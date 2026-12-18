"""Ground RDFS entailment and exact positive Datalog closures on small graphs."""

import json
import tempfile
from pathlib import Path

import clingo
from owlrl import DeductiveClosure, RDFS_Semantics
from rdflib import Graph, Namespace, RDF, URIRef

from cli import run
from rdf import fixture


def rows(binary, work, view="closure", *, named=False):
    keys = "gspo" if named else "spo"
    body = "GRAPH ?g { ?s ?p ?o }" if named else "?s ?p ?o"
    query = work / "rows.rq"
    query.write_text("SELECT " + " ".join("?" + k for k in keys) + " WHERE { " + body + " }")
    result = run(binary, "query", "--pack", work / "p", "--query", query, "--view", view)
    assert result["head"]["vars"] == list(keys)
    bindings = result["results"]["bindings"]
    assert all(row[k]["type"] == "uri" for row in bindings for k in keys)
    facts = {tuple(row[k]["value"] for k in keys) for row in bindings}
    assert len(facts) == len(bindings), "duplicate physical fact"
    return facts


def materialize(binary, work, source):
    data = work / "data"
    data.mkdir()
    (data / source.name).write_bytes(source.read_bytes())
    info = run(binary, "build", "--sources", data, "--pack", work / "p",
               "--profile", "rdfs-supported-v1")
    assert info["fixpoint_reached"] is True
    return info


def w3c_rdfs(binary, root):
    manifest = root / "rdf/rdf11/rdf-mt/manifest.ttl"
    mf = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#")
    tests = Graph().parse(manifest)
    # Ground RDFS conclusions, including cycles, conjunctive domain/range and
    # negative tests for tempting but unsound converses of the six rules.
    cases = {
        "rdfs-no-cycles-in-subClassOf-test001": True,
        "rdfs-no-cycles-in-subPropertyOf-test001": True,
        "rdfs-subPropertyOf-semantics-test001": True,
        "horst-01-subClassOf-intensional": False,
        "horst-01-subPropertyOf-intensional": False,
        "rdfs-domain-and-range-intensionality-domain": False,
        "rdfs-domain-and-range-intensionality-range": False,
    }
    for name, positive in cases.items():
        case = URIRef(manifest.as_uri() + "#" + name)
        kind = mf.PositiveEntailmentTest if positive else mf.NegativeEntailmentTest
        assert (case, RDF.type, kind) in tests, name
        def local(predicate):
            ref = tests.value(case, predicate, any=False)
            folder = str(ref).rsplit("/", 2)[1]
            return fixture(manifest.parent / folder, ref)

        source = local(mf.action)
        target = Graph().parse(local(mf.result))
        assert target and all(isinstance(t, URIRef) for triple in target for t in triple)
        oracle = Graph().parse(source)
        DeductiveClosure(RDFS_Semantics).expand(oracle)
        assert (set(target) <= set(oracle)) == positive, f"owlrl: {name}"
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            materialize(binary, work, source)
            required = {tuple(map(str, triple)) for triple in target}
            assert (required <= rows(binary, work)) == positive, f"OntoKiln: {name}"
    print(f"RDFS / W3C ground entailment: {len(cases)} checked with owlrl")


PREFIXES = """
@prefix : <urn:> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
"""


def profile(binary, work):
    # Independent, exact delta for all six rules. One type has two proofs,
    # one consequence is already asserted, and :ignored occurs only in :g.
    source = work / "input.trig"
    default = PREFIXES + """
        :p rdfs:subPropertyOf :q . :q rdfs:subPropertyOf :r .
        :A rdfs:subClassOf :B . :B rdfs:subClassOf :C .
        :r rdfs:domain :A ; rdfs:range :B .
        :x :p :y ; :q :y ; a :B .
    """
    source.write_text(default + ":g { :ignored :p :y . }")
    delta = Graph().parse(data=PREFIXES + """
        :p rdfs:subPropertyOf :r . :A rdfs:subClassOf :C .
        :x :r :y ; a :A, :C . :y a :B, :C .
    """, format="turtle")
    oracle = Graph().parse(data=default, format="turtle")
    before = set(oracle)
    DeductiveClosure(RDFS_Semantics).expand(oracle)
    # owlrl includes additional axiomatic consequences outside this profile.
    assert set(delta) <= set(oracle) - before
    stats = materialize(binary, work, source)
    actual = rows(binary, work, "inferred")
    expected = {tuple(map(str, triple)) for triple in delta}
    assert actual == expected, actual ^ expected
    assert stats["inferred_facts"] == len(expected) == 7
    print("RDFS / exact supported profile: 6 rules, 7 new facts, named input isolated")


def datalog(binary, work):
    # All directed graphs on three vertices, including loops. Distinct graph
    # names share vertices, so dropping a join on the graph leaks answers.
    data = work / "data"
    data.mkdir()
    seeds = {(g, x, y) for g in range(512) for x in range(3) for y in range(3)
             if g & (1 << (3 * x + y))}
    (data / "edges.nq").write_text("".join(
        f"<urn:v{x}> <urn:edge> <urn:v{y}> <urn:g{g}> .\n" for g, x, y in sorted(seeds)
    ))
    # Independent positive program. Its only stable model is the least closure.
    solver = clingo.Control(["0"])
    facts = "".join(f"edge({g},{x},{y}).\n" for g, x, y in sorted(seeds))
    solver.add("base", [], facts + """
        reach(G,X,Y) :- edge(G,X,Y).
        reach(G,X,Y) :- reach(G,X,Z), reach(G,Z,Y).
        cycle(G,X,X) :- reach(G,X,X).
    """)
    solver.ground([("base", [])])
    with solver.solve(yield_=True) as handle:
        (atoms,) = [model.symbols(atoms=True) for model in handle]
    expected = set()
    for atom in atoms:
        g, x, y = (term.number for term in atom.arguments)
        expected.add((f"urn:g{g}", f"urn:v{x}", "urn:" + atom.name, f"urn:v{y}"))
    # Graph 34 has 0→1 and 1→2, with exactly one extra transitive pair.
    assert {t[1:] for t in expected if t[0] == "urn:g34" and t[2] == "urn:reach"} == {
        ("urn:v0", "urn:reach", "urn:v1"), ("urn:v1", "urn:reach", "urn:v2"),
        ("urn:v0", "urn:reach", "urn:v2"),
    }
    rules = work / "rules.json"
    rules.write_text(json.dumps([
        dict(rule_id="seed", head=["?g", "?x", "<urn:reach>", "?y"],
             body=[["?g", "?x", "<urn:edge>", "?y"]]),
        dict(rule_id="join", head=["?g", "?x", "<urn:reach>", "?y"],
             body=[["?g", "?x", "<urn:reach>", "?z"], ["?g", "?z", "<urn:reach>", "?y"]]),
        dict(rule_id="cycle", head=["?g", "?x", "<urn:cycle>", "?x"],
             body=[["?g", "?x", "<urn:reach>", "?x"]]),
    ]))
    stats = run(binary, "build", "--sources", data, "--pack", work / "p",
                "--profile", "datalog-v1", "--rules", rules)
    asserted = {t for t in expected if t[2] == "urn:edge"}
    assert stats["fixpoint_reached"] is True and stats["quads"] == len(expected)
    for view, wanted in [("asserted", asserted), ("inferred", expected - asserted),
                         ("closure", expected)]:
        got = rows(binary, work, view, named=True)
        assert got == wanted, (view, sorted(got ^ wanted)[:5])
    print(f"Datalog / clingo: 512 edge sets, {len(asserted)} asserted, "
          f"{len(expected) - len(asserted)} inferred, 3 views")


def check(binary: Path, root: Path):
    w3c_rdfs(binary, root)
    for test in (profile, datalog):
        with tempfile.TemporaryDirectory() as directory:
            test(binary, Path(directory))
