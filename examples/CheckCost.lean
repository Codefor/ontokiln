import Lean.Data.Json
import src.engine.Cost

/-! Read the SDK capacity driver's JSONL. The fixture is a collection of
disjoint ten-node chains. This checker uses the independent Lean laws, never
the driver's predicted length as an input to another expectation. The JSON
adapter and raw metadata length are observations, outside the proofs. -/
open Lean
namespace Capacity

abbrev Read := Except String

def one (rows : List Json) (key : String) : Read Json := do
  let [j] := rows.filter fun j => (j.getObjVal? key).isOk
    | throw s!"expected exactly one {key} record"
  return j

def expect (j : Json) (field : String) (value : Json) : Read Unit := do
  unless (← j.getObjVal? field) == value do throw s!"mismatch {field}"

-- 0..n-1 each have one digit plus one per crossed decimal threshold.
-- The maximum fixture contains ten million nodes.
def dictionary (n : Nat) (plain : Bool) : Nat :=
  let thresholds := [10,100,1000,10000,100000,1000000]
  14*n + (thresholds.map fun t => n-t).sum +
    "<urn:scale:next>".length + "<urn:scale:ref>".length +
    if plain then 0 else "<urn:scale:reach>".length

def check (facts : Nat) (rows : List Json) : Read Nat := do
  unless 10000 ≤ facts && facts ≤ 1000000000 && facts % 1000 == 0 do
    throw "unsupported chain size"
  let header ← one rows "suite"
  expect header "suite" (.str "v4-chains/v1")
  expect header "facts" (toJson facts)
  expect header "serial_reload" (toJson true)
  expect header "resident_only" (toJson false)
  let profile ← (← header.getObjVal? "profile").getStr?
  let plain := profile == "no-rules-v1"
  unless plain || profile == "datalog-v1" do throw "unsupported profile"
  let n := facts / 100
  let added := if plain then 0 else facts / 1000 * 45
  let terms := n + if plain then 2 else 3
  let q := facts + added
  let d := dictionary n plain
  let stats ← one rows "closure"
  expect stats "explicit" (toJson facts)
  expect stats "inferred" (toJson added)
  expect stats "closure" (toJson q)
  expect stats "terms" (toJson terms)
  let size ← one rows "predicted_pack_bytes"
  expect size "terms" (toJson terms)
  expect size "quads" (toJson q)
  expect size "origins" (toJson facts)
  expect size "dictionary_bytes" (toJson d)
  let metadata ← (← size.getObjVal? "metadata_bytes").getNat?
  let body := Cost.body terms q facts d metadata
  expect size "predicted_pack_bytes" (toJson (body + 52))
  let costs ← one rows "indexed_payload_bytes"
  expect costs "compact_limit_bytes" (toJson (Cost.compactLimit q facts 0))
  expect costs "indexed_payload_bytes" (toJson (Cost.indexedBytes q facts))
  expect costs "describe_hash_bytes" (toJson (Cost.hashWork false body))
  expect costs "manifest_reload_hash_bytes" (toJson (Cost.hashWork true body))
  let pairs ← one rows "governed_edges"
  let edges := 9 * (n / 10)
  let matches₂ := 8 * (n / 10)
  expect pairs "governed_edges" (toJson edges)
  expect pairs "probe_bound" (toJson (Cost.boundProbes q))
  expect pairs "hash_bytes" (toJson (Cost.hashPayload edges))
  expect pairs "hash_count" (toJson matches₂)
  expect pairs "bind_count" (toJson matches₂)
  expect pairs "hash_scans" (toJson (2*edges))
  expect pairs "bind_scans" (toJson (edges + matches₂))
  let bind := Cost.work true q edges + Cost.seekBatch q edges 0 + 2 * matches₂
  expect pairs "bind_work" (toJson bind)
  let hashed ← (← pairs.getObjVal? "hash_work").getNat?
  unless 0 < hashed && hashed < bind do throw "hash work outside expected interval"
  -- The first key of POS is fixed, so the object varies first. DISTINCT
  -- subject needs a bitmap, or a complete subject-ordered SPO scan.
  let unique ← one rows "unique_subjects"
  let words := Cost.seenWords terms
  expect unique "unique_subjects" (toJson edges)
  expect unique "ordered_subjects" (toJson edges)
  expect unique "bitmap_bytes" (toJson (4 * words))
  expect unique "ordered_bytes" (toJson 0)
  expect unique "indexed_work" (toJson (Cost.work true q edges + 2 * edges + words))
  expect unique "ordered_work" (toJson (q + 2 * edges))
  expect unique "ordered_reads" (toJson q)
  -- Exactly the last edge in each chain has no successor. Its unbound
  -- OPTIONAL cell contributes a solution but not a distinct bound value.
  expect unique "optional_rows" (toJson (Cost.leftCeiling edges 1))
  expect unique "optional_misses" (toJson (n / 10))
  expect unique "unique_ends" (toJson matches₂)
  expect unique "optional_bytes" (toJson (4 * words))
  expect unique "optional_work"
    (toJson (Cost.work true q edges + Cost.seekBatch q edges 0 + matches₂ + 3 * edges + words))
  let filtered ← one rows "pinned_refs"
  expect filtered "pinned_refs" (toJson 99)
  expect filtered "pin_reads" (toJson 99)
  expect filtered "pin_ops" (toJson (Cost.evalCost 3 99))
  expect filtered "pin_work" (toJson (Cost.work true q 99 + 99 + Cost.evalCost 3 99))
  expect filtered "filter_misses" (toJson (n / 10))
  expect filtered "filter_ops" (toJson (Cost.evalCost 2 edges))
  expect filtered "filter_work"
    (toJson (Cost.work true q edges + Cost.seekBatch q edges 0 + matches₂ + 2 * edges + Cost.evalCost 2 edges))
  expect filtered "sample_probes" (toJson 32)
  expect filtered "sample_total" (toJson (32*99))
  expect filtered "sample_peak" (toJson 99)
  expect filtered "sample_rows" (toJson (Cost.sampleOutput edges (32*99)))
  let uniform := (facts - edges + terms - 1) / terms
  expect filtered "sample_fanout" (toJson (Cost.calibrated uniform (32*99)))
  let batch ← one rows "batch_count"
  let hits := 99 * edges
  let price := Cost.work true q edges + Cost.batchRead (Cost.boundProbes q) edges hits + hits
  expect batch "batch_count" (toJson hits)
  expect batch "batch_reads" (toJson (hits + edges))
  expect batch "batch_work" (toJson price)
  expect batch "batch_quote" (toJson price)
  expect batch "batch_peak" (toJson 0)
  let blocks ← one rows "block_rows"
  expect blocks "block_rows" (toJson hits)
  expect blocks "block_quote" (toJson (Cost.blockBytes 1 edges))
  expect blocks "block_peak" (toJson (Cost.blockBytes 1 edges))
  expect blocks "block_reserved" (toJson (Cost.blockBytes 1 edges))
  expect blocks "block_live" (toJson 0)
  expect blocks "block_work" (toJson price)
  if !plain && facts == 100000000 then
    let admission ← one rows "admission_rows"
    let intermediate := 45 * (n / 10)
    let full := 285 * (n / 10)
    let depth := Cost.boundProbes q
    let actual := Cost.work true q edges + Cost.batchRead depth edges edges +
      Cost.batchRead depth edges intermediate + Cost.batchRead depth intermediate full + full
    expect admission "admission_rows" (toJson full)
    expect admission "admission_work" (toJson actual)
    expect admission "admission_peak" (toJson (Cost.blockBytes 1 edges))
    expect admission "admission_low_work" (toJson (actual - 1))
    expect admission "admission_low_bytes_work" (toJson 0)
    expect admission "admission_live" (toJson 0)
    let quote ← (← admission.getObjVal? "admission_quote").getNat?
    unless actual < quote do throw "admission quote must exceed metered work"
  expect batch "hybrid_count" (toJson (7 * (n / 10)))
  expect batch "hybrid_peak" (toJson (Cost.hashPayload edges))
  expect batch "hybrid_live" (toJson 0)
  let hybrid ← (← batch.getObjVal? "hybrid_work").getNat?
  let cap ← (← batch.getObjVal? "hybrid_cap").getNat?
  unless 0 < hybrid && hybrid ≤ cap do throw "hybrid work outside budget"
  let anchor ← one rows "anchor_reads"
  expect anchor "anchor_reads" (toJson 101)
  expect anchor "anchor_rows" (toJson 99)
  expect anchor "governed_derived" (toJson 9)
  expect anchor "governed_rounds" (toJson 10)
  expect anchor "rule_peak_bytes" (toJson (4 + 9*20))
  let inv ← (← one rows "inventory").getObjVal? "inventory"
  expect inv "bytes" (toJson (body + 52))
  let final ← one rows "status"
  expect final "status" (.str "pass")
  expect final "scope" (.str "serial_reload")
  unless rows.getLast? == some final do throw "trailing events"
  for name in ["save","describe","verified_serial_reload","concurrent_queries","governed","governed_hash","governed_bind",
      "distinct_index","distinct_ordered","optional_distinct","filter_and_sample"] do
    let [stage] := rows.filter fun j => (j.getObjVal? "end").toOption == some (.str name)
      | throw s!"missing or repeated {name}"
    expect stage "success" (toJson true)
  return body + 52

def run (facts : Nat) (raw : String) : Read Nat := do
  let lines := (raw.splitOn "\n").filter (· != "")
  check facts (← lines.mapM Json.parse)

end Capacity

def main (args : List String) : IO UInt32 := do
  let [count, file] := args | do
    IO.eprintln "usage: ontokiln-check-cost FACTS SERIAL-RELOAD.jsonl"
    return 2
  let some facts := count.toNat? | return 2
  match Capacity.run facts (← IO.FS.readFile file) with
  | .ok bytes => IO.println s!"accepted {facts} facts, {bytes} Pack bytes"; return 0
  | .error msg => IO.eprintln msg; return 1
