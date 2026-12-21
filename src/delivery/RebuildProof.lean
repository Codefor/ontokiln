import RebuildRust
import src.delivery.RebuildCases
import src.engine.Product

/-! AP15. 'extracted' is regenerated from delivery::verify_rebuild and the
incremental Build branch. M, Q and D range over the types observed by the
Pack readers. This does not require the candidate to be correct. -/
namespace Rebuild

variable {M Q D : Type} [DecidableEq M] [DecidableEq Q] [DecidableEq D]

/-- A short loop or a missing comparison must fail at the corresponding
obligation, not just change an unrelated proof about parsing the source. -/
theorem comparison (a b : Snapshot M Q D) :
    check extracted a (some b) = true ↔ a = b := by
  simp only [check, extracted, header, column, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, Nat.sub_zero, List.all_eq_true, List.mem_range,
    and_true]
  constructor
  · rintro ⟨⟨hm, ht, hl⟩, rows⟩
    have eq : a.rows = b.rows := by
      apply List.ext_getElem hl
      intro i ha hb
      have fields := rows i ha
      rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at fields
      simp only [Option.map_some, Option.some.injEq] at fields
      exact Prod.ext fields.1 (Prod.ext fields.2.1 fields.2.2)
    cases a; cases b; simp_all
  · rintro rfl
    simp

theorem required_iff (a : Snapshot M Q D) (fresh : Option (Snapshot M Q D)) :
    check extracted a fresh = true ↔ required a fresh = true := by
  cases fresh with
  | none => simp [check, required]
  | some b =>
    rw [comparison]
    cases a; cases b; simp [required]

/-- Both the independent build's error and any comparison failure reject
the candidate. The verifier cannot satisfy this by always returning Err. -/
theorem accepts (a : Snapshot M Q D) (fresh : Option (Snapshot M Q D)) :
    check extracted a fresh = true ↔ fresh = some a := by
  cases fresh with
  | none => simp [check]
  | some b => rw [comparison, Option.some.injEq, eq_comm]

theorem publication (enabled ready : Bool) (a : Snapshot M Q D)
    (fresh : Option (Snapshot M Q D)) :
    reachesSave extracted enabled ready a fresh = true ↔
      ready = true ∧ (enabled = true → fresh = some a) := by
  cases enabled <;> simp [reachesSave, show extracted.propagate = true from rfl,
    accepts, and_comm]

/-- Instantiate the same comparison on the product model's decoded rows.
Keeping metadata, dictionary and the complete ordered row is lossless. -/
def logical (k : RDF.Product.ImageKey) : Snapshot (List UInt8) RDF.Quad String :=
  ⟨k.metadata, k.dictionary, k.rows.map fun r => (r.quad, r.asserted, r.origins)⟩

private def recover (s : Snapshot (List UInt8) RDF.Quad String) : RDF.Product.ImageKey :=
  ⟨s.metadata, s.terms, s.rows.map fun r => ⟨r.1, r.2.1, r.2.2⟩⟩

private theorem recover_logical (k : RDF.Product.ImageKey) : recover (logical k) = k := by
  simp [recover, logical, List.map_map, Function.comp_def]

theorem product_iff (a b : RDF.Product.ImageKey) :
    check extracted (logical a) (some (logical b)) = true ↔
      RDF.Product.verifyFull a b = true := by
  rw [comparison, RDF.Product.verify_full_iff]
  constructor
  · intro eq
    have h := congrArg recover eq
    rw [recover_logical, recover_logical] at h
    intro α f
    exact congrArg f h
  · intro same
    exact same logical

/-- The candidate was not assumed safe. If it reaches save with verification
enabled, even non-injective decoding cannot distinguish it from the independent
build. No converse is assumed for a decoder that throws away physical data. -/
theorem checked_read (a : Snapshot M Q D) (fresh : Option (Snapshot M Q D))
    (ready : Bool) (decode : Snapshot M Q D → RDF.Product.ImageKey)
    (passed : reachesSave extracted true ready a fresh = true) :
    ∃ b, fresh = some b ∧ RDF.Product.verifyFull (decode a) (decode b) = true := by
  have eq := ((publication true ready a fresh).mp passed).2 rfl
  exact ⟨a, eq, (RDF.Product.verify_full_iff _ _).mpr fun _ => rfl⟩

/-- A concrete mismatch is required to survive compilation of the changed
Rust and its projection. An unsupported syntax error cannot pass a control. -/
theorem rejects_changes :
    let b := Cases.sample
    let refuses := fun a => check extracted a (some b) = false
    refuses { b with metadata := 5 } ∧
    refuses { b with terms := ["x", "z"] } ∧
    refuses { b with rows := [(0, true, [0])] } ∧
    refuses { b with rows := [(0, true, [0]), (2, true, [0, 1])] } ∧
    check extracted ⟨4, ["x"], [(0, true, [])]⟩
      (some (⟨4, ["x"], [(0, false, [])]⟩ : Snapshot Nat Nat Nat)) = false ∧
    refuses { b with rows := [(0, true, [0]), (1, true, [1])] } ∧
    reachesSave extracted true true b none = false := by decide

end Rebuild
