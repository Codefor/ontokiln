import crates.pack.src.v4.matching_kernel.StoredProof
import crates.pack.src.v4.transfer

/-! Both creation and reload call the same Rust constructor. The wire
writer borrows all four physical columns from the resulting Pack. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
namespace PackMatching.Source

abbrev Owned := FactColumns (Vec RawQuad) (Vec U8) (Vec U64) (Vec U32)
abbrev Borrowed := FactColumns (Slice RawQuad) (Slice U8) (Slice U64) (Slice U32)

def contents (p : PackV4) :=
  RowTransfer.payload p.quads.val p.asserted.val (p.source_offsets.val.map UScalar.val) p.source_ids.val

theorem assemble_exact (terms : Vec String) (c : Owned) (s p o : Vec U32) (metadata : Metadata) :
    PackV4.assemble terms c s p o metadata ⦃ pack =>
      contents pack = RowTransfer.payload c.quads.val c.asserted.val
        (c.source_offsets.val.map UScalar.val) c.source_ids.val ∧
      pack.terms = terms ∧ pack.spo = s ∧ pack.pos = p ∧ pack.osp = o ∧ pack.metadata = metadata ⦄ := by
  simp [PackV4.assemble, contents]

theorem borrow_exact (p : PackV4) :
    PackV4.fact_columns p ⦃ c =>
      RowTransfer.payload c.quads.val c.asserted.val (c.source_offsets.val.map UScalar.val)
        c.source_ids.val = contents p ⦄ := by
  simp [PackV4.fact_columns, contents, alloc.vec.Vec.deref]

end PackMatching.Source
