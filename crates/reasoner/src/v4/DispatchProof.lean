import crates.reasoner.src.v4.DeliveryProof
import crates.reasoner.src.v4.ScanRequest

/-! Q4. Observe the call made by Rust plan and dispatch. Use a recording
implementation of Streams, so a dropped key, a changed graph, or a wrong
view can be detected before a consuming iterator filters any rows. -/
open Aeneas Aeneas.Std ontokiln_reasoner.v4
open scoped Aeneas
namespace DatasetRoute.Delivery

def record : delivery.Streams Unit Unit Request where
  empty := .ok .empty
  added _ := .ok .added
  union _ k v _ := .ok (.union (column k 0) (column k 1) (column k 2) (origin v))
  named _ k g v := .ok (.named (column k 0) (column k 1) (column k 2) g (origin v))
where
  column (k : Keys) (i : Fin 3) := k.val[i.val]'(by simp)

def graphKey {T : Type} : Option (Option (overlay.Encoded T)) → Option (Option (Option U32))
  | some none => none
  | none => some (some none)
  | some (some g) => some (physical (some g))

theorem dispatch_exact {T : Type} (names : Slice U32) (v : View)
    (s p o : Option (overlay.Encoded T)) (g : Option (Option (overlay.Encoded T))) :
    (do let scan ← delivery.plan names s p o g
        delivery.dispatch record () scan v ()) ⦃ call =>
      call = request (fun id => decide (id ∈ names.val)) (origin v)
        (physical s) (physical p) (physical o) (graphKey g) ⦄ := by
  apply Aeneas.Std.WP.spec_bind (plan_correct names s p o g)
  rintro scan rfl
  cases physical s <;> cases physical p <;> cases physical o <;>
    rcases g with _ | (_ | (_ | id)) <;>
    simp [request, graphKey, physical, selection, constraints, delivery.dispatch, record, record.column]
  split_ifs <;> simp

/-- Once the two sets are enumerated faithfully and the closure directory
is their union, the call depends solely on the physical graph/flag pairs. -/
theorem at_view {T : Type} (a b c : Slice U32) (xs : List (U32 × Bool)) (d : U32)
    (ha : ∀ k, k ∈ a.val ↔ Listed xs d k (some true))
    (hb : ∀ k, k ∈ b.val ↔ Listed xs d k (some false))
    (hc : ∀ k, k ∈ c.val ↔ k ∈ a.val ∨ k ∈ b.val)
    (v : View) (s p o : Option (overlay.Encoded T)) (g : Option (Option (overlay.Encoded T))) :
    (do let ns ← delivery.names_for v a b c
        let scan ← delivery.plan ns s p o g
        delivery.dispatch record () scan v ()) ⦃ call =>
      call = request (admitted xs d (origin v)) (origin v)
        (physical s) (physical p) (physical o) (graphKey g) ⦄ := by
  apply Aeneas.Std.WP.spec_bind (names_for_correct v a b c xs d ha hb hc)
  intro ns selected
  have eq : (fun id => decide (id ∈ ns.val)) = admitted xs d (origin v) := by
    funext id
    apply Bool.eq_iff_iff.mpr
    simp [selected, admitted_iff]
  rw [← eq]
  exact dispatch_exact ns v s p o g

end DatasetRoute.Delivery
