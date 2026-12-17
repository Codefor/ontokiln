import Std

/-! IDs are ranks of canonical spellings in sorted input. Every local
    occurrence maps back to its spelling, even when documents share terms.
    Document identity belongs to the input batch, independent of graph ID. -/
namespace SourceIds

structure Word (T Tag Key : Type) where
  text : T
  tag : Tag
  slot : Key

variable {T Tag Key Q D : Type}

structure Index (T Tag Key : Type) where
  entries : List (T × Tag)
  lookup : Key → Nat

def put [DecidableEq Key] (x : Index T Tag Key) (slot : Key) (id : Nat) :=
  { x with lookup := fun k => if k = slot then id else x.lookup k }

def lastText (xs : List (T × Tag)) := xs.getLast?.map Prod.fst

def insert [DecidableEq T] [DecidableEq Key]
    (x : Index T Tag Key) (w : Word T Tag Key) : Index T Tag Key :=
  if lastText x.entries = some w.text then put x w.slot (x.entries.length - 1)
  else put { x with entries := x.entries ++ [(w.text, w.tag)] } w.slot x.entries.length

def index [DecidableEq T] [DecidableEq Key] (x : Index T Tag Key) (ws : List (Word T Tag Key)) :=
  if (ws.foldl insert x).entries.length < 4294967295 then some (ws.foldl insert x) else none

def resolves (x : Index T Tag Key) (w : Word T Tag Key) :=
  x.entries[x.lookup w.slot]?.map Prod.fst = some w.text

section
variable [DecidableEq T] [DecidableEq Key]

theorem grows (x : Index T Tag Key) (ws : List (Word T Tag Key)) :
    x.entries.length ≤ (ws.foldl insert x).entries.length := by
  induction ws generalizing x with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    apply Nat.le_trans _ (ih (insert x w))
    unfold insert
    split <;> simp [put]

theorem fresh (x : Index T Tag Key) (w : Word T Tag Key) : resolves (insert x w) w := by
  unfold resolves insert
  split
  · rename_i h
    simpa [put, lastText, List.getLast?_eq_getElem?] using h
  · simp [put]

theorem preserves (x : Index T Tag Key) (w v : Word T Tag Key)
    (apart : w.slot ≠ v.slot) (ok : resolves x w) : resolves (insert x v) w := by
  have fits : x.lookup w.slot < x.entries.length := by
    apply Nat.lt_of_not_le
    intro h
    simp [resolves, List.getElem?_eq_none h] at ok
  unfold resolves insert
  split <;> simpa [put, apart, List.getElem?_append_left fits, resolves] using ok

theorem all_resolve (x : Index T Tag Key) (ws : List (Word T Tag Key))
    (unique : (ws.map Word.slot).Nodup) :
    ∀ w ∈ ws, resolves (ws.foldl insert x) w := by
  induction ws generalizing x with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    intro w mem
    rcases List.mem_cons.mp mem with rfl | rest
    · have keep (ys : List (Word T Tag Key)) (absent : w.slot ∉ ys.map Word.slot)
          (y : Index T Tag Key) (ok : resolves y w) : resolves (ys.foldl insert y) w := by
        induction ys generalizing y with
        | nil => exact ok
        | cons z zs recIH =>
          simp only [List.map_cons, List.mem_cons, not_or] at absent
          exact recIH absent.2 _ (preserves y w z absent.1 ok)
      exact keep vs unique.1 _ (fresh x w)
    · exact ih (insert x v) unique.2 w rest
end

def facts (ds : List (List Q × D)) : List (Q × D) :=
  ds.flatMap fun (qs, d) => qs.map (·, d)

theorem sources (ds : List (List Q × D)) :
    (facts ds).map Prod.fst = ds.flatMap Prod.fst ∧
    (facts ds).map Prod.snd = ds.flatMap (fun p => List.replicate p.1.length p.2) := by
  induction ds with
  | nil => simp [facts]
  | cons p ps ih =>
    rcases p with ⟨qs, d⟩
    have repeat_id : qs.map (fun _ => d) = List.replicate qs.length d := by
      induction qs <;> simp_all [List.replicate_succ]
    simpa [facts, Function.comp_def, repeat_id] using ih

/-- Keep the input sequence and all occurrences until Pack compaction.
An empty document contributes no facts but still occupies a metadata slot. -/
def occurrences (ds : List (String × List Q)) : List (String × Q) :=
  ds.flatMap fun (doc, qs) => qs.map (doc, ·)

def numbered (ds : List (String × List Q)) : List (List Q × Nat) :=
  ds.zipIdx.map fun (doc, i) => (doc.2, i)

end SourceIds

namespace SourceIds

/-- The local dictionary is dense. Lookups keep working even once the
    reserved sentinel prevents allocating another new ID. -/
def localId (existing : Option Nat) (count : Nat) : Option Nat :=
  match existing with
  | some n => some n
  | none => if count < 4294967295 then some count else none

end SourceIds
