import src.shacl.RdfValidation
import src.shacl.budget

/-! List constraints on parsed shapes. Every occurrence counts, even
when two positions refer to the same named shape. A conformance failure
aborts the group even if its Boolean value was already determined. -/
namespace RDF.Validation.Nested
open ShaclBudget.Memo

inductive Op where
  | any | all | one
  deriving DecidableEq

def decideList (op : Op) (xs : List Bool) : Bool :=
  match op with
  | .any => xs.any id
  | .all => xs.all id
  | .one => xs.count true == 1

def logic : Op → Logic
  | .any => .disjunction
  | .all => .conjunction
  | .one => .exclusive

variable {T S E : Type}

def collect (call : S → T → Except E Bool × S) (s : S) :
    List T → Except E (List Bool) × S
  | [] => (.ok [],s)
  | t :: ts =>
    match call s t with
    | (.error e,next) => (.error e,next)
    | (.ok b,next) =>
      let more := collect call next ts
      (more.1.map (b :: ·),more.2)

def combine (op : Op) (call : S → T → Except E Bool × S) (s : S) (ts : List T) :=
  let result := collect call s ts
  (result.1.map (decideList op), result.2)

inductive Clause where
  | leaf (test : Shape)
  | group (op : Op) (members : List Term)

inductive Issue where
  | cycle | depth | work | failed | exhausted | invalidState
  deriving DecidableEq

abbrev Key := Term × Term
abbrev Request := State Key Bool
abbrev Eval := Body Key Bool Issue

def errors : Errors Issue := ⟨.cycle,.depth,.work⟩

def terminal (s : Request) (answer : Option Bool) : Except Issue Bool × Request :=
  (match answer with | some b => .ok b | none => .error .failed,s)

/-- A parent may already use the last unit. A cached child can still run. -/
def invoke (depth work : Nat) (body : Eval) : Eval := fun s key =>
  if s.depth ≤ depth ∧ s.spent ≤ work then run errors depth work body s key
  else (.error .invalidState,s)

/-- Fuel bounds the model's recursion. The cache and active-key checks
run before the next body. Counted depth is independent of list length. -/
def layer (g : Graph) (lookup : Term → Clause) (depth work : Nat) : Nat → Eval
  | 0 => fun s _ => (.error .exhausted,s)
  | fuel + 1 => fun s key =>
    match lookup key.1 with
    | .leaf test => terminal s (test g key.2)
    | .group op names =>
      combine op (fun t child => invoke depth work (layer g lookup depth work fuel) t
        (child,key.2)) s names

def validate (g : Graph) (lookup : Term → Clause) (depth work : Nat) (root : Key) :=
  invoke depth work (layer g lookup depth work depth) empty root

def Valid {α : Type} : Except Issue α → Prop
  | .error .invalidState | .error .exhausted => False
  | _ => True

/-- SHACL §4.6 and §4.7.1. The focus belongs to the parent shape.
Each nonconforming value supplies its own RDF term. A failed check
invalidates all earlier rows, while retaining the request state. -/
def valueRows (base : Violation) (focus : Term) (call : S → Term → Except E Bool × S)
    (s : S) (vs : List Term) : Except E (List Violation) × S :=
  let result := collect call s vs
  (result.1.map (fun bs => (vs.zip bs).filterMap fun (v,ok) =>
    if ok then none else some { base with focus, value := some v }), result.2)

/-- One decision per value. A sibling match can exclude a value, but
cannot hide a later failure. All visits share state, including errors. -/
def siblingDecision (passed : Bool) (check : S → T → Except E Bool × S)
    (s : S) (others : List T) : Except E Bool × S :=
  let seen := collect check s others
  (seen.1.map (fun bs => passed && !(bs.any id)), seen.2)

def qualifiedValue (check : S → T → Except E Bool × S) (child : T)
    (others : List T) (s : S) : Except E Bool × S :=
  match check s child with
  | (.error e, next) => (.error e, next)
  | (.ok passed, next) => siblingDecision passed check next others

/-- Input values and siblings are already resolved and ordered. Failure
discards the whole count, while retaining the state of the failing visit. -/
def qualifiedCount {V : Type} (check : V → S → T → Except E Bool × S)
    (child : T) (others : List T) (s : S) (vs : List V) : Except E Nat × S :=
  let seen := collect (fun st v => qualifiedValue (check v) child others st) s vs
  (seen.1.map (fun bs => bs.count true), seen.2)

-- Refinement
/-- Bridge to the independent SHACL definition for any extensional
children. The operational result can additionally account for resource errors. -/
theorem logical_exact (op : Op) (g : Graph) (x : Term) (lookup : T → Shape)
    (call : S → T → Except E Bool × S)
    (agrees : ∀ s t, (call s t).1.toOption = lookup t g x) (s : S) (ts : List T) :
    (combine op call s ts).1.toOption = logical (logic op) (ts.map lookup) g x := by
  have all : (collect call s ts).1.toOption = (ts.map lookup).mapM (fun child => child g x) := by
    induction ts generalizing s with
    | nil => rfl
    | cons t ts ih =>
      rw [collect,List.map_cons,List.mapM_cons,← agrees s t]
      cases h : call s t with
      | mk answer next =>
        rw [← ih next]
        cases answer <;> cases h2 : (collect call next ts).1 <;> simp [h2,Except.map,Except.toOption]
  unfold combine logical
  dsimp only
  rw [← all]
  cases op <;> cases (collect call s ts).1 <;> rfl

private theorem collect_framed (work : Nat) (call : Request → T → Except Issue Bool × Request)
    (step : ∀ s t, s.spent ≤ work → Restored s (call s t).2 work)
    (s : Request) (ts : List T) (fits : s.spent ≤ work) :
    Restored s (collect call s ts).2 work := by
  induction ts generalizing s with
  | nil => exact unchanged s work fits
  | cons t ts ih =>
    have h := step s t fits
    rw [collect]
    cases e : call s t with
    | mk r next =>
      rw [e] at h
      cases r with
      | error => exact h
      | ok => exact compose h (ih next h.limit)

theorem layer_framed (g : Graph) (lookup : Term → Clause) (depth work fuel : Nat) :
    Framed (layer g lookup depth work fuel) work := by
  induction fuel with
  | zero => exact fun s _ fits => unchanged s work fits
  | succ n ih =>
    intro s key fits
    rw [layer]
    dsimp only
    cases lookup key.1 with
    | leaf => exact unchanged s work fits
    | group op names =>
      apply collect_framed work (fun t child =>
        invoke depth work (layer g lookup depth work n) t (child,key.2)) _ s names fits
      intro t child bound
      unfold invoke
      split
      · exact run_framed errors depth work ih t _ bound
      · exact unchanged t work bound

private theorem collect_valid (d w : Nat) (call : Request → T → Except Issue Bool × Request)
    (step : ∀ s t, s.depth = d → s.spent ≤ w →
      Valid (call s t).1 ∧ Restored s (call s t).2 w)
    (s : Request) (ts : List T) (level : s.depth = d) (fits : s.spent ≤ w) :
    Valid (collect call s ts).1 := by
  induction ts generalizing s with
  | nil => trivial
  | cons t ts ih =>
    have h := step s t level fits
    rw [collect]
    cases e : call s t with
    | mk r next =>
      rw [e] at h
      cases r with
      | error err => cases err <;> exact h.1
      | ok b =>
        have a := ih next (h.2.level.trans level) h.2.limit
        dsimp only
        cases l : (collect call next ts).1 with
        | ok => trivial
        | error err => rw [l] at a; cases err <;> exact a

private theorem invoke_valid (g : Graph) (lookup : Term → Clause) (depth work fuel : Nat)
    (s : Request) (key : Key) (level : s.depth ≤ depth) (fits : s.spent ≤ work)
    (enough : depth ≤ s.depth + fuel) :
    Valid (invoke depth work (layer g lookup depth work fuel) s key).1 := by
  induction fuel generalizing s key with
  | zero =>
    simp only [invoke,ite_eq_left (And.intro level fits),run]
    split
    · trivial
    split
    · trivial
    rw [ite_eq_left (show s.depth + 1 > depth by omega)]
    trivial
  | succ n ih =>
    simp only [invoke,ite_eq_left (And.intro level fits),run]
    split
    · trivial
    split
    · trivial
    split
    · trivial
    next room =>
      split
      · trivial
      next credit =>
        let start := { enter s key with spent := s.spent + 1 }
        have good : Valid (layer g lookup depth work (n+1) start key).1 := by
          rw [layer]
          dsimp only
          cases lookup key.1 with
          | leaf test => cases h : test g key.2 <;> simp [terminal,h,Valid]
          | group op names =>
            let call := fun t child =>
              invoke depth work (layer g lookup depth work n) t (child,key.2)
            have step : ∀ t child, t.depth = start.depth → t.spent ≤ work →
                Valid (call t child).1 ∧ Restored t (call t child).2 work := by
              intro t child same bound
              have eq : t.depth = s.depth + 1 := same
              have le : t.depth ≤ depth := by omega
              refine ⟨ih t _ le bound (by omega),?_⟩
              simp only [call,invoke,ite_eq_left (And.intro le bound)]
              exact run_framed errors depth work (layer_framed g lookup depth work n) t _ bound
            have ok := collect_valid start.depth work call step start names rfl (Nat.le_of_not_gt credit)
            change Valid ((collect call start names).1.map (decideList op))
            cases e : (collect call start names).1 with
            | ok => trivial
            | error err => rw [e] at ok; cases err <;> exact ok
        change Valid (finish key (layer g lookup depth work (n+1) start key)).1
        generalize layer g lookup depth work (n+1) start key = result at good ⊢
        obtain ⟨out,t⟩ := result
        cases out <;> exact good

/-- Starting empty, the model's recursion and state guards are unreachable.
Budget rejections, cycles and errors from leaf tests remain observable. -/
theorem validate_safe (g : Graph) (lookup : Term → Clause) (depth work : Nat) (root : Key) :
    Valid (validate g lookup depth work root).1 ∧
    Restored empty (validate g lookup depth work root).2 work := by
  refine ⟨invoke_valid g lookup depth work depth empty root (by simp [empty])
    (by simp [empty]) (by simp [empty]),?_⟩
  unfold validate invoke
  rw [ite_eq_left (by simp [empty])]
  exact run_framed errors depth work (layer_framed g lookup depth work depth) empty root
    (by simp [empty])

theorem valueRows_bound {S E : Type} (base : Violation) (focus : Term)
    (call : S → Term → Except E Bool × S) (s : S) (vs : List Term)
    (rows : List Violation) (ok : (valueRows base focus call s vs).1 = .ok rows) :
    rows.length ≤ vs.length := by
  unfold valueRows at ok
  cases h : (collect call s vs).1 <;> simp [h,Except.map] at ok
  subst rows
  exact Nat.le_trans (List.length_filterMap_le _ _) (by rw [List.length_zip]; exact Nat.min_le_left _ _)

end RDF.Validation.Nested
