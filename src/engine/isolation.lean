import Std

/-! Schema requests linearize while holding the Engine mutex. A change
    of configuration invalidates the entire previous table. A successful
    cache hit has to be observationally equivalent to fresh compilation.
    Each ordered derived query starts from its own empty overlay. -/
namespace Isolation

variable {K V E T F S : Type}

structure Cache (K V : Type) where
  config : Option K
  get : K → Option V

def empty : Cache K V := ⟨none, fun _ => none⟩

def Sound (compile : K → K → Except E V) (c : Cache K V) : Prop :=
  ∀ k v, c.get k = some v → ∃ config, c.config = some config ∧ compile config k = .ok v

def transaction [DecidableEq K] (compile : K → K → Except E V)
    (c : Cache K V) (config shape : K) : Except E V × Cache K V :=
  let table := if c.config = some config then c.get else fun _ => none
  match table shape with
  | some v => (.ok v, ⟨some config, table⟩)
  | none =>
    match compile config shape with
    | .error e => (.error e, ⟨some config, table⟩)
    | .ok v => (.ok v, ⟨some config, fun k => if k = shape then some v else table k⟩)

theorem transaction_correct [DecidableEq K] (compile : K → K → Except E V)
    (c : Cache K V) (ok : Sound compile c) (cfg key : K) :
    (transaction compile c cfg key).1 = compile cfg key ∧
    Sound compile (transaction compile c cfg key).2 := by
  let table := if c.config = some cfg then c.get else fun _ => none
  have valid : ∀ k v, table k = some v → compile cfg k = .ok v := by
    intro k v h
    by_cases eq : c.config = some cfg
    · obtain ⟨a, same, hit⟩ := ok k v (by simpa [table, eq] using h)
      rw [Option.some.inj (eq.symm.trans same)]
      exact hit
    · simp [table, eq] at h
  have good : Sound compile ⟨some cfg, table⟩ := fun k v h => ⟨_, rfl, valid k v h⟩
  unfold transaction
  dsimp only
  cases read : table key with
  | some v =>
    simp only [table] at read
    rw [read]
    exact ⟨(valid key v read).symm, good⟩
  | none =>
    simp only [table] at read
    rw [read]
    cases built : compile cfg key with
    | error => exact ⟨rfl, good⟩
    | ok v =>
      refine ⟨rfl, ?_⟩
      intro k x h
      refine ⟨cfg, rfl, ?_⟩
      change (if k = key then some v else table k) = some x at h
      split at h
      · rename_i same
        rw [same, ← Option.some.inj h]
        exact built
      · exact valid _ _ h

def schedule [DecidableEq K] (compile : K → K → Except E V) (c : Cache K V) :
    List (K × K) → List (Except E V)
  | [] => []
  | (cfg,key) :: rest =>
    let (answer, next) := transaction compile c cfg key
    answer :: schedule compile next rest

theorem all_schedules [DecidableEq K] (compile : K → K → Except E V)
    (requests : List (K × K)) (c : Cache K V) (ok : Sound compile c) :
    schedule compile c requests = requests.map (fun (cfg,key) => compile cfg key) := by
  induction requests generalizing c with
  | nil => rfl
  | cons req rest ih =>
    rcases req with ⟨cfg,key⟩
    obtain ⟨same, next⟩ := transaction_correct compile c ok cfg key
    simp [schedule, same, ih _ next]

abbrev Action (T F S E : Type) := S → T → List F → Except E (List F) × S

def chain (step : Action T F S E) (s : S) (acc : List F) : List T → Except E (List F)
  | [] => .ok acc
  | q :: qs =>
    match step s q acc with
    | (.error e, _) => .error e
    | (.ok more, next) => chain step next (acc ++ more) qs

/-- After acquiring a slot, a compiler completes that slot's identity, even
if the directory has since switched configuration. A failed or stopped
build publishes nothing. Slot identity includes the allocation, so a new
slot for a previously used configuration and shape still has a different key. -/
def completeSlot [DecidableEq K] (slots : K → Option V) (held : K) (built : Except E V) :
    K → Option V :=
  match built with
  | .error _ => slots
  | .ok v => fun key => if key = held then some v else slots key

theorem completeSlot_same [DecidableEq K] (slots : K → Option V) (held : K) (v : V) :
    completeSlot (E := E) slots held (.ok v) held = some v := by
  simp [completeSlot]

theorem completeSlot_retry [DecidableEq K] (slots : K → Option V) (held : K) (e : E) :
    completeSlot slots held (.error e) = slots := rfl

theorem completeSlot_other [DecidableEq K] (slots : K → Option V) {held current : K}
    (different : current ≠ held) (built : Except E V) :
    completeSlot slots held built current = slots current := by
  cases built <;> simp [completeSlot, different]

theorem completeSlot_commutes [DecidableEq K] (slots : K → Option V) {left right : K}
    (different : left ≠ right) (l r : Except E V) :
    completeSlot (completeSlot slots left l) right r =
      completeSlot (completeSlot slots right r) left l := by
  funext key
  cases l <;> cases r <;> simp only [completeSlot]
  by_cases leftKey : key = left
  · simp [leftKey, different]
  · simp [leftKey]

end Isolation
