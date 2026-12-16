import src.query.Mixed
import src.query.ConstructChain

/-! A projection transports all its rows through the existing history.
A template extends the history by one scope. The same step relation
drives the unbounded reference proof and the extracted Rust loop. -/
namespace RDF.Mixed
open Algebra Derived Fresh

def Aligned (base : Data) (qs : List Stage) (ms : List Move) (actual prior : List Triple) :=
  Fresh.Aligned base (plans qs) ms actual prior ∧
  ∀ m ∈ ms, ∀ q ∈ qs, CleanPlan m.scope (reader q)

variable {base : Data} {prior actual : List Triple} {q : Stage} {qs : List Stage}
    {ms : List Move} {xs ys : Bag} {s : String}

private def spo (r : Row) := statement (r.lookup "s") (r.lookup "p") (r.lookup "o")

private theorem carry_spo (ms : List Move) (r : Row) :
    (spo r).map (carry triple ms) = spo (carry row ms r) := by
  induction ms with
  | nil => simp [carry]
  | cons m ms ih =>
    have eq : (spo r).map (carry triple (m :: ms)) =
        ((spo r).map (carry triple ms)).map (triple m.scope m.forward) := by
      cases spo r <;> rfl
    rw [eq,ih]
    simp only [spo,statement_map,carry,Fresh.lookup_row]

private theorem carry_select (ms : List Move) (cols : List String) (xs : Bag) :
    (fromSelect cols xs).map (List.map (carry triple ms)) =
      fromSelect cols (xs.map (carry row ms)) := by
  unfold fromSelect
  cases ["s","p","o"].all cols.contains with
  | false => rfl
  | true =>
    change (xs.mapM spo).map _ = (xs.map _).mapM spo
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      rw [List.map_cons,List.mapM_cons,List.mapM_cons,← carry_spo,← ih]
      cases spo r <;> cases xs.mapM spo <;> rfl

theorem select_exact (ms : List Move) (cols : List String)
    (p : (xs.map (carry row ms)).Perm ys) :
    Option.Rel List.Perm ((fromSelect cols xs).map (List.map (carry triple ms)))
      (fromSelect cols ys) := by
  rw [carry_select]
  unfold fromSelect
  cases ["s","p","o"].all cols.contains with
  | false => exact .none
  | true => exact map_perm spo p

private theorem select_free {ts cols out} (h : Available s ts xs)
    (eq : fromSelect cols xs = some out) : priorFree s out := by
  unfold fromSelect at eq
  cases test : ["s","p","o"].all cols.contains <;> rw [test] at eq
  · cases eq
  change xs.mapM spo = some out at eq
  induction xs generalizing out with
  | nil => cases eq; simp [priorFree]
  | cons r xs ih =>
    rw [List.mapM_cons] at eq
    cases a : spo r <;> rw [a] at eq
    · cases eq
    cases b : xs.mapM spo <;> rw [b] at eq
    · cases eq
    cases eq
    intro t m
    rcases List.mem_cons.mp m with rfl | rest
    · simp only [spo,statement,Option.bind_eq_bind,Option.bind_eq_some_iff] at a
      obtain ⟨_,ha,_,_,_,hc,u,ch,hu⟩ := a
      cases hu
      have typed := (check_exact _ _).mp ch
      cases u
      simp [flatten] at typed
      obtain ⟨_,rfl,_,rfl⟩ := typed
      exact ⟨h.2 r List.mem_cons_self _ _ ha,h.2 r List.mem_cons_self _ _ hc⟩
    · exact ih ⟨h.1,fun _ k => h.2 _ (List.mem_cons_of_mem _ k)⟩ b t rest

private theorem same_inputs (q : Plan) (ok : ∀ m ∈ ms, CleanPlan m.scope q) :
    q.patterns.map (carry pattern ms) = q.patterns ∧ q.initial.map (carry row ms) = q.initial := by
  induction ms with
  | nil => simp [show carry pattern [] = id from rfl,show carry row [] = id from rfl]
  | cons m ms ih =>
    have past := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    rw [show carry pattern (m :: ms) = pattern m.scope m.forward ∘ carry pattern ms from rfl,
      show carry row (m :: ms) = row m.scope m.forward ∘ carry row ms from rfl,
      ← List.map_map,← List.map_map,past.1,past.2]
    exact same_plan (ok m List.mem_cons_self) _

/-- The two emissions either both fail, or extend the same aligned prefix.
Only template invocations can introduce a new move. -/
theorem advance (safe : Safe base prior (q :: qs)) (a : Aligned base (q :: qs) ms actual prior)
    (p : xs.Perm (canonical q (overlay base actual))) :
    Option.Rel (fun more want =>
      Safe base (prior ++ want) qs ∧ ∃ extra : List Move,
        extra.map Move.scope = (plans [q]).map Plan.scope ∧
        Aligned base qs (extra ++ ms) (actual ++ more) (prior ++ want))
      (emit q xs) (reference q (overlay base prior)) := by
  cases q with
  | build plan =>
    obtain ⟨m,scope,next⟩ := Fresh.advance (q := plan) (qs := plans qs) safe.1 a.1 p
    refine .some ⟨⟨later safe.1,fun s h t ht =>
      safe.2 s (List.mem_cons_of_mem _ h) t (List.mem_cons_of_mem _ ht)⟩,
      [m],by simp [scope,plans],next,?_⟩
    intro u hu t ht
    rcases List.mem_cons.mp hu with rfl | old
    · rw [scope]
      exact safe.2 _ List.mem_cons_self _ (List.mem_cons_of_mem _ ht)
    · exact a.2 _ old _ (List.mem_cons_of_mem _ ht)
  | project ps init cols unique =>
    let k := Stage.project ps init cols unique
    have fixed := same_inputs (reader k) (ms := ms) (fun m h => a.2 m h k List.mem_cons_self)
    have read := read_aligned a.1 (reader k).patterns (reader k).initial cols unique
    rw [fixed.1,fixed.2] at read
    have bags : (xs.map (carry row ms)).Perm (canonical k (overlay base prior)) :=
      (p.map _).trans read
    have pair := select_exact ms cols bags
    change Option.Rel _ (fromSelect cols xs) (fromSelect cols (canonical k (overlay base prior)))
    cases x : fromSelect cols xs <;> rw [x] at pair
    · cases y : fromSelect cols (canonical k (overlay base prior)) <;> rw [y] at pair
      · exact .none
      · cases pair
    case some more =>
      cases y : fromSelect cols (canonical k (overlay base prior)) <;> rw [y] at pair
      · cases pair
      case some want =>
        cases pair with
        | some perm =>
          refine .some ⟨⟨⟨safe.1.1,?_⟩,fun _ h _ ht => safe.2 _ h _ (List.mem_cons_of_mem _ ht)⟩,
            [],rfl,⟨a.1.stable,by rw [List.map_append]; exact a.1.rows.append perm⟩,
            fun _ h _ ht => a.2 _ h _ (List.mem_cons_of_mem _ ht)⟩
          intro s h
          obtain ⟨d,free,clean⟩ := safe.1.2 s h
          have added := select_free (available (overlay_clean d free) (safe.2 s h k List.mem_cons_self)) y
          exact ⟨d,fun t mem => (List.mem_append.mp mem).elim (free t) (added t),clean⟩

/-- Arbitrary finite mixed requests, including malformed SELECT rows.
A history chosen for a prefix must remain the suffix of the final history. -/
theorem chain (safe : Safe base prior qs) (a : Aligned base qs ms actual prior)
    {choose : Stage → Data → Bag} (order : ∀ q d, (choose q d).Perm (canonical q d)) :
    Option.Rel (fun out wanted => ∃ extra : List Move,
      extra.map Move.scope = ((plans qs).map Plan.scope).reverse ∧
      Fresh.Aligned base [] (extra ++ ms) out wanted)
      (run base choose actual qs) (run base canonical prior qs) := by
  induction qs generalizing ms actual prior with
  | nil => exact .some ⟨[],rfl,a.1⟩
  | cons q qs ih =>
    have step := advance safe a (order q _)
    rw [run,run]
    change Option.Rel _ ((emit q _).bind _) ((reference q (overlay base prior)).bind _)
    generalize emit q (choose q (overlay base actual)) = x at step ⊢
    generalize reference q (overlay base prior) = y at step ⊢
    cases step with
    | none => exact .none
    | @some more want h =>
      obtain ⟨ok,new,scopes,aligned⟩ := h
      have tail := ih ok aligned
      simp only [Option.bind_some]
      generalize run base choose (actual ++ more) qs = l at tail ⊢
      generalize run base canonical (prior ++ want) qs = r at tail ⊢
      cases tail with
      | none => exact .none
      | some done =>
        obtain ⟨later,eq,final⟩ := done
        refine .some ⟨later ++ new,?_,by rwa [List.append_assoc]⟩
        cases q <;> simp [eq,scopes,plans]

theorem as_steps (seed closed : List Quad) (v : View) (prior : List Triple) (qs : List Stage) :
    steps seed closed v prior (qs.map reference) =
      run ⟨unionGraph seed closed v,(data seed closed v).named⟩ canonical prior qs := by
  induction qs generalizing prior with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons,steps,run,Option.bind_eq_bind,ih]
    rfl

end RDF.Mixed
