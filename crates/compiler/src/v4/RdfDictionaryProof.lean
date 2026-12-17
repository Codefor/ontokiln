import crates.compiler.src.v4.SourceIdsProof
import crates.compiler.src.v4.RdfRemapProof

/-! Recover the global RDF vocabulary and its mapping from successful
source_ids.allocate. The sorted word stream may interleave documents
arbitrarily inside a run. Only spellings in this stream need a codec. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4
open scoped Aeneas
open RdfRefinement (Vocabulary)
namespace SourceIds.Source

abbrev TextWord := Word String U8 Key

def texts (x : TableView String) := x.entries.map Prod.fst

private theorem distinct_text {ts : List String} (order : ts.Pairwise (· < ·)) : ts.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  apply order.imp
  intro x y lt eq
  subst y
  exact _root_.Std.lt_irrefl lt

private theorem append_strict (ts : List String) (t : String)
    (sorted : ts.Pairwise (· < ·)) (bound : ∀ s ∈ ts, s ≤ t)
    (fresh : ts.getLast? ≠ some t) : (ts ++ [t]).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨sorted, by simp, ?_⟩
  intro s hs b hb
  have atEnd : b = t := List.mem_singleton.mp hb
  subst b
  apply _root_.Std.lt_of_le_of_ne (bound s hs)
  intro eq
  subst s
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hs
  cases r with
  | nil => exact fresh (by simp)
  | cons a r =>
    have lt := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 a (by simp)
    exact (_root_.Std.not_lt_of_ge (bound a (by simp))) lt

private theorem ranked (ws : List TextWord) (x : TableView String)
    (sorted : (ws.map Word.text).Pairwise (· ≤ ·)) (strict : (texts x).Pairwise (· < ·))
    (prior : ∀ s ∈ texts x, ∀ w ∈ ws, s ≤ w.text) :
    let out := ws.foldl insert x
    (texts out).Pairwise (· < ·) ∧
      ∀ s ∈ texts out, s ∈ texts x ∨ s ∈ ws.map Word.text := by
  induction ws generalizing x with
  | nil => simp [strict]
  | cons w ws ih =>
    rw [List.map_cons, List.pairwise_cons] at sorted
    have next : texts (insert x w) = texts x ∨ texts (insert x w) = texts x ++ [w.text] := by
      unfold insert
      split <;> simp [texts, put]
    have step : (texts (insert x w)).Pairwise (· < ·) := by
      unfold insert
      split
      · exact strict
      · rename_i ne
        simpa [texts, put] using append_strict (texts x) w.text strict
          (fun s hs => prior s hs w (by simp))
          (by simpa [texts, List.getLast?_map, lastText] using ne)
    have mem (s) (hs : s ∈ texts (insert x w)) : s ∈ texts x ∨ s = w.text := by
      rcases next with a | a
      · exact Or.inl (a ▸ hs)
      · simpa only [a, List.mem_append, List.mem_singleton] using hs
    obtain ⟨order, incl⟩ := ih (insert x w) sorted.2 step (by
      intro s hs t ht
      rcases mem _ hs with old | rfl
      · exact prior s old t (by simp [ht])
      · exact sorted.1 t.text (List.mem_map_of_mem ht))
    refine ⟨order, ?_⟩
    intro s hs
    rcases incl _ hs with old | rest
    · rcases mem _ old with orig | eq
      · exact Or.inl orig
      · exact Or.inr (by simp [eq])
    · exact Or.inr (by simp [rest])

variable {D I : Type} {it : source_ids.Items I (source_ids.Word String)}
    {items : I → List (source_ids.Word String)} {tb : source_ids.Table D String}
    {see : D → TableView String} {valid : D → Prop} {slot : Key → Prop}

/-- A successful allocation is strictly ordered, has no extra spelling,
and every word's slot contains the first index of its spelling. -/
def Ranks (ws : List (source_ids.Word String)) (x : TableView String) : Prop :=
  (texts x).length < RDF.Image.defaultId ∧ (texts x).Pairwise (· < ·) ∧
  (∀ s ∈ texts x, s ∈ ws.map source_ids.Word.text) ∧
  ∀ w ∈ ws, w.text ∈ texts x ∧ x.lookup (w.document, w.local) = (texts x).idxOf w.text

/-- Capacity counts distinct spellings, even across documents. -/
def fitsSpellings (ws : List (source_ids.Word String)) : Bool :=
  decide ((RDF.distinct (ws.map source_ids.Word.text)).length < RDF.Image.defaultId)

theorem allocation_ranks (iter : Stream it items) (law : TableLaw tb see valid slot)
    (i : I) (d : D) (ok : valid d) (empty : (see d).entries = [])
    (legal : ∀ w ∈ items i, slot (w.document, w.local))
    (unique : (((items i).map word).map Word.slot).Nodup)
    (sorted : ((items i).map source_ids.Word.text).Pairwise (· ≤ ·)) :
    source_ids.allocate it tb i d ⦃ r =>
      r.isSome = fitsSpellings (items i) ∧
      ∀ output, r = some output → Ranks (items i) (see output) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (allocate_correct iter law i d ok empty legal)
  intro r eq
  let ws := (items i).map word
  let final := ws.foldl insert (see d)
  have order : (ws.map Word.text).Pairwise (· ≤ ·) := by
    simpa [ws, List.map_map, word, Function.comp_def] using sorted
  have result := ranked ws (see d) order (by simp [texts, empty]) (by simp [texts, empty])
  have nd : (texts final).Nodup := distinct_text result.1
  have onlyInput (s) (hs : s ∈ texts final) : s ∈ (items i).map source_ids.Word.text := by
    simpa [texts, empty, ws, word, Function.comp_def] using result.2 s hs
  have located (w) (hw : w ∈ items i) :
      w.text ∈ texts final ∧ final.lookup (w.document, w.local) = (texts final).idxOf w.text := by
    have read : (texts final)[final.lookup (w.document, w.local)]? = some w.text := by
      rw [texts, List.getElem?_map]
      exact all_resolve (see d) ws unique (word w) (List.mem_map_of_mem hw)
    obtain ⟨hi, val⟩ := List.getElem?_eq_some_iff.mp read
    exact ⟨List.mem_of_getElem? read, by rw [← val, nd.idxOf_getElem]⟩
  have perm : (texts final).Perm (RDF.distinct ((items i).map source_ids.Word.text)) := by
    apply (List.perm_ext_iff_of_nodup nd (RDF.distinct_nodup _)).mpr
    intro s
    rw [RDF.mem_distinct]
    refine ⟨onlyInput s, ?_⟩
    intro hs
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
    exact (located w hw).1
  have count : final.entries.length = (RDF.distinct ((items i).map source_ids.Word.text)).length := by
    simpa only [texts, List.length_map] using perm.length_eq
  change r.map see = (if final.entries.length < 4294967295 then some final else none) at eq
  constructor
  · unfold fitsSpellings
    rw [← count, RDF.Image.defaultId]
    rw [← Option.isSome_map (f := see), eq]
    by_cases h : final.entries.length < 4294967295 <;> simp [h]
  · rintro out rfl
    rw [Option.map_some] at eq
    split at eq
    · rename_i fits
      rw [Option.some.inj eq]
      exact ⟨by simpa only [texts, List.length_map, RDF.Image.defaultId] using fits,
        result.1, onlyInput, located⟩
    · contradiction

/-- A word for every local slot and a slice exposing just this document's
writes. Neither condition states which global index a term should have. -/
def LocalWords (ws : List (source_ids.Word String)) (parse : String → RDF.Term)
    (doc : Usize) (src : Vocabulary) : Prop :=
  ∀ t ∈ src.terms, ∃ w ∈ ws, w.document = doc ∧ w.local = src.number t ∧ parse w.text = t

def Projected (x : TableView String) (doc : Usize) (src : Vocabulary)
    (mapping : Slice U32) : Prop :=
  ∀ t ∈ src.terms, mapping.val[(src.number t).val]?.map UScalar.val =
    some (x.lookup (doc, src.number t))

/-- The external spelling codec only needs to round-trip the supplied
spellings. Every document uses the same vocabulary even when two local
dictionaries assign different IDs to the same RDF term. -/
theorem allocated_dictionary (iter : Stream it items) (law : TableLaw tb see valid slot)
    (i : I) (d : D) (ok : valid d) (empty : (see d).entries = [])
    (legal : ∀ w ∈ items i, slot (w.document, w.local))
    (unique : (((items i).map word).map Word.slot).Nodup)
    (sorted : ((items i).map source_ids.Word.text).Pairwise (· ≤ ·))
    (parse : String → RDF.Term) (spell : RDF.Term → String)
    (codec : ∀ w ∈ items i, spell (parse w.text) = w.text) :
    source_ids.allocate it tb i d ⦃ r => r.isSome = fitsSpellings (items i) ∧
      ∀ output, r = some output →
      ∃ v : Vocabulary, v.terms.Nodup ∧ v.terms.map spell = texts (see output) ∧
        (∀ w ∈ items i, parse w.text ∈ v.terms ∧
          (see output).lookup (w.document, w.local) = (v.number (parse w.text)).val) ∧
        ∀ doc src mapping, LocalWords (items i) parse doc src →
          Projected (see output) doc src mapping → RdfRefinement.Remap.Corresponds src v mapping ⦄ := by
  apply Aeneas.Std.WP.spec_mono (allocation_ranks iter law i d ok empty legal unique sorted)
  rintro r ⟨size, rankedOut⟩
  refine ⟨size, ?_⟩
  intro out present
  obtain ⟨fits, ordered, allWords, rank⟩ := rankedOut out present
  let ts := texts (see out)
  let v : Vocabulary := ⟨ts.map parse, by rw [List.length_map]; exact fits⟩
  have back (s) (hs : s ∈ ts) : spell (parse s) = s := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (allWords s hs)
    exact codec w hw
  have nd : ts.Nodup := distinct_text ordered
  have distinct : v.terms.Nodup := nd.map_on
    (fun a ha b hb eq => (back a ha).symm.trans ((congrArg spell eq).trans (back b hb)))
  have projected : v.terms.map spell = ts := by
    change (ts.map parse).map spell = ts
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (l := ts)]
    exact List.map_congr_left (fun s hs => back s hs)
  have assigned (w) (hw : w ∈ items i) :
      parse w.text ∈ v.terms ∧ (see out).lookup (w.document, w.local) = (v.number (parse w.text)).val := by
    obtain ⟨mem, eq⟩ := rank _ hw
    have read : ts[(see out).lookup (w.document, w.local)]? = some w.text := by
      rw [eq, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr mem), List.getElem_idxOf]
    have found : v.terms[(see out).lookup (w.document, w.local)]? = some (parse w.text) := by
      change (ts.map parse)[_]? = _
      rw [List.getElem?_map, read]
      rfl
    obtain ⟨hi, val⟩ := List.getElem?_eq_some_iff.mp found
    exact ⟨List.mem_of_getElem? found, by rw [Vocabulary.number_val, ← val, distinct.idxOf_getElem]⟩
  refine ⟨v, distinct, projected, assigned, ?_⟩
  intro doc src mapping entries copy t ht
  obtain ⟨w, hw, hd, hl, rfl⟩ := entries t ht
  obtain ⟨mem, id⟩ := assigned w hw
  rw [hd, hl] at id
  have read := copy _ ht
  rw [id] at read
  obtain ⟨n, found, eq⟩ := Option.map_eq_some_iff.mp read
  exact ⟨mem, found.trans (congrArg some (UScalar.eq_of_val_eq eq))⟩

end SourceIds.Source
