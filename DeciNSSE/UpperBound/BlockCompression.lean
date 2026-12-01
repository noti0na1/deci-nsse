import DeciNSSE.UpperBound.SuffixTrie

/-! # Shortening a dictionary of blocks

Suffix-coherent compression yields an injective subsequence map on a finite block
dictionary `B` that preserves every hole of `derived D ℓ` over `B` while bounding the
reversed-word trie size by `2 * |B| * K`.

## Main declarations

- `UpperBound.exists_shortening`: simultaneously shortens a finite block dictionary while
  preserving all derived holes over it.
-/

namespace DeciNSSE.UpperBound

open Hierarchy Path

variable {Γ C : Type*}

private def labIn {α Q : Type*} (S : α → Prop) : Option (Q × α) → Prop
  | none => True
  | some (_, a) => S a

private theorem labIn_cutLabel {α Q : Type*} (D : TransitionReader α Q) {S : α → Prop}
    {v : List α} (hv : ∀ a ∈ v, S a) (x : ℕ) : labIn S (D.cutLabel v x) := by
  cases x with
  | zero => trivial
  | succ x =>
    simp only [TransitionReader.cutLabel]
    cases hx : v[x]? with
    | none => trivial
    | some a => exact hv a (List.mem_of_getElem? hx)

private theorem lift_ladder (D : TransitionReader Γ C) (ℓ : Γ) {F : Finset (List (Chunk Γ))}
    (hc : Coherent F) (hv : ∀ p ∈ F, ∀ q, Valid D q p) {x y} (hx : x ∈ F) (hy : y ∈ F)
    (c d : Option C) :
    derivedAdmitted D ℓ (some (c, letters x)) (some (d, letters y)) →
    derivedAdmitted D ℓ (some (c, original x)) (some (d, original y)) := by
  rintro ⟨a, b, s, ha, hb, hadm⟩
  obtain ⟨u, p, rfl, hau, hsp⟩ := List.map_eq_append_iff.mp ha
  obtain ⟨v, r, rfl, hbv, hsr⟩ := List.map_eq_append_iff.mp hb
  have hpr := hc _ hx _ hy p r (List.suffix_append ..) (List.suffix_append ..) (hsp.trans hsr.symm)
  subst r
  refine ⟨original u, original v, original p, original_append .., original_append .., ?_⟩
  rw [← label_cut ℓ c u p (hv _ hx), ← label_cut ℓ d v p (hv _ hy)]
  simpa only [letters, hau, hbv] using hadm

private theorem lift_position (D : TransitionReader Γ C) (ℓ : Γ) {x : List (Chunk Γ)}
    (hv : ∀ q, Valid D q x) (c : Option C) {i : ℕ} (hi : i ≤ (letters x).length) :
    ∃ j ≤ (original x).length, shiftedLabel D ℓ c (letters x) i = shiftedLabel D ℓ c (original x) j := by
  let p := x.take i
  let r := x.drop i
  have hsplit : p ++ r = x := List.take_append_drop ..
  have hlen : (letters p).length = i := by simp [p, Nat.min_eq_left (length_letters x ▸ hi)]
  refine ⟨(original p).length, ?_, ?_⟩
  · rw [← hsplit, original_append]; simp
  · simpa only [hsplit, hlen] using label_cut ℓ c p r (hsplit.symm ▸ hv)

private theorem map_hole {α Q : Type*} (D : TransitionReader α Q) (f : α → α) (S : α → Prop)
    (inj : ∀ a, S a → ∀ b, S b → f a = f b → a = b)
    (step : ∀ a, S a → ∀ c, D.step c (f a) = D.step c a)
    (target : ∀ a, S a → ∀ c, D.finalRejected c a → D.finalRejected c (f a))
    (adm : ∀ l r, labIn S l → labIn S r →
      D.admitted (mapCutLabel f id l) (mapCutLabel f id r) → D.admitted l r)
    (final : ∀ l r, labIn S l → labIn S r →
      D.terminalAdmitted (mapCutLabel f id l) (mapCutLabel f id r) → D.terminalAdmitted l r)
    (v : List α) (sub : ∀ a ∈ v, S a) (h : D.IsHole v) : D.IsHole (v.map f) := by
  have run (w : List α) (hw : ∀ a ∈ w, S a) (q : Q) :
      D.dfa.evalFrom q (w.map f) = D.dfa.evalFrom q w := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [List.map_cons, DFA.evalFrom_cons]
      change D.dfa.evalFrom (D.step q (f a)) (w.map f) = D.dfa.evalFrom (D.step q a) w
      rw [step a (hw _ List.mem_cons_self)]
      exact ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) _
  have lab (i) : D.cutLabel (v.map f) i = mapCutLabel f id (D.cutLabel v i) := by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [TransitionReader.cutLabel, List.getElem?_map, TransitionReader.core, DFA.eval,
        ← List.map_take, run _ (fun a ha => sub a (List.mem_of_mem_take ha))]
      cases v[i]? <;> rfl
  have inside := labIn_cutLabel D sub
  obtain ⟨⟨q, a, hlabel, hT⟩, hF, hI⟩ := h
  have ha := inside v.length
  rw [hlabel] at ha
  unfold TransitionReader.IsHole
  simp only [List.length_map, lab]
  refine ⟨⟨q, f a, by rw [hlabel]; rfl, target a ha q hT⟩, ?_, ?_⟩
  · exact fun s hs h => hF s hs (final _ _ (inside s) (inside _) h)
  · intro s e hc he hadm
    have refl := isComparison_map_iff f v (fun _ _ _ _ _ _ eq =>
      inj _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) eq) s e
    exact hI s e (refl.mp hc) he (adm _ _ (inside s) (inside e) hadm)

/-- There is an injective map sending each block in `B` to a subsequence while preserving
all derived holes over `B`, such that the suffix trie of the shortened dictionary has at
most `2 * B.card * K` edges. -/
theorem exists_shortening [DecidableEq Γ] (D : TransitionReader Γ C) (ℓ : Γ)
    (B : Finset (List Γ)) {K : ℕ} (hK : ActionBound D K) :
    ∃ f : List Γ → List Γ, Set.InjOn f (↑B) ∧
      (∀ X ∈ B, (f X).Sublist X) ∧
      (trieEdges (B.image f)).card ≤ 2 * B.card * K ∧
      ∀ v : List (List Γ), (∀ X ∈ v, X ∈ B) →
        (derived D ℓ).IsHole v → (derived D ℓ).IsHole (v.map f) := by
  classical
  by_cases hne : B.Nonempty
  · obtain ⟨F, hF, hc, hv, bound⟩ := exists_dictionary D hK B hne
    have rep (X : List Γ) (hx : X ∈ B) : ∃ p ∈ F, original p = X := by
      rw [← hF] at hx
      exact Finset.mem_image.mp hx
    let path (X : List Γ) := if hx : X ∈ B then (rep X hx).choose else []
    have spec (X : List Γ) (hx : X ∈ B) : path X ∈ F ∧ original (path X) = X := by
      simpa [path, hx] using (rep X hx).choose_spec
    let f (X : List Γ) := letters (path X)
    have inj : Set.InjOn f (↑B) := by
      intro x hx y hy he
      have hp := hc _ (spec _ hx).1 _ (spec _ hy).1 _ _ (List.suffix_refl _) (List.suffix_refl _) he
      rw [← (spec _ hx).2, ← (spec _ hy).2, hp]
    have ex (x) (hx : x ∈ B) (q) : exitCore D ℓ q (f x) = exitCore D ℓ q x :=
      (exit_eq ℓ q (hv _ (spec x hx).1)).trans (congrArg _ (spec x hx).2)
    have pos (x) (hx : x ∈ B) (q) (i) (hi : i ≤ (f x).length) :
        ∃ j ≤ x.length, shiftedLabel D ℓ q (f x) i = shiftedLabel D ℓ q x j := by
      have h := lift_position D ℓ (hv _ (spec x hx).1) q hi
      rwa [(spec x hx).2] at h
    have ladder (x) (hx : x ∈ B) (y) (hy : y ∈ B) (c d) :
        derivedAdmitted D ℓ (some (c, f x)) (some (d, f y)) →
          derivedAdmitted D ℓ (some (c, x)) (some (d, y)) := by
      have h := lift_ladder D ℓ hc hv (spec x hx).1 (spec y hy).1 c d
      rwa [(spec x hx).2, (spec y hy).2] at h
    refine ⟨f, inj, fun x hx => by simpa only [(spec x hx).2] using sublist (path x), ?_, ?_⟩
    · have hsub : B.image f ⊆ F.image letters := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image_of_mem _ (spec x hx).1
      exact (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hsub) :
          (trieEdges (B.image f)).card ≤ (trieEdges (F.image letters)).card).trans (by omega)
    · intro v hsub hh
      apply map_hole (derived D ℓ) f (· ∈ B) inj
        (fun x hx q => congrArg some (ex x hx q)) _ _ _ v hsub hh
      · intro x hx c ht
        refine ⟨(ex x hx c).symm ▸ ht.1, ?_⟩
        rintro ⟨i, hi, hr⟩
        obtain ⟨j, hj, he⟩ := pos x hx c i hi
        rw [he, ex x hx c] at hr
        exact ht.2 ⟨j, hj, hr⟩
      · rintro (_ | ⟨c, x⟩) (_ | ⟨d, y⟩) hx hy hr
        all_goals try exact hr
        exact ladder x hx y hy c d hr
      · rintro (_ | ⟨c, x⟩) (_ | ⟨d, y⟩) hx hy hr
        all_goals try exact hr
        rcases hr with hr | ⟨i, hi, hr⟩
        · exact Or.inl (ladder x hx y hy c d hr)
        · obtain ⟨j, hj, he⟩ := pos x hx c i hi
          simp only [id_eq] at hr
          rw [he, ex y hy d] at hr
          exact Or.inr ⟨j, hj, hr⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨id, Function.injective_id.injOn, by simp, by simp [trieEdges], by simp⟩

end DeciNSSE.UpperBound
