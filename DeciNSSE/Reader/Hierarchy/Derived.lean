import DeciNSSE.Reader.Transition
import DeciNSSE.Reader.Hierarchy.Expansion

/-! # Derived transition readers

Given a transition reader `D` and a marker `ℓ`, the derived reader `derived D ℓ` reads
words over the alphabet `List Γ` of blocks: each block `X` represents the factor `X ++ [ℓ]`
of the expansion. Its cores are `Option C` (adding one fresh start core `none`), its
interior admission is the right-aligned ladder `derivedAdmitted`, and its terminal
admission adds the terminal admissions of the blocks. A nonempty block word avoiding `ℓ`
is a hole of `derived D ℓ` iff its expansion is a hole of `D` (`isHole_derived_iff`).

## Main declarations

- `Hierarchy.cutLabelFrom`, `Hierarchy.exitCore`, `Hierarchy.shiftedLabel`: cut labels,
  block exit cores, and shifted-block labels.
- `Hierarchy.derived`: the derived transition reader `Der(D, ℓ)`.
- `Hierarchy.isHole_derived_iff`: desubstitution equivalence for holes.
-/

namespace DeciNSSE.Hierarchy

open scoped List

/-- Rename a cut label along letter and core maps. -/
def mapCutLabel {Γ C Γ' C' : Type*} (φ : Γ' → Γ) (ψ : C' → C) :
    Option (C' × Γ') → Option (C × Γ) :=
  Option.map (Prod.map ψ φ)

section Derived

variable {Γ C : Type*}

/-- The label of cut `x` of `w` read starting from core `c`. -/
def cutLabelFrom (D : TransitionReader Γ C) (c : C) (w : List Γ) : ℕ → Option (C × Γ)
  | 0 => none
  | x + 1 => (w[x]?).map fun a => (D.dfa.evalFrom c (w.take x), a)

theorem cutLabel_eq_cutLabelFrom (D : TransitionReader Γ C) (w : List Γ) (x : ℕ) :
    D.cutLabel w x = cutLabelFrom D D.start w x := by
  cases x <;> rfl

theorem cutLabelFrom_append_le (D : TransitionReader Γ C) (c : C) (A B : List Γ) {p : ℕ}
    (hp : p ≤ A.length) : cutLabelFrom D c (A ++ B) p = cutLabelFrom D c A p := by
  rcases p with _ | x
  · rfl
  · simp only [cutLabelFrom]
    rw [List.getElem?_append_left (by omega), List.take_append_of_le_length (by omega)]

theorem cutLabelFrom_append_add (D : TransitionReader Γ C) (c : C) (A B : List Γ) (q : ℕ) :
    cutLabelFrom D c (A ++ B) (A.length + (q + 1)) =
      cutLabelFrom D (D.dfa.evalFrom c A) B (q + 1) := by
  rw [show A.length + (q + 1) = (A.length + q) + 1 by omega]
  simp only [cutLabelFrom]
  rw [List.getElem?_append_right (by omega : A.length ≤ A.length + q), Nat.add_sub_cancel_left,
    List.take_length_add_append, DFA.evalFrom_of_append]

variable (D : TransitionReader Γ C) (ℓ : Γ)

/-- The core reached after reading a shifted block: `X` from `D.start` for the new start
core `none`, and `ℓ :: X` from `c` for an ordinary core `some c`. -/
def exitCore : Option C → List Γ → C
  | none, X => D.dfa.evalFrom D.start X
  | some c, X => D.dfa.evalFrom c (ℓ :: X)

/-- The `D`-label at position `p` of the shifted block for `(c, X)`. -/
def shiftedLabel : Option C → List Γ → ℕ → Option (C × Γ)
  | none, X, p => cutLabelFrom D D.start X p
  | some c, X, p => cutLabelFrom D c (ℓ :: X) (p + 1)

/-- Interior admission of the derived reader: the right-aligned ladder. -/
def derivedAdmitted : Option (Option C × List Γ) → Option (Option C × List Γ) → Prop
  | some (c, X), some (c', X') => ∃ x x' y, X = x ++ y ∧ X' = x' ++ y ∧
      D.admitted (shiftedLabel D ℓ c X x.length) (shiftedLabel D ℓ c' X' x'.length)
  | _, _ => False

/-- Terminal admission of the derived reader: ladder admission or a terminal admission into
the closing marker of the second block. -/
def derivedTerminalAdmitted : Option (Option C × List Γ) → Option (Option C × List Γ) → Prop
  | some (c, X), some (c', X') =>
      derivedAdmitted D ℓ (some (c, X)) (some (c', X')) ∨
      ∃ p ≤ X.length, D.terminalAdmitted (shiftedLabel D ℓ c X p) (some (exitCore D ℓ c' X', ℓ))
  | _, _ => False

/-- Final rejection predicate of the derived reader. -/
def derivedFinalRejected (c : Option C) (X : List Γ) : Prop :=
  D.finalRejected (exitCore D ℓ c X) ℓ ∧
    ¬ ∃ p ≤ X.length, D.terminalAdmitted (shiftedLabel D ℓ c X p) (some (exitCore D ℓ c X, ℓ))

/-- The derived transition reader `Der(D, ℓ)` over blocks terminated by `ℓ`. -/
def derived : TransitionReader (List Γ) (Option C) where
  start := none
  step c X := some (exitCore D ℓ c X)
  admitted := derivedAdmitted D ℓ
  terminalAdmitted := derivedTerminalAdmitted D ℓ
  finalRejected := derivedFinalRejected D ℓ

theorem shiftedLabel_append_le (c : Option C) (X Y : List Γ) {p : ℕ} (hp : p ≤ X.length) :
    shiftedLabel D ℓ c (X ++ Y) p = shiftedLabel D ℓ c X p := by
  rcases c with _ | c
  · exact cutLabelFrom_append_le D _ X Y hp
  · exact cutLabelFrom_append_le D _ (ℓ :: X) Y (p := p + 1) (by simp; omega)

theorem shiftedLabel_snoc_last (c : Option C) (X : List Γ) (z : Γ) :
    shiftedLabel D ℓ c (X ++ [z]) (X.length + 1) = some (exitCore D ℓ c X, z) := by
  cases c <;> simp [shiftedLabel, cutLabelFrom, exitCore]

theorem derived_core_zero (v : List (List Γ)) : (derived D ℓ).core v 0 = none := rfl

theorem derived_core_succ (v : List (List Γ)) (k : ℕ) (hk : k < v.length) :
    (derived D ℓ).core v (k + 1) = some (exitCore D ℓ ((derived D ℓ).core v k) v[k]) := by
  rw [TransitionReader.core, TransitionReader.core, List.take_succ_eq_append_getElem hk,
    DFA.eval_append_singleton]
  rfl

/-- The exit core after block `k` is the `D`-core just before the marker ending block `k`. -/
theorem exitCore_core (v : List (List Γ)) (k : ℕ) (hk : k < v.length) :
    exitCore D ℓ ((derived D ℓ).core v k) v[k] = D.dfa.eval (expand ℓ (v.take k) ++ v[k]) := by
  induction k with
  | zero => simp [derived_core_zero, exitCore, DFA.eval]
  | succ k ih =>
    rw [derived_core_succ D ℓ v k (by omega), exitCore, ih (by omega),
      DFA.eval, ← DFA.evalFrom_of_append, expand_take_succ ℓ v k (by omega)]
    simp

/-- Cut `blockStart ℓ v k + p` (`p ≤ |v[k]|`) of `expand ℓ v` carries `shiftedLabel`. -/
theorem cutLabel_expand (v : List (List Γ)) (k : ℕ) (hk : k < v.length) {p : ℕ}
    (hp : p ≤ v[k].length) :
    D.cutLabel (expand ℓ v) (blockStart ℓ v k + p) =
      shiftedLabel D ℓ ((derived D ℓ).core v k) v[k] p := by
  rw [cutLabel_eq_cutLabelFrom]
  rcases k with _ | k
  · rw [derived_core_zero]
    simp only [blockStart, List.take_zero, expand_nil, List.length_nil, Nat.zero_add, shiftedLabel]
    rw [expand_split ℓ v 0 hk]
    simp only [List.take_zero, expand_nil, List.nil_append]
    exact cutLabelFrom_append_le D _ _ _ hp
  · rw [derived_core_succ D ℓ v k (by omega), exitCore_core D ℓ v k (by omega)]
    simp only [shiftedLabel]
    rw [expand_split ℓ v (k + 1) hk, expand_take_succ ℓ v k (by omega)]
    have hc : blockStart ℓ v (k + 1) + p =
        (expand ℓ (v.take k) ++ v[k]).length + (p + 1) := by
      rw [blockStart_succ ℓ v k (by omega)]; simp [blockStart]; omega
    rw [hc, show expand ℓ (List.take k v) ++ v[k] ++ [ℓ] ++
        (v[k + 1] ++ ℓ :: expand ℓ (List.drop (k + 1 + 1) v)) =
        (expand ℓ (List.take k v) ++ v[k]) ++
          ((ℓ :: v[k + 1]) ++ ℓ :: expand ℓ (List.drop (k + 1 + 1) v)) by simp,
      cutLabelFrom_append_add, cutLabelFrom_append_le D _ _ _ (by simpa using hp)]
    rfl

/-- The final label of `expand ℓ v` is `(exitCore ..., ℓ)`. -/
theorem cutLabel_expand_length (v : List (List Γ)) (j : ℕ) (hj : v.length = j + 1) :
    D.cutLabel (expand ℓ v) (expand ℓ v).length =
      some (exitCore D ℓ ((derived D ℓ).core v j) v[j], ℓ) := by
  have hjv : j < v.length := by omega
  have hsplit : expand ℓ v = (expand ℓ (v.take j) ++ v[j]) ++ [ℓ] := by
    rw [expand_split ℓ v j hjv, List.drop_eq_nil_of_le (by omega)]
    simp
  rw [cutLabel_eq_cutLabelFrom, exitCore_core D ℓ v j hjv, hsplit]
  simp only [List.length_append, List.length_singleton, cutLabelFrom, DFA.eval]
  rw [List.getElem?_append_right (by simp), List.take_left' (by simp)]
  simp

@[simp] theorem derived_start : (derived D ℓ).start = none := rfl
@[simp] theorem derived_admitted : (derived D ℓ).admitted = derivedAdmitted D ℓ := rfl
@[simp] theorem derived_terminalAdmitted :
    (derived D ℓ).terminalAdmitted = derivedTerminalAdmitted D ℓ := rfl
@[simp] theorem derived_finalRejected :
    (derived D ℓ).finalRejected = derivedFinalRejected D ℓ := rfl
@[simp] theorem derived_step (c : Option C) (X : List Γ) :
    (derived D ℓ).step c X = some (exitCore D ℓ c X) := rfl

@[simp] theorem derivedAdmitted_none_left (L : Option (Option C × List Γ)) :
    ¬ derivedAdmitted D ℓ none L := by simp [derivedAdmitted]

@[simp] theorem derivedTerminalAdmitted_none_left (L : Option (Option C × List Γ)) :
    ¬ derivedTerminalAdmitted D ℓ none L := by simp [derivedTerminalAdmitted]

private theorem terminal_admissions_expand_iff (v : List (List Γ)) (L : Option (C × Γ)) :
    (∀ s, s < (expand ℓ v).length → ¬ D.terminalAdmitted (D.cutLabel (expand ℓ v) s) L) ↔
      ∀ a (ha : a < v.length), ∀ p ≤ v[a].length,
        ¬ D.terminalAdmitted (shiftedLabel D ℓ ((derived D ℓ).core v a) v[a] p) L := by
  constructor
  · intro h a ha p hp
    have := h _ (pos_lt ℓ v ha hp)
    rwa [cutLabel_expand D ℓ v a ha hp] at this
  · intro h s hs
    obtain ⟨a, ha, p, hp, rfl⟩ := pos_decomp ℓ v hs
    rw [cutLabel_expand D ℓ v a ha hp]
    exact h a ha p hp

private theorem internal_admissions_expand_iff (v : List (List Γ)) (hℓ : ∀ X ∈ v, ℓ ∉ X) :
    (∀ s e, IsComparison (expand ℓ v) s e → e < (expand ℓ v).length →
        ¬ D.admitted (D.cutLabel (expand ℓ v) s) (D.cutLabel (expand ℓ v) e)) ↔
      ∀ a b (ha : a < v.length) (hb : b < v.length), a < b →
        v.drop (b + 1) <+: v.drop (a + 1) →
        ¬ derivedAdmitted D ℓ
            (some ((derived D ℓ).core v a, v[a])) (some ((derived D ℓ).core v b, v[b])) := by
  constructor
  · rintro h a b ha hb hab hc ⟨xs, xe, y, hxs, hxe, hΛ⟩
    have hpa : xs.length ≤ v[a].length := by rw [hxs]; simp
    have hpb : xe.length ≤ v[b].length := by rw [hxe]; simp
    have he := pos_lt ℓ v hb hpb
    have hlt : blockStart ℓ v a + xs.length < blockStart ℓ v b + xe.length := by
      have h1 := blockStart_succ ℓ v a ha
      have h2 := blockStart_mono ℓ v (show a + 1 ≤ b by omega)
      omega
    refine h _ _ ⟨hlt, he.le, (alignment ℓ v hℓ hlt he).mpr
      ⟨a, b, ha, hb, hab, xs, xe, y, hxs, hxe, rfl, rfl, hc⟩⟩ he ?_
    rw [cutLabel_expand D ℓ v a ha hpa, cutLabel_expand D ℓ v b hb hpb]
    exact hΛ
  · rintro h s e ⟨hse, -, hc⟩ he hΛ
    obtain ⟨a, b, ha, hb, hab, xs, xe, y, hxs, hxe, rfl, rfl, hc'⟩ :=
      (alignment ℓ v hℓ hse he).mp hc
    rw [cutLabel_expand D ℓ v a ha (by rw [hxs]; simp),
      cutLabel_expand D ℓ v b hb (by rw [hxe]; simp)] at hΛ
    exact h a b ha hb hab hc' ⟨xs, xe, y, hxs, hxe, hΛ⟩

/-- Desubstitution: a nonempty block word avoiding `ℓ` is a hole of `derived D ℓ` iff its
expansion is a hole of `D`. -/
theorem isHole_derived_iff (v : List (List Γ)) (hv : v ≠ []) (hℓ : ∀ X ∈ v, ℓ ∉ X) :
    (derived D ℓ).IsHole v ↔ D.IsHole (expand ℓ v) := by
  obtain ⟨j, hlen⟩ : ∃ j, v.length = j + 1 :=
    ⟨v.length - 1, by have := List.length_pos_iff.mpr hv; omega⟩
  have hj : j < v.length := by omega
  set F := exitCore D ℓ ((derived D ℓ).core v j) v[j] with hF
  have hfin : D.cutLabel (expand ℓ v) (expand ℓ v).length = some (F, ℓ) :=
    cutLabel_expand_length D ℓ v j hlen
  have hfin' : (derived D ℓ).cutLabel v v.length = some ((derived D ℓ).core v j, v[j]) := by
    simp only [hlen]; exact (derived D ℓ).cutLabel_succ v hj
  unfold TransitionReader.IsHole
  rw [terminal_admissions_expand_iff D ℓ v, internal_admissions_expand_iff D ℓ v hℓ, hfin, hfin']
  simp only [Option.some.injEq, Prod.mk.injEq, and_assoc, exists_and_left, exists_eq_left',
    derived_finalRejected, derived_terminalAdmitted, derived_admitted]
  constructor
  · rintro ⟨⟨hT1, hT2⟩, hE', hI'⟩
    refine ⟨hT1, ?_, ?_⟩
    · intro a ha p hp hr
      rcases Nat.lt_or_ge a j with haj | haj
      · have := hE' (a + 1) (by omega)
        rw [(derived D ℓ).cutLabel_succ v ha] at this
        exact this (Or.inr ⟨p, hp, hr⟩)
      · obtain rfl : a = j := by omega
        exact hT2 ⟨p, hp, hr⟩
    · intro a b ha hb hab hc hr
      rcases Nat.lt_or_ge b j with hbj | hbj
      · have := hI' (a + 1) (b + 1) ⟨by omega, by omega, hc⟩ (by omega)
        rw [(derived D ℓ).cutLabel_succ v ha, (derived D ℓ).cutLabel_succ v hb] at this
        exact this hr
      · obtain rfl : b = j := by omega
        have := hE' (a + 1) (by omega)
        rw [(derived D ℓ).cutLabel_succ v ha] at this
        exact this (Or.inl hr)
  · rintro ⟨hT1, hE', hI'⟩
    refine ⟨⟨hT1, fun ⟨p, hp, hr⟩ => hE' j hj p hp hr⟩, ?_, ?_⟩
    · intro s hs
      rcases s with _ | a
      · exact derivedTerminalAdmitted_none_left D ℓ _
      · have ha : a < v.length := by omega
        rw [(derived D ℓ).cutLabel_succ v ha]
        rintro (hr | ⟨p, hp, hr⟩)
        · exact hI' a j ha hj (by omega) (by rw [List.drop_eq_nil_of_le (by omega)]; simp) hr
        · exact hE' a ha p hp hr
    · intro s e hc he
      rcases s with _ | a
      · exact derivedAdmitted_none_left D ℓ _
      · obtain ⟨b, rfl⟩ : ∃ b, e = b + 1 := ⟨e - 1, by have := hc.1; omega⟩
        have ha : a < v.length := by have := hc.1; omega
        have hb : b < v.length := by omega
        rw [(derived D ℓ).cutLabel_succ v ha, (derived D ℓ).cutLabel_succ v hb]
        exact hI' a b ha hb (by have := hc.1; omega) hc.2.2

end Derived

end DeciNSSE.Hierarchy
