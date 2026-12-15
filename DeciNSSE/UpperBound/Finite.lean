import DeciNSSE.UpperBound.Countermodel
import DeciNSSE.Satisfiability.Variance

/-! # Finite completion of a path model

Leave the witness untouched through its depth. Beyond it, fill in an extreme label
as soon as one sign has run out of upper paths. Common upper paths for opposite
signs are bounded by finite satisfiability. -/

namespace DeciNSSE.UpperBound

open SignDuality
open scoped List

variable {n k m : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y z t : Var (2 * k)}
  {i : Fin n} {u v w : Word n} {T : Facts n k} {ϕ : ConstraintSystem n k}
  {c : Fin n → Bool}

def Blocked (ψ : ConstraintSystem n (2 * k)) (m : ℕ) (v : Word n) (z : Var (2 * k)) : Prop :=
  ∃ t, UpperAt ψ (v.take (v.length - m)) z t

def chooseSign (ψ : ConstraintSystem n (2 * k)) (c : Fin n → Bool) (m : ℕ) : Facts n k :=
  fun v z => ¬ Blocked ψ m v z ∧ (Blocked ψ m v (flipV z) ∨ sign z = polarity c v)

def complete (ψ : ConstraintSystem n (2 * k)) (c : Fin n → Bool) (m : ℕ) (T : Facts n k) :
    Facts n k :=
  fun v z => T v z ∨ (¬ T v (flipV z) ∧ chooseSign ψ c m v z)

theorem blocked_short (hv : v.length ≤ m) : Blocked ψ m v z := by
  unfold Blocked
  rw [Nat.sub_eq_zero_of_le hv, List.take_zero]
  exact ⟨z, .nil (.refl _)⟩

theorem complete_short (hv : v.length ≤ m) : complete ψ c m T v = T v := by
  funext z
  exact propext ⟨fun h => h.elim id (fun he => (he.2.1 (blocked_short hv)).elim), Or.inl⟩

theorem block_edge (hf : FlipClosed ψ) (he : UpperAt ψ [i] z t) :
    (Blocked ψ m v t → Blocked ψ m (i :: v) z) ∧
    (Blocked ψ m (i :: v) (flipV z) → Blocked ψ m v (flipV t)) := by
  by_cases h : (i :: v).length ≤ m
  · exact ⟨fun _ => blocked_short h, fun _ => blocked_short (by simp at h; omega)⟩
  have e : (i :: v).length - m = v.length - m + 1 := by simp at *; omega
  unfold Blocked
  rw [e, List.take_succ_cons]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, he.comp ha⟩
  · rintro ⟨a, ha⟩
    have lo := upperAt_flip hf he
    exact ⟨a, lo.decompose_upper (π' := v.take (v.length - m)) ha⟩

theorem complete_legal (hf : FlipClosed ψ) (hc : SignCoherent c ψ)
    (h : Legal ψ T) (m : ℕ) : Legal ψ (complete ψ c m T) := by
  constructor
  · intro v z hz ho
    simp only [complete, chooseSign, sign_flipV, flipV_flipV] at hz ho
    have := fun h' => h.consistent (v := v) (z := z) h'
    grind
  · exact fun z hz => Or.inl (h.constant hz)
  · intro z hz
    rw [complete_short (by simp)] at hz
    exact h.root hz
  · intro a v z t hz he
    rcases hz with hz | ⟨hn, hu, hb⟩
    · exact Or.inl (h.forward hz he)
    have hh := block_edge (m := m) (v := v) hf he
    refine Or.inr ⟨fun ho => hn (h.backward ho (by simpa using he)), mt hh.1 hu, ?_⟩
    apply hb.imp hh.2
    intro hs
    rw [Signs.upperAt_sign hc he, hs]
    cases h₁ : c a <;> simp [h₁]
  · intro a v z t ht he
    rcases ht with ht | ⟨hn, hu, hb⟩
    · exact Or.inl (h.backward ht he)
    have hh := block_edge (m := m) (v := v) hf he
    simp only [flipV_flipV] at hh
    refine Or.inr ⟨fun ho => hn (h.forward ho he), mt hh.2 hu, ?_⟩
    apply hb.imp hh.1
    have hs := Signs.upperAt_sign hc he
    simp only [sign_flipV, polarity_cons, polarity_nil, Bool.xor_false] at hs
    intro heq
    rw [polarity_cons, ← heq]
    cases h₁ : sign z <;> cases h₂ : sign t <;> cases h₃ : c a <;> simp_all

theorem blocked_pair (hf : FlipClosed ψ) (hn : ¬ CycleClash ψ)
    (h : Blocked ψ m v z) (h' : Blocked ψ m v (flipV z)) :
    v.length ≤ (2 * k) * (2 * k) + m := by
  by_contra hl
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  have lo := upperAt_flip hf hq
  rw [flipV_flipV] at lo
  obtain ⟨r, a, b, hr, _, ha, hd, hb⟩ := cycleClash_bounded_of_long_path _ _ _ _ lo hp
    (by simp; omega)
  exact hn ⟨r, a, b, List.length_pos_iff.mp hr, ha, hd, hb⟩

theorem complete_depth (hf : FlipClosed ψ) (hn : ¬ CycleClash ψ)
    (h : value (complete ψ c m T) z v = .f) : v.length ≤ (2 * k) * (2 * k) + m := by
  have ⟨h₁, h₂⟩ := value_mid.mp h
  simp only [complete, chooseSign, flipV_flipV, sign_flipV] at h₁ h₂
  apply blocked_pair (z := z) hf hn <;> grind

/-- For witness length m the countermodel has depth at most m + 4k² + 1. -/
theorem finite_completion (hs : SatisfiableFin c ϕ) (pass : Checks (signed c ϕ) X Y w) :
    ∃ σ : Var k → FiniteTree n, Sat c (FiniteTree.toTree ∘ σ) ϕ ∧
      Separates c (FiniteTree.toTree ∘ σ) X Y w ∧
      ∀ x v, ((σ x).toTree.fn v).isSome → v.length ≤ (2 * k) ^ 2 + w.length + 1 := by
  obtain ⟨hd, hn⟩ := satFin_iff.mp ((satFin_iff_signed c ϕ).mp hs)
  have hf := signed_flipClosed c ϕ
  let T := complete (signed c ϕ) c w.length (solution (signed c ϕ) X w)
  have legal : Legal (signed c ϕ) T :=
    complete_legal hf (signed_signCoherent _ _) (pass.legal hf hd) _
  have depth (x : Var k) (v : Word n) (hv : ((decode c T x).fn v).isSome) :
      v.length ≤ (2 * k) * (2 * k) + w.length + 1 := by
    rw [decode, normalize_domain] at hv
    rcases List.eq_nil_or_concat v with rfl | ⟨u, i, rfl⟩
    · simp
    rw [List.concat_eq_append, Tree.child_isSome_iff] at hv
    have hl := complete_depth hf hn (trim_label hv).symm
    simpa using hl
  obtain ⟨σ, hσ⟩ := FiniteTree.exists_eq_of_depth depth
  refine ⟨σ, by rw [hσ]; exact legal.decoded, ?_, ?_⟩
  · rw [hσ]
    exact legal.separates (fun _ h => complete_short h.length_le) pass
  · intro x v
    simpa only [Function.comp_apply, sq] using
      (show (((FiniteTree.toTree ∘ σ) x).fn v).isSome →
        v.length ≤ (2 * k) * (2 * k) + w.length + 1 by rw [hσ]; exact depth x v)

end DeciNSSE.UpperBound
