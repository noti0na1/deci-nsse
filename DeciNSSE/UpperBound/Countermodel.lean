import DeciNSSE.UpperBound.Tables
import DeciNSSE.UpperBound.WitnessBound

/-! # The path test is exact, for every variance -/

namespace DeciNSSE.UpperBound

open SignDuality Safety
open scoped List

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y z t : Var (2 * k)}
  {i : Fin n} {u v w : Word n} {T : Facts n k} {ϕ : ConstraintSystem n k}
  {c : Fin n → Bool} {ρ : Var k → Tree n} {x y : Var k}

/-- A signed coordinate has top on a path if a pre-trim table agrees on all
prefixes with a persistent table that has top there. -/
theorem Legal.top_iff (h : Legal ψ T)
    (hp : ∀ ⦃v⦄, v <+: w → ∀ z, T v z → T w z) :
    covPrefTop w (tree T z) ↔ T w z := by
  classical
  rw [covPrefTop, trace_eq_top_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    exact hp hv _ (value_top.mp (trim_label he).symm)
  · intro ht
    have ex : ∃ i, T (w.take i) z := ⟨w.length, by simpa⟩
    let i := Nat.find ex
    have hi : i ≤ w.length := Nat.find_min' ex (show T (w.take w.length) z by simpa)
    have active : Active (value T z) (w.take i) := by
      intro v hv hn
      have lt := lt_of_le_of_ne hv.length_le (fun he => hn (hv.eq_of_length he))
      rw [List.length_take, Nat.min_eq_left hi] at lt
      have hw := hv.trans (List.take_prefix ..)
      apply value_mid.mpr
      exact ⟨fun t => Nat.find_min ex lt ((List.prefix_iff_eq_take.mp hw) ▸ t),
        fun t => h.consistent ht (hp hw _ t)⟩
    refine ⟨_, List.take_prefix i w, ?_⟩
    simp [tree, trim_fn, active, show T (w.take i) z from Nat.find_spec ex]

theorem Legal.separates (h : Legal (signed c ϕ) T)
    (same : ∀ ⦃v⦄, v <+: w → T v = solution (signed c ϕ) X w v)
    (pass : Checks (signed c ϕ) X Y w) : Separates c (decode c T) X Y w := by
  have per : ∀ ⦃v⦄, v <+: w → ∀ z, T v z → T w z := by
    intro v hv z
    rw [same hv, same (List.prefix_refl w)]
    exact fun h => solution_persistent h hv
  rw [Separates, h.decode_eq, h.top_iff per, h.top_iff per, same (List.prefix_refl w)]
  exact ⟨solution_x .., solution_y pass⟩

theorem trace_upper {ρ : Var (2 * k) → Tree n} (hs : Covariant.Sat ρ ψ)
    (hu : UpperAt ψ u z t) : trace (ρ z) u ≤ ρ t := by
  induction hu with
  | nil hd => exact hd.sound _ hs
  | @cons x r b y v i hd hl _ ih =>
    have h : ρ x ≤ Tree.node (ρ ∘ b) := le_trans (hd.sound _ hs) (hs _ hl)
    have step := descend_mono h i
    rw [descend_node] at step
    exact le_trans (trace_mono step v) ih

theorem checks_of_separates (h : Separates c ρ X Y w) (hs : Sat c ρ ϕ) :
    Checks (signed c ϕ) X Y w := by
  have sat := (sat_iff_signed c ρ ϕ).mp hs
  let A := normalized c ρ
  have high {u v z} (he : u ++ v = w) (hu : UpperAt (signed c ϕ) u X z) :
      trace (A z) v = Tree.top := by
    have ht := trace_mono (trace_upper sat hu) v
    rw [← trace_append, he, (show trace (A X) w = Tree.top from h.1)] at ht
    exact (Tree.top_le_iff _).mp ht
  have low {u v z} (he : u ++ v = w) (hu : targets X Y (UpperAt (signed c ϕ) u) z) :
      trace (A (flipV z)) v ≠ Tree.top := by
    intro htop
    have hb : trace (A z) v = Tree.bot := by
      simpa only [A, normalized_flipV, trace_dual, dual_eq_top] using htop
    rcases hu with hu | hu
    · rw [high he hu] at hb
      exact (by simp : (Tree.top : Tree n) ≠ Tree.bot) hb
    · have ht := trace_mono (trace_upper sat hu) v
      rw [← trace_append, he, hb, Tree.le_bot_iff, normalized_flipV, trace_dual,
        dual_eq_bot] at ht
      exact h.2 ht
  apply checks_iff_seeds.mpr
  constructor
  · intro z hz hf
    have ht : A z = Tree.top := high (v := []) (by simp) hz
    exact hf.sound sat (by rw [show normalized c ρ z = _ from ht]; rfl)
  · intro u v hu z hz ht
    apply low hu ht
    rw [flipV_flipV]
    rcases hz with hf | ⟨a, s, ha, ⟨t, rfl⟩, hx⟩
    · simp [A, LowerTop.sound hf sat]
    · rw [trace_append, high ha hx, trace_top]

theorem checks_iff (hs : Satisfiable c ϕ) :
    Checks (signed c ϕ) X Y w ↔ ∃ ρ, Sat c ρ ϕ ∧ Separates c ρ X Y w := by
  constructor
  · intro h
    have ht := h.legal (signed_flipClosed c ϕ) (signed_not_labelClash hs)
    exact ⟨_, ht.decoded, ht.separates (fun _ _ => rfl) h⟩
  · rintro ⟨ρ, hs, h⟩; exact checks_of_separates h hs

theorem unsafe_short (θ : Side) (h : Unsafe c ϕ x y θ w) :
    ∃ v, Unsafe c ϕ x y θ v ∧ v.length ≤ bound k := by
  obtain ⟨ρ, hs, h⟩ := (unsafe_iff_separates θ).mp h
  obtain ⟨v, hv, hl⟩ := (checks_of_separates h hs).short
  exact ⟨v, (unsafe_iff_separates θ).mpr ((checks_iff ⟨ρ, hs⟩).mp hv), hl⟩

theorem not_entails_iff :
    ¬ Entails c ϕ x y ↔ ∃ θ v, Unsafe c ϕ x y θ v ∧ v.length ≤ bound k := by
  rw [entails_iff_not_sideUnsafe]
  push Not
  exact ⟨fun ⟨θ, _, h⟩ => ⟨θ, unsafe_short θ h⟩, fun ⟨θ, w, h, _⟩ => ⟨θ, w, h⟩⟩

end DeciNSSE.UpperBound
