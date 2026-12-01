import DeciNSSE.Complexity.RejectionCountermodel
import Mathlib.Tactic.FinCases

/-! # An example of the rejection system

Checks `Rejection.unsafe_iff` and `Rejection.not_entailsFin_rejectionSystem` on
the concrete all-final automaton `noZeroZero`.
-/

namespace DeciNSSE.Complexity.Rejection

open Directions

private def noZeroZero : BinNFA 3 :=
  ⟨fun q => q = 0, fun _ => true, [(0, 0, 1), (0, 1, 2), (1, 1, 2), (2, 0, 2), (2, 1, 2)]⟩

private theorem noZeroZero_acceptsFrom_two (u : List (Fin 2)) : noZeroZero.AcceptsFrom 2 u := by
  refine ⟨2, rfl, ?_⟩
  induction u with
  | nil => rfl
  | cons a u ih => exact ⟨2, by fin_cases a <;> simp [noZeroZero], ih⟩

private theorem noZeroZero_accepts_iff (u : List (Fin 2)) :
    noZeroZero.Accepts u ↔ ¬ [0, 0] <+: u := by
  constructor
  · rintro ⟨p, hp, r, -, hpath⟩ ⟨v, rfl⟩
    obtain rfl : p = 0 := by simpa [noZeroZero] using hp
    obtain ⟨p₁, h₁, p₂, h₂, -⟩ := hpath
    obtain rfl : p₁ = 1 := by simpa [noZeroZero] using h₁
    simp [noZeroZero] at h₂
  · intro h
    refine ⟨0, rfl, ?_⟩
    rcases u with _ | ⟨a, v⟩
    · exact ⟨0, rfl, rfl⟩
    · fin_cases a
      · rcases v with _ | ⟨b, v⟩
        · exact ⟨1, rfl, 1, by simp [noZeroZero], rfl⟩
        · fin_cases b
          · exact absurd ⟨v, rfl⟩ h
          · exact noZeroZero.acceptsFrom_cons (q := 1) (by simp [noZeroZero])
              (noZeroZero.acceptsFrom_cons (by simp [noZeroZero]) (noZeroZero_acceptsFrom_two v))
      · exact noZeroZero.acceptsFrom_cons (by simp [noZeroZero]) (noZeroZero_acceptsFrom_two v)

example (θ : Side) (w : List (Fin 3)) :
    Unsafe (fun _ => false) (rejectionSystem 3 noZeroZero) xVar yVar θ w ↔
      θ = .right ∧ ∃ v, w = ([0, 0] ++ v).map (embedDir (by decide)) :=
  unsafe_iff _ (fun _ => rfl) (List.cons_ne_nil _ _) noZeroZero_accepts_iff θ w

example : ¬ EntailsFin (fun _ => false) (rejectionSystem 2 noZeroZero) xVar yVar :=
  not_entailsFin_rejectionSystem le_rfl (fun _ => rfl) (List.cons_ne_nil _ _)
    noZeroZero_accepts_iff

end DeciNSSE.Complexity.Rejection
