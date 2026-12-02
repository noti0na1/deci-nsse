import DeciNSSE.Complexity.ExpLowerBound.Rejection
import Mathlib.Tactic.FinCases

/-! # An example of the complement constraint system

Checks `Rejection.unsafe_iff` and `Rejection.not_entailsFin` on the concrete
all-final automaton `noZeroZero`.
-/

namespace DeciNSSE.Complexity.ExpLowerBound.Rejection

private def noZeroZero : BinNFA 3 :=
  ⟨fun q => q = 0, fun _ => true, [(0, 0, 1), (0, 1, 2), (1, 1, 2), (2, 0, 2), (2, 1, 2)]⟩

private theorem noZeroZero_evalFrom_two (u : List (Fin 2)) :
    2 ∈ noZeroZero.toNFA.evalFrom {2} u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [BinNFA.mem_toNFA_evalFrom_cons]
    exact ⟨2, by fin_cases a <;> simp [noZeroZero], ih⟩

private theorem noZeroZero_accepts_iff (u : List (Fin 2)) :
    u ∈ noZeroZero.toNFA.accepts ↔ ¬ [0, 0] <+: u := by
  rw [BinNFA.mem_toNFA_accepts]
  constructor
  · rintro ⟨p, hp, r, -, hpath⟩ ⟨v, rfl⟩
    obtain rfl : p = 0 := by simpa [noZeroZero] using hp
    simp only [List.cons_append, List.nil_append] at hpath
    rw [BinNFA.mem_toNFA_evalFrom_cons] at hpath
    obtain ⟨p₁, h₁, hpath⟩ := hpath
    rw [BinNFA.mem_toNFA_evalFrom_cons] at hpath
    obtain ⟨p₂, h₂, -⟩ := hpath
    obtain rfl : p₁ = 1 := by simpa [noZeroZero] using h₁
    simp [noZeroZero] at h₂
  · intro h
    refine ⟨0, rfl, ?_⟩
    rcases u with _ | ⟨a, v⟩
    · exact ⟨0, rfl, rfl⟩
    · fin_cases a
      · rcases v with _ | ⟨b, v⟩
        · exact ⟨1, rfl, by rw [BinNFA.mem_toNFA_evalFrom_cons]; exact ⟨1, by simp [noZeroZero], rfl⟩⟩
        · fin_cases b
          · exact absurd ⟨v, rfl⟩ h
          · refine ⟨2, rfl, ?_⟩
            rw [BinNFA.mem_toNFA_evalFrom_cons]
            refine ⟨1, by simp [noZeroZero], ?_⟩
            rw [BinNFA.mem_toNFA_evalFrom_cons]
            exact ⟨2, by simp [noZeroZero], noZeroZero_evalFrom_two v⟩
      · refine ⟨2, rfl, ?_⟩
        rw [BinNFA.mem_toNFA_evalFrom_cons]
        exact ⟨2, by simp [noZeroZero], noZeroZero_evalFrom_two v⟩

example (θ : Side) (w : List (Fin 3)) :
    Unsafe (fun _ => false) (complementSystem 3 noZeroZero) xVar yVar θ w ↔
      θ = .right ∧ ∃ v, w = ([0, 0] ++ v).map (Fin.castLE (by decide : 2 ≤ 3)) :=
  unsafe_iff _ (fun _ => rfl) (List.cons_ne_nil _ _) noZeroZero_accepts_iff θ w

example : ¬ EntailsFin (fun _ => false) (complementSystem 2 noZeroZero) xVar yVar :=
  not_entailsFin le_rfl (fun _ => rfl) (List.cons_ne_nil _ _) noZeroZero_accepts_iff

end DeciNSSE.Complexity.ExpLowerBound.Rejection
