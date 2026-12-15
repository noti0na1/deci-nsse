import DeciNSSE.Shortening.Lifting
import DeciNSSE.Data.Words
import Mathlib.Tactic.Ring

/-! # Shortening by induction on suffix height -/

namespace DeciNSSE.Shortening

open Words
open scoped List

variable {Γ M : Type*}

private theorem size_expand [DecidableEq Γ] (c : Γ) (b : List (List Γ))
    (B : Finset (List Γ)) (hb : ∀ x ∈ b, x ∈ B) :
    (expand c b).toFinset.card ≤ (trieEdges B).card + 1 ∧
    (expand c b).length ≤ b.length * ((trieEdges B).card + 1) := by
  have sub : (expand c b).toFinset ⊆ insert c (B.biUnion List.toFinset) := by
    intro a ha
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
    rcases List.mem_append.mp h with h | h
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨x, hb _ hx, List.mem_toFinset.mpr h⟩)
    · rw [List.mem_singleton.mp h]; exact Finset.mem_insert_self ..
  refine ⟨(Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (support_le_card_trieEdges B) _)), ?_⟩
  exact Words.length_flatMap_le b (· ++ [c]) fun x hx => by
    simpa using Nat.add_le_add_right (length_le_card_trieEdges (hb x hx)) 1

/-- Per-level multiplicative allowance. -/
def factor (N : ℕ) := 2 * (N + 1)

private theorem one_level [DecidableEq Γ] [Fintype M] {μ : List Γ → M}
    (hc : Congruent μ) {x : List Γ} {c : Γ} {p : Plan (List Γ)}
    (ha : Avoids c (x :: original p))
    (hk : Keeps (μ ∘ shift c) [] p) (hp : Reflects p) :
    ∃ q : Plan Γ, original q = expand c (x :: original p) ∧ Keeps μ [] q ∧ Reflects q ∧
      (letters q).toFinset.card + 1 ≤ (1 + (letters p).toFinset.card) * factor (Fintype.card M) ∧
      (letters q).length + 1 ≤ ((letters p).length + 1) *
        ((1 + (letters p).toFinset.card) * factor (Fintype.card M)) := by
  classical
  let B := (x :: letters p).toFinset
  obtain ⟨F, hF, coh, hv, size⟩ := exists_dictionary_of (Keeps μ []) (Keeps.join hc)
    (short_segment hc) B ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩
  have rep (y) (h : y ∈ B) : ∃ q ∈ F, original q = y := by
    rw [← hF] at h; exact Finset.mem_image.mp h
  let f := fun y => if h : y ∈ B then (rep y h).choose else []
  have ok (y) (h : y ∈ x :: letters p) : f y ∈ F ∧ original (f y) = y := by
    have hy : y ∈ B := List.mem_toFinset.mpr h
    simpa only [f, dite_eq_left hy] using (rep y hy).choose_spec
  have av : Avoids c (x :: letters p) :=
    fun _ h => ha _ (((sublist p).cons_cons x).subset h)
  have tail (y) (h : y ∈ letters p) : original (f y) = y ∧ Keeps μ [] (f y) :=
    ⟨(ok y (List.mem_cons_of_mem _ h)).2, hv _ (ok y (List.mem_cons_of_mem _ h)).1⟩
  obtain ⟨hx, ox⟩ := ok x List.mem_cons_self
  let q := f x ++ packets c f p
  have oh : original q = expand c (x :: original p) := by
    unfold q
    rw [original_append, ox,
      original_packets c (fun y h => (tail y h).1), expand_cons]
  refine ⟨q, oh, Keeps.join hc (hv _ hx) (keeps_packets hc tail hk),
    reflects_packets coh ok av hp, ?_⟩
  have eh : letters q = expand c ((x :: letters p).map (letters ∘ f)) := by
    simp only [q, letters_append, letters_packets, List.map_cons, expand_cons, Function.comp_apply]
  obtain ⟨hs, hl⟩ := size_expand c ((x :: letters p).map (letters ∘ f)) (F.image letters) (by
    intro a h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact Finset.mem_image_of_mem _ (ok y hy).1)
  rw [List.length_map, List.length_cons] at hl
  have hb : B.card ≤ 1 + (letters p).toFinset.card := by
    simp only [B, List.toFinset_cons, Nat.add_comm 1]
    exact Finset.card_insert_le _ _
  have bound : (trieEdges (F.image letters)).card + 2 ≤
      (1 + (letters p).toFinset.card) * factor (Fintype.card M) := by
    have h := Nat.mul_le_mul_right (Fintype.card M) (Nat.mul_le_mul_left 2 hb)
    unfold factor
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_add, Nat.mul_one]
    omega
  rw [eh]
  refine ⟨(Nat.add_le_add_right hs 1).trans bound, ?_⟩
  have aux := Nat.mul_le_mul_left ((letters p).length + 1) bound
  rw [show (trieEdges (F.image letters)).card + 2 = (trieEdges (F.image letters)).card + 1 + 1
    from rfl, Nat.mul_add, Nat.mul_one] at aux
  omega

/-- The exponent counts the sum of the heights of the successive block words. -/
def tri (d : ℕ) := d * (d + 1) / 2

theorem tri_succ (d : ℕ) : tri (d + 1) = tri d + (d + 1) := by
  unfold tri
  rw [show (d + 1) * (d + 1 + 1) = d * (d + 1) + (d + 1) * 2 by ring]
  exact Nat.add_mul_div_right _ _ (by decide)

/-- Bound a word by its suffix height, retaining products and reflecting comparisons. -/
theorem shorten [Fintype M] [DecidableEq Γ] {μ : List Γ → M} (hc : Congruent μ)
    {d : ℕ} {w : List Γ} (height : HeightLE w d) :
    ∃ p : Plan Γ, original p = w ∧ Keeps μ [] p ∧ Reflects p ∧
      (letters p).toFinset.card + 1 ≤ factor (Fintype.card M) ^ d ∧
      (letters p).length + 1 ≤ factor (Fintype.card M) ^ tri d := by
  induction d generalizing Γ with
  | zero =>
    rw [height.zero]
    exact ⟨[], rfl, trivial, by simp [Reflects], by simp [letters], by simp [letters, tri]⟩
  | succ d ih =>
    rcases List.eq_nil_or_concat w with rfl | ⟨a, c, rfl⟩
    · refine ⟨[], rfl, trivial, by simp [Reflects], ?_, ?_⟩ <;>
        simp only [letters, List.map_nil, List.toFinset_nil, Finset.card_empty, List.length_nil,
          Nat.zero_add] <;> exact Nat.one_le_pow _ _ (by unfold factor; omega)
    rw [List.concat_eq_append] at height ⊢
    obtain ⟨x, b, he, ha⟩ := split_last a c
    rw [he] at height ⊢
    obtain ⟨p, rfl, hk, hp, hs, hl⟩ := ih (shifted hc c) (height.blocks ha)
    obtain ⟨q, ho, hk', hp', hs', hl'⟩ := one_level hc ha hk hp
    rw [Nat.add_comm 1] at hs' hl'
    rw [tri_succ, Nat.pow_add _ (tri d) (d + 1), Nat.pow_succ _ d]
    exact ⟨q, ho, hk', hp', hs'.trans (Nat.mul_le_mul_right _ hs),
      hl'.trans (Nat.mul_le_mul hl (Nat.mul_le_mul_right _ hs))⟩

end DeciNSSE.Shortening
