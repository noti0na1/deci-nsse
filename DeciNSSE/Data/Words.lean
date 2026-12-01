import Mathlib.Data.List.Infix

/-! # Finite words and list slices

Repeated concatenation and generic list/prefix slice lemmas shared across
constraint analysis, certificates, and automaton proofs.

## Main declarations
- `Words.pow`, `Words.length_pow`, `Words.pow_append`, `Words.prefix_append_of_prefix_pow`
- `Words.exists_map_eq`: a word whose letters have preimages is an image
- `Words.length_flatMap_le`: length bound for flattening bounded pieces
- `Words.prefix_of_take_eq`, `Words.take_eq_of_prefix`, `Words.getElem_of_take_drop_eq`,
  `Words.take_drop_succ`: slice and prefix identities
-/

namespace DeciNSSE.Words
variable {α : Type*}

/-- Concatenate the word with itself the given number of times. -/
def pow (μ : List α) : ℕ → List α
  | 0 => []
  | n + 1 => μ ++ pow μ n

@[simp] theorem pow_zero (μ : List α) : pow μ 0 = [] := rfl
@[simp] theorem pow_succ (μ : List α) (n : ℕ) : pow μ (n + 1) = μ ++ pow μ n := rfl
@[simp] theorem pow_one (μ : List α) : pow μ 1 = μ := by simp

@[simp] theorem length_pow (μ : List α) (n : ℕ) : (pow μ n).length = n * μ.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem pow_nil (n : ℕ) : pow ([] : List α) n = [] := by
  induction n <;> simp_all

theorem pow_append (v : List α) (j : ℕ) : pow v j ++ v = pow v (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih => simpa only [pow_succ, List.append_assoc] using congrArg (v ++ ·) ih

theorem prefix_append_of_prefix_pow {μ π : List α} (n : ℕ) (h : π <+: pow μ n) :
    π <+: μ ++ π := by
  induction n generalizing π with
  | zero => simp only [pow_zero, List.prefix_nil] at h; simp [h]
  | succ n ih =>
    rw [pow_succ] at h
    by_cases hlen : π.length ≤ μ.length
    · exact ((List.isPrefix_append_of_length hlen).mp h).trans (List.prefix_append _ _)
    · have hμ : μ <+: π :=
        List.prefix_of_prefix_length_le (List.prefix_append _ _) h (by omega)
      obtain ⟨τ, rfl⟩ := hμ
      rw [List.prefix_append_right_inj] at h
      simpa only [List.append_assoc, List.prefix_append_right_inj] using ih h

/-- A word whose letters have preimages in `S` is the image of a word over `S`. -/
theorem exists_map_eq {β γ : Type*} {f : β → γ} {S : List β} :
    ∀ {u : List γ}, (∀ y ∈ u, ∃ b ∈ S, f b = y) → ∃ x : List β, x.map f = u ∧ ∀ b ∈ x, b ∈ S
  | [], _ => ⟨[], rfl, by simp⟩
  | y :: u, h => by
    obtain ⟨b, hb, rfl⟩ := h y List.mem_cons_self
    obtain ⟨x, hx, hxS⟩ := exists_map_eq fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨b :: x, by rw [List.map_cons, hx], by simpa [hb] using hxS⟩

/-- A list of lists, each of length at most `c`, flattens to at most `c` times its length. -/
theorem length_flatMap_le {β γ : Type*} (l : List β) (f : β → List γ) {c : ℕ}
    (h : ∀ x ∈ l, (f x).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    omega

/-- Equal slices `w[a..a+d)` and `w[b..b+d)` agree at every offset `k < d`. -/
theorem getElem_of_take_drop_eq {w : List α} {a b d k : ℕ} (hk : k < d)
    (ha : a + d ≤ w.length) (hb : b + d ≤ w.length)
    (h : (w.drop a).take d = (w.drop b).take d) :
    w[a + k]'(by omega) = w[b + k]'(by omega) := by
  have hk₁ : k < ((w.drop a).take d).length := by simp; omega
  have h1 := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem (h ▸ hk₁),
    List.getElem_take, List.getElem_drop, Option.some.injEq] at h1
  exact h1

/-- Extending a slice `(w.drop a).take d` by one element appends `w[a + d]`. -/
theorem take_drop_succ {w : List α} {a d : ℕ} (h : a + d < w.length) :
    (w.drop a).take (d + 1) = (w.drop a).take d ++ [w[a + d]'h] := by
  rw [List.take_succ_eq_append_getElem (by simp; omega), List.getElem_drop]

/-- Matching slices where the first runs to the end of `w` gives a suffix-prefix relation. -/
theorem prefix_of_take_eq {w : List α} {a b d : ℕ} (ha : a + d = w.length)
    (h : (w.drop a).take d = (w.drop b).take d) : w.drop a <+: w.drop b := by
  have hl : (w.drop a).take d = w.drop a := List.take_of_length_le (by simp; omega)
  rw [← hl, h]
  exact List.take_prefix d (w.drop b)

/-- A suffix-prefix relation equates the two slices of length `w.length - e`. -/
theorem take_eq_of_prefix {w : List α} {s e : ℕ} (hp : w.drop e <+: w.drop s) :
    (w.drop e).take (w.length - e) = (w.drop s).take (w.length - e) := by
  rw [List.take_of_length_le (by simp)]
  have h := List.prefix_iff_eq_take.mp hp
  rwa [List.length_drop] at h

end DeciNSSE.Words
