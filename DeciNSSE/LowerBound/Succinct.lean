import DeciNSSE.LowerBound.Encoding.Fields

/-! # One assignment table for Succinct 3SAT

The word argument of `paper/sections/lower-bound.tex`. The decoder is given by its
function. We assume that the local checks have verified its output and the two
enumerations. The headers can be arbitrary, including the circuit traces.

`sat_iff_certificate` proves both directions using comparisons of cuts in a
single word. It does not construct the local DFAs or the constraint system.
-/

namespace DeciNSSE.LowerBound.Succinct

open scoped List

abbrev Index (n : ℕ) := Fin (2 ^ n)
abbrev Decoder (m n : ℕ) := Index m → Fin 3 → Index n × Bool
abbrev DataLetter := Option Bool  -- none is the record marker
abbrev Field := List DataLetter
abbrev Text := List (Token DataLetter)

variable {m n : ℕ}

/-- The output bit is the value that makes the selected literal true. -/
def Sat (C : Decoder m n) : Prop :=
  ∃ σ : Index n → Bool, ∀ i, ∃ j, σ (C i j).1 = (C i j).2

def entry (a : Index n) (b : Bool) : Field :=
  none :: ((List.range n).map (fun k => some (a.val.testBit k)) ++ [some b])

def table (σ : Index n → Bool) : Field :=
  (List.finRange (2 ^ n)).flatMap fun a => entry a (σ a)

private theorem entry_inj {a a' : Index n} {b b' : Bool}
    (h : entry a b = entry a' b') : a = a' ∧ b = b' := by
  simp only [entry, List.cons.injEq, true_and] at h
  obtain ⟨bits, values⟩ := List.append_inj' h (by simp)
  refine ⟨Fin.ext (bits_ext a.isLt a'.isLt ?_), by simpa using values⟩
  intro k hk
  exact Option.some.inj (List.map_inj_left.mp bits k (List.mem_range.mpr hk))

/-- A suffix that starts with a complete entry must give the stored value.
The marker cannot occur inside the address or value. -/
private theorem read_entry (σ : Index n → Bool) (xs : List (Index n))
    {a : Index n} {b : Bool} {p : Field} (head : entry a b <+: p)
    (tail : p <:+ xs.flatMap fun x => entry x (σ x)) : σ a = b := by
  induction xs with
  | nil =>
    have := head.length_le
    simp [List.suffix_nil.mp tail, entry] at this
  | cons x xs ih =>
    let rest := xs.flatMap fun y => entry y (σ y)
    change p <:+ entry x (σ x) ++ rest at tail
    by_cases small : p.length ≤ rest.length
    · exact ih (List.suffix_of_suffix_length_le tail (List.suffix_append ..) small)
    obtain ⟨t, rfl⟩ := List.suffix_of_suffix_length_le
      (List.suffix_append (entry x (σ x)) rest) tail (by omega)
    have ht := List.suffix_append_self_iff.mp tail
    have full : t = entry x (σ x) := by
      cases t with
      | nil => simp at small
      | cons c t =>
        have hc : c = none := (List.cons_prefix_cons.mp head).1.symm
        subst c
        rcases List.suffix_cons_iff.mp ht with h | h
        · exact h
        · have := h.mem List.mem_cons_self
          simp at this
    subst t
    have eq := (List.prefix_of_prefix_length_le head (List.prefix_append _ rest)
      (by simp [entry])).eq_of_length (by simp [entry])
    obtain ⟨rfl, rfl⟩ := entry_inj eq
    rfl

theorem lookup_iff (σ : Index n → Bool) (a : Index n) (b : Bool) :
    (∃ p, entry a b <+: p ∧ p <:+ table σ) ↔ σ a = b := by
  constructor
  · rintro ⟨p, hp, hs⟩
    exact read_entry σ _ hp hs
  · rintro rfl
    obtain ⟨u, v, he⟩ := List.mem_iff_append.mp (List.mem_finRange a)
    rw [table, he, List.flatMap_append, List.flatMap_cons]
    exact ⟨_, List.prefix_append .., List.suffix_append ..⟩

/-- One field per clause. Only the probe, excluding its header, participates
in the comparison against the final table. -/
def block (header probe : Field) : Text :=
  header.map Token.data ++ (probe.map Token.data ++ [.stop])

def body (H P : Index m → Field) : Text :=
  (List.finRange (2 ^ m)).flatMap fun i => block (H i) (P i)

def word (H P : Index m → Field) (B : Field) : Text :=
  body H P ++ [.bang] ++ B.map Token.data ++ [.stop]

def start (H P : Index m → Field) (i : Index m) : ℕ :=
  (((List.finRange (2 ^ m)).take i).flatMap fun j => block (H j) (P j)).length +
    (H i).length

/-- The actual comparison test, including the sentinel at the start of the table. -/
def Clear (H P : Index m → Field) (B : Field) : Prop :=
  ∀ i, ¬ mismatch (word H P B) (start H P i) ((body H P).length + 1)
    ((P i).map Token.data) (B.map Token.data) true

theorem clear_iff (H P : Index m → Field) (B : Field) :
    Clear H P B ↔ ∀ i, P i <:+ B := by
  apply forall_congr'
  intro i
  let xs := List.finRange (2 ^ m)
  let f := fun j => block (H j) (P j)
  let pre := (xs.take i).flatMap f ++ (H i).map Token.data
  let post := (xs.drop (i.val + 1)).flatMap f
  let v := body H P ++ [.bang]
  have split : body H P = pre ++ ((P i).map Token.data ++ [.stop]) ++ post := by
    have hi : i.val < xs.length := by simp [xs]
    have h := flatMap_at f xs ⟨i.val, hi⟩
    simp only [Fin.getElem_fin] at h
    rw [show xs[i.val] = i by simp [xs]] at h
    simpa only [body, xs, pre, post, f, block, List.append_assoc] using h
  have h₁ : word H P B = pre ++ ((P i).map Token.data ++ .stop ::
      (post ++ [.bang] ++ B.map Token.data ++ [.stop])) := by
    simp [word, split, List.append_assoc]
  have h₂ : word H P B = v ++ (B.map Token.data ++ .stop :: []) := by
    simp [word, v, List.append_assoc]
  have order : pre.length + ((P i).map Token.data).length < v.length := by
    simp [v, split]
  simpa only [show pre.length = start H P i by simp [start, pre, xs, f], v,
    List.length_append, List.length_singleton, Bool.true_eq, ite_true,
    List.suffix_map_iff_of_injective Token.data_injective] using
    clear_fields_iff h₁ h₂ order (by simp) (by simp) List.nil_prefix true

/-- After the per-clause checks, only suffix comparisons are needed to
ensure that the chosen literals are all true in a single assignment. -/
theorem sat_iff_certificate (C : Decoder m n) (H : Index m → Fin 3 → Field) :
    Sat C ↔ ∃ (σ : Index n → Bool) (j : Index m → Fin 3) (P : Index m → Field),
      (∀ i, entry (C i (j i)).1 (C i (j i)).2 <+: P i) ∧
      Clear (fun i => H i (j i)) P (table σ) := by
  simp only [clear_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    choose j hj using hσ
    choose P head tail using fun i => (lookup_iff σ _ _).mpr (hj i)
    exact ⟨σ, j, P, head, tail⟩
  · rintro ⟨σ, j, P, head, tail⟩
    exact ⟨σ, fun i => ⟨j i, (lookup_iff σ _ _).mp ⟨P i, head i, tail i⟩⟩⟩

end DeciNSSE.LowerBound.Succinct
