import DeciNSSE.Reader.Basic

/-! # Expansion of marker-terminated block words

A word over `List Γ` expands to a word over `Γ` by appending a marker `ℓ` to every block:
`expand ℓ [X₀, …, X_{k-1}] = X₀ ++ [ℓ] ++ ⋯ ++ X_{k-1} ++ [ℓ]`.
The cut positions `blockStart ℓ v k` mark the start of block `k`, every position of an
expansion lies inside a unique block, and suffix comparisons of blocks avoiding `ℓ` align
at block boundaries (`alignment`).

## Main declarations

- `Hierarchy.expand`, `Hierarchy.blockStart`: block expansion and cut positions.
- `Hierarchy.mark_prefix_iff`, `Hierarchy.expand_prefix_iff`: prefix decoding through markers.
- `Hierarchy.pos_decomp`, `Hierarchy.pos_lt`, `Hierarchy.alignment`: position decomposition
  and comparison alignment.
- `Hierarchy.count_expand`, `Hierarchy.count_take_expand`: marker counting across blocks.
-/

namespace DeciNSSE.Hierarchy

open scoped List

section Expand

variable {Γ : Type*}

/-- Expand a block word by terminating every block with the marker `ℓ`. -/
def expand (ℓ : Γ) (v : List (List Γ)) : List Γ := v.flatMap (· ++ [ℓ])

@[simp] theorem expand_nil (ℓ : Γ) : expand ℓ [] = [] := rfl

@[simp] theorem expand_cons (ℓ : Γ) (X : List Γ) (v : List (List Γ)) :
    expand ℓ (X :: v) = X ++ ℓ :: expand ℓ v := by
  simp [expand]

@[simp] theorem expand_append (ℓ : Γ) (v w : List (List Γ)) :
    expand ℓ (v ++ w) = expand ℓ v ++ expand ℓ w := by
  simp [expand]

theorem expand_snoc (ℓ : Γ) (v : List (List Γ)) (X : List Γ) :
    expand ℓ (v ++ [X]) = expand ℓ v ++ X ++ [ℓ] := by
  simp

theorem expand_eq_nil {ℓ : Γ} {v : List (List Γ)} : expand ℓ v = [] ↔ v = [] := by
  cases v <;> simp

/-- The cut position `|expand ℓ (v.take k)|` at the start of block `k`. -/
def blockStart (ℓ : Γ) (v : List (List Γ)) (k : ℕ) : ℕ := (expand ℓ (v.take k)).length

/-- Splitting an expansion at block `k`. -/
theorem expand_split (ℓ : Γ) (v : List (List Γ)) (k : ℕ) (hk : k < v.length) :
    expand ℓ v = expand ℓ (v.take k) ++ (v[k] ++ ℓ :: expand ℓ (v.drop (k + 1))) := by
  have h := List.take_append_drop k v
  rw [List.drop_eq_getElem_cons hk] at h
  conv_lhs => rw [← h]
  rw [expand_append, expand_cons]

theorem expand_take_succ (ℓ : Γ) (v : List (List Γ)) (k : ℕ) (hk : k < v.length) :
    expand ℓ (v.take (k + 1)) = expand ℓ (v.take k) ++ v[k] ++ [ℓ] := by
  rw [List.take_succ_eq_append_getElem hk, expand_snoc]

theorem blockStart_succ (ℓ : Γ) (v : List (List Γ)) (k : ℕ) (hk : k < v.length) :
    blockStart ℓ v (k + 1) = blockStart ℓ v k + v[k].length + 1 := by
  simp only [blockStart, expand_take_succ ℓ v k hk, List.length_append, List.length_singleton]

theorem length_expand (ℓ : Γ) (v : List (List Γ)) :
    (expand ℓ v).length = blockStart ℓ v v.length := by
  simp [blockStart]

theorem blockStart_mono (ℓ : Γ) (v : List (List Γ)) {i j : ℕ} (hij : i ≤ j) :
    blockStart ℓ v i ≤ blockStart ℓ v j := by
  obtain ⟨t, ht⟩ := List.take_prefix_take_left (l := v) hij
  simp only [blockStart, ← ht, expand_append, List.length_append]
  omega

theorem blockStart_le_length (ℓ : Γ) (v : List (List Γ)) (k : ℕ) :
    blockStart ℓ v k ≤ (expand ℓ v).length := by
  rw [length_expand]
  rcases Nat.lt_or_ge k v.length with h | h
  · exact blockStart_mono ℓ v h.le
  · simp [blockStart, List.take_of_length_le h]

theorem blockStart_succ_pos (ℓ : Γ) (v : List (List Γ)) (k : ℕ) (hk : k < v.length) :
    1 ≤ blockStart ℓ v (k + 1) := by
  rw [blockStart_succ ℓ v k hk]; omega

theorem take_expand_blockStart (ℓ : Γ) (v : List (List Γ)) (k : ℕ) :
    (expand ℓ v).take (blockStart ℓ v k) = expand ℓ (v.take k) := by
  have h : expand ℓ v = expand ℓ (v.take k) ++ expand ℓ (v.drop k) := by
    rw [← expand_append, List.take_append_drop]
  rw [h]; exact List.take_left' rfl

/-- Prefix of `expand ℓ v` up to just before the marker ending block `k`. -/
theorem take_expand_pre (ℓ : Γ) (v : List (List Γ)) (k : ℕ) (hk : k < v.length) :
    (expand ℓ v).take (blockStart ℓ v (k + 1) - 1) = expand ℓ (v.take k) ++ v[k] := by
  rw [expand_split ℓ v k hk, ← List.append_assoc]
  refine List.take_left' ?_
  rw [blockStart_succ ℓ v k hk]; simp [blockStart]

theorem getElem?_expand_blockStart (ℓ : Γ) (v : List (List Γ)) {k : ℕ} (hk : k < v.length) {p : ℕ}
    (hp : p < v[k].length) : (expand ℓ v)[blockStart ℓ v k + p]? = v[k][p]? := by
  rw [expand_split ℓ v k hk, List.getElem?_append_right (by simp [blockStart])]
  rw [show blockStart ℓ v k + p - (expand ℓ (List.take k v)).length = p by simp [blockStart]]
  rw [List.getElem?_append_left hp]

theorem getElem?_expand_marker (ℓ : Γ) (v : List (List Γ)) {k : ℕ} (hk : k < v.length) :
    (expand ℓ v)[blockStart ℓ v k + v[k].length]? = some ℓ := by
  rw [expand_split ℓ v k hk, List.getElem?_append_right (by simp [blockStart])]
  rw [show blockStart ℓ v k + v[k].length - (expand ℓ (List.take k v)).length = v[k].length by
    simp [blockStart]]
  rw [List.getElem?_append_right le_rfl]
  simp

/-- Words `y ++ a :: X` and `y' ++ a :: Y` with `a` in neither `y` nor `y'` compare
through their first `a`: `y = y'` and `X <+: Y`. -/
theorem mark_prefix_iff {a : Γ} {X Y : List Γ} : ∀ {y y' : List Γ}, a ∉ y → a ∉ y' →
    (y ++ a :: X <+: y' ++ a :: Y ↔ y = y' ∧ X <+: Y)
  | [], [], _, _ => by simp
  | [], b :: y', _, hy' => by
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons, List.nil_eq,
        reduceCtorEq, false_and, iff_false, not_and]
      rintro rfl
      exact absurd List.mem_cons_self hy'
  | b :: y, [], hy, _ => by
      simp only [List.nil_append, List.cons_append, List.cons_prefix_cons, reduceCtorEq,
        false_and, iff_false, not_and]
      rintro rfl
      exact absurd List.mem_cons_self hy
  | b :: y, b' :: y', hy, hy' => by
      simp only [List.cons_append, List.cons_prefix_cons, List.cons.injEq]
      rw [mark_prefix_iff (fun h => hy (List.mem_cons_of_mem _ h))
        (fun h => hy' (List.mem_cons_of_mem _ h))]
      tauto

/-- Marker-terminated expansion preserves and reflects prefixes. -/
theorem expand_prefix_iff {ℓ : Γ} : ∀ {a b : List (List Γ)},
    (∀ X ∈ a, ℓ ∉ X) → (∀ X ∈ b, ℓ ∉ X) →
    (expand ℓ a <+: expand ℓ b ↔ a <+: b)
  | [], _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | X :: a, Y :: b, ha, hb => by
      rw [expand_cons, expand_cons, mark_prefix_iff (ha X List.mem_cons_self)
        (hb Y List.mem_cons_self), List.cons_prefix_cons,
        expand_prefix_iff (fun Z hZ => ha Z (List.mem_cons_of_mem _ hZ))
          (fun Z hZ => hb Z (List.mem_cons_of_mem _ hZ))]

/-- The suffix at a position inside block `k`. -/
theorem drop_expand_at (ℓ : Γ) (v : List (List Γ)) (k : ℕ) (hk : k < v.length)
    (x y : List Γ) (hxy : v[k] = x ++ y) :
    (expand ℓ v).drop (blockStart ℓ v k + x.length) = y ++ ℓ :: expand ℓ (v.drop (k + 1)) := by
  have h : expand ℓ v = (expand ℓ (v.take k) ++ x) ++
      (y ++ ℓ :: expand ℓ (v.drop (k + 1))) := by
    rw [expand_split ℓ v k hk, hxy]
    simp
  rw [h]
  exact List.drop_left' (by simp [blockStart])

/-- Every position `s < |expand ℓ v|` lies in a block: `s = blockStart ℓ v k + p` with
`p ≤ |v[k]|`. -/
theorem pos_decomp (ℓ : Γ) (v : List (List Γ)) {s : ℕ} (hs : s < (expand ℓ v).length) :
    ∃ k, ∃ hk : k < v.length, ∃ p, p ≤ v[k].length ∧ s = blockStart ℓ v k + p := by
  induction v generalizing s with
  | nil => simp at hs
  | cons X v ih =>
    by_cases hsX : s ≤ X.length
    · exact ⟨0, by simp, s, by simpa using hsX, by simp [blockStart]⟩
    · have hs' : s - (X.length + 1) < (expand ℓ v).length := by
        simp only [expand_cons, List.length_append, List.length_cons] at hs
        omega
      obtain ⟨k, hk, p, hp, hk'⟩ := ih hs'
      refine ⟨k + 1, by simp; omega, p, by simpa using hp, ?_⟩
      simp only [blockStart, List.take_succ_cons, expand_cons, List.length_append,
        List.length_cons] at hk' ⊢
      omega

/-- The position `blockStart ℓ v k + p` with `p ≤ |v[k]|` lies inside the expansion. -/
theorem pos_lt (ℓ : Γ) (v : List (List Γ)) {k : ℕ} (hk : k < v.length) {p : ℕ}
    (hp : p ≤ v[k].length) : blockStart ℓ v k + p < (expand ℓ v).length := by
  have h1 := blockStart_succ ℓ v k hk
  have h2 := blockStart_le_length ℓ v (k + 1)
  omega

/-- Alignment of interior suffix comparisons of a marker-terminated expansion. -/
theorem alignment (ℓ : Γ) (v : List (List Γ)) (hv : ∀ X ∈ v, ℓ ∉ X) {s e : ℕ} (hse : s < e)
    (he : e < (expand ℓ v).length) :
    (expand ℓ v).drop e <+: (expand ℓ v).drop s ↔
      ∃ ks ke, ∃ (hks : ks < v.length) (hke : ke < v.length), ks < ke ∧
        ∃ xs xe y, v[ks] = xs ++ y ∧ v[ke] = xe ++ y ∧
          s = blockStart ℓ v ks + xs.length ∧ e = blockStart ℓ v ke + xe.length ∧
          v.drop (ke + 1) <+: v.drop (ks + 1) := by
  constructor
  · intro hc
    obtain ⟨ks, hks, ps, hps, rfl⟩ := pos_decomp ℓ v (by omega : s < (expand ℓ v).length)
    obtain ⟨ke, hke, pe, hpe, rfl⟩ := pos_decomp ℓ v he
    obtain ⟨xs, ys, hs, hxs⟩ : ∃ xs ys, v[ks] = xs ++ ys ∧ xs.length = ps :=
      ⟨v[ks].take ps, v[ks].drop ps, (List.take_append_drop _ _).symm, by simp [hps]⟩
    obtain ⟨xe, ye, hee, hxe⟩ : ∃ xe ye, v[ke] = xe ++ ye ∧ xe.length = pe :=
      ⟨v[ke].take pe, v[ke].drop pe, (List.take_append_drop _ _).symm, by simp [hpe]⟩
    rw [← hxs, ← hxe, drop_expand_at ℓ v ke hke xe ye hee,
      drop_expand_at ℓ v ks hks xs ys hs,
      mark_prefix_iff (fun h => hv _ (List.getElem_mem _) (hee ▸ List.mem_append_right _ h))
        (fun h => hv _ (List.getElem_mem _) (hs ▸ List.mem_append_right _ h)),
      expand_prefix_iff (fun X hX => hv X (List.mem_of_mem_drop hX))
        (fun X hX => hv X (List.mem_of_mem_drop hX))] at hc
    obtain ⟨rfl, hc⟩ := hc
    refine ⟨ks, ke, hks, hke, ?_, xs, xe, ye, hs, hee, by rw [hxs], by rw [hxe], hc⟩
    by_contra hlt
    have hm := blockStart_mono ℓ v (show ke + 1 ≤ ks + 1 by omega)
    rw [blockStart_succ ℓ v ke hke, blockStart_succ ℓ v ks hks, hs, hee] at hm
    simp only [List.length_append] at hm
    omega
  · rintro ⟨ks, ke, hks, hke, -, xs, xe, y, hs, hee, rfl, rfl, hc⟩
    rw [drop_expand_at ℓ v ke hke xe y hee, drop_expand_at ℓ v ks hks xs y hs,
      List.prefix_append_right_inj, List.cons_prefix_cons]
    exact ⟨rfl, (expand_prefix_iff (fun X hX => hv X (List.mem_of_mem_drop hX))
      (fun X hX => hv X (List.mem_of_mem_drop hX))).mpr hc⟩

theorem mem_expand {ℓ a : Γ} {v : List (List Γ)} :
    a ∈ expand ℓ v ↔ ∃ X ∈ v, a ∈ X ++ [ℓ] := by
  simp [expand, List.mem_flatMap]

/-- An expansion of blocks avoiding `ℓ` contains one marker per block. -/
theorem count_expand [DecidableEq Γ] (ℓ : Γ) {v : List (List Γ)} (hv : ∀ X ∈ v, ℓ ∉ X) :
    (expand ℓ v).count ℓ = v.length := by
  induction v with
  | nil => simp
  | cons X v ih =>
    rw [expand_cons, List.count_append, List.count_cons_self,
      List.count_eq_zero.mpr (hv X List.mem_cons_self),
      ih (fun Y hY => hv Y (List.mem_cons_of_mem _ hY))]
    simp

/-- The prefix of length `s` contains at least `k + 1` markers iff it covers blocks `0..k`. -/
theorem count_take_expand [DecidableEq Γ] (ℓ : Γ) {v : List (List Γ)} (hv : ∀ X ∈ v, ℓ ∉ X)
    {k : ℕ} (hk : k < v.length) (s : ℕ) :
    k + 1 ≤ ((expand ℓ v).take s).count ℓ ↔ blockStart ℓ v (k + 1) ≤ s := by
  have hvt : ∀ m, ∀ X ∈ v.take m, ℓ ∉ X := fun m X hX => hv X (List.mem_of_mem_take hX)
  constructor
  · intro h
    by_contra hlt
    have hle : s ≤ blockStart ℓ v (k + 1) - 1 := by omega
    obtain ⟨t, ht⟩ := List.take_prefix_take_left (l := expand ℓ v) hle
    have h1 : ((expand ℓ v).take s).count ℓ ≤
        ((expand ℓ v).take (blockStart ℓ v (k + 1) - 1)).count ℓ := by
      rw [← ht, List.count_append]; omega
    rw [take_expand_pre ℓ v k hk, List.count_append, count_expand ℓ (hvt k),
      List.count_eq_zero.mpr (hv _ (List.getElem_mem hk)), List.length_take,
      Nat.min_eq_left (by omega)] at h1
    omega
  · intro h
    obtain ⟨t, ht⟩ := List.take_prefix_take_left (l := expand ℓ v) h
    rw [← ht, List.count_append, take_expand_blockStart, count_expand ℓ (hvt _),
      List.length_take, Nat.min_eq_left (by omega)]
    omega

end Expand

end DeciNSSE.Hierarchy
