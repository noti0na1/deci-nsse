import Mathlib.Data.Set.Finite.Lemmas
import DeciNSSE.Reader.Hierarchy.Canonical

/-! # Persistent cores and pure-word depth bounds

Tracing each position of level `h` of the canonical hierarchy back to level `0` yields
either `some p` (an ordinary core originating at position `p < |w|`) or `none` (a symbolic
start core introduced at some level). Because this map depends only on `w`, the start-core
prefix bound `startCount hw j ≤ j` and the empty-core depth bound
`depth w ≤ 2 * q - 1` hold purely combinatorially without referencing any reader.

Moreover, ordinary core positions at level `h` are exactly the non-final occurrences of
the common bridge word `bridge hw h`, so successive greatest ordinary cores witness strict
earlier occurrences of the terminal suffix (`core_occurrence`).

## Main declarations

- `Hierarchy.corePos`, `Hierarchy.ordinaryCores`: level-`0` origins of non-start cores.
- `Hierarchy.depth_le_of_ordinaryCores_empty`: if level `q` has no ordinary cores, then
  `depth w ≤ 2 * q - 1`.
- `Hierarchy.cores_anti`, `Hierarchy.cores_greatest`, `Hierarchy.core_occurrence`:
  nesting and occurrence geometry of ordinary cores.
-/

namespace DeciNSSE.Hierarchy

open scoped List

variable {α : Type*} [DecidableEq α] {w : List α}

/-- The level-`0` position corresponding to index `x` of `blockHierarchy w h`, or `none`
for a symbolic start core. -/
def corePos (hw : w ≠ []) : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | _ + 1, 0 => none
  | h + 1, x + 1 =>
      corePos hw h (blockStart (marker hw h) (blockHierarchy w (h + 1)) (x + 1) - 1)

/-- All ordinary (non-start) core positions at level `j`. -/
def ordinaryCores (hw : w ≠ []) (j : ℕ) : Set ℕ :=
  {p | ∃ x < (blockHierarchy w j).length, corePos hw j x = some p}

private theorem blockStart_pred_lt (hw : w ≠ []) (h x : ℕ)
    (hx : x < (blockHierarchy w (h + 1)).length) :
    blockStart (marker hw h) (blockHierarchy w (h + 1)) (x + 1) - 1 <
      (blockHierarchy w h).length := by
  have hc := blockStart_le_length (marker hw h) (blockHierarchy w (h + 1)) (x + 1)
  have hp := blockStart_succ_pos (marker hw h) (blockHierarchy w (h + 1)) x hx
  rw [expand_blockHierarchy hw h] at hc
  omega

/-- Every ordinary core position at level `h` is a valid index `< w.length`. -/
theorem corePos_lt (hw : w ≠ []) :
    ∀ h x, x < (blockHierarchy w h).length → ∀ p, corePos hw h x = some p → p < w.length
  | 0, x, hx, p, hp => by
      have he : x = p := Option.some.inj hp
      simpa [← he, blockHierarchy] using hx
  | _ + 1, 0, _, _, hp => by simp [corePos] at hp
  | h + 1, x + 1, hx, p, hp =>
      corePos_lt hw h _ (blockStart_pred_lt hw h x (by omega)) p hp

section StartCount

private theorem countP_range_lt (n s : ℕ) :
    (List.range n).countP (fun x => decide (x < s)) = min s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < s <;> simp [h] <;> omega

private theorem countP_range_of_prefix {n s : ℕ} {p : ℕ → Bool} (hs : s ≤ n)
    (hp : ∀ x < n, p x = true ↔ x < s) : (List.range n).countP p = s := by
  rw [List.countP_congr (q := fun x => decide (x < s)) (fun x hx => by
    rw [List.mem_range] at hx; simp [hp x hx]), countP_range_lt, Nat.min_eq_left hs]

/-- Number of symbolic start-core indices at level `j` of the canonical hierarchy. -/
def startCount (hw : w ≠ []) (j : ℕ) : ℕ :=
  (List.range (blockHierarchy w j).length).countP fun x => (corePos hw j x).isNone

/-- At every level `j`, the start-core indices form the prefix `[0, startCount hw j)`,
with `startCount hw j ≤ j`. -/
theorem startCount_spec (hw : w ≠ []) : ∀ j,
    (∀ x < (blockHierarchy w j).length, (corePos hw j x).isNone = true ↔ x < startCount hw j) ∧
      startCount hw j ≤ j
  | 0 => by
      have h0 : startCount hw 0 = 0 := by simp [startCount, corePos]
      exact ⟨fun x _ => by simp [h0, corePos], by omega⟩
  | j + 1 => by
      obtain ⟨hpre, hle⟩ := startCount_spec hw j
      have hu := expand_blockHierarchy hw j
      set s' := min (blockHierarchy w (j + 1)).length
        (1 + ((blockHierarchy w j).take (startCount hw j)).count (marker hw j)) with hs'
      have hpre' : ∀ x < (blockHierarchy w (j + 1)).length,
          (corePos hw (j + 1) x).isNone = true ↔ x < s' := by
        intro x hx
        rcases x with _ | k
        · simp [corePos, s']; omega
        · simp only [corePos]
          rw [hpre _ (blockStart_pred_lt hw j k (by omega))]
          have hpos := blockStart_succ_pos (marker hw j) (blockHierarchy w (j + 1)) k (by omega)
          have hcnt := count_take_expand (marker hw j) (avoid_blockHierarchy hw j)
            (k := k) (by omega) (startCount hw j)
          rw [hu] at hcnt
          constructor
          · intro h; exact lt_min hx (by omega)
          · intro h; have := lt_of_lt_of_le h (min_le_right _ _); omega
      have hseq : startCount hw (j + 1) = s' := countP_range_of_prefix (min_le_left _ _) hpre'
      have hcnt_le : ((blockHierarchy w j).take (startCount hw j)).count (marker hw j) ≤
          startCount hw j := by
        have h1 := List.count_le_length
          (l := (blockHierarchy w j).take (startCount hw j)) (a := marker hw j)
        have h2 := List.length_take_le (startCount hw j) (blockHierarchy w j)
        omega
      refine ⟨by rw [hseq]; exact hpre', ?_⟩
      rw [hseq]; omega

/-- Pure-word empty-core depth bound: if level `q` has no ordinary cores, then
`depth w ≤ 2 * q - 1`. -/
theorem depth_le_of_ordinaryCores_empty (hw : w ≠ []) {q : ℕ}
    (he : ¬ (ordinaryCores hw q).Nonempty) : depth w ≤ 2 * q - 1 := by
  obtain ⟨hpre, hle⟩ := startCount_spec hw q
  have hpos : 0 < (blockHierarchy w q).length :=
    List.length_pos_iff.mpr (blockHierarchy_ne_nil hw q)
  have hnone : (corePos hw q ((blockHierarchy w q).length - 1)).isNone = true := by
    cases h : corePos hw q ((blockHierarchy w q).length - 1) with
    | none => rfl
    | some p => exact (he ⟨p, (blockHierarchy w q).length - 1, by omega, h⟩).elim
  have hlen := (hpre _ (by omega)).mp hnone
  have hdep := depth_le_level_add_length hw q
  omega

end StartCount

section Geometry

/-- The common prefix separating a level-`h` ordinary core from the expansion of the
remaining level-`h` suffix. -/
def bridge (hw : w ≠ []) : ℕ → List α
  | 0 => []
  | h + 1 => bridge hw h ++ expandTo (marker hw) h [marker hw h]

private theorem drop_before_cut {Γ : Type*} (ℓ : Γ) (v : List (List Γ))
    (x : ℕ) (hx : x < v.length) :
    (expand ℓ v).drop (blockStart ℓ v (x + 1) - 1) = ℓ :: expand ℓ (v.drop (x + 1)) := by
  rw [expand_split ℓ v x hx, ← List.append_assoc]
  apply List.drop_left'
  rw [blockStart_succ ℓ v x hx]
  simp [blockStart]

private theorem corePos_mono_le (hw : w ≠ []) :
    ∀ h x y, x ≤ y → y < (blockHierarchy w h).length →
      ∀ p, corePos hw h x = some p → ∃ q, corePos hw h y = some q ∧ p ≤ q
  | 0, x, y, hxy, _, p, hp => ⟨y, rfl, by have := Option.some.inj hp; omega⟩
  | _ + 1, 0, _, _, _, _, hp => by simp [corePos] at hp
  | _ + 1, _ + 1, 0, hxy, _, _, _ => by omega
  | h + 1, x + 1, y + 1, hxy, hy, p, hp =>
      corePos_mono_le hw h _ _ (Nat.sub_le_sub_right (blockStart_mono _ _ hxy) 1)
        (blockStart_pred_lt hw h y (by omega)) p hp

private theorem drop_corePos (hw : w ≠ []) :
    ∀ h x, x < (blockHierarchy w h).length → ∀ p, corePos hw h x = some p →
      w.drop p = bridge hw h ++ expandTo (marker hw) h ((blockHierarchy w h).drop x)
  | 0, x, _, p, hp => by
      have : x = p := Option.some.inj hp
      subst p; rfl
  | _ + 1, 0, _, _, hp => by simp [corePos] at hp
  | h + 1, x + 1, hx, p, hp => by
      rw [drop_corePos hw h _ (blockStart_pred_lt hw h x (by omega)) p hp]
      rw [← expand_blockHierarchy hw h, drop_before_cut _ _ x (by omega)]
      change bridge hw h ++ expandTo (marker hw) h
        ([marker hw h] ++ expand (marker hw h) ((blockHierarchy w (h + 1)).drop (x + 1))) = _
      rw [expandTo_append, ← List.append_assoc]
      rfl

private theorem drop_hier_last (hw : w ≠ []) (h : ℕ) :
    (blockHierarchy w h).drop ((blockHierarchy w h).length - 1) = [marker hw h] := by
  rw [List.drop_length_sub_one (blockHierarchy_ne_nil hw h)]
  rfl

private theorem blockStart_pred_iff {Γ : Type*} {ℓ : Γ} {v : List (List Γ)} {u : List Γ}
    (hex : expand ℓ v = u) (hav : ∀ X ∈ v, ℓ ∉ X) (p : ℕ) :
    (∃ k, k + 1 < v.length ∧ blockStart ℓ v (k + 1) - 1 = p) ↔
      p + 1 < u.length ∧ u[p]? = some ℓ := by
  constructor
  · rintro ⟨k, hx, he⟩
    have hcut := blockStart_succ ℓ v k (by omega)
    have hpos := blockStart_succ_pos ℓ v k (by omega)
    have hcut' := blockStart_succ ℓ v (k + 1) hx
    have hle := blockStart_le_length ℓ v (k + 1 + 1)
    rw [hex] at hle
    refine ⟨by omega, ?_⟩
    have hg := getElem?_expand_marker ℓ v (show k < v.length by omega)
    rw [hex] at hg
    rw [show p = blockStart ℓ v k + v[k].length by omega]
    exact hg
  · rintro ⟨hp, hmark⟩
    have hlt : p < (expand ℓ v).length := by rw [hex]; omega
    obtain ⟨k, hk, o, ho, hpo⟩ := pos_decomp ℓ v hlt
    have hoe : o = v[k].length := by
      by_contra hne
      have hol : o < v[k].length := by omega
      have hg := getElem?_expand_blockStart ℓ v hk hol
      rw [hex, ← hpo, hmark] at hg
      exact hav v[k] (List.getElem_mem hk) (List.mem_of_getElem? hg.symm)
    have hcut := blockStart_succ ℓ v k hk
    have hx : k + 1 < v.length := by
      by_contra hn
      have he : k + 1 = v.length := by omega
      have htotal : blockStart ℓ v (k + 1) = u.length := by rw [he, ← length_expand, hex]
      omega
    exact ⟨k, hx, by omega⟩

private theorem corePos_succ_iff (hw : w ≠ []) (h p : ℕ) :
    (∃ y < (blockHierarchy w (h + 1)).length, corePos hw (h + 1) y = some p) ↔
      ∃ x, x + 1 < (blockHierarchy w h).length ∧
        (blockHierarchy w h)[x]? = some (marker hw h) ∧ corePos hw h x = some p := by
  have hiff := blockStart_pred_iff (expand_blockHierarchy hw h) (avoid_blockHierarchy hw h)
  constructor
  · rintro ⟨y, hy, hp⟩
    cases y with
    | zero => simp [corePos] at hp
    | succ y =>
      let x := blockStart (marker hw h) (blockHierarchy w (h + 1)) (y + 1) - 1
      obtain ⟨hlt, he⟩ := (hiff x).mp ⟨y, hy, rfl⟩
      exact ⟨x, hlt, he, hp⟩
  · rintro ⟨x, hx, hm', hp⟩
    obtain ⟨y, hy, he⟩ := (hiff x).mpr ⟨hx, hm'⟩
    refine ⟨y + 1, hy, ?_⟩
    change corePos hw h _ = some p
    rw [he]
    exact hp

private theorem corePos_iff_bridge (hw : w ≠ []) :
    ∀ h p, p ∈ ordinaryCores hw h ↔
      p + (bridge hw h).length < w.length ∧ bridge hw h <+: w.drop p
  | 0, p => by
      simp only [ordinaryCores, blockHierarchy, corePos, bridge, List.length_nil, Nat.add_zero,
        List.nil_prefix, and_true, Option.some.injEq, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx, he⟩ => he ▸ hx, fun hp => ⟨p, hp, rfl⟩⟩
  | h + 1, p => by
      constructor
      · rintro ⟨x, hx, hp⟩
        have he := drop_corePos hw (h + 1) x hx p hp
        have hpos := List.length_pos_iff.mpr
          (expandTo_ne_nil (marker hw) (h + 1) ((blockHierarchy w (h + 1)).drop x)
            (by rw [ne_eq, List.drop_eq_nil_iff]; omega))
        have hlen := congrArg List.length he
        have hpw := corePos_lt hw (h + 1) x hx p hp
        simp only [List.length_drop, List.length_append] at hlen
        exact ⟨by omega, he ▸ List.prefix_append _ _⟩
      · rintro ⟨hlt, hpref⟩
        have hsmall : p + (bridge hw h).length < w.length := by
          simp only [bridge, List.length_append] at hlt; omega
        have hpre : bridge hw h <+: w.drop p := (List.prefix_append _ _).trans hpref
        obtain ⟨x, hx, hp⟩ := (corePos_iff_bridge hw h p).mpr ⟨hsmall, hpre⟩
        have he := drop_corePos hw h x hx p hp
        have hpref' : expandTo (marker hw) h [marker hw h] <+:
            expandTo (marker hw) h ((blockHierarchy w h).drop x) := by
          rw [he] at hpref
          exact (List.prefix_append_right_inj _).mp hpref
        have hdecode : [marker hw h] <+: (blockHierarchy w h).drop x :=
          (expandTo_prefix_iff (marker hw) h _ _
            (admissible_of_subset _ _ _ _ (by simpa using marker_mem hw h)
              (admissible_blockHierarchy hw h))
            (admissible_of_subset _ _ _ _ (List.drop_subset _ _)
              (admissible_blockHierarchy hw h))).mp hpref'
        have hm : (blockHierarchy w h)[x]? = some (marker hw h) := by
          simpa only [List.singleton_prefix_iff_head?_eq_some, List.head?_drop] using hdecode
        have hxn : x + 1 < (blockHierarchy w h).length := by
          by_contra hn
          have hxlast : x = (blockHierarchy w h).length - 1 := by omega
          rw [hxlast, drop_hier_last hw h] at he
          have hlen := congrArg List.length he
          change (w.drop p).length = (bridge hw (h + 1)).length at hlen
          simp only [List.length_drop] at hlen
          omega
        exact (corePos_succ_iff hw h p).mpr ⟨x, hxn, hm, hp⟩

/-- Ordinary cores nest along levels. -/
theorem cores_succ_subset (hw : w ≠ []) (j : ℕ) :
    ordinaryCores hw (j + 1) ⊆ ordinaryCores hw j := by
  intro p hp
  obtain ⟨x, hx, _, hp⟩ := (corePos_succ_iff hw j p).mp hp
  exact ⟨x, by omega, hp⟩

/-- Nesting over arbitrary level spans. -/
theorem cores_anti (hw : w ≠ []) {a b : ℕ} (hab : a ≤ b) :
    ordinaryCores hw b ⊆ ordinaryCores hw a := by
  induction b, hab using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ b _ ih => exact (cores_succ_subset hw b).trans ih

/-- Every nonempty set of ordinary core positions has a greatest element. -/
theorem cores_greatest (hw : w ≠ []) (j : ℕ) (hne : (ordinaryCores hw j).Nonempty) :
    ∃ f, IsGreatest (ordinaryCores hw j) f := by
  have hf : (ordinaryCores hw j).Finite := ((Finset.range w.length).finite_toSet).subset (by
    rintro p ⟨x, hx, hp⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (corePos_lt hw j x hx p hp)))
  obtain ⟨f, hf, hm⟩ := Set.exists_max_image (ordinaryCores hw j) id hf hne
  exact ⟨f, hf, hm⟩

/-- The suffix at the greatest ordinary core of level `j` is `bridge hw (j + 1)`. -/
theorem drop_greatest_eq_bridge (hw : w ≠ []) {j f : ℕ}
    (hmax : IsGreatest (ordinaryCores hw j) f) :
    w.drop f = bridge hw (j + 1) := by
  obtain ⟨x, hx, hp⟩ := hmax.1
  have hlast : (blockHierarchy w j).length - 1 < (blockHierarchy w j).length := by omega
  obtain ⟨q, hq, hfq⟩ := corePos_mono_le hw j x ((blockHierarchy w j).length - 1)
    (by omega) hlast f hp
  have hqf := hmax.2 (show q ∈ ordinaryCores hw j from ⟨_, hlast, hq⟩)
  obtain rfl : q = f := by omega
  rw [drop_corePos hw j _ hlast q hq, drop_hier_last hw j]
  rfl

/-- Every level-`(j + 1)` ordinary core is a strict earlier occurrence of the suffix at the
greatest level-`j` ordinary core. -/
theorem core_occurrence (hw : w ≠ []) {j f p : ℕ}
    (hf : IsGreatest (ordinaryCores hw j) f) (hp : p ∈ ordinaryCores hw (j + 1)) :
    p < f ∧ w.drop f <+: w.drop p := by
  obtain ⟨hl, hpre⟩ := (corePos_iff_bridge hw (j + 1) p).mp hp
  rw [← drop_greatest_eq_bridge hw hf] at hl hpre
  simp only [List.length_drop] at hl
  exact ⟨by omega, hpre⟩

end Geometry

end DeciNSSE.Hierarchy
