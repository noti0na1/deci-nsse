import DeciNSSE.Constraints.Closure

/-! # Finite sets and tables backed by `BitVec` and `Vector`

Uses modern Lean 4 `BitVec` `GetElem` indexing (`s[i.val]`, `0#m`, `BitVec.twoPow`),
zero-allocation `Fin.foldl` relational images, and linear-time `Vector.set` scattering.

## Main declarations

- `BitSet.decode`, `BitSet.singleton`, `BitSet.union`, `BitSet.ofList`,
  `BitSet.image`, `BitSet.meets`: bit-vector set operations.
- `BitSet.Table`, `BitSet.table`, `BitSet.scatterOr`, `BitSet.scatterCons`:
  array-backed finite functions and scatter builders.
-/

namespace DeciNSSE.Checker.BitSet

variable {m : ℕ} {α β : Type}

/-- Decode the membership bits of a bit vector into a `Finset`. -/
def decode (s : BitVec m) : Finset (Fin m) :=
  Finset.univ.filter fun i => s[i.val]

@[simp] theorem mem_decode (s : BitVec m) (i : Fin m) :
    i ∈ decode s ↔ s[i.val] = true := by simp [decode]

/-- A single membership bit at index `i`. -/
def singleton (i : Fin m) : BitVec m := BitVec.twoPow m i.val

@[simp] theorem bit_singleton (i j : Fin m) :
    (singleton i)[j.val] = true ↔ i = j := by
  simp [singleton, BitVec.getElem_twoPow, Fin.ext_iff, eq_comm]

/-- Union of a list of bit masks. -/
def union (xs : List α) (f : α → BitVec m) : BitVec m :=
  xs.foldl (fun s x => s ||| f x) 0#m

theorem bit_fold (xs : List α) (f : α → BitVec m) (s : BitVec m) (i : Fin m) :
    (xs.foldl (fun s x => s ||| f x) s)[i.val] = true ↔
      s[i.val] = true ∨ ∃ x ∈ xs, (f x)[i.val] = true := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

@[simp] theorem bit_union (xs : List α) (f : α → BitVec m) (i : Fin m) :
    (union xs f)[i.val] = true ↔ ∃ x ∈ xs, (f x)[i.val] = true := by
  simp [union, bit_fold]

/-- Encode a finite list as a bit mask without retaining duplicates. -/
def ofList (xs : List (Fin m)) : BitVec m := union xs singleton

@[simp] theorem bit_ofList (xs : List (Fin m)) (i : Fin m) :
    (ofList xs)[i.val] = true ↔ i ∈ xs := by simp [ofList]

/-- An array-backed finite function on `Fin m`. -/
structure Table (m : ℕ) (β : Type) where
  values : Vector β m
  deriving DecidableEq

def Table.get (t : Table m β) (i : Fin m) : β := t.values[i]

instance : CoeFun (Table m β) (fun _ => Fin m → β) := ⟨Table.get⟩

/-- Tabulate all values before any lookup. -/
def table (f : Fin m → β) : Table m β := ⟨Vector.ofFn f⟩

@[simp] theorem table_eq (f : Fin m → β) :
    (table f : Fin m → β) = f := by
  funext i; simp [table, Table.get]

theorem Table.ext_fun {s t : Table m β}
    (h : (s : Fin m → β) = (t : Fin m → β)) : s = t := by
  cases s with
  | mk sv =>
    cases t with
    | mk tv =>
      congr 1
      apply Vector.ext
      intro i hi
      exact congrFun h ⟨i, hi⟩

/-- Scatter-update a `Table m β` by folding over a list of keyed updates. -/
def scatter (xs : List (Fin m × α)) (f : β → α → β) (init : β) : Table m β :=
  ⟨xs.foldl (fun v p => v.set p.1.val (f v[p.1.val] p.2)) (Vector.replicate m init)⟩

/-- Scatter-union bit masks into a `Table m (BitVec m)` in a single linear pass. -/
def scatterOr (xs : List (Fin m × BitVec m)) : Table m (BitVec m) :=
  scatter xs (· ||| ·) 0#m

private theorem bit_foldl_scatterOr (xs : List (Fin m × BitVec m))
    (v : Vector (BitVec m) m) (x y : Fin m) :
    (xs.foldl (fun v p => v.set p.1.val (v[p.1.val] ||| p.2)) v)[x.val][y.val] = true ↔
      v[x.val][y.val] = true ∨ ∃ b, (x, b) ∈ xs ∧ b[y.val] = true := by
  induction xs generalizing v with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨k, b⟩
    simp only [List.foldl_cons, ih, List.mem_cons, Prod.mk.injEq]
    by_cases h : k = x
    · subst h
      simp only [Vector.getElem_set_self, BitVec.getElem_or, Bool.or_eq_true, true_and,
        exists_eq_or_imp]
      tauto
    · have hne : k.val ≠ x.val := fun he => h (Fin.ext he)
      simp only [Vector.getElem_set_ne (h := hne), Ne.symm h, false_and, false_or]

@[simp] theorem bit_scatterOr (xs : List (Fin m × BitVec m)) (x y : Fin m) :
    (scatterOr xs x)[y.val] = true ↔ ∃ b, (x, b) ∈ xs ∧ b[y.val] = true := by
  change (xs.foldl _ (Vector.replicate m 0#m))[x.val][y.val] = true ↔ _
  simp [bit_foldl_scatterOr]

/-- Scatter-prepend elements into a `Table m (List α)` in a single linear pass. -/
def scatterCons (xs : List (Fin m × α)) : Table m (List α) :=
  scatter xs (fun l e => e :: l) []

private theorem mem_foldl_scatterCons (xs : List (Fin m × α))
    (v : Vector (List α) m) (x : Fin m) (e : α) :
    e ∈ (xs.foldl (fun v p => v.set p.1.val (p.2 :: v[p.1.val])) v)[x.val] ↔
      e ∈ v[x.val] ∨ (x, e) ∈ xs := by
  induction xs generalizing v with
  | nil => simp
  | cons p xs ih =>
    rcases p with ⟨k, a⟩
    simp only [List.foldl_cons, ih, List.mem_cons, Prod.mk.injEq]
    by_cases h : k = x
    · subst h
      simp only [Vector.getElem_set_self, List.mem_cons, true_and]
      tauto
    · have hne : k.val ≠ x.val := fun he => h (Fin.ext he)
      simp only [Vector.getElem_set_ne (h := hne), Ne.symm h, false_and, false_or]

@[simp] theorem mem_scatterCons (xs : List (Fin m × α)) (x : Fin m) (e : α) :
    e ∈ scatterCons xs x ↔ (x, e) ∈ xs := by
  change e ∈ (xs.foldl _ (Vector.replicate m []))[x.val] ↔ _
  simp [mem_foldl_scatterCons]

private theorem uint64_and_one_ne_zero (c : UInt64) :
    ((c &&& 1) != 0) = c.toNat.testBit 0 := by
  have h1 : (c &&& 1).toNat = c.toNat % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
  rw [Nat.testBit_zero]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, h1, UInt64.toNat_zero,
    decide_eq_true_eq]
  omega

private theorem uint64_shr_one_testBit (c : UInt64) (b : ℕ) :
    (c >>> 1).toNat.testBit b = c.toNat.testBit (b + 1) := by
  rw [UInt64.toNat_shiftRight]
  change (c.toNat >>> 1).testBit b = c.toNat.testBit (b + 1)
  rw [Nat.testBit_shiftRight, Nat.add_comm]

/-- Scan up to `k` low bits of a 64-bit word `chunk`, stopping early when `chunk = 0`. -/
private def imageWord (rows : Fin m → BitVec m) (acc : BitVec m) (offset : ℕ) :
    ℕ → UInt64 → BitVec m
  | 0, _ => acc
  | k + 1, chunk =>
    if chunk == 0 then acc
    else
      let acc :=
        if (chunk &&& 1) != 0 then
          if h : offset < m then acc ||| rows ⟨offset, h⟩ else acc
        else acc
      imageWord rows acc (offset + 1) k (chunk >>> 1)

private theorem bit_imageWord (rows : Fin m → BitVec m) (j : Fin m) :
    ∀ (k : ℕ) (acc : BitVec m) (offset : ℕ) (chunk : UInt64),
      (imageWord rows acc offset k chunk)[j.val] = true ↔
        acc[j.val] = true ∨
          ∃ b < k, chunk.toNat.testBit b = true ∧
            ∃ h : offset + b < m, (rows ⟨offset + b, h⟩)[j.val] = true
  | 0, acc, offset, chunk => by simp [imageWord]
  | k + 1, acc, offset, chunk => by
    unfold imageWord
    by_cases hz : chunk == 0
    · have hcz : chunk.toNat = 0 := by
        have : chunk = 0 := beq_iff_eq.mp hz
        simp [this]
      simp [hz, hcz]
    · simp only [hz, Bool.false_eq_true, ite_false]
      rw [bit_imageWord rows j k]
      have hex : (∃ b < k + 1, chunk.toNat.testBit b = true ∧
            ∃ h : offset + b < m, (rows ⟨offset + b, h⟩)[j.val] = true) ↔
          (chunk.toNat.testBit 0 = true ∧
            ∃ h : offset < m, (rows ⟨offset, h⟩)[j.val] = true) ∨
          (∃ b < k, (chunk >>> 1).toNat.testBit b = true ∧
            ∃ h : offset + 1 + b < m, (rows ⟨offset + 1 + b, h⟩)[j.val] = true) := by
        constructor
        · rintro ⟨b, hb, htb, hlt, hr⟩
          cases b with
          | zero => exact Or.inl ⟨htb, hlt, hr⟩
          | succ b =>
            refine Or.inr ⟨b, by omega, by rw [uint64_shr_one_testBit]; exact htb,
              by omega, ?_⟩
            have heq : (⟨offset + 1 + b, by omega⟩ : Fin m) = ⟨offset + (b + 1), hlt⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [heq]
        · rintro (⟨h0, hlt, hr⟩ | ⟨b, hb, htb, hlt, hr⟩)
          · exact ⟨0, by omega, h0, hlt, hr⟩
          · refine ⟨b + 1, by omega, by rwa [uint64_shr_one_testBit] at htb, by omega, ?_⟩
            have heq : (⟨offset + (b + 1), by omega⟩ : Fin m) = ⟨offset + 1 + b, hlt⟩ :=
              Fin.ext (by dsimp; omega)
            rwa [heq]
      rw [hex, uint64_and_one_ne_zero]
      by_cases h0 : chunk.toNat.testBit 0 = true
      · by_cases hlt : offset < m
        · simp [h0, hlt, or_assoc]
        · simp [h0, hlt]
      · simp [h0]

/-- Sparse word-by-word scan over the set bits of `w`. -/
private def imageNat (rows : Fin m → BitVec m) (acc : BitVec m) (offset w : ℕ) : BitVec m :=
  if _hw : w = 0 then acc
  else
    let chunk : UInt64 := UInt64.ofNat w
    let acc := if chunk == 0 then acc else imageWord rows acc offset 64 chunk
    imageNat rows acc (offset + 64) (w >>> 64)
termination_by w
decreasing_by
  simp only [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _hw) (by decide)

private theorem bit_imageNat (rows : Fin m → BitVec m) (j : Fin m)
    (acc : BitVec m) (offset w : ℕ) :
    (imageNat rows acc offset w)[j.val] = true ↔
      acc[j.val] = true ∨
        ∃ d, w.testBit d = true ∧
          ∃ h : offset + d < m, (rows ⟨offset + d, h⟩)[j.val] = true := by
  fun_induction imageNat rows acc offset w with
  | case1 acc offset => simp
  | case2 acc offset w hw chunk acc' ih =>
    rw [ih]
    have hchunk (b : ℕ) (hb : b < 64) : chunk.toNat.testBit b = w.testBit b := by
      have hc : chunk.toNat = w % 2 ^ 64 := by
        simp [chunk, UInt64.ofNat, UInt64.toNat, BitVec.toNat_ofNat]
      rw [hc, Nat.testBit_mod_two_pow]
      simp [hb]
    have hacc' : acc'[j.val] = true ↔
        acc[j.val] = true ∨
          ∃ b < 64, w.testBit b = true ∧
            ∃ h : offset + b < m, (rows ⟨offset + b, h⟩)[j.val] = true := by
      dsimp only [acc']
      by_cases hz : (chunk == 0) = true
      · have hcz : chunk.toNat = 0 := by
          have : chunk = 0 := beq_iff_eq.mp hz
          simp [this]
        simp only [hz, dite_true]
        refine ⟨Or.inl, fun h => h.elim id fun ⟨b, hb, htb, _⟩ => ?_⟩
        rw [← hchunk b hb, hcz] at htb
        simp at htb
      · simp only [hz, Bool.false_eq_true, dite_false, bit_imageWord]
        refine or_congr_right ⟨fun ⟨b, hb, htb, h⟩ => ⟨b, hb, by rwa [← hchunk b hb], h⟩,
          fun ⟨b, hb, htb, h⟩ => ⟨b, hb, by rwa [hchunk b hb], h⟩⟩
    rw [hacc', or_assoc]
    refine or_congr_right ?_
    constructor
    · rintro (⟨b, _, htb, hlt, hr⟩ | ⟨d, htd, hlt, hr⟩)
      · exact ⟨b, htb, hlt, hr⟩
      · rw [Nat.testBit_shiftRight] at htd
        refine ⟨64 + d, htd, by omega, ?_⟩
        have heq : (⟨offset + (64 + d), by omega⟩ : Fin m) = ⟨offset + 64 + d, hlt⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [heq]
    · rintro ⟨d, htd, hlt, hr⟩
      by_cases hd : d < 64
      · exact Or.inl ⟨d, hd, htd, hlt, hr⟩
      · refine Or.inr ⟨d - 64, ?_, by omega, ?_⟩
        · rw [Nat.testBit_shiftRight, show 64 + (d - 64) = d by omega]; exact htd
        · have heq : (⟨offset + 64 + (d - 64), by omega⟩ : Fin m) = ⟨offset + d, hlt⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [heq]

/-- Sparse relational image scanning only nonzero 64-bit chunks of `s`. -/
def image (rows : Fin m → BitVec m) (s : BitVec m) : BitVec m :=
  imageNat rows 0#m 0 s.toNat

theorem bit_finFoldl_or {k : ℕ} (f : Fin k → BitVec m) (p : Fin k → Bool)
    (acc : BitVec m) (j : Fin m) :
    (Fin.foldl k (fun a i => if p i then a ||| f i else a) acc)[j.val] = true ↔
      acc[j.val] = true ∨ ∃ i : Fin k, p i = true ∧ (f i)[j.val] = true := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    have hex : (∃ i : Fin (k + 1), p i = true ∧ (f i)[j.val] = true) ↔
        (p (Fin.last k) = true ∧ (f (Fin.last k))[j.val] = true) ∨
          ∃ i : Fin k, p i.castSucc = true ∧ (f i.castSucc)[j.val] = true :=
      ⟨fun ⟨i, hi⟩ => Fin.lastCases Or.inl (fun i h => Or.inr ⟨i, h⟩) i hi,
       fun h => h.elim (fun h => ⟨Fin.last k, h⟩) fun ⟨i, h⟩ => ⟨i.castSucc, h⟩⟩
    rw [hex]
    split_ifs with h
    · rw [BitVec.getElem_or, Bool.or_eq_true, ih]
      simp only [h, true_and, or_assoc]
      exact or_congr_right or_comm
    · rw [ih]
      simp [h]

@[simp] theorem bit_image (rows : Fin m → BitVec m) (s : BitVec m) (j : Fin m) :
    (image rows s)[j.val] = true ↔
      ∃ i : Fin m, s[i.val] = true ∧ (rows i)[j.val] = true := by
  rw [image, bit_imageNat]
  simp only [BitVec.getElem_zero, Bool.false_eq_true, false_or, Nat.zero_add]
  constructor
  · rintro ⟨d, htd, hlt, hr⟩
    exact ⟨⟨d, hlt⟩, by rwa [BitVec.getElem_eq_testBit_toNat], hr⟩
  · rintro ⟨i, hi, hr⟩
    exact ⟨i.val, by rwa [← BitVec.getElem_eq_testBit_toNat], i.isLt, hr⟩

/-- A nonempty bitwise intersection. -/
def meets (s t : BitVec m) : Bool := s &&& t != 0#m

@[simp] theorem meets_iff (s t : BitVec m) :
    meets s t = true ↔ ∃ i : Fin m, s[i.val] = true ∧ t[i.val] = true := by
  simp only [meets, bne_iff_ne]
  constructor
  · contrapose!
    intro h
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have := h ⟨i, hi⟩
    simp only [BitVec.getElem_and, BitVec.getElem_zero]
    cases hs : s[i] <;> cases ht : t[i] <;> simp_all
  · rintro ⟨i, hs, ht⟩ he
    have := congrArg (fun v : BitVec m => v[i.val]) he
    simp [hs, ht] at this

end DeciNSSE.Checker.BitSet
