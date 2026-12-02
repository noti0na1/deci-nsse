import DeciNSSE.LowerBound.Encoding.Packets
import Mathlib.Tactic.Linarith

/-! # Address bits, traversal order, and record authentication

## Main declarations

- `bitRank`, `Addr`, `Addr.bits`, `Addr.index`: physical bit slots and row- and column-major
  traversal indices.
- `order`, `map_index_order`, `index_order_get`: consecutive numbering of cells in each
  traversal.
- `record_at_suffix`, `authenticated_iff`: authenticating exposed probe records against
  the row-major master.
-/

namespace DeciNSSE.LowerBound

open scoped List

/-- The rank of a physical bit slot is its significance in row-major or column-major order. -/
def bitRank (p : ℕ) (master : Bool) (i : ℕ) : ℕ :=
  if master then i else if i < p then p + i else i - p

/-- An address is a column and a row, each below the side length `2 ^ p`. -/
abbrev Addr (p : ℕ) := Fin (2 ^ p) × Fin (2 ^ p)

namespace Addr

variable {p : ℕ}

/-- Number a cell in row-major order for the master or column-major order for the probes. -/
def index (master : Bool) (a : Addr p) : ℕ :=
  if master then 2 ^ p * a.2.val + a.1.val else 2 ^ p * a.1.val + a.2.val

/-- Read the physical address bit at a slot, with column bits first and row bits second. -/
def bits (a : Addr p) (i : ℕ) : Bool :=
  if i < p then a.1.val.testBit i else a.2.val.testBit (i - p)

/-- The significance of an address slot is less than the total number of address bits. -/
theorem rank_lt (master : Bool) {i : ℕ} (hi : i < 2 * p) : bitRank p master i < 2 * p := by
  unfold bitRank; split_ifs <;> omega

/-- Applying the traversal's bit-rank permutation twice recovers the physical slot. -/
theorem rank_inverse (master : Bool) {i : ℕ} (hi : i < 2 * p) :
    bitRank p master (bitRank p master i) = i := by
  unfold bitRank; split_ifs <;> omega

/-- Reading the traversal index at the rank of a slot gives the physical bit stored in that
slot. -/
theorem index_bit (a : Addr p) (master : Bool) (i : ℕ) (hi : i < 2 * p) :
    (index master a).testBit (bitRank p master i) = bits a i := by
  cases master <;> simp only [index, bitRank, bits, Bool.false_eq_true, ite_false, ite_true,
    Nat.testBit_two_pow_mul_add _ a.1.isLt, Nat.testBit_two_pow_mul_add _ a.2.isLt]
  split_ifs <;> simp_all; omega

/-- Every traversal index lies below the number of cells in the square. -/
theorem index_lt (a : Addr p) (master : Bool) : index master a < 2 ^ (2 * p) := by
  rw [show 2 * p = p + p by omega, pow_add]
  have h₁ := a.1.isLt
  have h₂ := a.2.isLt
  cases master <;> simp only [index, ite_true, Bool.false_eq_true, ite_false] <;>
    first | nlinarith [Nat.mul_le_mul_left (2 ^ p) h₁, Nat.mul_le_mul_left (2 ^ p) h₂]

/-- Within either traversal the index determines both coordinates. -/
theorem index_inj (master : Bool) : Function.Injective (index (p := p) master) := by
  intro x y he
  have hm := congrArg (· % (2 ^ p)) he
  have hd := congrArg (· / (2 ^ p)) he
  cases master <;> simp [index, Nat.mod_eq_of_lt, Nat.mul_add_div (Nat.two_pow_pos p),
    Nat.div_eq_of_lt, x.1.isLt, x.2.isLt, y.1.isLt, y.2.isLt] at hm hd <;>
    apply Prod.ext <;> apply Fin.ext <;> assumption

/-- Bit `i` of `v + 1` flips bit `i` of `v` exactly when all less significant bits of `v` are
`1`. -/
theorem increment_testBit (v i : ℕ) :
    (v + 1).testBit i = (v.testBit i ^^ decide (∀ j : Fin i, v.testBit j = true)) := by
  induction i generalizing v with
  | zero =>
    simp [Nat.testBit_zero]
    apply Bool.eq_iff_iff.mpr; simp; omega
  | succ i ih =>
    have carry : (∀ j : Fin (i + 1), v.testBit j = true) ↔ v.testBit 0 = true ∧
        ∀ j : Fin i, (v / 2).testBit j = true := by
      rw [Fin.forall_fin_succ]; simp [Nat.testBit_div_two]
    have eq : decide (∀ j : Fin (i + 1), v.testBit j = true) =
        decide (v.testBit 0 = true ∧ ∀ j : Fin i, (v / 2).testBit j = true) :=
      Bool.eq_iff_iff.mpr (by simpa using carry)
    rw [Nat.testBit_succ, Nat.testBit_succ, eq]
    by_cases ho : v % 2 = 1
    · rw [show (v + 1) / 2 = v / 2 + 1 by omega, ih]
      simp [Nat.testBit_zero, ho]
    · rw [show (v + 1) / 2 = v / 2 by omega]; simp [Nat.testBit_zero, ho]

/-- Two numbers below `2 ^ p` are equal if their first `p` bits agree. -/
theorem bits_ext {x y : ℕ} (hx : x < 2 ^ p) (hy : y < 2 ^ p)
    (he : ∀ i < p, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < p
  · exact he i hi
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hx.trans_le h'), Nat.testBit_lt_two_pow (hy.trans_le h')]

/-- Equality of all physical address bits implies equality of the cells. -/
theorem bits_inj {a b : Addr p} (h : ∀ i < 2 * p, bits a i = bits b i) : a = b := by
  apply Prod.ext <;> apply Fin.ext
  · apply bits_ext a.1.isLt b.1.isLt
    intro j hj; simpa [bits, hj] using h j (by omega)
  · apply bits_ext a.2.isLt b.2.isLt
    intro j hj; simpa [bits] using h (j + p) (by omega)

/-- A coordinate is zero exactly when all of its `p` bits are zero. -/
theorem zero_bits {x : Fin (2 ^ p)} : (∀ j < p, x.val.testBit j = false) ↔ x.val = 0 := by
  constructor
  · intro h; exact bits_ext x.isLt (Nat.two_pow_pos p) (by simpa using h)
  · intro h; simp [h]

/-- A coordinate is the last one on its axis exactly when all of its `p` bits are one. -/
theorem last_bits {x : Fin (2 ^ p)} : (∀ j < p, x.val.testBit j = true) ↔ x.val + 1 = 2 ^ p := by
  have pos := Nat.two_pow_pos p
  constructor
  · intro h
    have he : x.val = 2 ^ p - 1 := bits_ext x.isLt (by omega) (by intro i hi; simp [h i hi, hi])
    omega
  · intro h j hj
    rw [show x.val = 2 ^ p - 1 by omega]; simp [hj]

end Addr

/-- List the addresses in traversal order: row-major for the master (`master = true`) and
column-major for the probes (`master = false`). -/
def order (s : ℕ) (master : Bool) : List (Fin s × Fin s) :=
  if master then rowOrder s else colOrder s

/-- The traversal indices of the ordered cells are the consecutive integers starting at zero. -/
theorem map_index_order (p : ℕ) (master : Bool) :
    ((order (2 ^ p) master).map (Addr.index master)) = List.range (2 ^ (2 * p)) := by
  let s := 2 ^ p
  have one (x : Fin s) :
      (List.finRange s).map (fun y => s * x.val + y.val) = List.range' (s * x.val) s := by
    apply List.ext_getElem <;> simp
  have rows (k : ℕ) :
      ((List.range k).flatMap (fun i => List.range' (s * i) s)) = List.range (s * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add]
      simp [List.range'_eq_map_range]
  have idx : (List.finRange s).flatMap (fun x => List.range' (s * x.val) s) = List.range (s * s) := by
    have he : (List.finRange s).map Fin.val = List.range s := by apply List.ext_getElem <;> simp
    have h := rows s
    rw [← he, List.flatMap_map] at h
    exact h
  rw [show 2 ^ (2 * p) = s * s by dsimp [s]; rw [show 2 * p = p + p by omega, pow_add]]
  cases master <;>
    simp only [order, rowOrder, colOrder, Bool.false_eq_true, ite_false, ite_true, List.map_flatMap,
      List.map_map, Function.comp_def, Addr.index] <;>
    change (List.finRange s).flatMap
      (fun a => (List.finRange s).map (fun x => s * a.val + x.val)) = _ <;>
    simpa only [one] using idx

/-- The cell at position `i` in either traversal has index `i`. -/
theorem index_order_get (p : ℕ) (master : Bool) (i : ℕ) (hi : i < (order (2 ^ p) master).length) :
    Addr.index master (p := p) (order (2 ^ p) master)[i] = i := by
  have he := congrArg (fun xs : List ℕ => xs[i]?) (map_index_order p master)
  have hl := congrArg List.length (map_index_order p master)
  simp only [List.length_map, List.length_range] at hl
  simpa [List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by simpa [hl] using hi : i < (List.range (2 ^ (2 * p))).length)] using he

section Auth

variable {D : Type*} {p : ℕ}

/-- A record contains two `p`-bit coordinates, a marker and a tile. -/
@[simp] theorem length_record (p x y : ℕ) (d : D) : (record p x y d).length = 2 * p + 2 := by
  simp [record]; omega

private theorem record_inj {a b : Addr p} {d h : D}
    (he : record p a.1 a.2 d = record p b.1 b.2 h) : a = b ∧ d = h := by
  let ds (x : ℕ) : List (CellLetter D) := (List.range p).map (fun i => .bit (x.testBit i))
  have dih (x y : Fin (2 ^ p)) (eq : ds x = ds y) : x = y := by
    apply Fin.ext
    apply Addr.bits_ext x.isLt y.isLt
    intro i hi
    exact CellLetter.bit.inj ((List.map_inj_left.mp eq) i (List.mem_range.mpr hi))
  change [.record] ++ ds a.1 ++ ds a.2 ++ [.tile d] =
    [.record] ++ ds b.1 ++ ds b.2 ++ [.tile h] at he
  obtain ⟨left, tile⟩ := List.append_inj' he rfl
  obtain ⟨left, row⟩ := List.append_inj' left (by simp [ds])
  exact ⟨Prod.ext (dih _ _ (List.append_cancel_left left)) (dih _ _ row),
    CellLetter.tile.inj (List.cons.inj tile).1⟩

private theorem records_length (I : Square D) (g : I.Grid) (xs : List (Addr I.p)) :
    (xs.flatMap fun a => record I.p a.1 a.2 (g a.1 a.2)).length = xs.length * (2 * I.p + 2) := by
  simp [List.length_flatMap]

private theorem split_record {a : Addr p} {d : D} {g : Fin (2 ^ p) → Fin (2 ^ p) → D}
    (xs : List (Addr p)) {s : List (CellLetter D)} (exposed : record p a.1 a.2 d <+: s)
    (suffix : s <:+ xs.flatMap (fun xy => record p xy.1 xy.2 (g xy.1 xy.2))) :
    ∃ before after, xs = before ++ a :: after ∧ d = g a.1 a.2 ∧
      s = (a :: after).flatMap (fun xy => record p xy.1 xy.2 (g xy.1 xy.2)) := by
  induction xs with
  | nil =>
    have zero : s = [] := List.suffix_nil.mp suffix
    have small := exposed.length_le
    simp [zero] at small
  | cons b xs ih =>
    let f (xy : Addr p) := record p xy.1 xy.2 (g xy.1 xy.2)
    change s <:+ f b ++ xs.flatMap f at suffix
    by_cases le : s.length ≤ (xs.flatMap f).length
    · obtain ⟨u, v, rfl, ht, he⟩ := ih
        (List.suffix_of_suffix_length_le suffix (List.suffix_append ..) le)
      exact ⟨b :: u, v, rfl, ht, he⟩
    · obtain ⟨t, eq⟩ :=
        List.suffix_of_suffix_length_le (List.suffix_append (f b) (xs.flatMap f)) suffix (by omega)
      subst s
      have ht := List.suffix_append_self_iff.mp suffix
      have full : t = f b := by
        cases t with
        | nil => simp at le
        | cons c t =>
          obtain ⟨rest, hr⟩ := exposed
          have ec : c = .record := by
            change (.record :: _) ++ rest = c :: _ at hr
            exact (List.cons.inj hr).1.symm
          subst c
          change .record :: t <:+ .record :: _ at ht
          rcases List.suffix_cons_iff.mp ht with he | impossible
          · exact he
          · have mem := impossible.mem List.mem_cons_self
            simp at mem
      subst t
      have equal : record p a.1 a.2 d = f b := (List.prefix_of_prefix_length_le exposed
        (List.prefix_append ..) (by simp [f])).eq_of_length (by simp [f])
      obtain ⟨rfl, ht⟩ := record_inj equal
      exact ⟨[], xs, rfl, ht, rfl⟩

/-- A master suffix starting with the record for a given address exposes that cell's tile and
starts at its row-major record offset. -/
theorem record_at_suffix (I : Square D) (g : I.Grid) (xy : Addr I.p) {s d}
    (head : record I.p xy.1 xy.2 d <+: s) (tail : s <:+ masterWord I g) :
    d = g xy.1 xy.2 ∧ s = (masterWord I g).drop (Addr.index true xy * (2 * I.p + 2)) := by
  obtain ⟨u, v, split, ht, rfl⟩ := split_record (rowOrder I.side) head tail
  have index : Addr.index true xy = u.length := by
    have hu : u.length < (order I.side true).length := by
      change u.length < (rowOrder I.side).length; rw [split]; simp
    have hget : (order I.side true)[u.length] = xy := by
      change (rowOrder I.side)[u.length] = xy; simp [split]
    simpa [hget] using index_order_get I.p true u.length hu
  refine ⟨ht, ?_⟩
  rw [masterWord, split, List.flatMap_append, index, ← records_length I g u, List.drop_left]

private theorem all_mem_order (p : ℕ) (master : Bool) (a : Addr p) :
    a ∈ order (2 ^ p) master := by
  rcases a with ⟨x, y⟩
  cases master <;> simp [order, rowOrder, colOrder]

private theorem canonical_probes (I : Square D) (g : I.Grid) (a : Addr I.p) :
    record I.p a.1 a.2 (g a.1 a.2) <+:
      (masterWord I g).drop (Addr.index true a * (2 * I.p + 2)) := by
  obtain ⟨u, v, he⟩ := List.mem_iff_append.mp (all_mem_order I.p true a)
  change rowOrder I.side = u ++ a :: v at he
  let f (a : Addr I.p) := record I.p a.1 a.2 (g a.1 a.2)
  have pref : f a <+: (a :: v).flatMap f := List.prefix_append ..
  have suff : (a :: v).flatMap f <:+ masterWord I g := by
    rw [masterWord, he, List.flatMap_append]; exact List.suffix_append ..
  rw [← (record_at_suffix I g a pref suff).2]
  exact pref

/-- A regularly checked packet with every probe authenticated as a master suffix is exactly the
packet of a valid grid. -/
theorem authenticated_iff [Fintype D] (I : Square D) (P : Packet (CellLetter D)) :
    (PacketChecks I P ∧ ∀ a ∈ P.probes, a <:+ P.master) ↔
      ∃ g, I.Valid g ∧ P = gridPacket I g := by
  constructor
  · rintro ⟨⟨g, h, master, probes, valid, vertical⟩, auth⟩
    let suffix (a : Addr I.p) := (masterWord I g).drop (Addr.index true a * (2 * I.p + 2))
    have extract {xs : List (Addr I.p)} {ps : List (List (CellLetter D))}
        (hp : List.Forall₂ (fun a z => record I.p a.1 a.2 (h a.1 a.2) <+: z) xs ps)
        (ha : ∀ z ∈ ps, z <:+ masterWord I g) :
        ps = xs.map suffix ∧ ∀ a ∈ xs, h a.1 a.2 = g a.1 a.2 := by
      induction hp with
      | nil => simp
      | cons he _ ih =>
        obtain ⟨ht, hs⟩ := record_at_suffix I g _ he (ha _ List.mem_cons_self)
        obtain ⟨eq, agree⟩ := ih (fun _ hy => ha _ (List.mem_cons_of_mem _ hy))
        exact ⟨by rw [List.map_cons, eq, hs],
          fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ht) (agree _)⟩
    obtain ⟨list, tiles⟩ := extract probes (by simpa only [← master] using auth)
    have eq : h = g := by funext x y; exact tiles (x, y) (all_mem_order I.p false (x, y))
    subst h
    refine ⟨g, ⟨valid.horiz, vertical, valid.rowZero, valid.left, valid.right, valid.bottom⟩, ?_⟩
    have hs (a : Addr I.p) : Addr.index true a = a.2.val * I.side + a.1.val := by
      simp [Addr.index, Nat.mul_comm]
    cases P
    simp_all only [gridPacket, suffix]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨⟨g, g, rfl, ?_, ⟨hg.horiz, fun _ _ _ => Finset.mem_univ _,
      hg.rowZero, hg.left, hg.right, hg.bottom⟩, hg.vert⟩, ?_⟩
    · apply List.forall₂_map_right_iff.mpr
      apply List.forall₂_same.mpr
      exact fun a _ => by simpa [Addr.index, Nat.mul_comm] using canonical_probes I g a
    · intro a ha
      obtain ⟨xy, _, rfl⟩ := List.mem_map.mp ha
      exact List.drop_suffix ..

end Auth

end DeciNSSE.LowerBound
