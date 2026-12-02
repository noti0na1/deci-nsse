import DeciNSSE.LowerBound.Source
import DeciNSSE.Reader.Hierarchy.Expansion
import Mathlib.Tactic.ByContra

/-! # Delimited fields, packets, and grid encodings

## Main declarations

- `Token`, `CellLetter`, `tokenEquivFin`: the packet token alphabet and its canonical
  numbering in `Fin (t + 5)`.
- `cutColor`, `mismatch`, `clear_fields_iff`: predecessor-color authentication of
  delimited fields.
- `Packet`, `probeText`, `Packet.render`, `suffix_test_iff`, `copy_test_iff`: packet
  structure and comparison tests.
- `record`, `rowOrder`, `colOrder`, `masterWord`, `gridPacket`, `copies`, `PacketChecks`:
  encoding a square grid as a repeated packet.
-/

namespace DeciNSSE.LowerBound

open Hierarchy
open scoped List

/-- A token carries a data letter, ends a probe or master, or separates the probes from
the master. -/
inductive Token (α : Type*) where
  /-- A letter inside a probe or master. -/
  | data (a : α)
  /-- The delimiter ending a probe or a master. -/
  | stop
  /-- The delimiter between the probes and the master. -/
  | bang
  deriving DecidableEq

/-- Decide token equality by comparing the delimiters or the enclosed data letters. -/
add_decl_doc instDecidableEqToken

/-- A cell record uses a record marker, address bits and a tile from the input alphabet. -/
inductive CellLetter (D : Type*) where
  /-- One bit of a column or row coordinate. -/
  | bit (b : Bool)
  /-- The marker at the start of a cell record. -/
  | record
  /-- The tile at the address of a record. -/
  | tile (d : D)
  deriving DecidableEq

/-- Decide equality of record markers, address bits and tile letters. -/
add_decl_doc instDecidableEqCellLetter

/-- Canonical bijection numbering the two bits, record marker, two delimiters, and all tiles. -/
def tokenEquivFin {D : Type*} {t : ℕ} (e : D ≃ Fin t) :
    Token (CellLetter D) ≃ Fin (t + 5) where
  toFun
    | .data (.bit false) => ⟨0, by omega⟩
    | .data (.bit true) => ⟨1, by omega⟩
    | .data .record => ⟨2, by omega⟩
    | .stop => ⟨3, by omega⟩
    | .bang => ⟨4, by omega⟩
    | .data (.tile d) => ⟨(e d).val + 5, by omega⟩
  invFun i :=
    match h : i.val with
    | 0 => .data (.bit false)
    | 1 => .data (.bit true)
    | 2 => .data .record
    | 3 => .stop
    | 4 => .bang
    | j + 5 => .data (.tile (e.symm ⟨j, by omega⟩))
  left_inv a := by
    rcases a with ((_ | _) | _ | d) | _ | _
    all_goals try rfl
    simp
  right_inv i := by
    rcases i with ⟨v, hv⟩
    rcases v with _ | _ | _ | _ | _ | j
    all_goals try rfl
    simp

section Fields

variable {α : Type*}

/-- The color of a cut is the preceding letter, with `none` as the sentinel at the start of the
field. -/
def cutColor (w : List α) : ℕ → Option α
  | 0 => none
  | j + 1 => w[j]?

/-- A comparison between cuts in two specified fields whose preceding colors differ. Cut zero of
either field carries the field-start sentinel `none`. -/
def mismatch (w : List α) (s e : ℕ) (a b : List α) (skipStart : Bool) : Prop :=
  ∃ i ≤ a.length, ∃ j ≤ b.length, (skipStart = true → 0 < i) ∧
    IsComparison w (s + i) (e + j) ∧ cutColor a i ≠ cutColor b j

private def Aligned (a b : List α) (skip : Bool) : Prop :=
  ∀ x y z, x ++ z = a → y ++ z = b → (skip = true → x ≠ []) → x.getLast? = y.getLast?

private theorem aligned_iff (a b : List α) (skip : Bool) :
    Aligned a b skip ↔ if skip then a <:+ b else a = b := by
  constructor
  · intro clear
    induction a using List.reverseRecOn generalizing b with
    | nil =>
      cases skip with
      | true => exact List.nil_suffix
      | false =>
        have he := clear [] b [] rfl (by simp) (by simp)
        exact (List.getLast?_eq_none_iff.mp he.symm).symm
    | append_singleton a c ih =>
      have hlast := clear (a ++ [c]) b [] (by simp) (by simp) (by simp)
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton] at hlast
      obtain ⟨b', rfl⟩ := List.getLast?_eq_some_iff.mp hlast.symm
      have clear' : Aligned a b' skip := fun x y z hx hy hne =>
        clear x y (z ++ [c]) (by simp [← List.append_assoc, hx])
          (by simp [← List.append_assoc, hy]) hne
      have hrec := ih b' clear'
      cases skip with
      | true =>
        obtain ⟨p, hp⟩ := hrec
        exact ⟨p, by simp [← List.append_assoc, hp]⟩
      | false => exact congrArg (· ++ [c]) hrec
  · cases skip with
    | false =>
      intro he; simp only [Bool.false_eq_true, ite_false] at he
      rintro x y z hx hy _
      exact congrArg _ (List.append_cancel_right ((hx.trans he).trans hy.symm))
    | true =>
      rintro ⟨p, hp⟩ x y z hx hy nonempty
      have hxy : p ++ x = y := List.append_cancel_right (by rw [List.append_assoc, hx, hp, hy])
      rw [← hxy, List.getLast?_append_of_ne_nil _ (nonempty rfl)]

private theorem cutColor_append (p s : List α) : cutColor (p ++ s) p.length = p.getLast? := by
  obtain rfl | ⟨q, a, rfl⟩ := List.eq_nil_or_concat' p
  · rfl
  · simp [cutColor, List.append_assoc]

/-- The color at cut `j` equals the last letter of the prefix of length `j`. -/
theorem cutColor_eq_getLast?_take (w : List α) {j : ℕ} (hj : j ≤ w.length) :
    cutColor w j = (w.take j).getLast? := by
  have h := cutColor_append (w.take j) (w.drop j)
  rwa [List.take_append_drop, List.length_take_of_le hj] at h

/-- Absence of color mismatches authenticates a suffix when the earlier field's start cut is
skipped, and equality when both start cuts carry the sentinel. -/
theorem clear_fields_iff {w u v a b tail rest : List α} {d : α}
    (h₁ : w = u ++ (a ++ d :: rest)) (h₂ : w = v ++ (b ++ d :: tail))
    (order : u.length + a.length < v.length) (ha : d ∉ a) (hb : d ∉ b) (ht : tail <+: rest)
    (skip : Bool) :
    (¬ mismatch w u.length v.length a b skip) ↔ if skip then a <:+ b else a = b := by
  rw [← aligned_iff]
  have compare (i j : ℕ) (hi : i ≤ a.length) (hj : j ≤ b.length) :
      IsComparison w (u.length + i) (v.length + j) ↔ a.drop i = b.drop j := by
    have hu : w.drop (u.length + i) = a.drop i ++ d :: rest := by
      rw [h₁, List.drop_length_add_append, List.drop_append_of_le_length hi]
    have hv : w.drop (v.length + j) = b.drop j ++ d :: tail := by
      rw [h₂, List.drop_length_add_append, List.drop_append_of_le_length hj]
    have hs : u.length + i < v.length + j := by omega
    have he : v.length + j ≤ w.length := by rw [h₂]; simp; omega
    simp only [IsComparison, hs, he, true_and, hu, hv]
    rw [mark_prefix_iff (fun hm => hb (List.mem_of_mem_drop hm))
      (fun hm => ha (List.mem_of_mem_drop hm))]
    simp [ht, eq_comm]
  constructor
  · intro clear x y z hx hy hs
    have hi : x.length ≤ a.length := by rw [← hx]; simp
    have hj : y.length ≤ b.length := by rw [← hy]; simp
    have hc := (compare _ _ hi hj).mpr (by rw [← hx, ← hy]; simp)
    by_contra ne
    apply clear
    refine ⟨x.length, hi, y.length, hj, fun h => List.length_pos_iff.mpr (hs h), hc, ?_⟩
    simpa only [← hx, ← hy, cutColor_append] using ne
  · rintro h ⟨i, hi, j, hj, hs, hc, ne⟩
    have eq := (compare _ _ hi hj).mp hc
    let x := a.take i
    let y := b.take j
    have hx : x ++ a.drop i = a := List.take_append_drop ..
    have hy : y ++ a.drop i = b := by rw [eq]; exact List.take_append_drop ..
    have hxi : x.length = i := by simp [x, hi]
    have hyj : y.length = j := by simp [y, hj]
    have c := h x y _ hx hy (fun h => List.length_pos_iff.mp (hxi.symm ▸ hs h))
    apply ne
    calc
      cutColor a i = x.getLast? := by simpa only [hx, hxi] using cutColor_append x (a.drop i)
      _ = y.getLast? := c
      _ = cutColor b j := by simpa only [hy, hyj] using (cutColor_append y (a.drop i)).symm

end Fields

/-- A packet contains a list of probe words followed by a master word over the same data
alphabet. -/
structure Packet (α : Type*) where
  /-- The probe words in their order of appearance in the packet. -/
  probes : List (List α)
  /-- The data word against which the probes are authenticated. -/
  master : List α
  deriving DecidableEq

/-- Decide packet equality by comparing the complete list of probes and the master word. -/
add_decl_doc instDecidableEqPacket

section Packets

variable {α : Type*}

/-- Render the probes as data words, each followed by a stop token. -/
def probeText (ps : List (List α)) : List (Token α) :=
  ps.flatMap fun a => a.map Token.data ++ [.stop]

/-- Render the probes, the field delimiter, the master and the final stop token. -/
def Packet.render (P : Packet α) : List (Token α) :=
  probeText P.probes ++ [.bang] ++ P.master.map Token.data ++ [.stop]

/-- Split a concatenation of word images into the text before an indexed item, its image, and
the text after it. -/
theorem flatMap_at {β γ : Type*} (f : β → List γ) (xs : List β) (i : Fin xs.length) :
    xs.flatMap f = (xs.take i).flatMap f ++ f xs[i] ++ (xs.drop (i.val + 1)).flatMap f := by
  have split := List.take_append_drop i.val xs
  rw [List.drop_eq_getElem_cons i.isLt] at split
  simpa only [List.flatMap_append, List.flatMap_cons, List.append_assoc, Fin.getElem_fin]
    using congrArg (List.flatMap f) split.symm

private theorem data_inj : Function.Injective (Token.data : α → Token α) :=
  fun _ _ h => Token.data.inj h

private theorem probes_inj : Function.Injective (probeText (α := α)) := by
  intro ps qs he
  have expand_eq (v : List (List α)) :
      probeText v = Hierarchy.expand .stop (v.map (List.map Token.data)) := by
    simp [probeText, Hierarchy.expand, List.flatMap_map]
  have noStop (v : List (List α)) : ∀ X ∈ v.map (List.map Token.data), Token.stop ∉ X := by
    rintro _ hX
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hX
    simp
  have hp : ps.map (List.map Token.data) <+: qs.map (List.map Token.data) :=
    (Hierarchy.expand_prefix_iff (noStop ps) (noStop qs)).mp
      (by rw [← expand_eq ps, ← expand_eq qs, he])
  have hq : qs.map (List.map Token.data) <+: ps.map (List.map Token.data) :=
    (Hierarchy.expand_prefix_iff (noStop qs) (noStop ps)).mp
      (by rw [← expand_eq qs, ← expand_eq ps, he])
  exact List.map_injective_iff.mpr (List.map_injective_iff.mpr data_inj)
    (hp.eq_of_length (le_antisymm hp.length_le hq.length_le))

private theorem no_bang (v : List (List α)) : .bang ∉ probeText v := by simp [probeText]

/-- All probe-to-master comparisons are clear exactly when every probe is a suffix of the
master. -/
theorem suffix_test_iff (P : Packet α) :
    (∀ i : Fin P.probes.length, ¬ mismatch P.render (probeText (P.probes.take i)).length
      ((probeText P.probes).length + 1) (P.probes[i].map Token.data)
      (P.master.map Token.data) true) ↔ ∀ a ∈ P.probes, a <:+ P.master := by
  have atProbe (i : Fin P.probes.length) :=
    flatMap_at (fun a : List α => a.map Token.data ++ [.stop]) P.probes i
  have one (i : Fin P.probes.length) :
      (¬ mismatch P.render (probeText (P.probes.take i)).length ((probeText P.probes).length + 1)
        (P.probes[i].map Token.data) (P.master.map Token.data) true) ↔
        P.probes[i] <:+ P.master := by
    let u := probeText (P.probes.take i)
    let rest := probeText (P.probes.drop (i.val + 1)) ++ [.bang]
      ++ P.master.map Token.data ++ [.stop]
    let v := probeText P.probes ++ [.bang]
    have h := atProbe i
    change probeText P.probes = u ++ (P.probes[i].map Token.data ++ [.stop]) ++ _ at h
    have h₁ : P.render = u ++ (P.probes[i].map Token.data ++ .stop :: rest) := by
      unfold Packet.render; rw [h]; simp [rest, List.append_assoc, probeText]
    have h₂ : P.render = v ++ (P.master.map Token.data ++ .stop :: []) := by
      simp [v, Packet.render, List.append_assoc]
    have order : u.length + (P.probes[i].map Token.data).length < v.length := by simp [v, h]
    have equiv := clear_fields_iff h₁ h₂ order (by simp) (by simp) List.nil_prefix true
    simpa only [v, List.length_append, List.length_singleton, Bool.true_eq, ite_true,
      List.suffix_map_iff_of_injective data_inj] using equiv
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact (one ⟨i, hi⟩).mp (h _)
  · intro h i
    exact (one i).mpr (h _ (List.getElem_mem _))

/-- Every earlier probe field and master field has no color-mismatched comparison against its
counterpart in the last packet. -/
def CopyClear (ps : List (Packet α)) (P : Packet α) : Prop :=
  let w := ps.flatMap Packet.render ++ P.render
  let e := (ps.flatMap Packet.render).length
  ∀ i : Fin ps.length,
    let s := ((ps.take i).flatMap Packet.render).length
    let Q := ps[i]
    ¬ mismatch w s e (probeText Q.probes) (probeText P.probes) false ∧
    ¬ mismatch w (s + (probeText Q.probes).length + 1) (e + (probeText P.probes).length + 1)
      (Q.master.map Token.data) (P.master.map Token.data) false

/-- Comparisons between the corresponding fields of earlier and final packets are clear exactly
when every earlier packet equals the final one. -/
theorem copy_test_iff (ps : List (Packet α)) (P : Packet α) :
    CopyClear ps P ↔ ∀ Q ∈ ps, Q = P := by
  let all := ps.flatMap Packet.render
  let w := all ++ P.render
  have tests (i : Fin ps.length) :
      (¬ mismatch w ((ps.take i).flatMap Packet.render).length all.length
          (probeText ps[i].probes) (probeText P.probes) false ∧
       ¬ mismatch w (((ps.take i).flatMap Packet.render).length + (probeText ps[i].probes).length + 1)
         (all.length + (probeText P.probes).length + 1)
           (ps[i].master.map Token.data) (P.master.map Token.data) false)
        ↔ ps[i] = P := by
    let u := (ps.take i).flatMap Packet.render
    let Q := ps[i]
    let mid := (ps.drop (i.val + 1)).flatMap Packet.render
    have split : all = u ++ Q.render ++ mid := flatMap_at _ _ _
    let left := u ++ probeText Q.probes ++ [.bang]
    let right := all ++ probeText P.probes ++ [.bang]
    have h₁ : w = left ++ (Q.master.map Token.data ++ .stop :: (mid ++ P.render)) := by
      simp [w, split, left, Packet.render, List.append_assoc]
    have h₂ : w = right ++ (P.master.map Token.data ++ .stop :: []) := by
      simp [w, right, Packet.render, List.append_assoc]
    have ho : left.length + (Q.master.map Token.data).length < right.length := by
      simp [left, right, split, Packet.render]; omega
    have master := clear_fields_iff h₁ h₂ ho (by simp) (by simp) List.nil_prefix false
    simp only [left, right, List.length_append, List.length_singleton, Bool.false_eq_true,
      ite_false, List.map_injective_iff.mpr data_inj |>.eq_iff] at master
    have probes (hm : Q.master = P.master) :
        (¬ mismatch w u.length all.length (probeText Q.probes) (probeText P.probes) false) ↔
          Q.probes = P.probes := by
      have h₃ : w = u ++ (probeText Q.probes ++ .bang ::
          ((Q.master.map Token.data ++ [.stop]) ++ (mid ++ P.render))) := by
        simp [w, split, Packet.render, List.append_assoc]
      have h₄ :
          w = all ++ (probeText P.probes ++ .bang :: (P.master.map Token.data ++ [.stop])) := by
        simp [w, Packet.render, List.append_assoc]
      have horder : u.length + (probeText Q.probes).length < all.length := by
        rw [split]; simp [Packet.render]
      simpa only [Bool.false_eq_true, ite_false, probes_inj.eq_iff] using
        clear_fields_iff h₃ h₄ horder (no_bang _) (no_bang _)
          (by rw [hm]; exact List.prefix_append ..) false
    change (_ ∧ _) ↔ Q = P
    rw [master, and_congr_left probes]
    cases Q; cases P; simp
  exact ⟨fun h Q hQ => let ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hQ; he ▸ (tests ⟨i, hi⟩).mp (h _),
    fun h i => (tests i).mpr (h _ (List.getElem_mem _))⟩

end Packets

section GridPackets

variable {D : Type*}

/-- Encode a cell with a record marker, the column and row in `p` bits each, least significant
bit first, and its tile. -/
def record (p x y : ℕ) (d : D) : List (CellLetter D) :=
  [.record] ++ (List.range p).map (fun i => .bit (x.testBit i)) ++
    (List.range p).map (fun i => .bit (y.testBit i)) ++ [.tile d]

/-- List the square's coordinates one row at a time, advancing the column first. -/
def rowOrder (s : ℕ) : List (Fin s × Fin s) :=
  (List.finRange s).flatMap fun y => (List.finRange s).map fun x => (x, y)

/-- List the square's coordinates one column at a time, advancing the row first. -/
def colOrder (s : ℕ) : List (Fin s × Fin s) :=
  (List.finRange s).flatMap fun x => (List.finRange s).map fun y => (x, y)

/-- Concatenate the grid's cell records in row-major order. -/
def masterWord (I : Square D) (g : I.Grid) : List (CellLetter D) :=
  (rowOrder I.side).flatMap fun (x, y) => record I.p x y (g x y)

/-- Form a row-major master and, in column-major order, one complete master suffix starting at
each cell. -/
def gridPacket (I : Square D) (g : I.Grid) : Packet (CellLetter D) :=
  let b := masterWord I g
  ⟨(colOrder I.side).map (fun (x, y) => b.drop ((y.val * I.side + x.val) * (2 * I.p + 2))), b⟩

/-- Repeat the rendered packet once for each of the `2*p` bit checkers and once for the tile
checker. -/
def copies (I : Square D) (P : Packet (CellLetter D)) : List (Token (CellLetter D)) :=
  (List.replicate (2 * I.p + 1) P.render).flatten

/-- The master lists a grid in row-major order satisfying horizontal and boundary tests. The
exposed probe records list a grid in column-major order satisfying vertical tests. -/
def PacketChecks [Fintype D] (I : Square D) (P : Packet (CellLetter D)) : Prop :=
  ∃ g h : I.Grid, P.master = masterWord I g ∧
    List.Forall₂ (fun (xy : Fin I.side × Fin I.side) a =>
      record I.p xy.1 xy.2 (h xy.1 xy.2) <+: a)
      (colOrder I.side) P.probes ∧
    ({ I with vertical := Finset.univ } : Square D).Valid g ∧
    ∀ x y (hy : y.val + 1 < I.side), (h x y, h x ⟨y.val + 1, hy⟩) ∈ I.vertical

end GridPackets

end DeciNSSE.LowerBound
