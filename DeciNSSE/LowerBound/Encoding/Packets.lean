import DeciNSSE.LowerBound.Source
import DeciNSSE.LowerBound.Encoding.Fields
import Mathlib.Tactic.ByContra

/-! # Delimited fields, packets, and grid encodings

## Main declarations

- `CellLetter`, `tokenEquivFin`: the packet token alphabet and its canonical
  numbering in `Fin (t + 5)`.
- `Packet`, `probeText`, `Packet.render`, `suffix_test_iff`, `copy_test_iff`: packet
  structure and comparison tests.
- `record`, `rowOrder`, `colOrder`, `masterWord`, `gridPacket`, `copies`, `PacketChecks`:
  encoding a square grid as a repeated packet.
-/

namespace DeciNSSE.LowerBound

open Words
open scoped List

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

private theorem probes_inj : Function.Injective (probeText (α := α)) := by
  intro ps qs he
  have expand_eq (v : List (List α)) :
      probeText v = Words.expand .stop (v.map (List.map Token.data)) := by
    simp [probeText, Words.expand, List.flatMap_map]
  have noStop (v : List (List α)) : ∀ X ∈ v.map (List.map Token.data), Token.stop ∉ X := by
    rintro _ hX
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hX
    simp
  have hp : ps.map (List.map Token.data) <+: qs.map (List.map Token.data) :=
    (Words.expand_prefix_iff (noStop ps) (noStop qs)).mp
      (by rw [← expand_eq ps, ← expand_eq qs, he])
  have hq : qs.map (List.map Token.data) <+: ps.map (List.map Token.data) :=
    (Words.expand_prefix_iff (noStop qs) (noStop ps)).mp
      (by rw [← expand_eq qs, ← expand_eq ps, he])
  exact List.map_injective_iff.mpr (List.map_injective_iff.mpr Token.data_injective)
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
      List.suffix_map_iff_of_injective Token.data_injective] using equiv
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
      ite_false, List.map_injective_iff.mpr Token.data_injective |>.eq_iff] at master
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
