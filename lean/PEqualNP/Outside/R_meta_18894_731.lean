import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm

-- The tail can read the eight wires computed by the prefix.
set_option maxHeartbeats 1000000 in
theorem R_meta_18894_731
    (hPrefix : ∃ A : Circuit, A.size = 8 ∧ IsAO2 26 A ∧
      (∀ g ∈ A.gates, g.inputs.Nodup) ∧ ∀ x : Fin 26 → Bool,
        A.wires (List.ofFn x) = List.ofFn (fun i : Fin 34 =>
          Fin.addCases (motive := fun _ => Bool) x (fun j : Fin 8 =>
            let ls := ([[4, 10], [4, 10, 12], [1, 5], [1, 5, 11],
              [2, 3], [2, 3, 7], [6, 8], [6, 8, 9]] : List (List (Fin 13))).getD j.val []
            ls.any (fun l => x (Fin.natAdd 13 l))) i))
    (hTail : ∃ B : Circuit, B.size ≤ 42 ∧ IsAO2 34 B ∧
      (∀ g ∈ B.gates, g.inputs.Nodup) ∧
      B.output < 34 + B.size ∧ ∀ x : Fin 26 → Bool,
        BlindGate.wireValue B 34 (fun i : Fin 34 =>
          Fin.addCases (motive := fun _ => Bool) x (fun j : Fin 8 =>
            let ls := ([[4, 10], [4, 10, 12], [1, 5], [1, 5, 11],
              [2, 3], [2, 3, 7], [6, 8], [6, 8, 9]] : List (List (Fin 13))).getD j.val []
            ls.any (fun l => x (Fin.natAdd 13 l))) i) B.output = true ↔
          ∃ p l : Fin 13, p ∉ PEqualNP.HeptadCover.singerLines3 0 ∧ l ≠ 0 ∧
            p ∈ PEqualNP.HeptadCover.singerLines3 l ∧
            x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true) :
    have x1 : Finset (Fin (13 : ℕ)) := PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ))
    let x2 : Fin (13 : ℕ) → Fin (13 : ℕ) → Fin (13 : ℕ) → Prop :=
      fun (x2 x3 x4 : Fin (13 : ℕ)) =>
        x4 ≠ (0 : Fin (13 : ℕ)) ∧ x3 ∈ PEqualNP.HeptadCover.singerLines3 x4 ∧ if x2 ∈ x1 then x3 = x2 else x3 ∉ x1
    ∃ (x3 : PEqualNP.CircuitLowerBounds.Circuit) (x4 : Fin (13 : ℕ) → ℕ),
      x3.size ≤ (50 : ℕ) ∧
      PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 ∧
      (∀ x5 ∈ x3.gates, x5.inputs.Nodup) ∧
      x3.output < (26 : ℕ) + x3.size ∧
      (∀ x5 ∈ x1, x4 x5 < (26 : ℕ) + x3.size ∧ x4 x5 ≠ ↑x5) ∧
      ∀ (x5 : Fin (13 : ℕ)),
        have x6 : ℕ := if x5 ∈ x1 then x4 x5 else x3.output
        (∀ (x7 x8 : Fin (13 : ℕ)), x2 x5 x7 x8 →
          PEqualNP.BlindGate.wireValue x3 (26 : ℕ)
            (fun (x10 : Fin (26 : ℕ)) =>
              Decidable.decide (x10 = Fin.natAdd (13 : ℕ) x8 ∨ x5 ∉ x1 ∧ x10 = Fin.castAdd (13 : ℕ) x7)) x6 = Bool.true) ∧
        ∀ (x7 : Finset (Fin (13 : ℕ))), (∀ x8 ∈ x7, x8 ∉ x1) → (x5 ∈ x1 → x7 = x1ᶜ) →
          PEqualNP.BlindGate.wireValue x3 (26 : ℕ)
            (fun (x10 : Fin (26 : ℕ)) => Fin.addCases
              (fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x7 ∨ x11 ∈ x1))
              (fun (x11 : Fin (13 : ℕ)) =>
                Decidable.decide ¬∃ (x12 : Fin (13 : ℕ)), x2 x5 x12 x11 ∧ (x12 ∈ x7 ∨ x5 ∈ x1)) x10) x6 = Bool.false := by
  intro x1 x2
  let baseLine := PEqualNP.HeptadCover.singerLines3 0
  let line := PEqualNP.HeptadCover.singerLines3
  let lineGroup (j : Fin 8) : List (Fin 13) :=
    ([[4, 10], [4, 10, 12], [1, 5], [1, 5, 11],
      [2, 3], [2, 3, 7], [6, 8], [6, 8, 9]] : List (List (Fin 13))).getD j.val []
  let groupIndex (p : Fin 13) : Fin 8 :=
    if p = 0 then 1 else if p = 1 then 3 else if p = 3 then 5 else 7
  let augment (x : Fin 26 → Bool) (i : Fin 34) : Bool :=
    Fin.addCases (motive := fun _ => Bool) x
      (fun j => (lineGroup j).any (fun l => x (Fin.natAdd 13 l))) i
  let residual (x : Fin 26 → Bool) : Prop :=
    ∃ p l : Fin 13, p ∉ baseLine ∧ l ≠ 0 ∧ p ∈ line l ∧
      x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true
  have group_incidence : ∀ p l : Fin 13, p ∈ baseLine →
      (l ∈ lineGroup (groupIndex p) ↔ l ≠ 0 ∧ p ∈ line l) := by
    dsimp only [baseLine, line, lineGroup, groupIndex]
    decide
  have append_shape {A B : Circuit} (hA : IsAO2 26 A) (hB : IsAO2 34 B)
      (hs : A.size = 8) :
      IsAO2 26 (⟨A.gates ++ B.gates, B.output⟩ : Circuit) := by
    obtain ⟨hopA, hreadA, hlenA⟩ := hA
    obtain ⟨hopB, hreadB, hlenB⟩ := hB
    change A.gates.length = 8 at hs
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      exact (List.mem_append.mp hg).elim (hopA g) (hopB g)
    · intro j hj w hw
      change j < (A.gates ++ B.gates).length at hj
      change w ∈ ((A.gates ++ B.gates).getD j ⟨.or, []⟩).inputs at hw
      by_cases h : j < A.gates.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h,
          ← List.getD_eq_getElem?_getD] at hw
        exact hreadA j h w hw
      · have hle : A.gates.length ≤ j := Nat.le_of_not_gt h
        have hjB : j - A.gates.length < B.gates.length := by
          apply (Nat.sub_lt_iff_lt_add hle).2
          rw [Nat.add_comm, ← List.length_append]
          exact hj
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle,
          ← List.getD_eq_getElem?_getD] at hw
        have hwB := hreadB (j - A.gates.length) hjB w hw
        rw [hs] at hwB
        rw [← Nat.add_sub_of_le hle, ← Nat.add_assoc, hs]
        exact hwB
    · intro g hg
      exact (List.mem_append.mp hg).elim (hlenA g) (hlenB g)

  have append_wires {A B : Circuit} {x : Fin 26 → Bool}
      (hA : A.wires (List.ofFn x) = List.ofFn (augment x)) :
      (⟨A.gates ++ B.gates, B.output⟩ : Circuit).wires (List.ofFn x) =
        B.wires (List.ofFn (augment x)) := by
    let step (w : List Bool) (g : Gate) :=
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    change (A.gates ++ B.gates).foldl step (List.ofFn x) =
      B.gates.foldl step (List.ofFn (augment x))
    rw [List.foldl_append]
    exact congrArg (B.wires) hA

  have aux_value {A : Circuit}
      (hA : ∀ x : Fin 26 → Bool, A.wires (List.ofFn x) = List.ofFn (augment x))
      (x : Fin 26 → Bool) {p : Fin 13} (hp : p ∈ baseLine) :
      (A.wires (List.ofFn x)).getD (26 + (groupIndex p).val) false = true ↔
        ∃ l : Fin 13, l ≠ 0 ∧ p ∈ line l ∧ x (Fin.natAdd 13 l) = true := by
    rw [hA]
    have hi : (26 + (groupIndex p).val) < (List.ofFn (augment x)).length := by
      rw [List.length_ofFn]
      exact Nat.add_lt_add_left (groupIndex p).isLt 26
    rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
    change (augment x (Fin.natAdd 26 (groupIndex p)) = true ↔ _)
    dsimp only [augment]
    rw [Fin.addCases_right]
    refine List.any_eq_true.trans ?_
    constructor
    · rintro ⟨l, hl, hx⟩
      obtain ⟨hl0, hpl⟩ := (group_incidence p l hp).mp hl
      exact ⟨l, hl0, hpl, hx⟩
    · rintro ⟨l, hl, hpl, hx⟩
      exact ⟨l, (group_incidence p l hp).mpr ⟨hl, hpl⟩, hx⟩

  obtain ⟨A, hAsize, hAshape, hAdist, hAug⟩ := hPrefix
  obtain ⟨B, hBsize, hBshape, hBdist, hBout, hBsem⟩ := hTail
  change ∀ x : Fin 26 → Bool, A.wires (List.ofFn x) = List.ofFn (augment x) at hAug
  change ∀ x : Fin 26 → Bool,
    BlindGate.wireValue B 34 (augment x) B.output = true ↔ residual x at hBsem
  let C : Circuit := ⟨A.gates ++ B.gates, B.output⟩
  let out (p : Fin 13) : ℕ := 26 + (groupIndex p).val
  have hSize : C.size = 8 + B.size := by
    change (A.gates ++ B.gates).length = 8 + B.gates.length
    rw [List.length_append, show A.gates.length = 8 from hAsize]
  have hShape : IsAO2 26 C := append_shape hAshape hBshape hAsize
  have hDistinct : ∀ g ∈ C.gates, g.inputs.Nodup := fun g hg =>
    (List.mem_append.mp hg).elim (hAdist g) (hBdist g)
  have hMain (x : Fin 26 → Bool) :
      BlindGate.wireValue C 26 x C.output = true ↔ residual x := by
    change (C.wires (List.ofFn x)).getD B.output false = true ↔ residual x
    rw [append_wires (B := B) (hAug x)]
    exact hBsem x
  have hAux (x : Fin 26 → Bool) (p : Fin 13) (hp : p ∈ baseLine) :
      BlindGate.wireValue C 26 x (out p) = true ↔
        ∃ l : Fin 13, l ≠ 0 ∧ p ∈ line l ∧ x (Fin.natAdd 13 l) = true := by
    have hi : out p < (A.wires (List.ofFn x)).length := by
      rw [hAug, List.length_ofFn]
      exact Nat.add_lt_add_left (groupIndex p).isLt 26
    have keep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
        (gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun j => v.getD j false)]) w).getD
          i false = w.getD i false := by
      induction gs generalizing w with
      | nil => rfl
      | cons g gs ih =>
        rw [List.foldl_cons, ih _ (by
          rw [List.length_append]
          exact Nat.lt_add_right _ hi)]
        exact List.getD_append _ _ _ _ hi
    change ((A.gates ++ B.gates).foldl _ (List.ofFn x)).getD (out p) false = true ↔ _
    rw [List.foldl_append]
    change (B.gates.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun j => v.getD j false)])
      (A.wires (List.ofFn x))).getD (out p) false = true ↔ _
    rw [keep B.gates (A.wires (List.ofFn x)) (out p) hi]
    exact aux_value hAug x hp
  refine ⟨C, out, ?_, hShape, hDistinct, ?_, ?_, ?_⟩
  · rw [hSize]
    exact Nat.add_le_add_left hBsize 8
  · change B.output < 26 + C.size
    rw [hSize, ← Nat.add_assoc]
    exact hBout
  · intro p hp
    dsimp only [out]
    constructor
    · rw [hSize, ← Nat.add_assoc]
      exact Nat.lt_add_right _ (Nat.add_lt_add_left (groupIndex p).isLt 26)
    · exact Nat.ne_of_gt (p.isLt.trans_le (Nat.le_trans (by decide : 13 ≤ 26)
        (Nat.le_add_right 26 _)))
  · intro p
    change (∀ u l : Fin 13, x2 p u l → _) ∧ _
    have hx2 (u l : Fin 13) :
        x2 p u l ↔ l ≠ 0 ∧ u ∈ line l ∧ (if p ∈ baseLine then u = p else u ∉ baseLine) := Iff.rfl
    by_cases hp : p ∈ baseLine
    · simp only [show x1 = baseLine from rfl, ite_eq_left hp]
      constructor
      · intro u l h
        obtain ⟨hl, hu, he⟩ := (hx2 u l).mp h
        simp only [ite_eq_left hp] at he
        subst u
        apply (hAux _ p hp).mpr
        exact ⟨l, hl, hu, decide_eq_true (Or.inl rfl)⟩
      · intro S hS he
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨l, hl, hpl, hxl⟩ := (hAux _ p hp).mp h
        simp only [Fin.addCases_right, decide_eq_true_eq] at hxl
        exact hxl ⟨p, (hx2 _ _).mpr ⟨hl, hpl, by rw [ite_eq_left hp]⟩, Or.inr hp⟩
    · simp only [show x1 = baseLine from rfl, ite_eq_right hp]
      constructor
      · intro u l h
        obtain ⟨hl, hu, hoff⟩ := (hx2 u l).mp h
        simp only [ite_eq_right hp] at hoff
        apply (hMain _).mpr
        exact ⟨u, l, hoff, hl, hu,
          decide_eq_true (Or.inr ⟨hp, rfl⟩), decide_eq_true (Or.inl rfl)⟩
      · intro S hS he
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨u, l, hu, hl, hul, hxu, hxl⟩ := (hMain _).mp h
        simp only [Fin.addCases_left, decide_eq_true_eq] at hxu
        simp only [Fin.addCases_right, decide_eq_true_eq] at hxl
        have huS := hxu.resolve_right hu
        exact hxl ⟨u, (hx2 _ _).mpr ⟨hl, hul, by rwa [ite_eq_right hp]⟩, Or.inl huS⟩

end PEqualNP.Outside
