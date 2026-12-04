import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.MetaComplexity.NestedCover (gateAt)

namespace PEqualNP.Outside

/-- Reduce to single-input gate elimination and the case where every leaf has a unique OR reader
in a smallest circuit. -/
theorem R_meta_17681_731
    (restrict :
      ∀ (n : ℕ) (C : Circuit) (v : Fin n), IsAO2 n C →
        (∃ x, circuitFun n C (Function.update x v false) ≠
          circuitFun n C (Function.update x v true)) →
        (∃ x y, circuitFun n C (Function.update x v false) ≠
          circuitFun n C (Function.update y v false)) →
        (¬ ∃ j < C.gates.length, (gateAt C j).op = GateOp.or ∧
          v.val ∈ (gateAt C j).inputs ∧
          ∀ k < C.gates.length, v.val ∈ (gateAt C k).inputs → k = j) →
        ∃ D : Circuit, Monotone2 D ∧
          circuitFun n D = (fun x => circuitFun n C (Function.update x v false)) ∧
          D.size + 2 ≤ C.size)
    (single :
      ∀ (m n : ℕ) (E : Finset (Fin m × Fin n)) (C : Circuit),
        let incident := fun (v : Fin (m + n)) (e : Fin m × Fin n) =>
          Fin.castAdd n e.1 = v ∨ Fin.natAdd m e.2 = v
        let eval := fun (S : Finset (Fin m × Fin n)) (x : Fin (m + n) → Bool) =>
          decide (∃ e ∈ S, x (Fin.castAdd n e.1) = true ∧ x (Fin.natAdd m e.2) = true)
        (∀ (a b : Fin m) (c d : Fin n), a ≠ b → c ≠ d →
          ¬ ((a, c) ∈ E ∧ (a, d) ∈ E ∧ (b, c) ∈ E ∧ (b, d) ∈ E)) →
        IsAO2 (m + n) C → circuitFun (m + n) C = eval E →
        (∀ D : Circuit, IsAO2 (m + n) D → circuitFun (m + n) D = eval E →
          C.size ≤ D.size) →
        (∃ v, (E.filter (incident v)).card = 1) →
        (∀ v w, v ≠ w → (E.filter (incident v)).card = 1 →
          (∃ e ∈ E, incident v e ∧ incident w e) → 3 ≤ (E.filter (incident w)).card) →
        (∀ v, (E.filter fun e => ¬ incident v e).Nonempty) →
        m % 2 ≠ 0 →
        (∀ v, (E.filter (incident v)).card = 1 →
          ∃ j < C.gates.length, (gateAt C j).op = GateOp.or ∧
            v.val ∈ (gateAt C j).inputs ∧
            ∀ k < C.gates.length, v.val ∈ (gateAt C k).inputs → k = j) →
        ∃ v, (E.filter (incident v)).Nonempty ∧
          ∃ D : Circuit, Monotone2 D ∧
            circuitFun (m + n) D = eval (E.filter fun e => ¬ incident v e) ∧
            D.size + (E.filter (incident v)).card + 1 ≤ C.size) :
  ∀ (x1 x2 : ℕ) (x3 : Finset (Fin x1 × Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),
  let x5 : Fin (x1 + x2) → Fin x1 × Fin x2 → Prop :=
    fun (x5 : Fin (x1 + x2)) (x6 : Fin x1 × Fin x2) =>
      Fin.castAdd x2 x6.1 = x5 ∨ Fin.natAdd x1 x6.2 = x5;
  have x6 : Finset (Fin x1 × Fin x2) → (Fin (x1 + x2) → Bool) → Bool :=
    fun (x6 : Finset (Fin x1 × Fin x2)) (x7 : Fin (x1 + x2) → Bool) =>
      Decidable.decide (∃ x8 ∈ x6, x7 (Fin.castAdd x2 x8.1) = Bool.true ∧
        x7 (Fin.natAdd x1 x8.2) = Bool.true);
  (∀ (x7 x8 : Fin x1) (x9 x10 : Fin x2), x7 ≠ x8 → x9 ≠ x10 →
    ¬((x7, x9) ∈ x3 ∧ (x7, x10) ∈ x3 ∧ (x8, x9) ∈ x3 ∧ (x8, x10) ∈ x3)) →
  PEqualNP.TopForm.IsAO2 (x1 + x2) x4 →
  PEqualNP.MetaComplexity.circuitFun (x1 + x2) x4 = x6 x3 →
  (∃ (x10 : Fin (x1 + x2)), (Finset.filter (x5 x10) x3).card = (1 : ℕ)) →
  (∀ (x11 x12 : Fin (x1 + x2)), x11 ≠ x12 →
    (Finset.filter (x5 x11) x3).card = (1 : ℕ) →
    (∃ x15 ∈ x3, x5 x11 x15 ∧ x5 x12 x15) → (3 : ℕ) ≤ (Finset.filter (x5 x12) x3).card) →
  (∀ (x12 : Fin (x1 + x2)), {x13 ∈ x3 | ¬x5 x12 x13}.Nonempty) →
  ¬x1 % (2 : ℕ) = (0 : ℕ) →
  ∃ (x14 : Fin (x1 + x2)), (Finset.filter (x5 x14) x3).Nonempty ∧
    ∃ (x15 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x15 ∧
      PEqualNP.MetaComplexity.circuitFun (x1 + x2) x15 = x6 ({x16 ∈ x3 | ¬x5 x14 x16}) ∧
      x15.size + (Finset.filter (x5 x14) x3).card + (1 : ℕ) ≤ x4.size := by
  intro m n E C₀ inc fn hC4 hC₀ hfun₀ hleaf hdegree hrest hodd
  let Incident {m n : ℕ} (v : Fin (m + n)) (e : Fin m × Fin n) : Prop :=
    Fin.castAdd n e.1 = v ∨ Fin.natAdd m e.2 = v
  let _ {m n : ℕ} (v : Fin (m + n)) : DecidablePred (Incident v) :=
    fun _ => inferInstanceAs (Decidable (_ ∨ _))
  let edgeFun {m n : ℕ} (E : Finset (Fin m × Fin n)) (x : Fin (m + n) → Bool) : Bool :=
    decide (∃ e ∈ E, x (Fin.castAdd n e.1) = true ∧ x (Fin.natAdd m e.2) = true)
  let UniqueOrReader {n : ℕ} (C : Circuit) (v : Fin n) : Prop :=
    ∃ j < C.gates.length, (gateAt C j).op = GateOp.or ∧ v.val ∈ (gateAt C j).inputs ∧
      ∀ k < C.gates.length, v.val ∈ (gateAt C k).inputs → k = j
  have endpoints_ne {m n : ℕ} (a : Fin m) (b : Fin n) :
      Fin.castAdd n a ≠ Fin.natAdd m b := by
    intro he
    have hval := congrArg Fin.val he
    change a.val = m + b.val at hval
    have hlt := a.isLt
    rw [hval] at hlt
    exact (Nat.not_lt_of_ge (Nat.le_add_right m b.val)) hlt
  have edgeFun_update_false {m n : ℕ} (E : Finset (Fin m × Fin n))
      (v : Fin (m + n)) (x : Fin (m + n) → Bool) :
      edgeFun E (Function.update x v false) = edgeFun (E.filter fun e => ¬Incident v e) x := by
    unfold edgeFun
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨e, he, hl, hr⟩
      have hleft : Fin.castAdd n e.1 ≠ v := by
        intro h
        simp [h] at hl
      have hright : Fin.natAdd m e.2 ≠ v := by
        intro h
        simp [h] at hr
      rw [Function.update_of_ne hleft] at hl
      rw [Function.update_of_ne hright] at hr
      exact ⟨e, Finset.mem_filter.mpr ⟨he, fun hi => hi.elim hleft hright⟩, hl, hr⟩
    · rintro ⟨e, he, hl, hr⟩
      obtain ⟨he, hnot⟩ := Finset.mem_filter.mp he
      exact ⟨e, he,
        (Function.update_of_ne (fun h => hnot (Or.inl h)) false x).trans hl,
        (Function.update_of_ne (fun h => hnot (Or.inr h)) false x).trans hr⟩
  have edgeFun_depends {m n : ℕ} (E : Finset (Fin m × Fin n))
      (v : Fin (m + n)) (hv : (E.filter (Incident v)).Nonempty) :
      ∃ x, edgeFun E (Function.update x v false) ≠ edgeFun E (Function.update x v true) := by
    obtain ⟨e, he⟩ := hv
    obtain ⟨he, hIncident⟩ := Finset.mem_filter.mp he
    have point {w : Fin (m + n)} (x : Fin (m + n) → Bool)
        (hx : ∀ i, x i = true ↔ i = w) :
        edgeFun E (Function.update x v false) = false := by
      rw [edgeFun_update_false]
      dsimp only [edgeFun]
      rw [decide_eq_false_iff_not]
      rintro ⟨a, _, hl, hr⟩
      exact endpoints_ne a.1 a.2 ((hx _).mp hl |>.trans ((hx _).mp hr).symm)
    rcases hIncident with hleft | hright
    · let x : Fin (m + n) → Bool := fun i => decide (i = Fin.natAdd m e.2)
      refine ⟨x, ?_⟩
      rw [point x (fun _ => decide_eq_true_iff)]
      have ht : edgeFun E (Function.update x v true) = true := by
        dsimp only [edgeFun]
        rw [decide_eq_true_iff]
        refine ⟨e, he, by simp [hleft], ?_⟩
        rw [Function.update_of_ne (hleft ▸ (endpoints_ne e.1 e.2).symm)]
        simp [x]
      simp [ht]
    · let x : Fin (m + n) → Bool := fun i => decide (i = Fin.castAdd n e.1)
      refine ⟨x, ?_⟩
      rw [point x (fun _ => decide_eq_true_iff)]
      have ht : edgeFun E (Function.update x v true) = true := by
        dsimp only [edgeFun]
        rw [decide_eq_true_iff]
        refine ⟨e, he, ?_, by simp [hright]⟩
        rw [Function.update_of_ne (hright ▸ endpoints_ne e.1 e.2)]
        simp [x]
      simp [ht]
  have edgeFun_nonconstant {m n : ℕ} (E : Finset (Fin m × Fin n))
      (hE : E.Nonempty) : ∃ x y, edgeFun E x ≠ edgeFun E y := by
    obtain ⟨e, he⟩ := hE
    use (fun _ => false), (fun _ => true)
    have ht : edgeFun E (fun _ => true) = true := by
      dsimp only [edgeFun]
      rw [decide_eq_true_iff]
      exact ⟨e, he, rfl, rfl⟩
    have hf : edgeFun E (fun _ => false) = false := by simp [edgeFun]
    rw [hf, ht]
    decide
  change circuitFun (m + n) C₀ = edgeFun E at hfun₀
  change (∃ v, (E.filter (Incident v)).card = 1) at hleaf
  change (∀ v, (E.filter fun e => ¬ Incident v e).Nonempty) at hrest
  change ∃ v, (E.filter (Incident v)).Nonempty ∧ ∃ D : Circuit, Monotone2 D ∧
    circuitFun (m + n) D = edgeFun (E.filter fun e => ¬ Incident v e) ∧
    D.size + (E.filter (Incident v)).card + 1 ≤ C₀.size
  classical
  have existsSize : ∃ k : ℕ, ∃ C : Circuit,
      IsAO2 (m + n) C ∧ circuitFun (m + n) C = edgeFun E ∧ C.size = k :=
    ⟨C₀.size, C₀, hC₀, hfun₀, rfl⟩
  obtain ⟨C, hC, hfun, hsize⟩ := Nat.find_spec existsSize
  have least (D : Circuit) (hD : IsAO2 (m + n) D)
      (heval : circuitFun (m + n) D = edgeFun E) : C.size ≤ D.size := by
    rw [hsize]
    exact Nat.find_min' existsSize ⟨D, hD, heval, rfl⟩
  have hle := least C₀ hC₀ hfun₀
  by_cases hread : ∀ v, (E.filter (Incident v)).card = 1 → UniqueOrReader C v
  · obtain ⟨v, hv, D, hD, heval, hbound⟩ := single m n E C hC4 hC hfun least
      hleaf hdegree hrest hodd hread
    exact ⟨v, hv, D, hD, heval, hbound.trans hle⟩
  · push Not at hread
    obtain ⟨v, hcard, hv⟩ := hread
    have hnonempty : (E.filter (Incident v)).Nonempty :=
      Finset.card_pos.mp (hcard.symm ▸ Nat.zero_lt_one)
    have hdep : ∃ x, circuitFun (m + n) C (Function.update x v false) ≠
        circuitFun (m + n) C (Function.update x v true) := by
      rw [hfun]
      exact edgeFun_depends E v hnonempty
    have hnc : ∃ x y, circuitFun (m + n) C (Function.update x v false) ≠
        circuitFun (m + n) C (Function.update y v false) := by
      simpa only [hfun, edgeFun_update_false] using
        edgeFun_nonconstant (E.filter fun e => ¬ Incident v e) (hrest v)
    obtain ⟨D, hD, heval, hsize⟩ := restrict (m + n) C v hC hdep hnc hv
    refine ⟨v, hnonempty, D, hD, ?_, ?_⟩
    · simpa only [hfun, edgeFun_update_false] using heval
    · rw [hcard, Nat.add_assoc]
      exact hsize.trans hle

end PEqualNP.Outside
