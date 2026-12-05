import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside

private def circuit : Circuit :=
  ⟨[⟨.and, [1, 5]⟩, ⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.not, [8]⟩,
    ⟨.or, [7, 9]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 11]⟩], 12⟩

theorem L_meta_168225 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675837813121613583 : ℕ).testBit (tableIndex x)) 7 := by
  refine ⟨circuit, ?_, Nat.le_refl 7, ?_⟩
  · simp [FanInTwo, circuit]
  · intro x
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      cases h3 : x 3 <;> cases h4 : x 4 <;> cases h5 : x 5 <;>
      simp [circuit, Circuit.eval, Circuit.wires, GateOp.eval, tableIndex,
        Fin.sum_univ_succ, List.ofFn_succ, h0, h1, h2, h3, h4, h5] <;> rfl

end PEqualNP.Outside
