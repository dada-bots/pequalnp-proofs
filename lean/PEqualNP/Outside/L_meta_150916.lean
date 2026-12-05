import PEqualNP.Defs

namespace PEqualNP.Outside

open CircuitLowerBounds MetaComplexity

theorem L_meta_150916 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (14757394382780891136 : ℕ).testBit (tableIndex x)) 6 := by
  -- The gates produce wires 6 through 11 in order.
  let circuit : Circuit :=
    ⟨[⟨.and, [4, 3]⟩,
      ⟨.or, [6, 5]⟩,
      ⟨.and, [3, 7]⟩,
      ⟨.or, [8, 4]⟩,
      ⟨.and, [9, 7]⟩,
      ⟨.and, [10, 1]⟩], 11⟩
  refine ⟨circuit, ?_, ?_, ?_⟩
  · intro gate member
    simp [circuit] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact Nat.le_refl 6
  · dsimp only [circuit]
    -- The kernel checks the output on all 64 input assignments.
    decide +kernel

end PEqualNP.Outside
