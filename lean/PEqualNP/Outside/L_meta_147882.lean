import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [1, 0]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 2]⟩,
    ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩], 10⟩

theorem L_meta_147882 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (9223653509684068351 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

end PEqualNP.Outside
