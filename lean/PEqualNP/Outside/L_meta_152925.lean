import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witnessCircuit : Circuit :=
  ⟨[⟨.not, [3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩,
    ⟨.or, [4, 3]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 2]⟩], 12⟩

theorem L_meta_152925 : HasCircuitSize 6
    (fun x : Fin 6 → Bool => (17365863606041706480 : ℕ).testBit (tableIndex x)) 7 := by
  refine ⟨witnessCircuit, ?_, Nat.le_refl 7, ?_⟩
  · intro gate hgate
    simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hgate
    rcases hgate with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Set.mem_insert_iff]
  · decide +kernel

end PEqualNP.Outside
