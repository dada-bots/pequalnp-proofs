import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem L_meta_143330 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18446683364346757120 : ℕ).testBit (tableIndex x)) 4 := by
  let c : Circuit :=
    ⟨[⟨.and, [1, 5]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩], 9⟩
  refine ⟨c, ?_, by decide, ?_⟩
  · intro g hg
    simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

end PEqualNP.Outside
