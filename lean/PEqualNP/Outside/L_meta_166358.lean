import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem L_meta_166358 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (17365863262192660640 : ℕ).testBit (tableIndex x)) 7 := by
  let C : Circuit :=
    ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [3]⟩,
      ⟨.and, [8, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [10, 11]⟩], 12⟩
  refine ⟨C, ?_, Nat.le_refl 7, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [Fin.forall_fin_succ_pi, Fin.forall_fin_zero_pi]
    intro a b c d e f
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

end PEqualNP.Outside
