import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem L_meta_168151 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (2814814192271375 : ℕ).testBit (tableIndex x)) 7 := by
  let C : Circuit :=
    ⟨[⟨.or, [3, 2]⟩,
       ⟨.or, [6, 0]⟩,
       ⟨.not, [4]⟩,
       ⟨.or, [8, 7]⟩,
       ⟨.or, [9, 7]⟩,
       ⟨.not, [6]⟩,
       ⟨.and, [10, 11]⟩], 12⟩
  refine ⟨C, ?_, Nat.le_refl 7, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    have inputs : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    have index : tableIndex x =
        (if x 0 = true then 1 else 0) + (if x 1 = true then 2 else 0) +
        (if x 2 = true then 4 else 0) + (if x 3 = true then 8 else 0) +
        (if x 4 = true then 16 else 0) + (if x 5 = true then 32 else 0) := by
      simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero, Nat.add_assoc]
      rfl
    simp only [inputs, index]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> rfl

end PEqualNP.Outside
