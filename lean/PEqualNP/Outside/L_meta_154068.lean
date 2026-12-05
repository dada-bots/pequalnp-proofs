import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem L_meta_154068 :
    HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      (18415218390986653696 : ℕ).testBit (tableIndex x)) 6 := by
  let C : Circuit :=
    ⟨[⟨.and, [1, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [7]⟩,
      ⟨.or, [6, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩
  refine ⟨C, ?_, by simp [C, Circuit.size], ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have check (a b c d e f : Bool) :
        C.eval (List.ofFn ![a, b, c, d, e, f]) =
          (18415218390986653696 : ℕ).testBit (tableIndex ![a, b, c, d, e, f]) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    intro x
    have hx : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
      funext i
      fin_cases i <;> rfl
    rw [← hx]
    exact check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside
