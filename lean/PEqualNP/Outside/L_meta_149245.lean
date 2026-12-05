import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem L_meta_149245 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (3689348814456693299 : ℕ).testBit (tableIndex x)) 6 := by
  let C : Circuit :=
    ⟨[⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 0]⟩,
      ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩
  refine ⟨C, ?_, Nat.le_refl 6, ?_⟩
  · simp [FanInTwo, C]
  · have check (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) :
        let x : Fin 6 → Bool := ![b₀, b₁, b₂, b₃, b₄, b₅]
        C.eval (List.ofFn x) = (3689348814456693299 : ℕ).testBit (tableIndex x) := by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> rfl
    intro x
    have hx : (![x 0, x 1, x 2, x 3, x 4, x 5] : Fin 6 → Bool) = x := by
      funext i
      fin_cases i <;> rfl
    simpa only [hx] using check (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside
