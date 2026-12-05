import PEqualNP.Defs

namespace PEqualNP.Outside

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩,
    ⟨.and, [4, 3]⟩, ⟨.or, [9, 8]⟩], 10⟩

private theorem witness_eval (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) :
    witness.eval [b₀, b₁, b₂, b₃, b₄, b₅] =
      (18422724877122994175 : ℕ).testBit
        ((if b₀ = true then 2 ^ (0 : Fin 6).val else 0) +
          (if b₁ = true then 2 ^ (1 : Fin 6).val else 0) +
          (if b₂ = true then 2 ^ (2 : Fin 6).val else 0) +
          (if b₃ = true then 2 ^ (3 : Fin 6).val else 0) +
          (if b₄ = true then 2 ^ (4 : Fin 6).val else 0) +
          (if b₅ = true then 2 ^ (5 : Fin 6).val else 0)) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> rfl

theorem L_meta_155638 :
    HasCircuitSize 6
      (fun x : Fin 6 → Bool => (18422724877122994175 : ℕ).testBit (tableIndex x)) 5 := by
  refine ⟨witness, ?_, Nat.le_refl 5, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    have hx : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
      simp [List.ofFn_succ]
    simpa only [hx, tableIndex, Fin.sum_univ_six] using
      witness_eval (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

end PEqualNP.Outside
