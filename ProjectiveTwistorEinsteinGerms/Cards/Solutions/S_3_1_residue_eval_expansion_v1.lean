module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_eval_expansion

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Expansion of a symmetric form on the diagonal by its records. -/
theorem S_3_1_residue_eval_expansion_v1.diag_expand (n : ℕ)
    (ψ : Spinor.symmetricForms ℂ n) (ξ : Spinor.Space ℂ) :
    ψ.val (fun _ => ξ) =
      ∑ s : Fin n → Fin 2, (∏ i, ξ (s i)) * Spinor.generalRecord ℂ ψ (Spinor.onesCount s) := by
  calc ψ.val (fun _ => ξ) =
        ψ.val (fun _ => ∑ k, ξ k • Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ)) := by
        rw [← pi_eq_sum_univ' ξ]
    _ = ∑ s : Fin n → Fin 2,
          ψ.val (fun i => ξ (s i) • Pi.single (M := fun _ ↦ ℂ) (s i) (1 : ℂ)) :=
        ψ.val.map_sum (fun _ k => ξ k • Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ))
    _ = _ := Finset.sum_congr rfl (fun s _ => by
        rw [ψ.val.map_smul_univ, smul_eq_mul]
        congr 1
        exact Spinor.component_eq_generalRecord ℂ ψ s)

theorem S_3_1_residue_eval_expansion_v1 : T_3_1_residue_eval_expansion := by
  unfold T_3_1_residue_eval_expansion
  intro n m U ξ π
  induction U using TensorProduct.inductionOn with
  | tmul ψ φ =>
    rw [Spinor.mixedEvaluation_tmul, S_3_1_residue_eval_expansion_v1.diag_expand n ψ ξ,
      S_3_1_residue_eval_expansion_v1.diag_expand m φ π, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    rw [Spinor.mixedComponent_tmul]
    ring
  | add x y hx hy =>
    rw [map_add, hx, hy, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [map_add, mul_add]

end ProjectiveTwistorEinsteinGerms.Cards
