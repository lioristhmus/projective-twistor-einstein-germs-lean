module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_rulings
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The spinor `(1, ζ)` or `(ζ, 1)` is nonzero. -/
theorem S_4_2_ray_rulings_v1.spin_ne (a : Bool) (ζ : ℂ) : p1Spinor a ζ ≠ 0 := by
  intro h
  have := congrFun h (p1Hat a)
  simp [p1Spinor] at this

/-- `c · η(n, v) = η(λ ⊗ π, v)` when `c n = λ ⊗ π` (symmetry of `η`). -/
theorem S_4_2_ray_rulings_v1.alg (c : ℂ) (n : Point) (lam π : Fin 2 → ℂ) (v : MPt)
    (hn : ∀ p : Index, c * n p = lam p.1 * π p.2) :
    c * metricPair metric ((1 : Matrix Index Index ℂ).mulVec n) v = rayKodModel lam π v := by
  rw [Matrix.one_mulVec, metricPair, Matrix.dotProduct_mulVec]
  simp only [dotProduct, Matrix.vecMul, rayKodModel, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [metric_symmetric q p, ← hn q]
  ring

/-- At `x = 0` (`F 0 = 1`, `g 0 = η`) the Kodaira map is `skyTwist · η(λ_a(z₁) ⊗ π_b(z₂), ·)`
(`T_4_2_sky_kodaira`); the scalar is absorbed in the free factor. -/
theorem S_4_2_ray_rulings_v1 (hK : T_4_2_sky_kodaira) : T_4_2_ray_rulings := by
  unfold T_4_2_ray_rulings
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ hg0
  have hF0 : F 0 = 1 := hD.2.2.2.2.2.1.1
  have h0 : ‖(0 : MPt)‖ < r / 5 := by
    rw [norm_zero]
    linarith
  have hK0 := hK g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ 0 h0
  refine ⟨fun b z₂ => ⟨p1Spinor b z₂, S_4_2_ray_rulings_v1.spin_ne b z₂, fun a z₁ j hj =>
      ⟨skyTwist F γ Tm r e φ 0 a b (z₁, z₂) j • p1Spinor a z₁, fun v => ?_⟩⟩,
    fun a z₁ => ⟨p1Spinor a z₁, S_4_2_ray_rulings_v1.spin_ne a z₁, fun b z₂ j hj =>
      ⟨skyTwist F γ Tm r e φ 0 a b (z₁, z₂) j • p1Spinor b z₂, fun v => ?_⟩⟩⟩
  · rw [hK0 v a b (z₁, z₂) j hj, hF0, hg0]
    refine S_4_2_ray_rulings_v1.alg _ _ _ _ v fun p => ?_
    simp only [nullDir, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hK0 v a b (z₁, z₂) j hj, hF0, hg0]
    refine S_4_2_ray_rulings_v1.alg _ _ _ _ v fun p => ?_
    simp only [nullDir, Pi.smul_apply, smul_eq_mul]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
