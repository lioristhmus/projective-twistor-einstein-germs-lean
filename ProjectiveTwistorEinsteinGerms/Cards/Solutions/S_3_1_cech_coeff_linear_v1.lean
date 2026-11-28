module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_linear
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The iterated integral over `[0, 2π]³`, innermost variable first. -/
def S_3_1_cech_coeff_linear_v1.T3 (Ψ : ℝ × ℝ × ℝ → ℂ) : ℂ :=
  ∫ θ2 in (0 : ℝ)..2 * Real.pi, ∫ θ1 in (0 : ℝ)..2 * Real.pi,
    ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ (θ0, θ1, θ2)

/-- The angle-parametrized integrand of the coefficient functional. -/
def S_3_1_cech_coeff_linear_v1.Psi (r s : ℝ) (e0 e1 e2 : ℤ) (F : CechPt → ℂ)
    (θ : ℝ × ℝ × ℝ) : ℂ :=
  circleMap 0 s θ.2.2 * Complex.I * (circleMap 0 r θ.2.1 * Complex.I *
    (circleMap 0 r θ.1 * Complex.I *
      (circleMap 0 r θ.1 ^ e0 * circleMap 0 r θ.2.1 ^ e1 * circleMap 0 s θ.2.2 ^ e2 *
        F (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2))))

theorem S_3_1_cech_coeff_linear_v1.eq (r s : ℝ) (n a : ℕ) (h : ℤ) (F : CechPt → ℂ) :
    cechCoeff r s n a h F = ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 3 *
      S_3_1_cech_coeff_linear_v1.T3
        (S_3_1_cech_coeff_linear_v1.Psi r s (-((n - a : ℕ) : ℤ) - 1) (-(a : ℤ) - 1) (-h - 1) F) := by
  unfold cechCoeff
  congr 1
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  rfl

theorem S_3_1_cech_coeff_linear_v1.contPsi (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (e0 e1 e2 : ℤ)
    (F : CechPt → ℂ)
    (hF : Continuous (fun θ : ℝ × ℝ × ℝ =>
      F (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2))) :
    Continuous (S_3_1_cech_coeff_linear_v1.Psi r s e0 e1 e2 F) := by
  have c0 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.1) :=
    (continuous_circleMap 0 r).comp continuous_fst
  have c1 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.2.1) :=
    (continuous_circleMap 0 r).comp (continuous_fst.comp continuous_snd)
  have c2 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 s θ.2.2) :=
    (continuous_circleMap 0 s).comp (continuous_snd.comp continuous_snd)
  have k0 := c0.zpow₀ e0 (fun _ => Or.inl (circleMap_ne_center hr.ne'))
  have k1 := c1.zpow₀ e1 (fun _ => Or.inl (circleMap_ne_center hr.ne'))
  have k2 := c2.zpow₀ e2 (fun _ => Or.inl (circleMap_ne_center hs.ne'))
  exact (c2.mul continuous_const).mul ((c1.mul continuous_const).mul
    ((c0.mul continuous_const).mul (((k0.mul k1).mul k2).mul hF)))

theorem S_3_1_cech_coeff_linear_v1.T3_add (Ψ Φ : ℝ × ℝ × ℝ → ℂ) (hΨ : Continuous Ψ)
    (hΦ : Continuous Φ) :
    S_3_1_cech_coeff_linear_v1.T3 (fun θ => Ψ θ + Φ θ) =
      S_3_1_cech_coeff_linear_v1.T3 Ψ + S_3_1_cech_coeff_linear_v1.T3 Φ := by
  have i0 : ∀ X : ℝ × ℝ × ℝ → ℂ, Continuous X → ∀ θ1 θ2 : ℝ,
      IntervalIntegrable (fun θ0 => X (θ0, θ1, θ2)) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun X hX θ1 θ2 => (hX.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have c1 : ∀ X : ℝ × ℝ × ℝ → ℂ, Continuous X →
      Continuous (fun q : ℝ × ℝ => ∫ θ0 in (0 : ℝ)..2 * Real.pi, X (θ0, q.1, q.2)) :=
    fun X hX => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (θ0 : ℝ) => X (θ0, q.1, q.2))
      (hX.comp (continuous_snd.prodMk continuous_fst)) _ _
  have c2 : ∀ X : ℝ × ℝ × ℝ → ℂ, Continuous X →
      Continuous (fun θ2 : ℝ => ∫ θ1 in (0 : ℝ)..2 * Real.pi,
        ∫ θ0 in (0 : ℝ)..2 * Real.pi, X (θ0, θ1, θ2)) :=
    fun X hX => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (θ2 θ1 : ℝ) => ∫ θ0 in (0 : ℝ)..2 * Real.pi, X (θ0, θ1, θ2))
      ((c1 X hX).comp continuous_swap) _ _
  have e0 : ∀ θ1 θ2 : ℝ, (∫ θ0 in (0 : ℝ)..2 * Real.pi, (Ψ (θ0, θ1, θ2) + Φ (θ0, θ1, θ2))) =
      (∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ (θ0, θ1, θ2)) +
        ∫ θ0 in (0 : ℝ)..2 * Real.pi, Φ (θ0, θ1, θ2) :=
    fun θ1 θ2 => intervalIntegral.integral_add (i0 Ψ hΨ θ1 θ2) (i0 Φ hΦ θ1 θ2)
  have e1 : ∀ θ2 : ℝ, (∫ θ1 in (0 : ℝ)..2 * Real.pi,
      ((∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ (θ0, θ1, θ2)) +
        ∫ θ0 in (0 : ℝ)..2 * Real.pi, Φ (θ0, θ1, θ2))) =
      (∫ θ1 in (0 : ℝ)..2 * Real.pi, ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ (θ0, θ1, θ2)) +
        ∫ θ1 in (0 : ℝ)..2 * Real.pi, ∫ θ0 in (0 : ℝ)..2 * Real.pi, Φ (θ0, θ1, θ2) :=
    fun θ2 => intervalIntegral.integral_add
      (((c1 Ψ hΨ).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (((c1 Φ hΦ).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  simp only [S_3_1_cech_coeff_linear_v1.T3, e0, e1]
  exact intervalIntegral.integral_add ((c2 Ψ hΨ).intervalIntegrable _ _)
    ((c2 Φ hΦ).intervalIntegrable _ _)

theorem S_3_1_cech_coeff_linear_v1 : T_3_1_cech_coeff_linear := by
  unfold T_3_1_cech_coeff_linear
  intro r s n a h hr hs
  refine ⟨fun c F => ?_, fun F G hF hG => ?_⟩
  · have hΨ : ∀ e0 e1 e2 : ℤ, S_3_1_cech_coeff_linear_v1.Psi r s e0 e1 e2 (fun p => c * F p) =
        fun θ => c * S_3_1_cech_coeff_linear_v1.Psi r s e0 e1 e2 F θ := by
      intro e0 e1 e2
      funext θ
      simp only [S_3_1_cech_coeff_linear_v1.Psi]
      ring
    rw [S_3_1_cech_coeff_linear_v1.eq, S_3_1_cech_coeff_linear_v1.eq, hΨ]
    simp only [S_3_1_cech_coeff_linear_v1.T3, intervalIntegral.integral_const_mul]
    ring
  · have hΨ : ∀ e0 e1 e2 : ℤ, S_3_1_cech_coeff_linear_v1.Psi r s e0 e1 e2 (fun p => F p + G p) =
        fun θ => S_3_1_cech_coeff_linear_v1.Psi r s e0 e1 e2 F θ +
          S_3_1_cech_coeff_linear_v1.Psi r s e0 e1 e2 G θ := by
      intro e0 e1 e2
      funext θ
      simp only [S_3_1_cech_coeff_linear_v1.Psi]
      ring
    rw [S_3_1_cech_coeff_linear_v1.eq, S_3_1_cech_coeff_linear_v1.eq,
      S_3_1_cech_coeff_linear_v1.eq, hΨ,
      S_3_1_cech_coeff_linear_v1.T3_add _ _
        (S_3_1_cech_coeff_linear_v1.contPsi r s hr hs _ _ _ F hF)
        (S_3_1_cech_coeff_linear_v1.contPsi r s hr hs _ _ _ G hG)]
    ring

end ProjectiveTwistorEinsteinGerms.Cards
