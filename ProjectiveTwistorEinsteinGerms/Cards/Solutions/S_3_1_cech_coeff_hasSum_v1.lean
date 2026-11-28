module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_hasSum
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The iterated integral over `[0, 2π]³`, innermost variable first. -/
def S_3_1_cech_coeff_hasSum_v1.T3 (Ψ : ℝ × ℝ × ℝ → ℂ) : ℂ :=
  ∫ θ2 in (0 : ℝ)..2 * Real.pi, ∫ θ1 in (0 : ℝ)..2 * Real.pi,
    ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ (θ0, θ1, θ2)

/-- The angle-dependent weight of the coefficient functional. -/
def S_3_1_cech_coeff_hasSum_v1.W (r s : ℝ) (e0 e1 e2 : ℤ) (θ : ℝ × ℝ × ℝ) : ℂ :=
  circleMap 0 s θ.2.2 * Complex.I * (circleMap 0 r θ.2.1 * Complex.I *
    (circleMap 0 r θ.1 * Complex.I *
      (circleMap 0 r θ.1 ^ e0 * circleMap 0 r θ.2.1 ^ e1 * circleMap 0 s θ.2.2 ^ e2)))

/-- The angle-parametrized integrand of the coefficient functional. -/
def S_3_1_cech_coeff_hasSum_v1.Psi (r s : ℝ) (e0 e1 e2 : ℤ) (F : CechPt → ℂ)
    (θ : ℝ × ℝ × ℝ) : ℂ :=
  circleMap 0 s θ.2.2 * Complex.I * (circleMap 0 r θ.2.1 * Complex.I *
    (circleMap 0 r θ.1 * Complex.I *
      (circleMap 0 r θ.1 ^ e0 * circleMap 0 r θ.2.1 ^ e1 * circleMap 0 s θ.2.2 ^ e2 *
        F (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2))))

theorem S_3_1_cech_coeff_hasSum_v1.eq (r s : ℝ) (n a : ℕ) (h : ℤ) (F : CechPt → ℂ) :
    cechCoeff r s n a h F = ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 3 *
      S_3_1_cech_coeff_hasSum_v1.T3
        (S_3_1_cech_coeff_hasSum_v1.Psi r s (-((n - a : ℕ) : ℤ) - 1) (-(a : ℤ) - 1) (-h - 1) F) := by
  unfold cechCoeff
  congr 1
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  rfl

theorem S_3_1_cech_coeff_hasSum_v1.PsiW (r s : ℝ) (e0 e1 e2 : ℤ) (F : CechPt → ℂ)
    (θ : ℝ × ℝ × ℝ) :
    S_3_1_cech_coeff_hasSum_v1.Psi r s e0 e1 e2 F θ = S_3_1_cech_coeff_hasSum_v1.W r s e0 e1 e2 θ *
      F (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2) := by
  simp only [S_3_1_cech_coeff_hasSum_v1.Psi, S_3_1_cech_coeff_hasSum_v1.W]
  ring

theorem S_3_1_cech_coeff_hasSum_v1.normW (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (e0 e1 e2 : ℤ)
    (θ : ℝ × ℝ × ℝ) :
    ‖S_3_1_cech_coeff_hasSum_v1.W r s e0 e1 e2 θ‖ = s * (r * (r * (r ^ e0 * r ^ e1 * s ^ e2))) := by
  simp only [S_3_1_cech_coeff_hasSum_v1.W, norm_mul, norm_zpow, norm_circleMap_zero,
    Complex.norm_I, mul_one, abs_of_pos hr, abs_of_pos hs]

theorem S_3_1_cech_coeff_hasSum_v1.contPsi (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (e0 e1 e2 : ℤ)
    (F : CechPt → ℂ)
    (hF : Continuous (fun θ : ℝ × ℝ × ℝ =>
      F (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2))) :
    Continuous (S_3_1_cech_coeff_hasSum_v1.Psi r s e0 e1 e2 F) := by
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

/-- Dominated convergence on `[0, 2π]` for continuous functions with summable sup bounds. -/
theorem S_3_1_cech_coeff_hasSum_v1.lvl {ι : Type} [Countable ι] (f : ι → ℝ → ℂ) (g : ℝ → ℂ)
    (v : ι → ℝ) (hc : ∀ i, Continuous (f i)) (hv : Summable v) (hb : ∀ i t, ‖f i t‖ ≤ v i)
    (hl : ∀ t, HasSum (fun i => f i t) (g t)) :
    HasSum (fun i => ∫ t in (0 : ℝ)..2 * Real.pi, f i t) (∫ t in (0 : ℝ)..2 * Real.pi, g t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => v i)
    (fun i => (hc i).aestronglyMeasurable)
    (fun i => MeasureTheory.ae_of_all _ (fun t _ => hb i t))
    (MeasureTheory.ae_of_all _ (fun _ _ => hv)) intervalIntegrable_const
    (MeasureTheory.ae_of_all _ (fun t _ => hl t))

theorem S_3_1_cech_coeff_hasSum_v1.T3_hasSum {ι : Type} [Countable ι] (Ψ : ι → ℝ × ℝ × ℝ → ℂ)
    (Ψg : ℝ × ℝ × ℝ → ℂ) (v : ι → ℝ) (hc : ∀ i, Continuous (Ψ i)) (hv : Summable v)
    (hb : ∀ i θ, ‖Ψ i θ‖ ≤ v i) (hl : ∀ θ, HasSum (fun i => Ψ i θ) (Ψg θ)) :
    HasSum (fun i => S_3_1_cech_coeff_hasSum_v1.T3 (Ψ i)) (S_3_1_cech_coeff_hasSum_v1.T3 Ψg) := by
  have c1 : ∀ i, Continuous (fun q : ℝ × ℝ => ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, q.1, q.2)) :=
    fun i => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (θ0 : ℝ) => Ψ i (θ0, q.1, q.2))
      ((hc i).comp (continuous_snd.prodMk continuous_fst)) _ _
  have c2 : ∀ i, Continuous (fun θ2 : ℝ => ∫ θ1 in (0 : ℝ)..2 * Real.pi,
      ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, θ1, θ2)) :=
    fun i => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (θ2 θ1 : ℝ) => ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, θ1, θ2))
      ((c1 i).comp continuous_swap) _ _
  have l0 : ∀ θ1 θ2 : ℝ, HasSum (fun i => ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, θ1, θ2))
      (∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψg (θ0, θ1, θ2)) := fun θ1 θ2 =>
    S_3_1_cech_coeff_hasSum_v1.lvl (fun i θ0 => Ψ i (θ0, θ1, θ2)) _ v
      (fun i => (hc i).comp (continuous_id.prodMk continuous_const)) hv
      (fun i t => hb i _) (fun t => hl _)
  have b1 : ∀ i (θ1 θ2 : ℝ),
      ‖∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, θ1, θ2)‖ ≤ v i * |2 * Real.pi - 0| :=
    fun i θ1 θ2 => intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb i _)
  have l1 : ∀ θ2 : ℝ, HasSum (fun i => ∫ θ1 in (0 : ℝ)..2 * Real.pi,
      ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, θ1, θ2))
      (∫ θ1 in (0 : ℝ)..2 * Real.pi, ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψg (θ0, θ1, θ2)) :=
    fun θ2 => S_3_1_cech_coeff_hasSum_v1.lvl
      (fun i θ1 => ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, θ1, θ2)) _
      (fun i => v i * |2 * Real.pi - 0|)
      (fun i => (c1 i).comp (continuous_id.prodMk continuous_const)) (hv.mul_right _)
      (fun i t => b1 i t θ2) (fun t => l0 t θ2)
  have b2 : ∀ i (θ2 : ℝ), ‖∫ θ1 in (0 : ℝ)..2 * Real.pi,
      ∫ θ0 in (0 : ℝ)..2 * Real.pi, Ψ i (θ0, θ1, θ2)‖ ≤
        v i * |2 * Real.pi - 0| * |2 * Real.pi - 0| :=
    fun i θ2 => intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => b1 i t θ2)
  simp only [S_3_1_cech_coeff_hasSum_v1.T3]
  exact S_3_1_cech_coeff_hasSum_v1.lvl _ _ (fun i => v i * |2 * Real.pi - 0| * |2 * Real.pi - 0|)
    c2 ((hv.mul_right _).mul_right _) b2 l1

theorem S_3_1_cech_coeff_hasSum_v1 : T_3_1_cech_coeff_hasSum := by
  unfold T_3_1_cech_coeff_hasSum
  intro ι _ r s F G u hr hs hF hu hb hl n a h
  simp only [S_3_1_cech_coeff_hasSum_v1.eq]
  apply HasSum.mul_left
  refine S_3_1_cech_coeff_hasSum_v1.T3_hasSum _ _
    (fun i => s * (r * (r * (r ^ (-((n - a : ℕ) : ℤ) - 1) * r ^ (-(a : ℤ) - 1) *
      s ^ (-h - 1)))) * u i)
    (fun i => S_3_1_cech_coeff_hasSum_v1.contPsi r s hr hs _ _ _ (F i) (hF i))
    (hu.mul_left _) (fun i θ => ?_) (fun θ => ?_)
  · rw [S_3_1_cech_coeff_hasSum_v1.PsiW, norm_mul, S_3_1_cech_coeff_hasSum_v1.normW r s hr hs]
    exact mul_le_mul_of_nonneg_left (hb i θ.1 θ.2.1 θ.2.2)
      (mul_nonneg hs.le (mul_nonneg hr.le (mul_nonneg hr.le (mul_nonneg
        (mul_nonneg (zpow_nonneg hr.le _) (zpow_nonneg hr.le _)) (zpow_nonneg hs.le _)))))
  · simp only [S_3_1_cech_coeff_hasSum_v1.PsiW]
    exact (hl θ.1 θ.2.1 θ.2.2).mul_left _

end ProjectiveTwistorEinsteinGerms.Cards
