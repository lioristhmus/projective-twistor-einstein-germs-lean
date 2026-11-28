module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_derivatives
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_iteratedFDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_iteratedFDeriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_incidence_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

theorem S_3_1_residue_flat_contour_derivatives_v1.circ_congr (f g : ℂ → ℂ)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) 1, f z = g z) :
    circleIntegral f 0 1 = circleIntegral g 0 1 := by
  unfold circleIntegral
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  show deriv (circleMap 0 1) θ • f (circleMap 0 1 θ) = deriv (circleMap 0 1) θ • g (circleMap 0 1 θ)
  rw [h _ (by simp)]

/-- The incidence `x ↦ xπ` at fixed `ζ` as a continuous linear map. -/
def S_3_1_residue_flat_contour_derivatives_v1.incL (z : ℂ) :
    ResidueFlatPoint →L[ℂ] CechFiber :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => residueFlatIncidence y z
      map_add' := fun a b => by
        funext A
        show (a + b) A 0 + (a + b) A 1 * z = (a A 0 + a A 1 * z) + (b A 0 + b A 1 * z)
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c a => by
        funext A
        show (c • a) A 0 + (c • a) A 1 * z = c * (a A 0 + a A 1 * z)
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }

theorem S_3_1_residue_flat_contour_derivatives_v1.incL_apply (z : ℂ) (y : ResidueFlatPoint) :
    S_3_1_residue_flat_contour_derivatives_v1.incL z y = residueFlatIncidence y z := rfl

theorem S_3_1_residue_flat_contour_derivatives_v1 (h₁ : T_holo_osgood)
    (h₂ : T_holo_circle_integral_iteratedFDeriv) (h₃ : T_holo_iteratedFDeriv_comp_affine)
    (h₄ : T_holo_iteratedFDeriv_iteratedFDeriv) (h₅ : T_3_1_residue_flat_incidence_overlap)
    (h₆ : T_3_1_cech_domain_geometry) : T_3_1_residue_flat_contour_derivatives := by
  unfold T_3_1_residue_flat_contour_derivatives
  unfold T_holo_osgood at h₁
  unfold T_holo_circle_integral_iteratedFDeriv at h₂
  unfold T_holo_iteratedFDeriv_comp_affine at h₃
  unfold T_holo_iteratedFDeriv_iteratedFDeriv at h₄
  unfold T_3_1_residue_flat_incidence_overlap at h₅
  unfold T_3_1_cech_domain_geometry at h₆
  intro δ ρ F hF
  obtain ⟨hδ, hρ, hdiff⟩ := hF
  obtain ⟨hmem, hφ, hWo⟩ := h₅
  have hΩ : IsOpen (cechOverlapDomain δ ρ) := (h₆ δ ρ).2.1
  have hFan : AnalyticOnNhd ℂ F (cechOverlapDomain δ ρ) := h₁ CechPt _ F hΩ hdiff
  have hW := hWo δ ρ
  have hsub : Metric.ball (0 : ResidueFlatPoint) (δ / 2) ×ˢ Metric.sphere (0 : ℂ) |(1 : ℝ)| ⊆
      {q : ResidueFlatPoint × ℂ |
        (residueFlatIncidence q.1 q.2, q.2) ∈ cechOverlapDomain δ ρ} := by
    rw [abs_one]
    exact fun q hq => hmem δ ρ hδ hρ q.1 hq.1 q.2 (mem_sphere_zero_iff_norm.mp hq.2)
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ∀ y ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2),
      (residueFlatIncidence y z, z) ∈ cechOverlapDomain δ ρ :=
    fun z hz y hy => hmem δ ρ hδ hρ y hy z (mem_sphere_zero_iff_norm.mp hz)
  -- slices of `F`
  have hSo : ∀ z : ℂ, IsOpen {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} := fun z =>
    hΩ.preimage (continuous_id.prodMk continuous_const)
  have hsl : ∀ z : ℂ, AnalyticOnNhd ℂ (fun w : CechFiber => F (w, z))
      {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} := by
    intro z w hw
    have h := (hFan (w, z) hw).comp (f := fun w' : CechFiber => (w', z)) (x := w)
      (analyticAt_id.prod analyticAt_const)
    exact h
  have hpartial : ∀ (m : ℕ) (u : Fin m → CechFiber) (w : CechFiber) (z : ℂ),
      (w, z) ∈ cechOverlapDomain δ ρ →
      iteratedFDeriv ℂ m (fun w' => F (w', z)) w u =
        iteratedFDeriv ℂ m F (w, z) (fun i => (u i, 0)) := by
    intro m u w z hw
    have h := h₃ CechFiber CechPt F _ (ContinuousLinearMap.inl ℂ CechFiber ℂ)
      ((0 : CechFiber), z) w m hΩ hFan.contDiffOn_of_completeSpace (by simpa using hw) u
    simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
    exact h
  have hcomp : ∀ (G : CechFiber → ℂ) (z : ℂ) (m : ℕ),
      AnalyticOnNhd ℂ G {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} →
      ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ‖z‖ = 1 →
      ∀ d : Fin m → ResidueFlatPoint,
      iteratedFDeriv ℂ m (fun y => G (residueFlatIncidence y z)) x d =
        iteratedFDeriv ℂ m G (residueFlatIncidence x z)
          (fun k => residueFlatIncidence (d k) z) := by
    intro G z m hG x hx hz d
    have h := h₃ ResidueFlatPoint CechFiber G _
      (S_3_1_residue_flat_contour_derivatives_v1.incL z) 0 x m (hSo z)
      hG.contDiffOn_of_completeSpace (by rw [add_zero]; exact hmem δ ρ hδ hρ x hx z hz) d
    simp only [add_zero, S_3_1_residue_flat_contour_derivatives_v1.incL_apply] at h
    exact h
  refine ⟨fun x hx A r d => ?_, fun x hx B r d => ?_⟩
  · -- positive field
    have hD : AnalyticOnNhd ℂ (fun p : CechPt => iteratedFDeriv ℂ 4 F p
        (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)))) (cechOverlapDomain δ ρ) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 4 => CechPt) ℂ
        (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)))).comp_analyticOnNhd
        (hFan.iteratedFDeriv 4)
    have hΦ : DifferentiableOn ℂ (fun q : ResidueFlatPoint × ℂ =>
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * iteratedFDeriv ℂ 4 F
          (residueFlatIncidence q.1 q.2, q.2)
          (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ))))
        {q : ResidueFlatPoint × ℂ |
          (residueFlatIncidence q.1 q.2, q.2) ∈ cechOverlapDomain δ ρ} :=
      (hD.differentiableOn.comp hφ.differentiableOn (fun _ hq => hq)).const_mul _
    have e1 : (fun y => residueFlatContourPlus F y A) =ᶠ[𝓝 x]
        (fun y => circleIntegral (fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          iteratedFDeriv ℂ 4 F (residueFlatIncidence y z, z)
            (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)))) 0 1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      unfold residueFlatContourPlus
      rw [← circleIntegral.integral_const_mul]
      exact S_3_1_residue_flat_contour_derivatives_v1.circ_congr _ _
        (fun z hz => by rw [hpartial 4 _ _ z (hsph z hz y hy)])
    rw [(e1.iteratedFDeriv ℂ r).eq_of_nhds,
      h₂ ResidueFlatPoint _ _ _ 0 1 Metric.isOpen_ball hW hsub hΦ r x hx d,
      ← circleIntegral.integral_const_mul]
    refine S_3_1_residue_flat_contour_derivatives_v1.circ_congr _ _ (fun z hz => ?_)
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hG : AnalyticOnNhd ℂ (fun w : CechFiber => iteratedFDeriv ℂ 4 (fun w' => F (w', z)) w
        (fun i => Pi.single (A i) (1 : ℂ)))
        {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 4 => CechFiber) ℂ
        (fun i => Pi.single (A i) (1 : ℂ))).comp_analyticOnNhd ((hsl z).iteratedFDeriv 4)
    have e2 : (fun y => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          iteratedFDeriv ℂ 4 F (residueFlatIncidence y z, z)
            (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)))) =ᶠ[𝓝 x]
        (fun y => (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          iteratedFDeriv ℂ 4 (fun w' => F (w', z)) (residueFlatIncidence y z)
            (fun i => Pi.single (A i) (1 : ℂ))) := by
      filter_upwards [(hW.preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (hsph z hz x hx)] with y hy
      rw [smul_eq_mul,
        hpartial 4 (fun i => Pi.single (A i) (1 : ℂ)) (residueFlatIncidence y z) z hy]
    have hcd : ContDiffAt ℂ r (fun y => iteratedFDeriv ℂ 4 (fun w' => F (w', z))
        (residueFlatIncidence y z) (fun i => Pi.single (A i) (1 : ℂ))) x := by
      have h := (hG (residueFlatIncidence x z) (hsph z hz x hx)).comp
        (f := S_3_1_residue_flat_contour_derivatives_v1.incL z) (x := x)
        ((S_3_1_residue_flat_contour_derivatives_v1.incL z).analyticAt x)
      exact h.contDiffAt
    rw [(e2.iteratedFDeriv ℂ r).eq_of_nhds, iteratedFDeriv_const_smul_apply' hcd]
    show (2 * Real.pi * Complex.I : ℂ)⁻¹ * iteratedFDeriv ℂ r
      (fun y => iteratedFDeriv ℂ 4 (fun w' => F (w', z)) (residueFlatIncidence y z)
        (fun i => Pi.single (A i) (1 : ℂ))) x d = _
    rw [hcomp _ z r hG x hx hz1 d,
      h₄ CechFiber (fun w' => F (w', z)) _ (residueFlatIncidence x z) (hSo z) (hsl z)
        (hsph z hz x hx) r 4 _ _]
  · -- negative field
    have hP : Differentiable ℂ (fun z : ℂ => ∏ i : Fin 4, residueNorthSpinor z (B i)) := by
      have hb : ∀ b : Fin 2, Differentiable ℂ (fun z : ℂ => residueNorthSpinor z b) := by
        intro b
        fin_cases b <;> simp [residueNorthSpinor]
      simp only [Fin.prod_univ_four]
      exact (((hb _).mul (hb _)).mul (hb _)).mul (hb _)
    have hΦ : DifferentiableOn ℂ (fun q : ResidueFlatPoint × ℂ =>
        ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ∏ i : Fin 4, residueNorthSpinor q.2 (B i)) *
          F (residueFlatIncidence q.1 q.2, q.2))
        {q : ResidueFlatPoint × ℂ |
          (residueFlatIncidence q.1 q.2, q.2) ∈ cechOverlapDomain δ ρ} :=
      ((hP.comp differentiable_snd).differentiableOn.const_mul _).mul
        (hdiff.comp hφ.differentiableOn (fun _ hq => hq))
    have e1 : (fun y => residueFlatContourMinus F y B) =ᶠ[𝓝 x]
        (fun y => circleIntegral (fun z =>
          ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ∏ i : Fin 4, residueNorthSpinor z (B i)) *
            F (residueFlatIncidence y z, z)) 0 1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y _
      unfold residueFlatContourMinus
      rw [← circleIntegral.integral_const_mul]
      exact S_3_1_residue_flat_contour_derivatives_v1.circ_congr _ _
        (fun z _ => (mul_assoc _ _ _).symm)
    rw [(e1.iteratedFDeriv ℂ r).eq_of_nhds,
      h₂ ResidueFlatPoint _ _ _ 0 1 Metric.isOpen_ball hW hsub hΦ r x hx d,
      ← circleIntegral.integral_const_mul]
    refine S_3_1_residue_flat_contour_derivatives_v1.circ_congr _ _ (fun z hz => ?_)
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hcd : ContDiffAt ℂ r (fun y => F (residueFlatIncidence y z, z)) x := by
      have h := (hsl z (residueFlatIncidence x z) (hsph z hz x hx)).comp
        (f := S_3_1_residue_flat_contour_derivatives_v1.incL z) (x := x)
        ((S_3_1_residue_flat_contour_derivatives_v1.incL z).analyticAt x)
      exact h.contDiffAt
    have e2 : (fun y => ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∏ i : Fin 4, residueNorthSpinor z (B i)) * F (residueFlatIncidence y z, z)) =
        (fun y => ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∏ i : Fin 4, residueNorthSpinor z (B i)) • F (residueFlatIncidence y z, z)) := rfl
    rw [e2, iteratedFDeriv_const_smul_apply' hcd]
    show ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ∏ i : Fin 4, residueNorthSpinor z (B i)) *
      iteratedFDeriv ℂ r (fun y => F (residueFlatIncidence y z, z)) x d = _
    rw [hcomp (fun w => F (w, z)) z r (hsl z) x hx hz1 d, mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards
