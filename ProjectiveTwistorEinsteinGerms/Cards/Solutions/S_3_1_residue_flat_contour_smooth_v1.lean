module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_smooth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_incidence_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A circle integral over `|ζ| = 1` of an integrand that agrees, on an open set `W`
containing `V × (unit circle)`, with a jointly holomorphic function is `C^n` on `V`. -/
theorem S_3_1_residue_flat_contour_smooth_v1.integral (hos : T_holo_osgood)
    (hcid : T_holo_circle_integral_differentiable) (V : Set ResidueFlatPoint)
    (W : Set (ResidueFlatPoint × ℂ)) (g : ResidueFlatPoint → ℂ → ℂ)
    (Φ : ResidueFlatPoint × ℂ → ℂ) (hV : IsOpen V)
    (hsub : V ×ˢ Metric.sphere (0 : ℂ) 1 ⊆ W) (hΦ : DifferentiableOn ℂ Φ W)
    (hgΦ : ∀ q ∈ W, g q.1 q.2 = Φ q) (n : ℕ) :
    ContDiffOn ℂ n (fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (g x) 0 1) V := by
  unfold T_holo_osgood at hos
  unfold T_holo_circle_integral_differentiable at hcid
  have hcont : ContinuousOn (fun p : ResidueFlatPoint × ℂ => g p.1 p.2)
      (V ×ˢ Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    rw [abs_one]
    exact (hΦ.continuousOn.mono hsub).congr (fun q hq => hgΦ q (hsub hq))
  have hslice : ∀ z ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|,
      DifferentiableOn ℂ (fun x => g x z) V := by
    intro z hz
    rw [abs_one] at hz
    have h1 : DifferentiableOn ℂ (fun x => Φ (x, z)) V :=
      hΦ.comp (differentiable_id.prodMk (differentiable_const z)).differentiableOn
        (fun x hx => hsub ⟨hx, hz⟩)
    exact h1.congr (fun x hx => hgΦ (x, z) (hsub ⟨hx, hz⟩))
  have hd : DifferentiableOn ℂ
      (fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (g x) 0 1) V :=
    (hcid ResidueFlatPoint V g 0 1 hV hcont hslice).const_mul _
  exact (hos ResidueFlatPoint V _ hV hd).contDiffOn_of_completeSpace

/-- A partial iterated derivative in the fiber variable is a full iterated derivative
along the fiber directions. -/
theorem S_3_1_residue_flat_contour_smooth_v1.partial (hca : T_holo_iteratedFDeriv_comp_affine)
    (F : CechPt → ℂ) (Ω : Set CechPt) (hΩ : IsOpen Ω) (hF : ∀ m : ℕ, ContDiffOn ℂ m F Ω)
    (w : CechFiber) (z : ℂ) (hw : (w, z) ∈ Ω) (n : ℕ) (v : Fin n → CechFiber) :
    iteratedFDeriv ℂ n (fun w' => F (w', z)) w v =
      iteratedFDeriv ℂ n F (w, z) (fun i => (v i, 0)) := by
  unfold T_holo_iteratedFDeriv_comp_affine at hca
  have h := hca CechFiber CechPt F Ω (ContinuousLinearMap.inl ℂ CechFiber ℂ)
    ((0 : CechFiber), z) w n hΩ (hF n) (by simpa using hw) v
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
  exact h

theorem S_3_1_residue_flat_contour_smooth_v1.north (b : Fin 2) :
    Differentiable ℂ (fun z : ℂ => residueNorthSpinor z b) := by
  fin_cases b <;> simp [residueNorthSpinor]

theorem S_3_1_residue_flat_contour_smooth_v1 (h₁ : T_holo_osgood)
    (h₂ : T_holo_circle_integral_differentiable) (h₃ : T_holo_iteratedFDeriv_comp_affine)
    (h₄ : T_3_1_residue_flat_incidence_overlap) (h₅ : T_3_1_cech_domain_geometry) :
    T_3_1_residue_flat_contour_smooth := by
  unfold T_3_1_residue_flat_contour_smooth
  intro δ ρ F hF
  obtain ⟨hδ, hρ, hdiff⟩ := hF
  have h₁' := h₁
  unfold T_holo_osgood at h₁'
  unfold T_3_1_residue_flat_incidence_overlap at h₄
  unfold T_3_1_cech_domain_geometry at h₅
  obtain ⟨hmem, hφ, hW⟩ := h₄
  have hΩ : IsOpen (cechOverlapDomain δ ρ) := (h₅ δ ρ).2.1
  have hFan : AnalyticOnNhd ℂ F (cechOverlapDomain δ ρ) := h₁' CechPt _ F hΩ hdiff
  have hsub : Metric.ball (0 : ResidueFlatPoint) (δ / 2) ×ˢ Metric.sphere (0 : ℂ) 1 ⊆
      {q : ResidueFlatPoint × ℂ |
        (residueFlatIncidence q.1 q.2, q.2) ∈ cechOverlapDomain δ ρ} :=
    fun q hq => hmem δ ρ hδ hρ q.1 hq.1 q.2 (mem_sphere_zero_iff_norm.mp hq.2)
  refine ⟨fun A n => ?_, fun B n => ?_⟩
  · have hD : AnalyticOnNhd ℂ (fun p : CechPt => iteratedFDeriv ℂ 4 F p
        (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)))) (cechOverlapDomain δ ρ) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 4 => CechPt) ℂ
        (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)))).comp_analyticOnNhd
        (hFan.iteratedFDeriv 4)
    exact S_3_1_residue_flat_contour_smooth_v1.integral h₁ h₂ _ _
      (fun x z => iteratedFDeriv ℂ 4 (fun w : CechFiber => F (w, z)) (residueFlatIncidence x z)
        (fun i => Pi.single (A i) (1 : ℂ)))
      (fun q => iteratedFDeriv ℂ 4 F (residueFlatIncidence q.1 q.2, q.2)
        (fun i => ((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ))))
      Metric.isOpen_ball hsub
      (hD.differentiableOn.comp hφ.differentiableOn (fun _ hq => hq))
      (fun q hq => S_3_1_residue_flat_contour_smooth_v1.partial h₃ F _ hΩ
        (fun _ => hFan.contDiffOn_of_completeSpace) _ _ hq 4
        (fun i => Pi.single (A i) (1 : ℂ))) n
  · have hprod : Differentiable ℂ (fun z : ℂ => ∏ i : Fin 4, residueNorthSpinor z (B i)) := by
      simp only [Fin.prod_univ_four]
      exact (((S_3_1_residue_flat_contour_smooth_v1.north _).mul
        (S_3_1_residue_flat_contour_smooth_v1.north _)).mul
        (S_3_1_residue_flat_contour_smooth_v1.north _)).mul
        (S_3_1_residue_flat_contour_smooth_v1.north _)
    have hΦ : DifferentiableOn ℂ (fun q : ResidueFlatPoint × ℂ =>
        (∏ i : Fin 4, residueNorthSpinor q.2 (B i)) * F (residueFlatIncidence q.1 q.2, q.2))
        {q : ResidueFlatPoint × ℂ |
          (residueFlatIncidence q.1 q.2, q.2) ∈ cechOverlapDomain δ ρ} :=
      (hprod.comp differentiable_snd).differentiableOn.mul
        (hdiff.comp hφ.differentiableOn (fun _ hq => hq))
    exact S_3_1_residue_flat_contour_smooth_v1.integral h₁ h₂ _ _
      (fun x z => (∏ i : Fin 4, residueNorthSpinor z (B i)) * F (residueFlatIncidence x z, z)) _
      Metric.isOpen_ball hsub hΦ (fun _ _ => rfl) n

end ProjectiveTwistorEinsteinGerms.Cards
