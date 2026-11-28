module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_coboundary_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_incidence_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_contour_rep_independent_v1.partial
    (hca : T_holo_iteratedFDeriv_comp_affine)
    (F : CechPt → ℂ) (Ω : Set CechPt) (hΩ : IsOpen Ω) (hF : ∀ m : ℕ, ContDiffOn ℂ m F Ω)
    (w : CechFiber) (z : ℂ) (hw : (w, z) ∈ Ω) (n : ℕ) (v : Fin n → CechFiber) :
    iteratedFDeriv ℂ n (fun w' => F (w', z)) w v =
      iteratedFDeriv ℂ n F (w, z) (fun i => (v i, 0)) := by
  unfold T_holo_iteratedFDeriv_comp_affine at hca
  have h := hca CechFiber CechPt F Ω (ContinuousLinearMap.inl ℂ CechFiber ℂ)
    ((0 : CechFiber), z) w n hΩ (hF n) (by simpa using hw) v
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
  exact h

theorem S_3_1_residue_contour_rep_independent_v1.north (b : Fin 2) :
    Differentiable ℂ (fun z : ℂ => residueNorthSpinor z b) := by
  fin_cases b <;> simp [residueNorthSpinor]

theorem S_3_1_residue_contour_rep_independent_v1.rep_mono (hgeo : T_3_1_cech_domain_geometry)
    {δ ρ : ℝ} {F : CechPt → ℂ} (hF : IsCechRep δ ρ F) {δ' ρ' : ℝ} (hδ' : 0 < δ') (hρ' : 1 < ρ')
    (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) : IsCechRep δ' ρ' F := by
  unfold T_3_1_cech_domain_geometry at hgeo
  obtain ⟨-, -, hd⟩ := hF
  exact ⟨hδ', hρ', hd.mono ((hgeo δ ρ).2.2.2.1 δ' ρ' hδ hρ).2⟩

theorem S_3_1_residue_contour_rep_independent_v1.cob_mono (hgeo : T_3_1_cech_domain_geometry)
    {m : ℤ} {δ ρ : ℝ} {G : CechPt → ℂ} (hG : CechCoboundaryOn m δ ρ G) {δ' ρ' : ℝ}
    (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) : CechCoboundaryOn m δ' ρ' G := by
  unfold T_3_1_cech_domain_geometry at hgeo
  obtain ⟨aN, aS, hN, hS, h⟩ := hG
  obtain ⟨hc, ho⟩ := (hgeo δ ρ).2.2.2.1 δ' ρ' hδ hρ
  exact ⟨aN, aS, hN.mono hc, hS.mono hc, fun p hp => h p (ho hp)⟩

theorem S_3_1_residue_contour_rep_independent_v1.integrable_plus (hos : T_holo_osgood)
    (hca : T_holo_iteratedFDeriv_comp_affine) (hinc : T_3_1_residue_flat_incidence_overlap)
    (hgeo : T_3_1_cech_domain_geometry) (δ ρ : ℝ) (F : CechPt → ℂ) (hF : IsCechRep δ ρ F)
    (x : ResidueFlatPoint) (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2))
    (e : Fin 4 → CechFiber) :
    CircleIntegrable (fun z => iteratedFDeriv ℂ 4 (fun w : CechFiber => F (w, z))
      (residueFlatIncidence x z) e) 0 1 := by
  obtain ⟨hδ, hρ, hd⟩ := hF
  unfold T_holo_osgood at hos
  unfold T_3_1_residue_flat_incidence_overlap at hinc
  unfold T_3_1_cech_domain_geometry at hgeo
  have hΩ := (hgeo δ ρ).2.1
  have hFan := hos CechPt _ F hΩ hd
  have hD : ContinuousOn (fun p : CechPt => iteratedFDeriv ℂ 4 F p
      (fun i => ((e i, (0 : ℂ)) : CechPt))) (cechOverlapDomain δ ρ) :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 4 => CechPt) ℂ
      (fun i => ((e i, (0 : ℂ)) : CechPt))).comp_analyticOnNhd
      (hFan.iteratedFDeriv 4)).continuousOn
  have hmem : ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      (residueFlatIncidence x z, z) ∈ cechOverlapDomain δ ρ :=
    fun z hz => hinc.1 δ ρ hδ hρ x hx z (mem_sphere_zero_iff_norm.mp hz)
  have hcont : ContinuousOn (fun z : ℂ => iteratedFDeriv ℂ 4 F (residueFlatIncidence x z, z)
      (fun i => ((e i, (0 : ℂ)) : CechPt))) (Metric.sphere (0 : ℂ) 1) :=
    hD.comp
      (hinc.2.1.comp ((differentiable_const x).prodMk differentiable_id)).continuous.continuousOn
      hmem
  refine ContinuousOn.circleIntegrable zero_le_one (hcont.congr fun z hz => ?_)
  exact S_3_1_residue_contour_rep_independent_v1.partial hca F _ hΩ
    (fun _ => hFan.contDiffOn_of_completeSpace) _ _ (hmem z hz) 4 e

theorem S_3_1_residue_contour_rep_independent_v1.integrable_minus
    (hinc : T_3_1_residue_flat_incidence_overlap) (δ ρ : ℝ) (F : CechPt → ℂ)
    (hF : IsCechRep δ ρ F) (x : ResidueFlatPoint)
    (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2)) (B : Fin 4 → Fin 2) :
    CircleIntegrable (fun z : ℂ => (∏ i : Fin 4, residueNorthSpinor z (B i)) *
      F (residueFlatIncidence x z, z)) 0 1 := by
  obtain ⟨hδ, hρ, hd⟩ := hF
  unfold T_3_1_residue_flat_incidence_overlap at hinc
  have hprod : Differentiable ℂ (fun z : ℂ => ∏ i : Fin 4, residueNorthSpinor z (B i)) := by
    simp only [Fin.prod_univ_four]
    exact (((S_3_1_residue_contour_rep_independent_v1.north _).mul
      (S_3_1_residue_contour_rep_independent_v1.north _)).mul
      (S_3_1_residue_contour_rep_independent_v1.north _)).mul
      (S_3_1_residue_contour_rep_independent_v1.north _)
  exact ContinuousOn.circleIntegrable zero_le_one (hprod.continuous.continuousOn.mul
    (hd.continuousOn.comp
      (hinc.2.1.comp ((differentiable_const x).prodMk differentiable_id)).continuous.continuousOn
      fun z hz => hinc.1 δ ρ hδ hρ x hx z (mem_sphere_zero_iff_norm.mp hz)))

theorem S_3_1_residue_contour_rep_independent_v1.sub_plus (hos : T_holo_osgood)
    (hca : T_holo_iteratedFDeriv_comp_affine) (hinc : T_3_1_residue_flat_incidence_overlap)
    (hgeo : T_3_1_cech_domain_geometry) (δ ρ : ℝ) (F₁ F₂ : CechPt → ℂ)
    (h₁ : IsCechRep δ ρ F₁) (h₂ : IsCechRep δ ρ F₂) (x : ResidueFlatPoint)
    (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2)) (A : Fin 4 → Fin 2) :
    residueFlatContourPlus (fun p => F₁ p - F₂ p) x A =
      residueFlatContourPlus F₁ x A - residueFlatContourPlus F₂ x A := by
  have hc : ∀ F : CechPt → ℂ, IsCechRep δ ρ F → ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      ContDiffAt ℂ (4 : ℕ) (fun w : CechFiber => F (w, z)) (residueFlatIncidence x z) := by
    intro F hF z hz
    obtain ⟨hδ, hρ, hd⟩ := hF
    have hos' := hos
    have hinc' := hinc
    have hgeo' := hgeo
    unfold T_holo_osgood at hos'
    unfold T_3_1_residue_flat_incidence_overlap at hinc'
    unfold T_3_1_cech_domain_geometry at hgeo'
    have hp := hinc'.1 δ ρ hδ hρ x hx z (mem_sphere_zero_iff_norm.mp hz)
    exact ((hos' CechPt _ F (hgeo' δ ρ).2.1 hd) _ hp).contDiffAt.comp
      (f := fun w : CechFiber => ((w, z) : CechPt)) (residueFlatIncidence x z)
      ((contDiff_id.prodMk contDiff_const).contDiffAt)
  unfold residueFlatContourPlus
  rw [← mul_sub, ← circleIntegral.integral_sub
    (S_3_1_residue_contour_rep_independent_v1.integrable_plus hos hca hinc hgeo δ ρ F₁ h₁ x hx _)
    (S_3_1_residue_contour_rep_independent_v1.integrable_plus hos hca hinc hgeo δ ρ F₂ h₂ x hx _)]
  congr 1
  refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
  exact congrArg (fun M => M (fun i => Pi.single (A i) (1 : ℂ)))
    (iteratedFDeriv_sub_apply (hc F₁ h₁ z hz) (hc F₂ h₂ z hz))

theorem S_3_1_residue_contour_rep_independent_v1.sub_minus
    (hinc : T_3_1_residue_flat_incidence_overlap) (δ ρ : ℝ) (F₁ F₂ : CechPt → ℂ)
    (h₁ : IsCechRep δ ρ F₁) (h₂ : IsCechRep δ ρ F₂) (x : ResidueFlatPoint)
    (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2)) (B : Fin 4 → Fin 2) :
    residueFlatContourMinus (fun p => F₁ p - F₂ p) x B =
      residueFlatContourMinus F₁ x B - residueFlatContourMinus F₂ x B := by
  simp only [residueFlatContourMinus]
  rw [← mul_sub, ← circleIntegral.integral_sub
    (S_3_1_residue_contour_rep_independent_v1.integrable_minus hinc δ ρ F₁ h₁ x hx B)
    (S_3_1_residue_contour_rep_independent_v1.integrable_minus hinc δ ρ F₂ h₂ x hx B)]
  simp only [mul_sub]

theorem S_3_1_residue_contour_rep_independent_v1.records_plus
    (C₁ C₂ : ResidueFlatPoint → (Fin 4 → Fin 2) → ℂ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ A : Fin 4 → Fin 2, C₁ x A = C₂ x A)
    (r : ℕ) : residueFlatRecordPlus C₁ r = residueFlatRecordPlus C₂ r := by
  have hd : ∀ (n : ℕ) (A : Fin 4 → Fin 2),
      iteratedFDeriv ℂ n (fun x => C₁ x A) 0 = iteratedFDeriv ℂ n (fun x => C₂ x A) 0 := by
    intro n A
    have hev : (fun x => C₁ x A) =ᶠ[nhds (0 : ResidueFlatPoint)] (fun x => C₂ x A) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun x hx => h x hx A
    exact (hev.iteratedFDeriv ℂ n).eq_of_nhds
  unfold residueFlatRecordPlus residueFlatArrayPlus
  simp only [hd]

theorem S_3_1_residue_contour_rep_independent_v1.records_minus
    (C₁ C₂ : ResidueFlatPoint → (Fin 4 → Fin 2) → ℂ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ B : Fin 4 → Fin 2, C₁ x B = C₂ x B)
    (r : ℕ) : residueFlatRecordMinus C₁ r = residueFlatRecordMinus C₂ r := by
  have hd : ∀ (n : ℕ) (B : Fin 4 → Fin 2),
      iteratedFDeriv ℂ n (fun x => C₁ x B) 0 = iteratedFDeriv ℂ n (fun x => C₂ x B) 0 := by
    intro n B
    have hev : (fun x => C₁ x B) =ᶠ[nhds (0 : ResidueFlatPoint)] (fun x => C₂ x B) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hε) fun x hx => h x hx B
    exact (hev.iteratedFDeriv ℂ n).eq_of_nhds
  unfold residueFlatRecordMinus residueFlatArrayMinus
  simp only [hd]

theorem S_3_1_residue_contour_rep_independent_v1.main_plus
    (h₀ : T_3_1_residue_contour_coboundary_zero) (hos : T_holo_osgood)
    (hca : T_holo_iteratedFDeriv_comp_affine) (hinc : T_3_1_residue_flat_incidence_overlap)
    (hgeo : T_3_1_cech_domain_geometry) :
    ∀ (δ₁ ρ₁ : ℝ) (F₁ : CechPt → ℂ) (δ₂ ρ₂ : ℝ) (F₂ : CechPt → ℂ),
      IsCechRep δ₁ ρ₁ F₁ → IsCechRep δ₂ ρ₂ F₂ → CechCohomologous 2 δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ →
      ∃ ε : ℝ, 0 < ε ∧
        (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ A : Fin 4 → Fin 2,
          residueFlatContourPlus F₁ x A = residueFlatContourPlus F₂ x A) ∧
        ∀ r : ℕ, residueFlatRecordPlus (residueFlatContourPlus F₁) r =
          residueFlatRecordPlus (residueFlatContourPlus F₂) r := by
  intro δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ hF₁ hF₂ hc
  obtain ⟨δ, ρ, hδ, hρ, hδ₁, hδ₂, hρ₁, hρ₂, hcob⟩ := hc
  have hR₁ := S_3_1_residue_contour_rep_independent_v1.rep_mono hgeo hF₁ hδ hρ hδ₁ hρ₁
  have hR₂ := S_3_1_residue_contour_rep_independent_v1.rep_mono hgeo hF₂ hδ hρ hδ₂ hρ₂
  have hEq : ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ A : Fin 4 → Fin 2,
      residueFlatContourPlus F₁ x A = residueFlatContourPlus F₂ x A := by
    intro x hx A
    have h := S_3_1_residue_contour_rep_independent_v1.sub_plus hos hca hinc hgeo δ ρ F₁ F₂
      hR₁ hR₂ x hx A
    have h0 : residueFlatContourPlus (fun p => F₁ p - F₂ p) x A = 0 := by
      unfold T_3_1_residue_contour_coboundary_zero at h₀
      exact h₀.1 δ ρ _ hδ hρ hcob x hx A
    rw [h0] at h
    exact sub_eq_zero.mp h.symm
  exact ⟨δ / 2, half_pos hδ, hEq,
    S_3_1_residue_contour_rep_independent_v1.records_plus _ _ _ (half_pos hδ) hEq⟩

theorem S_3_1_residue_contour_rep_independent_v1.main_minus
    (h₀ : T_3_1_residue_contour_coboundary_zero) (hinc : T_3_1_residue_flat_incidence_overlap)
    (hgeo : T_3_1_cech_domain_geometry) :
    ∀ (δ₁ ρ₁ : ℝ) (F₁ : CechPt → ℂ) (δ₂ ρ₂ : ℝ) (F₂ : CechPt → ℂ),
      IsCechRep δ₁ ρ₁ F₁ → IsCechRep δ₂ ρ₂ F₂ → CechCohomologous (-6) δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ →
      ∃ ε : ℝ, 0 < ε ∧
        (∀ x ∈ Metric.ball (0 : ResidueFlatPoint) ε, ∀ B : Fin 4 → Fin 2,
          residueFlatContourMinus F₁ x B = residueFlatContourMinus F₂ x B) ∧
        ∀ r : ℕ, residueFlatRecordMinus (residueFlatContourMinus F₁) r =
          residueFlatRecordMinus (residueFlatContourMinus F₂) r := by
  intro δ₁ ρ₁ F₁ δ₂ ρ₂ F₂ hF₁ hF₂ hc
  obtain ⟨δ, ρ, hδ, hρ, hδ₁, hδ₂, hρ₁, hρ₂, hcob⟩ := hc
  have hR₁ := S_3_1_residue_contour_rep_independent_v1.rep_mono hgeo hF₁ hδ hρ hδ₁ hρ₁
  have hR₂ := S_3_1_residue_contour_rep_independent_v1.rep_mono hgeo hF₂ hδ hρ hδ₂ hρ₂
  have hEq : ∀ x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2), ∀ B : Fin 4 → Fin 2,
      residueFlatContourMinus F₁ x B = residueFlatContourMinus F₂ x B := by
    intro x hx B
    have h := S_3_1_residue_contour_rep_independent_v1.sub_minus hinc δ ρ F₁ F₂ hR₁ hR₂ x hx B
    have h0 : residueFlatContourMinus (fun p => F₁ p - F₂ p) x B = 0 := by
      unfold T_3_1_residue_contour_coboundary_zero at h₀
      exact h₀.2 δ ρ _ hδ hρ hcob x hx B
    rw [h0] at h
    exact sub_eq_zero.mp h.symm
  exact ⟨δ / 2, half_pos hδ, hEq,
    S_3_1_residue_contour_rep_independent_v1.records_minus _ _ _ (half_pos hδ) hEq⟩

/-- Shrink a representative and the encoder to one common standard neighborhood on which
their difference is an actual coboundary. -/
theorem S_3_1_residue_contour_rep_independent_v1.common (hgeo : T_3_1_cech_domain_geometry)
    (m : ℤ) (E : CechPt → ℂ) (δc ρc : ℝ) (hE : IsCechRep δc ρc E)
    (δ ρ : ℝ) (F : CechPt → ℂ) (δ' ρ' : ℝ) (hF : IsCechRep δ ρ F)
    (hc : CechCohomologous m δ ρ F δ' ρ' E) :
    ∃ δ₁ ρ₁ : ℝ, IsCechRep δ₁ ρ₁ F ∧ IsCechRep δ₁ ρ₁ E ∧
      CechCohomologous m δ₁ ρ₁ F δ₁ ρ₁ E := by
  obtain ⟨δ0, ρ0, hδ0, hρ0, hδa, -, hρa, -, hcob⟩ := hc
  obtain ⟨hδc, hρc, -⟩ := id hE
  have hd1 : 0 < min δ0 δc := lt_min hδ0 hδc
  have hr1 : 1 < min ρ0 ρc := lt_min hρ0 hρc
  refine ⟨min δ0 δc, min ρ0 ρc,
    S_3_1_residue_contour_rep_independent_v1.rep_mono hgeo hF hd1 hr1
      ((min_le_left _ _).trans hδa) ((min_le_left _ _).trans hρa),
    S_3_1_residue_contour_rep_independent_v1.rep_mono hgeo hE hd1 hr1
      (min_le_right _ _) (min_le_right _ _),
    min δ0 δc, min ρ0 ρc, hd1, hr1, le_rfl, le_rfl, le_rfl, le_rfl,
    S_3_1_residue_contour_rep_independent_v1.cob_mono hgeo hcob (min_le_left _ _)
      (min_le_left _ _)⟩

theorem S_3_1_residue_contour_rep_independent_v1 (h₁ : T_3_1_residue_contour_coboundary_zero)
    (h₂ : T_3_1_residue_correspondence) (h₃ : T_3_1_residue_flat_contour_records)
    (h₄ : T_holo_osgood) (h₅ : T_holo_iteratedFDeriv_comp_affine)
    (h₆ : T_3_1_residue_flat_incidence_overlap) (h₇ : T_3_1_cech_domain_geometry) :
    T_3_1_residue_contour_rep_independent := by
  have hP := S_3_1_residue_contour_rep_independent_v1.main_plus h₁ h₄ h₅ h₆ h₇
  have hM := S_3_1_residue_contour_rep_independent_v1.main_minus h₁ h₆ h₇
  unfold T_3_1_residue_correspondence at h₂
  unfold T_3_1_residue_flat_contour_records at h₃
  unfold T_3_1_residue_contour_rep_independent
  refine ⟨⟨hP, fun U hU δ ρ F δ' ρ' hF hc => ?_⟩, ⟨hM, fun U hU δ ρ F δ' ρ' hF hc => ?_⟩⟩
  · obtain ⟨δc, ρc, hE, -⟩ := h₂.1.2.2 U hU
    obtain ⟨δ₁, ρ₁, hF₁, hE₁, hc₁⟩ := S_3_1_residue_contour_rep_independent_v1.common h₇ 2 _
      δc ρc hE δ ρ F δ' ρ' hF hc
    obtain ⟨ε, hε, hEq, hrec⟩ := hP δ₁ ρ₁ F δ₁ ρ₁ _ hF₁ hE₁ hc₁
    obtain ⟨-, -, -, -, -, hU'⟩ := h₃.1 U hU
    exact ⟨ε, hε, hEq, fun r => (hrec r).trans (hU' r)⟩
  · obtain ⟨δc, ρc, hE, -⟩ := h₂.2.2.2 U hU
    obtain ⟨δ₁, ρ₁, hF₁, hE₁, hc₁⟩ := S_3_1_residue_contour_rep_independent_v1.common h₇ (-6) _
      δc ρc hE δ ρ F δ' ρ' hF hc
    obtain ⟨ε, hε, hEq, hrec⟩ := hM δ₁ ρ₁ F δ₁ ρ₁ _ hF₁ hE₁ hc₁
    obtain ⟨-, -, -, -, -, hU'⟩ := h₃.2 U hU
    exact ⟨ε, hε, hEq, fun r => (hrec r).trans (hU' r)⟩

end ProjectiveTwistorEinsteinGerms.Cards
