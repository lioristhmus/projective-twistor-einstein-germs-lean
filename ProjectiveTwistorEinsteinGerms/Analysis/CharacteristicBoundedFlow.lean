module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicInitializedFlow
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicBoundedFlow

open Set Metric ActualScalarCharacteristicBounds ActualScalarCharacteristicField
open CharacteristicInitializedFlow NormalizedQGroupedCoefficientBounds

/-- Actual time displacement,measured in the original finite phase scales. -/
def scaledDisplacement (f : PhaseSpace → PhaseSpace) (rho W : ℝ) (u : PhaseSpace) : PhaseSpace :=
  (((f u).1-(f (0,u.2)).1)/(rho : ℂ),((f u).2-(f (0,u.2)).2)/(W : ℂ))

theorem scaledDisplacement_zero (f : PhaseSpace → PhaseSpace) (rho W : ℝ) (zeta : ℂ) :
    scaledDisplacement f rho W (0,zeta) = 0 := by
  simp [scaledDisplacement]

/-- Compact uniform continuity gives one time width for every point of the closed initial disk. -/
theorem uniform_scaled_displacement (f : PhaseSpace → PhaseSpace) (sigma rho W : ℝ)
    (hsigma : 0 < sigma) (hf : ContinuousOn f (polydisc sigma rho)) :
    ∃ T : ℝ, 0 < T ∧ T ≤ sigma ∧ ∀ tau zeta : ℂ, ‖tau‖ < T → ‖zeta‖ ≤ rho →
      ‖scaledDisplacement f rho W (tau,zeta)‖ < 1/8 := by
  have hzero : ContinuousOn (fun u : PhaseSpace => f (0,u.2)) (polydisc sigma rho) := by
    apply hf.comp (continuous_const.prodMk continuous_snd).continuousOn
    intro u hu
    rw [polydisc_mem] at hu ⊢
    exact ⟨by simpa only [norm_zero] using hsigma.le,hu.2⟩
  have hg : ContinuousOn (scaledDisplacement f rho W) (polydisc sigma rho) :=
    ((hf.fst.sub hzero.fst).div_const (rho : ℂ)).prodMk
      ((hf.snd.sub hzero.snd).div_const (W : ℂ))
  have huc := (polydisc_compact sigma rho).uniformContinuousOn_of_continuous hg
  obtain ⟨eta,heta,hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (1/8) (by norm_num)
  refine ⟨min sigma eta,lt_min hsigma heta,min_le_left _ _,?_⟩
  intro tau zeta ht hz
  have htu : (tau,zeta) ∈ polydisc sigma rho := by
    rw [polydisc_mem]
    exact ⟨(ht.trans_le (min_le_left _ _)).le,hz⟩
  have hzu : ((0,zeta) : PhaseSpace) ∈ polydisc sigma rho := by
    rw [polydisc_mem]
    exact ⟨by simpa only [norm_zero] using hsigma.le,hz⟩
  have hd : dist ((tau,zeta) : PhaseSpace) (0,zeta) < eta := by
    simpa only [dist_prod_same_right,dist_zero_right] using ht.trans_le (min_le_right _ _)
  simpa only [scaledDisplacement_zero,dist_zero_right] using hclose _ htu _ hzu hd

theorem component_displacements (f : PhaseSpace → PhaseSpace) (rho W : ℝ)
    (hrho : 0 < rho) (hW : 0 < W) (tau zeta : ℂ)
    (h : ‖scaledDisplacement f rho W (tau,zeta)‖ < 1/8) :
    ‖(f (tau,zeta)).1-(f (0,zeta)).1‖ < rho/8 ∧
      ‖(f (tau,zeta)).2-(f (0,zeta)).2‖ < W/8 := by
  have h1 := (le_max_left
    ‖(scaledDisplacement f rho W (tau,zeta)).1‖
    ‖(scaledDisplacement f rho W (tau,zeta)).2‖).trans_lt h
  have h2 := (le_max_right
    ‖(scaledDisplacement f rho W (tau,zeta)).1‖
    ‖(scaledDisplacement f rho W (tau,zeta)).2‖).trans_lt h
  simp only [scaledDisplacement,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hrho,abs_of_pos hW] at h1 h2
  constructor
  · have hx := (div_lt_iff₀ hrho).mp h1
    linarith
  · have hx := (div_lt_iff₀ hW).mp h2
    linarith

theorem original_reserve_below (M R rho : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (hrho : 0 ≤ rho) (hle : rho ≤ originalRadius M R) :
    rho ≤ R/8 ∧ 16*groupedB*rho^2*scalarCeiling M ≤ 1 := by
  rcases original_radius_reserve M R hM hR with ⟨hp,hR8,hs⟩
  have hsq := (sq_le_sq₀ hrho hp.le).mpr hle
  refine ⟨hle.trans hR8,?_⟩
  calc
    16*groupedB*rho^2*scalarCeiling M ≤
        16*groupedB*(originalRadius M R)^2*scalarCeiling M :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by have hb := groupedB_pos; positivity))
        (scalarCeiling_positive M hM).le
    _ ≤ 1 := hs

theorem displacement_implies_original_polydisc (M R rho : ℝ) (hM : 0 ≤ M) (hR : 0 < R)
    (hrho : 0 < rho) (hR8 : rho ≤ R/8) (zeta : ℂ) (hzeta : ‖zeta‖ ≤ rho)
    (p : PhaseSpace) (hz : ‖p.1-zeta‖ < rho/8)
    (hw : ‖p.2-initialValue M R zeta‖ < scalarCeiling M/8) :
    p ∈ polydisc (2*rho) (scalarCeiling M) := by
  have hW := scalarCeiling_positive M hM
  have hi := (div_lt_iff₀ hW).mp (initialValue_scaled_norm M R rho hM hR hR8 zeta hzeta)
  rw [polydisc_mem]
  constructor
  · calc
      ‖p.1‖ = ‖(p.1-zeta)+zeta‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.1-zeta‖+‖zeta‖ := norm_add_le _ _
      _ ≤ 2*rho := by linarith
  · calc
      ‖p.2‖ = ‖(p.2-initialValue M R zeta)+initialValue M R zeta‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.2-initialValue M R zeta‖+‖initialValue M R zeta‖ := norm_add_le _ _
      _ ≤ scalarCeiling M := by linarith

/-- The actual initialized solution has the original quantitative output domain and displacement. -/
theorem actual_original_bounded_characteristics (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ rho T : ℝ, 0 < rho ∧ rho ≤ R/8 ∧ 16*groupedB*rho^2*scalarCeiling M ≤ 1 ∧
      0 < T ∧ ∀ tau zeta : ℂ, ‖tau‖ < T → ‖zeta‖ ≤ rho →
        AnalyticAt ℂ (flow A groupedA groupedB M R) (tau,zeta) ∧
        HasDerivAt (fun t => flow A groupedA groupedB M R (t,zeta))
          (vectorField A groupedA groupedB (flow A groupedA groupedB M R (tau,zeta))) tau ∧
        flow A groupedA groupedB M R (0,zeta) = initialCurve M R zeta ∧
        ‖scaledDisplacement (flow A groupedA groupedB M R) rho (scalarCeiling M) (tau,zeta)‖ < 1/8 ∧
        ‖(flow A groupedA groupedB M R (tau,zeta)).1-zeta‖ < rho/8 ∧
        ‖(flow A groupedA groupedB M R (tau,zeta)).2-initialValue M R zeta‖ < scalarCeiling M/8 ∧
        flow A groupedA groupedB M R (tau,zeta) ∈ polydisc (2*rho) (scalarCeiling M) := by
  obtain ⟨delta,hdelta,hflow⟩ := actual_common_complex_time_flow A groupedA groupedB M R
  have hhalf : delta/2 < delta := by linarith
  let rho := min (originalRadius M R) (delta/2)
  have hrho : 0 < rho := lt_min (original_radius_reserve M R hM hR).1 (by positivity)
  have hrhod : rho ≤ delta/2 := min_le_right _ _
  have hreserve := original_reserve_below M R rho hM hR hrho.le (min_le_left _ _)
  have hf : ContinuousOn (flow A groupedA groupedB M R) (polydisc (delta/2) rho) := by
    intro u hu
    rw [polydisc_mem] at hu
    exact (hflow u.1 u.2 (hu.1.trans_lt hhalf) ((hu.2.trans hrhod).trans_lt hhalf)).1.continuousAt.continuousWithinAt
  obtain ⟨T,hT,hTd,hdisp⟩ := uniform_scaled_displacement
    (flow A groupedA groupedB M R) (delta/2) rho (scalarCeiling M) (by positivity) hf
  refine ⟨rho,T,hrho,hreserve.1,hreserve.2,hT,?_⟩
  intro tau zeta ht hzeta
  rcases hflow tau zeta ((ht.trans_le hTd).trans hhalf) ((hzeta.trans hrhod).trans_lt hhalf) with
    ⟨ha,hd,hi⟩
  have hs := hdisp tau zeta ht hzeta
  have hc := component_displacements (flow A groupedA groupedB M R) rho (scalarCeiling M)
    hrho (scalarCeiling_positive M hM) tau zeta hs
  have hc' : ‖(flow A groupedA groupedB M R (tau,zeta)).1-zeta‖ < rho/8 ∧
      ‖(flow A groupedA groupedB M R (tau,zeta)).2-initialValue M R zeta‖ < scalarCeiling M/8 := by
    simpa only [hi,initialCurve] using hc
  exact ⟨ha,hd,hi,hs,hc'.1,hc'.2,
    displacement_implies_original_polydisc M R rho hM hR hrho hreserve.1 zeta hzeta _ hc'.1 hc'.2⟩

end ProjectiveTwistorEinsteinGerms.CharacteristicBoundedFlow
