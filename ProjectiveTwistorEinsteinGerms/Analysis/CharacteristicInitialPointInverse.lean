module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicBoundedFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicInitialPointInverse

open Set Filter Metric ActualScalarCharacteristicField CharacteristicInitializedFlow
open scoped Topology

/-- The actual time and spatial characteristic map;this is different from the phase chart Psi. -/
def coordinateMap (A a b M R : ℝ) (u : PhaseSpace) : PhaseSpace :=
  (u.1,(flow A a b M R u).1)

theorem coordinateMap_analyticAt_zero (A a b M R : ℝ) :
    AnalyticAt ℂ (coordinateMap A a b M R) ((0,0) : PhaseSpace) :=
  analyticAt_fst.prod (analyticAt_fst.comp (flow_analyticAt_zero A a b M R))

theorem initial_spatial_identity (A a b M R : ℝ) :
    (fun zeta : ℂ => (flow A a b M R (0,zeta)).1) =ᶠ[𝓝 0] id := by
  obtain ⟨delta,hdelta,hflow⟩ := actual_common_complex_time_flow A a b M R
  filter_upwards [ball_mem_nhds (0 : ℂ) hdelta] with zeta hzeta
  have hi := (hflow 0 zeta (by simpa using hdelta) (by simpa using hzeta)).2.2
  exact congrArg Prod.fst hi

theorem coordinateMap_zero (A a b M R : ℝ) : coordinateMap A a b M R (0,0) = (0,0) := by
  apply Prod.ext
  · rfl
  · exact (initial_spatial_identity A a b M R).self_of_nhds

theorem spatial_derivative_at_zero (A a b M R : ℝ) :
    fderiv ℂ (fun u : PhaseSpace => (flow A a b M R u).1) (0,0) (0,1) = 1 := by
  have hf := (analyticAt_fst.comp (flow_analyticAt_zero A a b M R)).differentiableAt.hasFDerivAt
  have hc := hf.comp (0 : ℂ) (hasFDerivAt_prodMk_right (0 : ℂ) (0 : ℂ))
  have hid := (hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).congr_of_eventuallyEq
    (initial_spatial_identity A a b M R)
  have heq := hc.unique hid
  have hv := congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) heq
  simpa [Function.comp_def] using! hv

/-- The actual differential is a triangular equivalence;its time coefficient need not be divided out. -/
def coordinateDifferential (A a b M R : ℝ) : PhaseSpace ≃L[ℂ] PhaseSpace :=
  (ContinuousLinearEquiv.refl ℂ ℂ).skewProd (ContinuousLinearEquiv.refl ℂ ℂ)
    ((fderiv ℂ (fun u : PhaseSpace => (flow A a b M R u).1) (0,0) (1,0)) •
      ContinuousLinearMap.id ℂ ℂ)

theorem hasFDerivAt_coordinateMap (A a b M R : ℝ) :
    HasFDerivAt (coordinateMap A a b M R)
      (coordinateDifferential A a b M R : PhaseSpace →L[ℂ] PhaseSpace) (0,0) := by
  let L := fderiv ℂ (fun u : PhaseSpace => (flow A a b M R u).1) (0,0)
  have hcol : L (0,1) = 1 := spatial_derivative_at_zero A a b M R
  have heq : (coordinateDifferential A a b M R : PhaseSpace →L[ℂ] PhaseSpace) =
      (ContinuousLinearMap.fst ℂ ℂ ℂ).prod L := by
    apply ContinuousLinearMap.ext
    intro u
    apply Prod.ext
    · rfl
    · change u.2+L (1,0)*u.1 = L u
      have hu : u = u.1 • ((1,0) : PhaseSpace)+u.2 • ((0,1) : PhaseSpace) := by
        ext <;> simp
      conv_rhs => rw [hu,map_add,map_smul,map_smul,hcol]
      simp only [smul_eq_mul,mul_one]
      ring
  rw [heq]
  exact (hasFDerivAt_fst).prodMk
    (analyticAt_fst.comp (flow_analyticAt_zero A a b M R)).differentiableAt.hasFDerivAt

theorem hasStrictFDerivAt_coordinateMap (A a b M R : ℝ) :
    HasStrictFDerivAt (coordinateMap A a b M R)
      (coordinateDifferential A a b M R : PhaseSpace →L[ℂ] PhaseSpace) (0,0) := by
  have h := (coordinateMap_analyticAt_zero A a b M R).hasStrictFDerivAt
  rw [(hasFDerivAt_coordinateMap A a b M R).fderiv] at h
  exact h

def chart (A a b M R : ℝ) : OpenPartialHomeomorph PhaseSpace PhaseSpace :=
  (hasStrictFDerivAt_coordinateMap A a b M R).toOpenPartialHomeomorph
    (f' := coordinateDifferential A a b M R) (coordinateMap A a b M R)

def inverse (A a b M R : ℝ) : PhaseSpace → PhaseSpace := (chart A a b M R).symm

def initialPoint (A a b M R : ℝ) (u : PhaseSpace) : ℂ := (inverse A a b M R u).2

theorem chart_apply (A a b M R : ℝ) (u : PhaseSpace) :
    chart A a b M R u = coordinateMap A a b M R u := rfl

theorem zero_mem_source (A a b M R : ℝ) : ((0,0) : PhaseSpace) ∈ (chart A a b M R).source :=
  (hasStrictFDerivAt_coordinateMap A a b M R).mem_toOpenPartialHomeomorph_source
    (f' := coordinateDifferential A a b M R)

theorem zero_mem_target (A a b M R : ℝ) : ((0,0) : PhaseSpace) ∈ (chart A a b M R).target := by
  simpa only [chart_apply,coordinateMap_zero] using
    (chart A a b M R).map_source (zero_mem_source A a b M R)

theorem inverse_coordinateMap (A a b M R : ℝ) (u : PhaseSpace)
    (hu : u ∈ (chart A a b M R).source) :
    inverse A a b M R (coordinateMap A a b M R u) = u := by
  simpa only [chart_apply,inverse] using (chart A a b M R).left_inv hu

theorem coordinateMap_inverse (A a b M R : ℝ) (u : PhaseSpace)
    (hu : u ∈ (chart A a b M R).target) :
    coordinateMap A a b M R (inverse A a b M R u) = u := by
  simpa only [chart_apply,inverse] using (chart A a b M R).right_inv hu

theorem inverse_zero (A a b M R : ℝ) : inverse A a b M R (0,0) = (0,0) := by
  simpa only [coordinateMap_zero] using
    inverse_coordinateMap A a b M R (0,0) (zero_mem_source A a b M R)

theorem inverse_analyticAt_zero (A a b M R : ℝ) :
    AnalyticAt ℂ (inverse A a b M R) ((0,0) : PhaseSpace) := by
  have h := (chart A a b M R).analyticAt_symm' (i := coordinateDifferential A a b M R)
    (zero_mem_source A a b M R) (coordinateMap_analyticAt_zero A a b M R)
    (hasFDerivAt_coordinateMap A a b M R).fderiv
  simpa only [chart_apply,coordinateMap_zero,inverse] using h

theorem inverse_preserves_time (A a b M R : ℝ) (u : PhaseSpace)
    (hu : u ∈ (chart A a b M R).target) : (inverse A a b M R u).1 = u.1 := by
  have h := congrArg (fun p : PhaseSpace => p.1) (coordinateMap_inverse A a b M R u hu)
  exact h

theorem actual_initial_point_right_inverse (A a b M R : ℝ) (tau z : ℂ)
    (hu : ((tau,z) : PhaseSpace) ∈ (chart A a b M R).target) :
    (flow A a b M R (tau,initialPoint A a b M R (tau,z))).1 = z := by
  have hi := coordinateMap_inverse A a b M R (tau,z) hu
  have ht := inverse_preserves_time A a b M R (tau,z) hu
  have hp : inverse A a b M R (tau,z) = (tau,initialPoint A a b M R (tau,z)) := by
    apply Prod.ext
    · exact ht
    · rfl
  simpa only [coordinateMap,hp] using congrArg Prod.snd hi

theorem actual_initial_point_unique_in_source (A a b M R : ℝ) (tau z zeta : ℂ)
    (hzeta : ((tau,zeta) : PhaseSpace) ∈ (chart A a b M R).source)
    (hroot : (flow A a b M R (tau,zeta)).1 = z) :
    zeta = initialPoint A a b M R (tau,z) := by
  have he : coordinateMap A a b M R (tau,zeta) = (tau,z) := Prod.ext rfl hroot
  have hi := inverse_coordinateMap A a b M R (tau,zeta) hzeta
  rw [he] at hi
  exact (congrArg Prod.snd hi).symm

end ProjectiveTwistorEinsteinGerms.CharacteristicInitialPointInverse
