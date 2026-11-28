module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticRadialLift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc

/-!
# The actual bounded primitive on continuous paths

The segment is the same [0,1] used by the joint analytic radial lift. The
primitive is the ordinary interval integral of the clamped continuous path.
Both scalar actions are the existing compatible actions; the original Pi
norms are not replaced. This constructs the operator, not an ODE witness.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.VolterraPrimitive

open AnalyticRadialLift
open scoped Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [CompleteSpace F]

def primitive (f : C(Segment, F)) : C(Segment, F) := by
  let g : ℝ → F := Set.IccExtend (show (0 : ℝ) ≤ 1 from zero_le_one) f
  have hg : Continuous g := f.continuous.Icc_extend'
  exact ⟨fun s => ∫ t in (0 : ℝ)..(s : ℝ), g t,
    (intervalIntegral.differentiable_integral_of_continuous hg).continuous.comp
      continuous_subtype_val⟩

omit [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] in
theorem primitive_apply (f : C(Segment, F)) (s : Segment) :
    primitive f s = ∫ t in (0 : ℝ)..(s : ℝ),
      f (Set.projIcc (0 : ℝ) 1 zero_le_one t) := rfl

omit [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] in
theorem norm_primitive_le (f : C(Segment, F)) : ‖primitive f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro s
  change ‖∫ t in (0 : ℝ)..(s : ℝ), Set.IccExtend zero_le_one f t‖ ≤ ‖f‖
  calc
    _ ≤ ‖f‖ * |(s : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (by
        intro t _
        exact f.norm_coe_le_norm (Set.projIcc (0 : ℝ) 1 zero_le_one t))
    _ ≤ ‖f‖ := by
      rw [sub_zero, abs_of_nonneg s.property.1]
      exact mul_le_of_le_one_right (norm_nonneg f) s.property.2

def primitiveLinear : C(Segment, F) →ₗ[ℂ] C(Segment, F) where
  toFun := primitive
  map_add' f g := by
    ext s
    change (∫ t in (0 : ℝ)..(s : ℝ),
      f (Set.projIcc (0 : ℝ) 1 zero_le_one t) +
        g (Set.projIcc (0 : ℝ) 1 zero_le_one t)) = _
    exact intervalIntegral.integral_add
      (f.continuous.Icc_extend'.intervalIntegrable _ _)
      (g.continuous.Icc_extend'.intervalIntegrable _ _)
  map_smul' c f := by
    ext s
    change (∫ t in (0 : ℝ)..(s : ℝ),
      c • f (Set.projIcc (0 : ℝ) 1 zero_le_one t)) = _
    exact intervalIntegral.integral_smul c _

def primitiveCLM : C(Segment, F) →L[ℂ] C(Segment, F) := by
  let L : C(Segment, F) →ₗ[ℂ] C(Segment, F) := primitiveLinear
  have hL : ∀ f : C(Segment, F), ‖L f‖ ≤ 1 * ‖f‖ := by
    intro f
    change ‖primitive f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using norm_primitive_le f
  exact LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ)
    (E := C(Segment, F)) (F := C(Segment, F)) (σ := RingHom.id ℂ) L 1 hL

theorem primitiveCLM_apply (f : C(Segment, F)) : primitiveCLM f = primitive f := rfl

theorem norm_primitiveCLM_le : ‖(primitiveCLM : C(Segment, F) →L[ℂ] C(Segment, F))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul, primitiveCLM_apply] using norm_primitive_le f

omit [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] in
theorem primitive_zero_value (f : C(Segment, F)) :
    primitive f ⟨0, le_rfl, zero_le_one⟩ = 0 := by
  change (∫ t in (0 : ℝ)..0, Set.IccExtend zero_le_one f t) = 0
  exact intervalIntegral.integral_same

omit [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] in
theorem hasDerivAt_extended (f : C(Segment, F)) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, Set.IccExtend zero_le_one f t)
      (Set.IccExtend zero_le_one f s) s := by
  have hg : Continuous (Set.IccExtend (show (0 : ℝ) ≤ 1 from zero_le_one) f) :=
    f.continuous.Icc_extend'
  exact intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

end ProjectiveTwistorEinsteinGerms.VolterraPrimitive
