module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraPath

/-!
# Reparameterization of the actual inverse-defined Volterra path

The coefficient and path are composed with multiplication on the original
real segment. The actual interval-integral substitution includes scale zero.
The initial vector is fixed, and uniqueness is the existing inverse-derived
uniqueness theorem. The equation retains its original plus sign.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.VolterraPathReparameterization

open AnalyticRadialLift AnalyticVolterraPath Set
open scoped Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F]

def rescale (s : Segment) : C(Segment, Segment) :=
  ⟨fun t => ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1, by
      calc
        (s : ℝ) * (t : ℝ) ≤ 1 * (t : ℝ) :=
          mul_le_mul_of_nonneg_right s.property.2 t.property.1
        _ = (t : ℝ) := one_mul _
        _ ≤ 1 := t.property.2⟩,
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩

/-- Clamp and rescaling commute only on the original real segment. -/
theorem projIcc_rescale_of_mem (s : Segment) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) * u) =
      rescale s (projIcc (0 : ℝ) 1 zero_le_one u) := by
  have hsu : (s : ℝ) * u ∈ Icc (0 : ℝ) 1 :=
    (rescale s ⟨u, hu⟩).property
  rw [projIcc_of_mem zero_le_one hsu, projIcc_of_mem zero_le_one hu]
  rfl

/-- The actual operator commutes with path rescaling and the corresponding parameter change. -/
theorem operator_rescale (A : C(Segment, F →L[ℂ] F)) (z : ℂ)
    (f : Path F) (s t : Segment) :
    operator (A.comp (rescale s)) (((s : ℝ) : ℂ) * z)
      (f.comp (rescale s)) t = operator A z f (rescale s t) := by
  let H : ℝ → F := fun u => A (projIcc (0 : ℝ) 1 zero_le_one u)
    (f (projIcc (0 : ℝ) 1 zero_le_one u))
  have hint : (∫ u in (0 : ℝ)..(t : ℝ),
      A (rescale s (projIcc (0 : ℝ) 1 zero_le_one u))
        (f (rescale s (projIcc (0 : ℝ) 1 zero_le_one u)))) =
      ∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hut : u ∈ Icc (0 : ℝ) (t : ℝ) := by
      simpa only [uIcc_of_le t.property.1] using hu
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hut.1, hut.2.trans t.property.2⟩
    dsimp only [H]
    simp only [projIcc_rescale_of_mem s u hu']
  have hchange : (s : ℝ) • (∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u)) =
      ∫ u in (0 : ℝ)..((s : ℝ) * (t : ℝ)), H u := by
    simpa only [mul_zero] using
      intervalIntegral.smul_integral_comp_mul_left H (s : ℝ) (a := 0) (b := (t : ℝ))
  have hreal (v : F) : ((s : ℝ) : ℂ) • v = (s : ℝ) • v :=
    IsScalarTower.algebraMap_smul ℂ (s : ℝ) v
  simp only [operator_apply]
  change (((s : ℝ) : ℂ) * z) • (∫ u in (0 : ℝ)..(t : ℝ),
      A (rescale s (projIcc (0 : ℝ) 1 zero_le_one u))
        (f (rescale s (projIcc (0 : ℝ) 1 zero_le_one u)))) =
      z • ∫ u in (0 : ℝ)..((s : ℝ) * (t : ℝ)), H u
  rw [hint]
  calc
    (((s : ℝ) : ℂ) * z) • (∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u)) =
        z • (((s : ℝ) : ℂ) • (∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u))) := by
      rw [smul_smul, mul_comm]
    _ = z • ((s : ℝ) • (∫ u in (0 : ℝ)..(t : ℝ), H ((s : ℝ) * u))) := by
      rw [hreal]
    _ = z • ∫ u in (0 : ℝ)..((s : ℝ) * (t : ℝ)), H u := congrArg (fun v : F => z • v) hchange

theorem solution_rescaled_equation (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (h : ‖operator A z‖ < 1) (s : Segment) :
    (solution A z v).comp (rescale s) +
      operator (A.comp (rescale s)) (((s : ℝ) : ℂ) * z)
        ((solution A z v).comp (rescale s)) = ContinuousMap.const Segment v := by
  ext t
  change solution A z v (rescale s t) +
    operator (A.comp (rescale s)) (((s : ℝ) : ℂ) * z)
      ((solution A z v).comp (rescale s)) t = v
  rw [operator_rescale]
  have he := congrArg (fun f : Path F => f (rescale s t)) (solution_add_operator A z v h)
  simpa only [ContinuousMap.add_apply, ContinuousMap.const_apply] using he

/-- Both paths are the actual inverse-defined solution, including at scale zero. -/
theorem solution_reparameterization (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (h : ‖operator A z‖ < 1) (s : Segment)
    (hs : ‖operator (A.comp (rescale s)) (((s : ℝ) : ℂ) * z)‖ < 1) (t : Segment) :
    solution (A.comp (rescale s)) (((s : ℝ) : ℂ) * z) v t =
      solution A z v (rescale s t) := by
  have he := solution_unique (A.comp (rescale s)) (((s : ℝ) : ℂ) * z) v hs
    ((solution A z v).comp (rescale s)) (solution_rescaled_equation A z v h s)
  exact congrArg (fun f : Path F => f t) he.symm

end ProjectiveTwistorEinsteinGerms.VolterraPathReparameterization
