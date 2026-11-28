module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticVolterraPath
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The real segment derivative of the actual inverse-defined Volterra solution

The ordinary primitive uses the same clamped continuous integrand. It agrees
with the actual solution on the closed original segment, including both
endpoints. The plus sign in the original equation gives the negative
coefficient in the derivative. No differential-equation witness is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.VolterraPathDerivative

open AnalyticRadialLift AnalyticVolterraPath Set
open scoped Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [CompleteSpace F]

theorem solution_hasDerivWithinAt (A : C(Segment, F →L[ℂ] F)) (z : ℂ) (v : F)
    (h : ‖operator A z‖ < 1) (s : Segment) :
    HasDerivWithinAt
      (fun u : ℝ => solution A z v (projIcc (0 : ℝ) 1 zero_le_one u))
      ((-z) • (A s (solution A z v s))) (Icc (0 : ℝ) 1) (s : ℝ) := by
  let G : C(Segment, F) := ContinuousPathOperator.applyPath A (solution A z v)
  let H : ℝ → F := IccExtend zero_le_one G
  have hH : Continuous H := G.continuous.Icc_extend'
  have hHs : H (s : ℝ) = A s (solution A z v s) := by
    dsimp only [H]
    rw [IccExtend_of_mem zero_le_one G s.property]
    rfl
  have hEq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      solution A z v (projIcc (0 : ℝ) 1 zero_le_one u) =
        v - z • (∫ t in (0 : ℝ)..u, H t) := by
    rw [projIcc_of_mem zero_le_one hu]
    have he := solution_integral_equation A z v h ⟨u, hu⟩
    change solution A z v ⟨u, hu⟩ + z • (∫ t in (0 : ℝ)..u, H t) = v at he
    exact eq_sub_iff_add_eq.mpr he
  have hp := (hH.integral_hasStrictDerivAt (0 : ℝ) (s : ℝ)).hasDerivAt
  have hd := HasDerivAt.const_sub v (HasDerivAt.const_smul z hp)
  change HasDerivAt (fun u : ℝ => v - z • (∫ t in (0 : ℝ)..u, H t))
    (-(z • H (s : ℝ))) (s : ℝ) at hd
  have hd' : HasDerivAt (fun u : ℝ => v - z • (∫ t in (0 : ℝ)..u, H t))
      ((-z) • (A s (solution A z v s))) (s : ℝ) := by
    simpa only [hHs, neg_smul] using hd
  exact hd'.hasDerivWithinAt.congr_of_mem hEq s.property

end ProjectiveTwistorEinsteinGerms.VolterraPathDerivative
