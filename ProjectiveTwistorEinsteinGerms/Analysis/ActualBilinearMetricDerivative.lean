module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameOperations
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualBilinearMetricDerivative

open FixedTangent PlaneWaves MetricFrameOperations SpinConnectionAlgebra Matrix
open scoped BigOperators

/-- The original bilinear metric pairing as an actual bounded bilinear map. -/
def pairCLM (M : Matrix Index Index ℂ) : Point →L[ℂ] Point →L[ℂ] ℂ :=
  ∑ a : Index, ∑ b : Index, (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).smulRight
    ((M a b) • (ContinuousLinearMap.proj b : Point →L[ℂ] ℂ))

theorem pairCLM_apply (M : Matrix Index Index ℂ) (u v : Point) :
    pairCLM M u v = pair M u v := by
  simp [pairCLM, pair]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pair_add_left (M : Matrix Index Index ℂ) (u v w : Point) :
    pair M (u + v) w = pair M u w + pair M v w := by
  simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem pair_add_right (M : Matrix Index Index ℂ) (u v w : Point) :
    pair M u (v + w) = pair M u v + pair M u w := by
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pair_neg_left (M : Matrix Index Index ℂ) (u v : Point) :
    pair M (-u) v = -pair M u v := by
  simp only [pair, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

theorem pair_neg_right (M : Matrix Index Index ℂ) (u v : Point) :
    pair M u (-v) = -pair M u v := by
  simp only [pair, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem fderiv_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Matrix Index Index ℂ) (f g : E → Point) (x w : E)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    fderiv ℂ (fun y => pair M (f y) (g y)) x w =
      pair M (fderiv ℂ f x w) (g x) + pair M (f x) (fderiv ℂ g x w) := by
  have he := congrArg (fun L : E →L[ℂ] ℂ => L w)
    ((pairCLM M).fderiv_of_bilinear hf hg)
  simpa [pairCLM_apply, add_comm] using he

theorem pair_eq_dot (M : Matrix Index Index ℂ) (u v : Point) :
    pair M u v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Eta-skewness of the SAME matrix action preserves the original pairing. -/
theorem eta_skew_pair (B : Matrix Index Index ℂ) (hB : EtaSkew B) (u v : Point) :
    pair metric (B *ᵥ u) v + pair metric u (B *ᵥ v) = 0 := by
  have hM : B.transpose * metric + metric * B = 0 := by
    ext i j
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, mul_comm] using hB i j
  simp only [pair_eq_dot]
  have hleft : (B *ᵥ u) ⬝ᵥ (metric *ᵥ v) = u ⬝ᵥ ((B.transpose * metric) *ᵥ v) := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [hleft, Matrix.mulVec_mulVec, ← dotProduct_add, ← Matrix.add_mulVec, hM,
    Matrix.zero_mulVec, dotProduct_zero]

end ProjectiveTwistorEinsteinGerms.ActualBilinearMetricDerivative
