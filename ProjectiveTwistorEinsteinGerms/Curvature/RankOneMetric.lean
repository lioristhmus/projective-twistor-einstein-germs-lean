module

public import ProjectiveTwistorEinsteinGerms.Analysis.PlaneWaves

/-!
# Actual two-sided inverse of a null rank-one metric perturbation

The inverse is constructed by a square-zero endomorphism. The source's spin
polarizations discharge nullness. This is not a nonlinear superposition claim.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.RankOneMetric

open FixedTangent PlaneWaves
open scoped BigOperators Matrix

def raised (p : Covector) : Covector := metricInverse *ᵥ p

def nullEndomorphism (p : Covector) : Matrix Index Index ℂ :=
  Matrix.vecMulVec (raised p) p

theorem dot_raised (p : Covector) : p ⬝ᵥ raised p = pairing p p := by
  simp only [raised, dotProduct, Matrix.mulVec, pairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem nullEndomorphism_sq (p : Covector) (hp : pairing p p = 0) :
    nullEndomorphism p * nullEndomorphism p = 0 := by
  unfold nullEndomorphism
  rw [Matrix.vecMulVec_mul_vecMulVec, dot_raised, hp]
  simp

theorem metric_mul_nullEndomorphism (p : Covector) :
    FixedTangent.metric * nullEndomorphism p = Matrix.vecMulVec p p := by
  unfold nullEndomorphism raised
  rw [Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, metricInverse_eq_metric,
    metric_mul_self, Matrix.one_mulVec]

def deformed (t : ℂ) (p : Covector) : Matrix Index Index ℂ :=
  FixedTangent.metric * (1 + t • nullEndomorphism p)

def inverse (t : ℂ) (p : Covector) : Matrix Index Index ℂ :=
  (1 - t • nullEndomorphism p) * metricInverse

theorem deformed_eq (t : ℂ) (p : Covector) :
    deformed t p = FixedTangent.metric + t • Matrix.vecMulVec p p := by
  simp only [deformed, mul_add, mul_one, mul_smul_comm, metric_mul_nullEndomorphism]

theorem deformed_inverse (t : ℂ) (p : Covector) (hp : pairing p p = 0) :
    deformed t p * inverse t p = 1 ∧ inverse t p * deformed t p = 1 := by
  have hsq : (t • nullEndomorphism p) * (t • nullEndomorphism p) = 0 := by
    rw [smul_mul_smul_comm, nullEndomorphism_sq p hp, smul_zero]
  have hpm : (1 + t • nullEndomorphism p) * (1 - t • nullEndomorphism p) = 1 := by
    simp only [add_mul, one_mul, mul_sub, mul_one, hsq]
    abel
  have hmp : (1 - t • nullEndomorphism p) * (1 + t • nullEndomorphism p) = 1 := by
    simp only [sub_mul, one_mul, mul_add, mul_one, hsq]
    abel
  have hη : FixedTangent.metric * metricInverse = 1 := by
    rw [metricInverse_eq_metric, metric_mul_self]
  have hη' : metricInverse * FixedTangent.metric = 1 := by
    rw [metricInverse_eq_metric, metric_mul_self]
  constructor
  · unfold deformed inverse
    calc
      _ = FixedTangent.metric *
          ((1 + t • nullEndomorphism p) * (1 - t • nullEndomorphism p)) * metricInverse := by
            simp only [mul_assoc]
      _ = 1 := by rw [hpm, mul_one, hη]
  · unfold deformed inverse
    calc
      _ = (1 - t • nullEndomorphism p) * (metricInverse * FixedTangent.metric) *
          (1 + t • nullEndomorphism p) := by simp only [mul_assoc]
      _ = 1 := by rw [hη', mul_one, hmp]

def waveMetric (s amplitude : ℂ) (τ : ℝ) (k p : Covector) : Point → Matrix Index Index ℂ :=
  fun x => deformed (s * amplitude * Complex.exp (Complex.I * (τ : ℂ) * phase k x)) p

def waveInverse (s amplitude : ℂ) (τ : ℝ) (k p : Covector) : Point → Matrix Index Index ℂ :=
  fun x => inverse (s * amplitude * Complex.exp (Complex.I * (τ : ℂ) * phase k x)) p

theorem waveMetric_eq (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (a b : Index) :
    waveMetric s amplitude τ k p x a b = FixedTangent.metric a b + s * wave amplitude τ k p x a b := by
  simp only [waveMetric, deformed_eq, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, wave]
  ring

theorem spin_waveMetric_inverse (s amplitude : ℂ) (τ : ℝ) (k : Covector)
    (κ μ : SpinIndex → ℂ) (x : Point) :
    waveMetric s amplitude τ k (spinCovector κ μ) x *
        waveInverse s amplitude τ k (spinCovector κ μ) x = 1 ∧
      waveInverse s amplitude τ k (spinCovector κ μ) x *
        waveMetric s amplitude τ k (spinCovector κ μ) x = 1 :=
  deformed_inverse _ _ (spin_null κ μ)

end ProjectiveTwistorEinsteinGerms.RankOneMetric
