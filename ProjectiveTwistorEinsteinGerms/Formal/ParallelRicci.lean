module

public import ProjectiveTwistorEinsteinGerms.Formal.ParallelCurvatureJacobi

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalParallelRicci

open FixedTangent FormalNormalMetric FormalMetricCurvature FormalRadialization
open FormalParallelTransport FormalParallelMetric FormalParallelCurvatureJacobi
open scoped BigOperators Matrix

private theorem sum_swap_pairs {ι S : Type*} [Fintype ι] [CommRing S]
    (F : ι → ι → ι → ι → S) :
    (∑ a : ι, ∑ d : ι, ∑ i : ι, ∑ l : ι, F a d i l) =
      ∑ i : ι, ∑ l : ι, ∑ a : ι, ∑ d : ι, F a d i l := by
  calc
    _ = ∑ a : ι, ∑ i : ι, ∑ d : ι, ∑ l : ι, F a d i l := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ i : ι, ∑ a : ι, ∑ d : ι, ∑ l : ι, F a d i l := Finset.sum_comm
    _ = ∑ i : ι, ∑ a : ι, ∑ l : ι, ∑ d : ι, F a d i l := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

private theorem split_four {ι S : Type*} [Fintype ι] [CommRing S]
    (P : Matrix ι ι S) (T : ι → ι → ι → ι → S) (a b c d : ι) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      (P i a * P j b * P k c * P l d) * T i j k l) =
      ∑ i : ι, ∑ l : ι, (P i a * P l d) *
        (∑ j : ι, ∑ k : ι, (P j b * P k c) * T i j k l) := by
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j : ι, ∑ l : ι, ∑ k : ι,
        (P i a * P j b * P k c * P l d) * T i j k l := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ l : ι, ∑ j : ι, ∑ k : ι,
        (P i a * P j b * P k c * P l d) * T i j k l := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

/-- Contract precisely the first and fourth FULL curvature slots. -/
theorem contract_first_last {ι S : Type*} [Fintype ι] [CommRing S]
    (P E B : Matrix ι ι S) (hB : P * E * P.transpose = B)
    (T : ι → ι → ι → ι → S) (b c : ι) :
    (∑ a : ι, ∑ d : ι, E a d *
      (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (P i a * P j b * P k c * P l d) * T i j k l)) =
      ∑ j : ι, ∑ k : ι, (P j b * P k c) *
        (∑ i : ι, ∑ l : ι, B i l * T i j k l) := by
  have hkernel (i l : ι) : (∑ a : ι, ∑ d : ι, E a d * P i a * P l d) = B i l := by
    calc
      _ = (P * E * P.transpose) i l := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := congrArg (fun M : Matrix ι ι S => M i l) hB
  simp_rw [split_four]
  calc
    _ = ∑ i : ι, ∑ l : ι, (∑ a : ι, ∑ d : ι, E a d * P i a * P l d) *
        (∑ j : ι, ∑ k : ι, (P j b * P k c) * T i j k l) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [sum_swap_pairs]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      rw [sum_swap_pairs]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ i : ι, ∑ l : ι, B i l *
        (∑ j : ι, ∑ k : ι, (P j b * P k c) * T i j k l) := by
      simp_rw [hkernel]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [sum_swap_pairs]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The original raised convention: trace of R(a,b)c in output a. -/
def ricci (g : Metric R) (b c : Index) : Series R :=
  ∑ a : Index, curvature g a b c a

def radialRicci (g : Metric R) : TimeMatrix R := fun b c => radial (ricci g b c)

def radialInverse (g : Metric R) : TimeMatrix R :=
  (radial (R := R)).toRingHom.mapMatrix (inverse g)

theorem ricci_eq_inverse_full (g : Metric R) (hg : IsMarkedMetric g) (b c : Index) :
    ricci g b c = ∑ a : Index, ∑ d : Index, inverse g a d * loweredCurvature g a b c d := by
  unfold ricci loweredCurvature
  apply Finset.sum_congr rfl
  intro a _
  symm
  calc
    _ = ∑ e : Index, (∑ d : Index, inverse g a d * g d e) * curvature g a b c e := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ e : Index, (1 : Metric R) a e * curvature g a b c e := by
      apply Finset.sum_congr rfl
      intro e _
      have h := congrArg (fun M : Metric R => M a e) (inverse_mul_metric g hg.2)
      change (∑ d : Index, inverse g a d * g d e) = _ at h
      rw [h]
    _ = _ := by
      change (∑ e : Index, (if a = e then (1 : Series R) else 0) *
        curvature g a b c e) = curvature g a b c a
      simp

/-- The inverse metric expressed with the SAME constructed parallel frame. -/
theorem transport_eta_transpose (g : Metric R) (hg : IsMarkedMetric g) :
    transport g * etaTime * (transport g).transpose = radialInverse g := by
  let P := transport g
  let Q := reverseTransport g
  let A := radialMetric g
  let E : TimeMatrix R := etaTime
  let B := radialInverse g
  have hPQ : P * Q = 1 := transport_mul_reverse g
  have hGram : P.transpose * A * P = E := transport_preserves_metric g hg
  have hE : E * E = 1 := etaTime_squared
  have hAB : A * B = 1 := by
    change (radial (R := R)).toRingHom.mapMatrix g *
      (radial (R := R)).toRingHom.mapMatrix (inverse g) = 1
    rw [← map_mul, metric_mul_inverse g hg.2, map_one]
  have hPA : P.transpose * A = E * Q := by
    calc
      _ = (P.transpose * A) * (P * Q) := by rw [hPQ, Matrix.mul_one]
      _ = (P.transpose * A * P) * Q := by simp only [Matrix.mul_assoc]
      _ = E * Q := by rw [hGram]
  have hLeft : (P * E * P.transpose) * A = 1 := by
    calc
      _ = P * E * (P.transpose * A) := by simp only [Matrix.mul_assoc]
      _ = P * E * (E * Q) := by rw [hPA]
      _ = P * (E * E) * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE, Matrix.mul_one, hPQ]
  exact left_inv_eq_right_inv hLeft hAB

/-- Parallel FULL Ricci trace is congruence of the actual coordinate Ricci. -/
theorem parallel_ricci_matrix (g : Metric R) (hg : IsMarkedMetric g) (b c : Index) :
    (∑ a : Index, ∑ d : Index, etaTime a d * parallelCurvature g a b c d) =
      ((transport g).transpose * radialRicci g * transport g) b c := by
  simp_rw [parallelCurvature_expansion]
  rw [contract_first_last (transport g) etaTime (radialInverse g)
    (transport_eta_transpose g hg)]
  have hinner (j k : Index) :
      (∑ i : Index, ∑ l : Index, radialInverse g i l * radial (loweredCurvature g i j k l)) =
      radial (ricci g j k) := by
    rw [ricci_eq_inverse_full g hg]
    simp only [map_sum, map_mul]
    rfl
  simp_rw [hinner]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, radialRicci, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Constant parallel Ricci trace forces the original formal Einstein equation.
The reverse frame cancels a congruence, and radial substitution is injective. -/
theorem einstein_of_parallel_trace (g : Metric R) (hg : IsMarkedMetric g) (Λ : R)
    (htrace : ∀ b c : Index,
      (∑ a : Index, ∑ d : Index, etaTime a d * parallelCurvature g a b c d) =
        PowerSeries.C (MvPowerSeries.C (Λ * metricOver R b c))) (b c : Index) :
    ricci g b c = MvPowerSeries.C Λ * g b c := by
  let P := transport g
  let Q := reverseTransport g
  let s : PowerSeries (Series R) := PowerSeries.C (MvPowerSeries.C Λ)
  have hPQ : P * Q = 1 := transport_mul_reverse g
  have htraceM : P.transpose * radialRicci g * P = s • etaTime := by
    funext i j
    change ((transport g).transpose * radialRicci g * transport g) i j =
      s * etaTime i j
    rw [← parallel_ricci_matrix g hg, htrace]
    change PowerSeries.C (MvPowerSeries.C (Λ * metricOver R i j)) =
      PowerSeries.C (MvPowerSeries.C Λ) * PowerSeries.C (MvPowerSeries.C (metricOver R i j))
    simp only [map_mul]
  have hcompare : P.transpose * radialRicci g * P =
      P.transpose * (s • radialMetric g) * P := by
    rw [Matrix.mul_smul, Matrix.smul_mul, transport_preserves_metric g hg]
    exact htraceM
  have hQP : Q.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hcancel (M : TimeMatrix R) : Q.transpose * (P.transpose * M * P) * Q = M := by
    calc
      _ = (Q.transpose * P.transpose) * M * (P * Q) := by
        simp only [Matrix.mul_assoc]
      _ = M := by rw [hQP, hPQ, Matrix.one_mul, Matrix.mul_one]
  have hR : radialRicci g = s • radialMetric g := by
    calc
      _ = Q.transpose * (P.transpose * radialRicci g * P) * Q := (hcancel _).symm
      _ = Q.transpose * (P.transpose * (s • radialMetric g) * P) * Q := by rw [hcompare]
      _ = _ := hcancel _
  apply radial_injective
  rw [map_mul, radial_C]
  exact congrArg (fun M : TimeMatrix R => M b c) hR

end ProjectiveTwistorEinsteinGerms.FormalParallelRicci
