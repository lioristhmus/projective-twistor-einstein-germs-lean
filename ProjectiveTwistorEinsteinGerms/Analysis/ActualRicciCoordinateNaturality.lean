module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualFullJetCoordinateNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.ParallelRicci

/-!
# Actual Ricci and Einstein transport through an actual analytic coordinate map

The ordinary inverse removes the original first/fourth FULL curvature slots.
The genuine Jacobian and Hessian-dependent LC transformation are inherited from
the already proved actual curvature law. No Ricci transformation witness is input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRicciCoordinateNaturality

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped BigOperators Topology

theorem inverse_metric_transport (χ : Point → Point) (g : MetricField) (x : Point)
    (hd : (pullback χ g x).det ≠ 0) :
    jacobian χ x * (pullback χ g x)⁻¹ * (jacobian χ x).transpose = (g (χ x))⁻¹ := by
  let J := jacobian χ x
  let G := g (χ x)
  let H := pullback χ g x
  have hJ := (ActualLCTransformation.pullback_det_factors χ g x hd).1
  have hG := (ActualLCTransformation.pullback_det_factors χ g x hd).2
  have hT : (J.transpose)⁻¹ * J.transpose = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa only [Matrix.det_transpose] using hJ))
  have hH : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  have hright : G * (J * H⁻¹ * J.transpose) = 1 := by
    calc
      _ = ((J.transpose)⁻¹ * J.transpose) * (G * J * H⁻¹) * J.transpose := by
        rw [hT]
        noncomm_ring
      _ = (J.transpose)⁻¹ * (H * H⁻¹) * J.transpose := by
        change _ = (J.transpose)⁻¹ * ((J.transpose * G * J) * H⁻¹) * J.transpose
        noncomm_ring
      _ = 1 := by rw [hH, Matrix.mul_one]; exact hT
  exact (left_inv_eq_right_inv
    (Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG)) hright).symm

theorem full_curvature_four (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in nhds (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (a b c d : Index) :
    curvature (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b c d =
      ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        (jacobian χ x i a * jacobian χ x j b * jacobian χ x k c * jacobian χ x l d) *
          curvature g (ordinaryMetricInverse g) (χ x) i j k l := by
  simpa only [Finset.mul_sum, mul_assoc] using
    ActualDoubleCovariantNaturality.full_curvature_formula χ g x hχ hg hs hd a b c d

theorem ricci_pullback (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in nhds (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (b c : Index) :
    WaveMetricGeometry.ricci (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x b c =
      ∑ j : Index, ∑ k : Index, (jacobian χ x j b * jacobian χ x k c) *
        WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (χ x) j k := by
  unfold WaveMetricGeometry.ricci
  simp_rw [full_curvature_four χ g x hχ hg hs hd]
  exact FormalParallelRicci.contract_first_last (jacobian χ x) (pullback χ g x)⁻¹
    (g (χ x))⁻¹ (inverse_metric_transport χ g x hd)
    (curvature g (ordinaryMetricInverse g) (χ x)) b c

theorem pullback_entry (χ : Point → Point) (g : MetricField) (x : Point) (b c : Index) :
    pullback χ g x b c = ∑ j : Index, ∑ k : Index,
      (jacobian χ x j b * g (χ x) j k) * jacobian χ x k c := by
  change ((jacobian χ x).transpose * g (χ x) * jacobian χ x) b c = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- The SAME scalar multiplies the SAME actual pulled-back metric. -/
theorem einstein_pullback (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x) (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in nhds (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (Λ : ℂ)
    (hE : ∀ j k, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) (χ x) j k =
      Λ * g (χ x) j k) (b c : Index) :
    WaveMetricGeometry.ricci (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x b c =
      Λ * pullback χ g x b c := by
  rw [ricci_pullback χ g x hχ hg hs hd b c, pullback_entry]
  simp_rw [hE]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end ProjectiveTwistorEinsteinGerms.ActualRicciCoordinateNaturality
