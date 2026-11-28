module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalCartanPullback

/-!
# Actual complex bilinear metric pairing and its derivative

The pairing is the existing finite coordinate sum, with no conjugation. Its
continuous bilinear realization supplies genuine Frechet product rules.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalMetricPairCalculus

open FixedTangent PlaneWaves SpinConnectionAlgebra MetricFrameOperations
open ActualGroupedAnalyticRecordSpace OriginalNativeCartanChart OriginalNativeCartanForms
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalCartanPullback
open scoped Topology BigOperators

def constantPair (M : Matrix Index Index ℂ) : Point →L[ℂ] Point →L[ℂ] ℂ :=
  ∑ a : Index, ∑ b : Index, M a b •
    (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).smulRight
      (ContinuousLinearMap.proj b : Point →L[ℂ] ℂ)

theorem constantPair_apply (M : Matrix Index Index ℂ) (u v : Point) :
    constantPair M u v = pair M u v := by
  simp [constantPair, pair, mul_comm, mul_left_comm]

theorem pair_single_single (M : Matrix Index Index ℂ) (a b : Index) :
    pair M (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) = M a b := by
  simp [pair, Pi.single_apply]

theorem pair_single_left (M : Matrix Index Index ℂ) (a : Index) (v : Point) :
    pair M (Pi.single a (1 : ℂ)) v = ∑ b : Index, M a b * v b := by
  simp [pair, Pi.single_apply]

theorem pair_single_right (M : Matrix Index Index ℂ) (v : Point) (b : Index) :
    pair M v (Pi.single b (1 : ℂ)) = ∑ a : Index, M a b * v a := by
  simp [pair, Pi.single_apply]

theorem pair_add_left (M : Matrix Index Index ℂ) (u v w : Point) :
    pair M (u + v) w = pair M u w + pair M v w := by
  simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem pair_add_right (M : Matrix Index Index ℂ) (u v w : Point) :
    pair M u (v + w) = pair M u v + pair M u w := by
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem point_coordinate_expansion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : Point →L[ℂ] F) (v : Point) : L v = ∑ a : Index, v a • L (Pi.single a (1 : ℂ)) := by
  have hv : v = ∑ a : Index, v a • Pi.single a (1 : ℂ) := by
    funext b
    simp [Pi.single_apply]
  calc
    L v = L (∑ a : Index, v a • Pi.single a (1 : ℂ)) := congrArg L hv
    _ = _ := by simp only [map_sum, map_smul]

theorem bilinear_eq_of_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (B D : Point →L[ℂ] Point →L[ℂ] F)
    (h : ∀ a b : Index, B (Pi.single a 1) (Pi.single b 1) = D (Pi.single a 1) (Pi.single b 1)) :
    B = D := by
  have hb (a : Index) : B (Pi.single a 1) = D (Pi.single a 1) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [point_coordinate_expansion (B (Pi.single a 1)) v,
      point_coordinate_expansion (D (Pi.single a 1)) v]
    simp_rw [h a]
  apply ContinuousLinearMap.ext
  intro u
  rw [point_coordinate_expansion B u, point_coordinate_expansion D u]
  simp_rw [hb]

def matrixCLM (B : Matrix Index Index ℂ) : Point →L[ℂ] Point :=
  (Matrix.toLin' B : Point →ₗ[ℂ] Point).toContinuousLinearMap

def skewPair (B : Matrix Index Index ℂ) : Point →L[ℂ] Point →L[ℂ] ℂ :=
  (constantPair FixedTangent.metric).comp (matrixCLM B) +
    ((ContinuousLinearMap.compL ℂ Point Point ℂ).flip (matrixCLM B)).comp
      (constantPair FixedTangent.metric)

theorem skewPair_apply (B : Matrix Index Index ℂ) (u v : Point) : skewPair B u v =
    pair FixedTangent.metric (B.mulVec u) v + pair FixedTangent.metric u (B.mulVec v) := by
  change constantPair FixedTangent.metric (matrixCLM B u) v +
    constantPair FixedTangent.metric u (matrixCLM B v) = _
  rw [constantPair_apply, constantPair_apply]
  rfl

theorem etaSkew_pair (B : Matrix Index Index ℂ) (hB : EtaSkew B) (u v : Point) :
    pair FixedTangent.metric (B.mulVec u) v + pair FixedTangent.metric u (B.mulVec v) = 0 := by
  have hz : skewPair B = 0 := by
    apply bilinear_eq_of_basis
    intro a b
    rw [skewPair_apply]
    simpa [pair, Pi.single_apply, Matrix.mulVec_single_one] using hB a b
  have hh := congrArg (fun D : Point →L[ℂ] Point →L[ℂ] ℂ => D u v) hz
  simpa only [skewPair_apply, zero_apply] using hh

def pulledPair (M : Matrix Index Index ℂ) (T : Point →L[ℂ] Point) :
    Point →L[ℂ] Point →L[ℂ] ℂ :=
  ((ContinuousLinearMap.compL ℂ Point Point ℂ).flip T).comp ((constantPair M).comp T)

theorem pulledPair_apply (M : Matrix Index Index ℂ) (T : Point →L[ℂ] Point) (u v : Point) :
    pulledPair M T u v = pair M (T u) (T v) := constantPair_apply M (T u) (T v)

variable {A R N : ℝ} {X₀ : Record R}

theorem metric_pair (C : Chart A R N (fun i : Fin 10 => i) X₀) (x u v : Point) :
    pair (actualMetric C x) u v = pair FixedTangent.metric (sliceTheta C x u) (sliceTheta C x v) := by
  have hh : constantPair (actualMetric C x) = pulledPair FixedTangent.metric (sliceTheta C x) := by
    apply bilinear_eq_of_basis
    intro a b
    rw [constantPair_apply, pulledPair_apply, pair_single_single, actualMetric_entry]
  have hv := congrArg (fun B : Point →L[ℂ] Point →L[ℂ] ℂ => B u v) hh
  simpa only [constantPair_apply, pulledPair_apply] using hv

theorem hasFDerivAt_pair (M : Matrix Index Index ℂ) (f g : Point → Point) (x : Point)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    HasFDerivAt (fun y => pair M (f y) (g y))
      ((constantPair M (f x)).comp (fderiv ℂ g x) +
        ((constantPair M).comp (fderiv ℂ f x)).flip (g x)) x := by
  have hL := (constantPair M).hasFDerivAt.comp x hf.hasFDerivAt
  simpa only [Function.comp_apply, constantPair_apply] using! hL.clm_apply hg.hasFDerivAt

theorem metric_pair_derivative (C : Chart A R N (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (u v w : Point) :
    fderiv ℂ (fun y => pair (actualMetric C y) v w) x u =
      pair FixedTangent.metric ((fderiv ℂ (sliceTheta C) x u) v) (sliceTheta C x w) +
        pair FixedTangent.metric (sliceTheta C x v) ((fderiv ℂ (sliceTheta C) x u) w) := by
  have hθ := analyticAt_sliceTheta C x hx
  have hv := hθ.differentiableAt.clm_apply (differentiableAt_const v)
  have hw := hθ.differentiableAt.clm_apply (differentiableAt_const w)
  have hp := congrArg (fun L : Point →L[ℂ] ℂ => L u)
    (hasFDerivAt_pair FixedTangent.metric (fun y => sliceTheta C y v)
      (fun y => sliceTheta C y w) x hv hw).fderiv
  change fderiv ℂ (fun y => pair FixedTangent.metric (sliceTheta C y v) (sliceTheta C y w)) x u =
    constantPair FixedTangent.metric (sliceTheta C x v)
        (fderiv ℂ (fun y => sliceTheta C y w) x u) +
      constantPair FixedTangent.metric (fderiv ℂ (fun y => sliceTheta C y v) x u)
        (sliceTheta C x w) at hp
  rw [constantPair_apply, constantPair_apply,
    fderiv_eval_const (sliceTheta C) x u w hθ, fderiv_eval_const (sliceTheta C) x u v hθ] at hp
  have heq : (fun y => pair (actualMetric C y) v w) =
      fun y => pair FixedTangent.metric (sliceTheta C y v) (sliceTheta C y w) :=
    funext (fun y => metric_pair C y v w)
  rw [heq]
  exact hp.trans (add_comm _ _)

end ProjectiveTwistorEinsteinGerms.OriginalMetricPairCalculus
