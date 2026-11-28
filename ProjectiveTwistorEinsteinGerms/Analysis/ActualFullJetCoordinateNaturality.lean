module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualDoubleCovariantNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.FourSlotTransform

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualFullJetCoordinateNaturality

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualCoordinateCalculus ActualSpinTaylor ActualMetricCovariantSlotCommutator
open ActualTensorCoordinateNaturality ActualDoubleCovariantNaturality
open ActualFullRiemannJets CoordinateCovariantJets
open FormalFourSlotTransform (four)
open scoped BigOperators Topology

theorem zero_assignment (v : Slots 0 → Index) :
    Sum.elim Fin.elim0 (four (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) = v := by
  funext s
  rcases s with i | j
  · exact Fin.elim0 i
  · fin_cases j <;> rfl

/-- Literal original rank-zero FULL Riemann field, with every curvature slot. -/
theorem riemannField_pullback (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (v : Slots 0 → Index) :
    riemannField (pullback χ g) x v = tensorPullback χ (riemannField g) x v := by
  have htr : tensorPullback χ (riemannField g) x v =
      ∑ q : Index, ∑ r : Index, ∑ s : Index,
        (jacobian χ x q (v (.inr 0)) * jacobian χ x r (v (.inr 1)) * jacobian χ x s (v (.inr 2))) *
          (∑ t : Index, jacobian χ x t (v (.inr 3)) *
            curvature g (ordinaryMetricInverse g) (χ x) q r s t) := by
    calc
      _ = FormalFiniteCovariantTensor.transform (matrixFrame χ x) (riemannField g (χ x))
          (Sum.elim Fin.elim0 (four (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)))) :=
        congrArg (FormalFiniteCovariantTensor.transform (matrixFrame χ x) (riemannField g (χ x)))
          (zero_assignment v).symm
      _ = FormalFiniteCovariantTensor.transform (matrixFrame χ x)
          (fun q : Fin 4 → Index => curvature g (ordinaryMetricInverse g) (χ x) (q 0) (q 1) (q 2) (q 3))
          (four (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) :=
        FormalFourSlotTransform.transform_zeroSlots (matrixFrame χ x) (riemannField g (χ x)) _
      _ = ∑ q : Index, ∑ r : Index, ∑ s : Index, ∑ t : Index,
          (jacobian χ x q (v (.inr 0)) * jacobian χ x r (v (.inr 1)) *
            jacobian χ x s (v (.inr 2)) * jacobian χ x t (v (.inr 3))) *
              curvature g (ordinaryMetricInverse g) (χ x) q r s t :=
        FormalFourSlotTransform.transform_four (matrixFrame χ x)
          (fun q : Fin 4 → Index => curvature g (ordinaryMetricInverse g) (χ x) (q 0) (q 1) (q 2) (q 3))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  exact (full_curvature_formula χ g x hχ hg hs hd
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))).trans htr.symm

theorem step_germ_congr {r : ℕ} (g inverse : MetricField) (T U : Field r)
    (x : Point) (he : T =ᶠ[𝓝 x] U) (v : Slots (r + 1) → Index) :
    step g inverse T x v = step g inverse U x v := by
  have hp := coordPartial_congr
    (he.mono (fun _ h => congrArg (fun F => F (tail v)) h)) (v (.inl 0))
  unfold step
  rw [hp, he.self_of_nhds]

/-- ALL ordered FULL jets; each induction differentiates a local identity.
There is no rank bound and no uniform-neighborhood hypothesis across ranks. -/
theorem riemannJet_pullback_germ (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (r : ℕ) :
    riemannJet (pullback χ g) r =ᶠ[𝓝 x] tensorPullback χ (riemannJet g r) := by
  have hlocal := coordinate_hypotheses χ g x hχ hg hs hd
  induction r with
  | zero =>
      filter_upwards [hlocal] with y hy
      funext v
      exact riemannField_pullback χ g y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 v
  | succ r ih =>
      filter_upwards [hlocal, ih.eventually_nhds] with y hy he
      funext v
      exact (step_germ_congr (pullback χ g) (ordinaryMetricInverse (pullback χ g))
        (riemannJet (pullback χ g) r) (tensorPullback χ (riemannJet g r)) y he v).trans
        (ordered_step_pullback χ g (riemannJet g r) y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
          (analyticAt_riemannJet g (χ y) hy.2.1
            (ActualLCTransformation.pullback_det_factors χ g y hy.2.2.2).2 r) v)

theorem riemannJet_pullback (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (r : ℕ) (v : Slots r → Index) :
    riemannJet (pullback χ g) r x v = tensorPullback χ (riemannJet g r) x v :=
  congrFun (riemannJet_pullback_germ χ g x hχ hg hs hd r).self_of_nhds v

/-- The SAME marked derivative gives the original frame transform on ALL slots. -/
theorem riemannJet_marked_origin (χ : Point → Point) (g : MetricField) (x₀ : Point)
    (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = x₀)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) x₀)
    (hs : ∀ᶠ y in 𝓝 x₀, ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g 0).det ≠ 0) (E : Point ≃ₗ[ℂ] Point)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0)
    (r : ℕ) (v : Slots r → Index) :
    riemannJet (pullback χ g) r 0 v = FrameContraction.transform
      (fun i => E (Pi.single i (1 : ℂ))) (riemannJet g r x₀) v := by
  have hgχ : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ 0) := by simpa only [hχ0] using hg
  have hsχ : ∀ᶠ y in 𝓝 (χ 0), ∀ p q, g y p q = g y q p := by simpa only [hχ0] using hs
  have hM : matrixFrame χ 0 = fun i => E (Pi.single i (1 : ℂ)) := by
    funext i p
    exact (congrArg (fun M : Matrix Index Index ℂ => M p i)
      (ActualNonlinearMetricPullback.jacobian_origin χ E hD)).trans
      (ActualMarkedMetricTaylor.frameMatrix_apply E p i)
  have he := riemannJet_pullback χ g 0 hχ hgχ hsχ hd r v
  change _ = FormalFiniteCovariantTensor.transform (matrixFrame χ 0) (riemannJet g r (χ 0)) v at he
  rw [hM, hχ0] at he
  exact he

/-- Every formal FULL ordered jet of the SAME pullback Taylor has the original
actual metric's SAME-frame value, with no formal completion premise. -/
theorem Taylor_FULL_jet_marked_origin (χ : Point → Point) (g : MetricField) (x₀ : Point)
    (hχ : AnalyticAt ℂ χ 0) (hχ0 : χ 0 = x₀)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) x₀)
    (hs : ∀ᶠ y in 𝓝 x₀, ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g 0).det ≠ 0) (E : Point ≃ₗ[ℂ] Point)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0)
    (r : ℕ) (v : Slots r → Index) :
    MvPowerSeries.constantCoeff (FormalOrderedCovariantJets.curvatureJet
      (ActualMarkedMetricTaylor.matrixTaylor (pullback χ g)
        (ActualNonlinearMetricPullback.pullback_analytic χ hχ g x₀ hχ0 hg)) r v) =
      FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) (riemannJet g r x₀) v := by
  have hH := ActualNonlinearMetricPullback.pullback_analytic χ hχ g x₀ hχ0 hg
  have hSH := ActualNonlinearMetricPullback.pullback_symmetric_germ χ hχ g x₀ hχ0 hs
  have ht := ActualMetricTaylorCurvature.taylor_riemannJet (pullback χ g) hH hd hSH r v
  exact (congrArg MvPowerSeries.constantCoeff ht).symm.trans
    ((taylor_value _ (analyticAt_riemannJet (pullback χ g) 0 hH hd r v)).trans
      (riemannJet_marked_origin χ g x₀ hχ hχ0 hg hs hd E hD r v))

end ProjectiveTwistorEinsteinGerms.ActualFullJetCoordinateNaturality
