module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameBasis

/-!
# The constructed frame is the actual bilinear solder

The total component formula is used for differentiation. On the constructed
domain it equals the actual linear equivalence and sends the original eta to
the same variable metric, preserving the original Point/Pi norm conventions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MetricSolder

open FixedTangent PlaneWaves MetricFrameOperations IndefiniteMetricFrame MetricFrameBasis Module
open scoped BigOperators

def pairRightLinear (M : Matrix Index Index ℂ) (v : Point) : Point →ₗ[ℂ] ℂ where
  toFun w := pair M v w
  map_add' w u := by simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by simpa only [smul_eq_mul, RingHom.id_apply] using pair_smul_right M c v w

theorem frameEquiv_pair (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (x y : Point) :
    pair M (frameEquiv M hD hM x) (frameEquiv M hD hM y) = pair FixedTangent.metric x y := by
  have hs (i : Fin 4) :
      (pairRightLinear M (frameEquiv M hD hM (PhysicalFrame.frame i))).comp
          (frameEquiv M hD hM).toLinearMap =
        pairRightLinear FixedTangent.metric (PhysicalFrame.frame i) := by
    apply PhysicalFrame.complexFrameBasis.ext
    intro j
    change pair M (frameEquiv M hD hM (PhysicalFrame.frame i))
      (frameEquiv M hD hM (PhysicalFrame.complexFrameBasis j)) =
        pair FixedTangent.metric (PhysicalFrame.frame i) (PhysicalFrame.complexFrameBasis j)
    rw [PhysicalFrame.complexFrameBasis_apply, frameEquiv_on_seed, frameEquiv_on_seed,
      IndefiniteMetricFrame.frame_gram M hD hM, pair_metric_frame]
  have hl : (pairLeftLinear M (frameEquiv M hD hM y)).comp (frameEquiv M hD hM).toLinearMap =
      pairLeftLinear FixedTangent.metric y := by
    apply PhysicalFrame.complexFrameBasis.ext
    intro i
    change pair M (frameEquiv M hD hM (PhysicalFrame.complexFrameBasis i))
      (frameEquiv M hD hM y) = pair FixedTangent.metric (PhysicalFrame.complexFrameBasis i) y
    rw [PhysicalFrame.complexFrameBasis_apply]
    exact congrArg (fun L : Point →ₗ[ℂ] ℂ => L y) (hs i)
  exact congrArg (fun L : Point →ₗ[ℂ] ℂ => L x) hl

theorem frameEquiv_metric :
    frameEquiv FixedTangent.metric admissible_metric FixedTangent.metric_symmetric =
      LinearEquiv.refl ℂ Point := by
  apply PhysicalFrame.complexFrameBasis.ext'
  intro j
  rw [PhysicalFrame.complexFrameBasis_apply, frameEquiv_on_seed, frameVector_metric]
  rfl

def solder (M : Matrix Index Index ℂ) (v : Point) : Point := fun a =>
  ∑ j, PhysicalFrame.pointToCoordinates v j * frameVector M j a

theorem frameEquiv_apply (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (v : Point) : frameEquiv M hD hM v = solder M v := by
  calc
    frameEquiv M hD hM v = frameEquiv M hD hM
        (∑ j, PhysicalFrame.complexFrameBasis.repr v j • PhysicalFrame.complexFrameBasis j) := by
      rw [PhysicalFrame.complexFrameBasis.sum_repr]
    _ = solder M v := by
      simp only [map_sum, map_smul, PhysicalFrame.complexFrameBasis_apply, frameEquiv_on_seed]
      funext a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [show PhysicalFrame.complexFrameBasis.repr v j = PhysicalFrame.pointToCoordinates v j from
        Basis.ofEquivFun_repr_apply PhysicalFrame.complexFrameEquiv.symm v j]

theorem solder_pair (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (x y : Point) :
    pair M (solder M x) (solder M y) = pair FixedTangent.metric x y := by
  rw [← frameEquiv_apply M hD hM x, ← frameEquiv_apply M hD hM y, frameEquiv_pair]

theorem solder_metric (x : Point) : solder FixedTangent.metric x = x := by
  rw [← frameEquiv_apply FixedTangent.metric admissible_metric FixedTangent.metric_symmetric x,
    frameEquiv_metric]
  rfl

theorem solder_on_seed (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (j : Fin 4) :
    solder M (PhysicalFrame.frame j) = frameVector M j := by
  rw [← frameEquiv_apply M hD hM, frameEquiv_on_seed]

theorem analyticAt_solder_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hD : Admissible (M u))
    (v : Point) (a : Index) : AnalyticAt ℂ (fun z => solder (M z) v a) u := by
  unfold solder
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_const.fun_mul (AnalyticMetricFrame.analyticAt_frameVector hM hD j a)

end ProjectiveTwistorEinsteinGerms.MetricSolder
