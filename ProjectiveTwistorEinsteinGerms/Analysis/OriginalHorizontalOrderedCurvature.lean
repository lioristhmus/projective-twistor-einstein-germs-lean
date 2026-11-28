module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalTensorAnchor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoframeTensorTransport
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualFullJetCoordinateNaturality

/-!
# ALL actual ordered FULL curvature jets of the original horizontal metric

The original polynomial anchor supplies the next tensor. Every existing
derivative and curvature slot participates in the connection cancellation.
The FULL riemannJet, rather than the Weyl nativeJet, is the induction base.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalOrderedCurvature

open FixedTangent PlaneWaves FiniteCurvature HighestCurvature CoordinateFields Filter
open ActualGroupedAnalyticRecordSpace OriginalNativeCartanChart OriginalNativeCartanCoframe
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalHorizontalMetricDomain
open OriginalHorizontalCurvature OriginalHorizontalLeviCivita OriginalHorizontalEinstein
open OriginalHorizontalTensorAnchor OriginalHorizontalFrameEinstein
open OriginalFlowPolynomialEvaluation OriginalFiniteWords OriginalFiniteWordCancellation
open FormalFiniteCovariantTensor ActualCoframeTensorTransport ActualFullRiemannJets
open scoped Topology BigOperators

theorem transform_cons {ι S : Type*} [Fintype ι] [CommRing S]
    (M : ι → ι → S) {r : ℕ} (T : (Slots (r + 1) → ι) → S)
    (a : ι) (v : Slots r → ι) :
    transform M T (FormalOrderedTensorSlots.cons a v) =
      ∑ b : ι, M a b * transform M (fun w => T (FormalOrderedTensorSlots.cons b w)) v := by
  classical
  let e := FormalOrderedTensorSlots.slotEquiv r
  have hc (b : ι) (w : Slots r → ι) :
      (fun s => (Sum.elim (fun _ : Unit => b) w) (e.symm s)) =
        FormalOrderedTensorSlots.cons b w := by
    funext s
    simpa only [e, Equiv.apply_symm_apply] using
      (congrFun (FormalOrderedTensorSlots.cons_comp_slotEquiv b w) (e.symm s)).symm
  simpa only [hc] using
    (FormalOrderedTensorSlots.transform_reindex e.symm M T
      (Sum.elim (fun _ : Unit => a) v)).symm.trans
        (transform_prepend M
          (fun w : (Unit ⊕ Slots r) → ι => T (fun s => w (e.symm s))) a v)

variable {A R M : ℝ} {X₀ : Record R}

def componentFrame (C : Chart A R M (fun i : Fin 10 => i) X₀) (x : Point) : Index → Point :=
  fun i p => thetaField C x p i

def transportedTensor (C : Chart A R M (fun i : Fin 10 => i) X₀) (r : ℕ) :
    CoordinateCovariantJets.Field r := transformField (componentFrame C) (originalTensor C r)

theorem componentFrame_analytic (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (i p : Index) :
    AnalyticAt ℂ (fun y => componentFrame C y i p) x := theta_analytic C x hx p i

theorem componentFrame_first_order (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (hs : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (a i p : Index) :
    coordPartial a (fun y => componentFrame C y i p) x =
      (∑ m : Index, connection (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a i m *
        componentFrame C x m p) -
      ∑ m : Index, omegaField C a x p m * componentFrame C x i m := by
  have he := congrArg (fun B : Matrix Index Index ℂ => B p i) (first_order C hC x hx hs a)
  change coordPartial a (fun y => thetaField C y p i) x =
    (∑ m : Index, thetaField C x p m *
      connection (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a i m) -
      ∑ m : Index, omegaField C a x p m * thetaField C x m i at he
  exact he.trans (congrArg₂ (fun z w : ℂ => z - w)
    (Finset.sum_congr rfl (fun m _ => mul_comm _ _)) rfl)

theorem transportedTensor_analytic (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (r : ℕ) (x : Point) (hx : x ∈ Metric.ball 0 C.radius) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y => transportedTensor C r y v) x :=
  transform_analytic (componentFrame C) (originalTensor C r) x
    (componentFrame_analytic C x hx) (originalTensor_analytic C r x hx) v

theorem transportedTensor_step (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (r : ℕ) (x : Point) (hx : x ∈ Metric.ball 0 C.radius)
    (hs : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (v : Slots (r + 1) → Index) :
    CoordinateCovariantJets.step (actualMetric C) (fun y => (actualMetric C y)⁻¹)
      (transportedTensor C r) x v = transportedTensor C (r + 1) x v := by
  let a := v (.inl 0)
  let w := CoordinateCovariantJets.tail v
  let O : Index → Point := fun i p => omegaField C a x p i
  have he := covariant_transform_derivative (componentFrame C) (originalTensor C r) x
    (componentFrame_analytic C x hx) (originalTensor_analytic C r x hx) a O
    (connection (actualMetric C) (fun y => (actualMetric C y)⁻¹) x a)
    (componentFrame_first_order C hC x hx hs a) w
  have hin : ((fun z => coordPartial a (fun y => originalTensor C r y z) x) -
      connectionAction O (originalTensor C r x)) =
      fun z => ∑ b : Index, componentFrame C x a b *
        originalTensor C (r + 1) x (FormalOrderedTensorSlots.cons b z) := by
    funext z
    exact sub_eq_iff_eq_add.mpr (originalTensor_anchor C r x hx a z)
  have hcons : FormalOrderedTensorSlots.cons a w = v := FormalOrderedTensorSlots.cons_tail v
  calc
    _ = transform (componentFrame C x)
        (fun z => ∑ b : Index, componentFrame C x a b *
          originalTensor C (r + 1) x (FormalOrderedTensorSlots.cons b z)) w := by
      rw [hin] at he
      exact he
    _ = ∑ b : Index, componentFrame C x a b * transform (componentFrame C x)
        (fun z => originalTensor C (r + 1) x (FormalOrderedTensorSlots.cons b z)) w := by
      rw [ActualTensorCoordinateNaturality.transform_sum]
      apply Finset.sum_congr rfl
      intro b _
      exact transform_const_mul _ _ _ w
    _ = transform (componentFrame C x) (originalTensor C (r + 1) x)
        (FormalOrderedTensorSlots.cons a w) := (transform_cons _ _ a w).symm
    _ = _ := by rw [hcons]; rfl

theorem originalTensor_zero_eq_frameTensor (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (a b c d : Index) :
    originalTensor C 0 x (Sum.elim Fin.elim0 (FormalFourSlotTransform.four a b c d)) =
      frameTensor (outputRadius C.plan) (sliceRecord C x) a b c d :=
  (frameTensor_eq_candidate (outputRadius C.plan) (sliceRecord C x) a b c d).symm

theorem transportedTensor_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρC : ρ ≤ C.radius) (hD : MetricDomain C ρ)
    (x : Point) (hx : x ∈ Metric.ball 0 ρ) (v : Slots 0 → Index) :
    transportedTensor C 0 x v = riemannField (actualMetric C) x v := by
  let a := v (.inr 0)
  let b := v (.inr 1)
  let c := v (.inr 2)
  let d := v (.inr 3)
  have hz := ActualFullJetCoordinateNaturality.zero_assignment v
  calc
    _ = transform (componentFrame C x) (originalTensor C 0 x)
        (Sum.elim Fin.elim0 (FormalFourSlotTransform.four a b c d)) :=
      congrArg (transform (componentFrame C x) (originalTensor C 0 x)) hz.symm
    _ = transform (componentFrame C x)
        (fun q : Fin 4 → Index => originalTensor C 0 x (Sum.elim Fin.elim0 q))
        (FormalFourSlotTransform.four a b c d) :=
      FormalFourSlotTransform.transform_zeroSlots _ _ _
    _ = ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        (thetaField C x i a * thetaField C x j b * thetaField C x k c * thetaField C x l d) *
          originalTensor C 0 x (Sum.elim Fin.elim0 (FormalFourSlotTransform.four i j k l)) :=
      FormalFourSlotTransform.transform_four _ _ a b c d
    _ = _ := by
      simp_rw [originalTensor_zero_eq_frameTensor]
      exact (actual_curvature_expansion C hC ρ hρC hD x hx a b c d).symm

/-- ALL ranks and all independent ordered slots, on the SAME actual domain.
The successor differentiates a neighborhood identity, never a point equality. -/
theorem riemannJet_eq_transported (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρC : ρ ≤ C.radius) (hD : MetricDomain C ρ) (r : ℕ) :
    ∀ x ∈ Metric.ball (0 : Point) ρ,
      riemannJet (actualMetric C) r x = transportedTensor C r x := by
  induction r with
  | zero =>
      intro x hx
      funext v
      exact (transportedTensor_zero C hC ρ hρC hD x hx v).symm
  | succ r ih =>
      intro x hx
      funext v
      have he : riemannJet (actualMetric C) r =ᶠ[nhds x] transportedTensor C r := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact ih y hy
      exact (ActualFullJetCoordinateNaturality.step_germ_congr (actualMetric C)
        (fun y => (actualMetric C y)⁻¹) (riemannJet (actualMetric C) r)
        (transportedTensor C r) x he v).trans
        (transportedTensor_step C hC r x (Metric.ball_subset_ball hρC hx) (hD.2.2 x hx).1 v)

theorem componentFrame_mark (C : Chart A R M (fun i : Fin 10 => i) X₀) :
    componentFrame C 0 = fun i p => if i = p then 1 else 0 := by
  funext i p
  change operatorMatrix (sliceTheta C 0) p i = _
  rw [sliceTheta_mark, operatorMatrix_one, Matrix.one_apply]
  simp only [eq_comm]

theorem originalTensor_mark (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (r : ℕ) (v : Slots r → Index) :
    originalTensor C r 0 v = evaluation R X₀ (polynomialTensor r v) := by
  change evaluation (outputRadius C.plan) (C.U (embedding 0)) (polynomialTensor r v) = _
  rw [map_zero]
  exact C.mark_evaluation _

theorem riemannJet_mark (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (hC : HasCoframe C) (ρ : ℝ) (hρ : 0 < ρ) (hρC : ρ ≤ C.radius)
    (hD : MetricDomain C ρ) (r : ℕ) (v : Slots r → Index) :
    riemannJet (actualMetric C) r 0 v = evaluation R X₀ (polynomialTensor r v) := by
  have hz : (0 : Point) ∈ Metric.ball 0 ρ := by simpa only [Metric.mem_ball,dist_self] using hρ
  rw [riemannJet_eq_transported C hC ρ hρC hD r 0 hz]
  change transform (componentFrame C 0) (originalTensor C r 0) v = _
  rw [componentFrame_mark, transform_identity]
  exact originalTensor_mark C r v

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalOrderedCurvature
