module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicNormality
public import ProjectiveTwistorEinsteinGerms.Formal.OrderedTensorSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualTensorCoordinateNaturality

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualCoordinateCalculus ActualSpinTaylor ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology

section Algebra

open FormalFiniteCovariantTensor
variable {σ ι S : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [CommRing S]

theorem transform_sum {τ : Type*} [Fintype τ] (M : ι → ι → S)
    (T : τ → (σ → ι) → S) (v : σ → ι) :
    transform M (fun w => ∑ b : τ, T b w) v = ∑ b : τ, transform M (T b) v := by
  simp only [transform, Finset.mul_sum]
  exact Finset.sum_comm

theorem frameDerivative_add (M B C : ι → ι → S) (T : (σ → ι) → S) (v : σ → ι) :
    frameDerivative M (B + C) T v =
      frameDerivative M B T v + frameDerivative M C T v := by
  simp only [frameDerivative, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

omit [Fintype ι] in
private theorem input_product_update (M : ι → ι → S) (v w : σ → ι) (s : σ) (m : ι) :
    (∏ t : σ, M (Function.update v s m t) (w t)) =
      M m (w s) * ∏ t ∈ Finset.univ.erase s, M (v t) (w t) := by
  calc
    _ = M m (w s) * ∏ t ∈ Finset.univ.erase s, M (Function.update v s m t) (w t) := by
      simpa only [Function.update_self] using
        (Finset.mul_prod_erase Finset.univ
          (fun t : σ => M (Function.update v s m t) (w t)) (Finset.mem_univ s)).symm
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro t ht
      rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

/-- Input-frame variation is the positive action on EVERY input slot. -/
theorem frameDerivative_input (M Γ : ι → ι → S) (T : (σ → ι) → S) (v : σ → ι) :
    frameDerivative M (fun i p => ∑ m : ι, Γ i m * M m p) T v =
      connectionAction Γ (transform M T) v := by
  simp only [frameDerivative, connectionAction, transform, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro w _
  rw [input_product_update]
  ring

theorem connectionAction_weighted_sum {τ : Type*} [Fintype τ]
    (c : τ → S) (Γ : τ → ι → ι → S) (T : (σ → ι) → S) (v : σ → ι) :
    connectionAction (fun i m => ∑ b : τ, c b * Γ b i m) T v =
      ∑ b : τ, c b * connectionAction (Γ b) T v := by
  have hs (s : σ) :
      (∑ m : ι, (∑ b : τ, c b * Γ b (v s) m) * T (Function.update v s m)) =
      ∑ b : τ, c b * ∑ m : ι, Γ b (v s) m * T (Function.update v s m) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp only [connectionAction, hs, Finset.mul_sum]
  exact Finset.sum_comm

/-- Finite all-slot chain rule with both old and new connection actions.
The actual coordinate caller proves hM from the genuine LC transformation. -/
theorem covariant_transform (M dM Γ Γ' : ι → ι → S)
    (T dT : (σ → ι) → S)
    (hM : ∀ i p, dM i p =
      (∑ m : ι, Γ' i m * M m p) - ∑ m : ι, Γ m p * M i m) (v : σ → ι) :
    transform M dT v + frameDerivative M dM T v -
        connectionAction Γ' (transform M T) v =
      transform M (dT - connectionAction Γ T) v := by
  have hd : dM = (fun i p => ∑ m : ι, Γ' i m * M m p) + parallelFrameDerivative Γ M := by
    funext i p
    simpa only [Pi.add_apply, parallelFrameDerivative, sub_eq_add_neg] using hM i p
  rw [hd, frameDerivative_add, frameDerivative_input, frameDerivative_parallel, transform_sub]
  ring

end Algebra

section Actual

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def matrixFrame (χ : Point → Point) (x : Point) : Index → Point :=
  fun i p => jacobian χ x p i

/-- The original full finite-slot component transform at the actual nonlinear map. -/
def tensorPullback (χ : Point → Point) (T : Point → (σ → Index) → ℂ) :
    Point → (σ → Index) → ℂ := fun x v =>
  FormalFiniteCovariantTensor.transform (matrixFrame χ x) (T (χ x)) v

theorem tensorPullback_original_transform {r : ℕ} (χ : Point → Point)
    (T : CoordinateCovariantJets.Field r) (x : Point) (v : CoordinateCovariantJets.Slots r → Index) :
    tensorPullback χ T x v = FrameContraction.transform (matrixFrame χ x) (T (χ x)) v := rfl

theorem tensorPullback_analytic (χ : Point → Point) (T : Point → (σ → Index) → ℂ)
    (x : Point) (hχ : AnalyticAt ℂ χ x)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x)) (v : σ → Index) :
    AnalyticAt ℂ (fun y => tensorPullback χ T y v) x := by
  unfold tensorPullback FormalFiniteCovariantTensor.transform
  apply Finset.analyticAt_fun_sum
  intro w _
  exact (Finset.analyticAt_fun_prod Finset.univ
    (fun s _ => jacobian_analytic_at χ x hχ (w s) (v s))).fun_mul ((hT w).comp hχ)

theorem line_hasDerivAt (f : Point → ℂ) (x : Point) (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun t : ℂ => f (shift x a t)) (coordPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hf'.comp (f := shift x a) (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

/-- Product rule at an arbitrary finite slot type, including Unit and empty slots. -/
theorem hasDerivAt_transform (M : ℂ → Index → Point)
    (T : ℂ → (σ → Index) → ℂ) (dM : Index → Point) (dT : (σ → Index) → ℂ)
    (hM : ∀ i p, HasDerivAt (fun t => M t i p) (dM i p) 0)
    (hT : ∀ w, HasDerivAt (fun t => T t w) (dT w) 0) (v : σ → Index) :
    HasDerivAt (fun t => FormalFiniteCovariantTensor.transform (M t) (T t) v)
      (FormalFiniteCovariantTensor.transform (M 0) dT v +
        FormalFiniteCovariantTensor.frameDerivative (M 0) dM (T 0) v) 0 := by
  have hp (w : σ → Index) :
      HasDerivAt (fun t : ℂ => ∏ s : σ, M t (v s) (w s))
        (∑ s : σ, (∏ u ∈ Finset.univ.erase s, M 0 (v u) (w u)) * dM (v s) (w s)) 0 := by
    simpa only [smul_eq_mul] using!
      HasDerivAt.fun_finsetProd (u := Finset.univ) (fun s _ => hM (v s) (w s))
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun w _ => (hp w).fun_mul (hT w))
  apply hd.congr_deriv
  calc
    _ = (∑ w : σ → Index, (∏ s : σ, M 0 (v s) (w s)) * dT w) +
        ∑ w : σ → Index, ∑ s : σ,
          ((∏ u ∈ Finset.univ.erase s, M 0 (v u) (w u)) * dM (v s) (w s)) * T 0 w := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul]
      ring
    _ = _ := by
      unfold FormalFiniteCovariantTensor.transform FormalFiniteCovariantTensor.frameDerivative
      rw [Finset.sum_comm]

theorem tensorPullback_derivative (χ : Point → Point) (T : Point → (σ → Index) → ℂ)
    (x : Point) (hχ : AnalyticAt ℂ χ x)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x)) (a : Index) (v : σ → Index) :
    coordPartial a (fun y => tensorPullback χ T y v) x =
      FormalFiniteCovariantTensor.transform (matrixFrame χ x)
        (fun w => ∑ b : Index, coordPartial b (fun y => T y w) (χ x) * jacobian χ x b a) v +
      FormalFiniteCovariantTensor.frameDerivative (matrixFrame χ x)
        (fun i p => coordPartial a (fun y => jacobian χ y p i) x) (T (χ x)) v := by
  have hDt (w : σ → Index) :
      HasDerivAt (fun t : ℂ => T (χ (shift x a t)) w)
        (∑ b : Index, coordPartial b (fun y => T y w) (χ x) * jacobian χ x b a) 0 := by
    apply (line_hasDerivAt (fun y => T (χ y) w) x ((hT w).comp hχ) a).congr_deriv
    apply (coordPartial_comp (fun y => T y w) χ x (hT w).differentiableAt hχ.differentiableAt a).trans
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun z : ℂ => coordPartial b (fun y => T y w) (χ x) * z)
      (jacobian_eq_partial χ x hχ.differentiableAt b a).symm
  have hd := hasDerivAt_transform
    (fun t => matrixFrame χ (shift x a t)) (fun t => T (χ (shift x a t)))
    (fun i p => coordPartial a (fun y => jacobian χ y p i) x)
    (fun w => ∑ b : Index, coordPartial b (fun y => T y w) (χ x) * jacobian χ x b a)
    (fun i p => line_hasDerivAt (fun y => jacobian χ y p i) x
      (jacobian_analytic_at χ x hχ p i) a) hDt v
  change deriv (fun t : ℂ => FormalFiniteCovariantTensor.transform
    (matrixFrame χ (shift x a t)) (T (χ (shift x a t))) v) 0 = _
  simpa only [shift_zero] using hd.deriv

/-- Actual nonlinear coordinate naturality of every finite covariant tensor.
Both connection actions are the original metric LC coefficients. -/
theorem covariant_pullback (χ : Point → Point) (g : MetricField)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x)) (a : Index) (v : σ → Index) :
    ActualCovariantSlotCommutator.covariantDerivative
        (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
        (tensorPullback χ T) a x v =
      ∑ b : Index, jacobian χ x b a *
        FormalFiniteCovariantTensor.transform (matrixFrame χ x)
          (fun w => ActualCovariantSlotCommutator.covariantDerivative
            (connection g (ordinaryMetricInverse g)) T b (χ x) w) v := by
  let M := matrixFrame χ x
  let D : Index → Point := fun i p => coordPartial a (fun y => jacobian χ y p i) x
  let A : Index → Index → ℂ := fun i m =>
    connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a i m
  let B : Index → Index → ℂ := fun i m =>
    ∑ b : Index, jacobian χ x b a * connection g (ordinaryMetricInverse g) (χ x) b i m
  let DT : (σ → Index) → ℂ := fun w =>
    ∑ b : Index, coordPartial b (fun y => T y w) (χ x) * jacobian χ x b a
  have hM (i p : Index) : D i p =
      (∑ m : Index, A i m * M m p) - ∑ m : Index, B m p * M i m := by
    have hc := ActualLCTransformation.LC_coordinate_formula χ g x hχ hg hs hd a p i
    have hleft : (∑ m : Index, A i m * M m p) =
        ∑ m : Index, jacobian χ x p m *
          connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a i m := by
      apply Finset.sum_congr rfl
      intro m _
      exact mul_comm _ _
    have hright : (∑ m : Index, B m p * M i m) =
        ∑ r : Index, ∑ q : Index, connection g (ordinaryMetricInverse g) (χ x) q r p *
          jacobian χ x q a * jacobian χ x r i := by
      simp only [B, M, matrixFrame, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro q _
      ring
    exact (eq_sub_of_add_eq hc.symm).trans (congrArg₂ HSub.hSub hleft.symm hright.symm)
  have hinner : (DT - FormalFiniteCovariantTensor.connectionAction B (T (χ x))) =
      (fun w => ∑ b : Index, jacobian χ x b a *
        ActualCovariantSlotCommutator.covariantDerivative
          (connection g (ordinaryMetricInverse g)) T b (χ x) w) := by
    funext w
    have ha := connectionAction_weighted_sum (fun b : Index => jacobian χ x b a)
      (fun b i m => connection g (ordinaryMetricInverse g) (χ x) b i m) (T (χ x)) w
    change DT w - FormalFiniteCovariantTensor.connectionAction B (T (χ x)) w = _
    rw [ha, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    change coordPartial b (fun y => T y w) (χ x) * jacobian χ x b a -
      jacobian χ x b a * FormalFiniteCovariantTensor.connectionAction
        (connection g (ordinaryMetricInverse g) (χ x) b) (T (χ x)) w = _
    unfold ActualCovariantSlotCommutator.covariantDerivative
    change _ = jacobian χ x b a * (coordPartial b (fun y => T y w) (χ x) -
      FormalFiniteCovariantTensor.connectionAction
        (connection g (ordinaryMetricInverse g) (χ x) b) (T (χ x)) w)
    ring
  unfold ActualCovariantSlotCommutator.covariantDerivative
  rw [tensorPullback_derivative χ T x hχ hT a v]
  change FormalFiniteCovariantTensor.transform M DT v +
    FormalFiniteCovariantTensor.frameDerivative M D (T (χ x)) v -
    FormalFiniteCovariantTensor.connectionAction A
      (FormalFiniteCovariantTensor.transform M (T (χ x))) v = _
  apply (covariant_transform M D B A (T (χ x)) DT hM v).trans
  rw [hinner, transform_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact FormalFiniteCovariantTensor.transform_const_mul M _ (jacobian χ x b a) v

/-- Add one genuine OUTER derivative slot to any finite slot type. -/
def covariantField (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) : Point → ((Unit ⊕ σ) → Index) → ℂ := fun x v =>
  ActualCovariantSlotCommutator.covariantDerivative Γ T (v (.inl ())) x (fun s => v (.inr s))

theorem covariantField_analytic (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hΓ : ∀ a i m, AnalyticAt ℂ (fun y => Γ y a i m) x)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x) (v : (Unit ⊕ σ) → Index) :
    AnalyticAt ℂ (fun y => covariantField Γ T y v) x := by
  apply (analytic_coordPartial_at _ x (hT (fun s => v (.inr s))) (v (.inl ()))).fun_sub
  apply Finset.analyticAt_fun_sum
  intro s _
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (hΓ (v (.inl ())) (v (.inr s)) m).fun_mul
    (hT (Function.update (fun s => v (.inr s)) s m))

theorem covariantField_pullback (χ : Point → Point) (g : MetricField)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x)) (v : (Unit ⊕ σ) → Index) :
    covariantField (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
        (tensorPullback χ T) x v =
      tensorPullback χ (covariantField (connection g (ordinaryMetricInverse g)) T) x v := by
  have hv : Sum.elim (fun _ : Unit => v (.inl ())) (fun s => v (.inr s)) = v := by
    funext s
    rcases s with u | s
    · cases u
      rfl
    · rfl
  rw [← hv]
  exact (covariant_pullback χ g T x hχ hg hs hd hT (v (.inl ()))
    (fun s => v (.inr s))).trans
    (FormalFiniteCovariantTensor.transform_prepend (matrixFrame χ x)
      (covariantField (connection g (ordinaryMetricInverse g)) T (χ x))
      (v (.inl ())) (fun s => v (.inr s))).symm

theorem ordered_step_eq_covariantField {r : ℕ} (g inverse : MetricField)
    (T : CoordinateCovariantJets.Field r) (x : Point)
    (v : CoordinateCovariantJets.Slots (r + 1) → Index) :
    CoordinateCovariantJets.step g inverse T x v =
      covariantField (connection g inverse) T x
        (fun s => v (FormalOrderedTensorSlots.slotEquiv r s)) := by
  have ht : (fun s : CoordinateCovariantJets.Slots r =>
      v (FormalOrderedTensorSlots.slotEquiv r (.inr s))) = CoordinateCovariantJets.tail v := by
    funext s
    cases s <;> rfl
  unfold CoordinateCovariantJets.step covariantField ActualCovariantSlotCommutator.covariantDerivative
  rw [ht]
  rfl

/-- Literal original ordered step: ALL old derivative slots and four curvature slots. -/
theorem ordered_step_pullback {r : ℕ} (χ : Point → Point) (g : MetricField)
    (T : CoordinateCovariantJets.Field r) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x))
    (v : CoordinateCovariantJets.Slots (r + 1) → Index) :
    CoordinateCovariantJets.step (pullback χ g) (ordinaryMetricInverse (pullback χ g))
        (tensorPullback χ T) x v =
      tensorPullback χ (CoordinateCovariantJets.step g (ordinaryMetricInverse g) T) x v := by
  have hc := covariantField_pullback χ g T x hχ hg hs hd hT
    (fun s => v (FormalOrderedTensorSlots.slotEquiv r s))
  have hr := FormalOrderedTensorSlots.transform_reindex (FormalOrderedTensorSlots.slotEquiv r)
    (matrixFrame χ x) (covariantField (connection g (ordinaryMetricInverse g)) T (χ x)) v
  have he : (fun w : CoordinateCovariantJets.Slots (r + 1) → Index =>
      covariantField (connection g (ordinaryMetricInverse g)) T (χ x)
        (fun s => w (FormalOrderedTensorSlots.slotEquiv r s))) =
      CoordinateCovariantJets.step g (ordinaryMetricInverse g) T (χ x) := by
    funext w
    exact (ordered_step_eq_covariantField g (ordinaryMetricInverse g) T (χ x) w).symm
  exact (ordered_step_eq_covariantField (pullback χ g) (ordinaryMetricInverse (pullback χ g))
    (tensorPullback χ T) x v).trans (hc.trans (hr.symm.trans
      (congrArg (fun F => FormalFiniteCovariantTensor.transform (matrixFrame χ x) F v) he)))

end Actual

end ProjectiveTwistorEinsteinGerms.ActualTensorCoordinateNaturality
