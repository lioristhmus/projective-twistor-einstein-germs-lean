module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTensorCoordinateNaturality

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualDoubleCovariantNaturality

open FixedTangent PlaneWaves CoordinateFields Filter Matrix
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualCoordinateCalculus ActualSpinTaylor ActualMetricCovariantSlotCommutator
open ActualTensorCoordinateNaturality
open ActualCovariantSlotCommutator (connectionAction covariantDerivative secondCovariantDerivative)
open scoped BigOperators Topology

theorem pullback_analytic_at (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x)) :
    ∀ i j, AnalyticAt ℂ (fun y => pullback χ g y i j) x := by
  intro i j
  change AnalyticAt ℂ (fun y => ∑ q : Index,
    (∑ p : Index, jacobian χ y p i * g (χ y) p q) * jacobian χ y q j) x
  apply Finset.analyticAt_fun_sum
  intro q _
  apply AnalyticAt.fun_mul _ (jacobian_analytic_at χ x hχ q j)
  apply Finset.analyticAt_fun_sum
  intro p _
  exact (jacobian_analytic_at χ x hχ p i).fun_mul ((hg p q).comp hχ)

theorem coordinate_hypotheses (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, AnalyticAt ℂ χ y ∧
      (∀ p q, AnalyticAt ℂ (fun z => g z p q) (χ y)) ∧
      (∀ᶠ z in 𝓝 (χ y), ∀ p q, g z p q = g z q p) ∧
      (pullback χ g y).det ≠ 0 := by
  have hG : ∀ᶠ z in 𝓝 (χ x), ∀ p q, AnalyticAt ℂ (fun y => g y p q) z :=
    eventually_all.mpr (fun p => eventually_all.mpr (fun q => (hg p q).eventually_analyticAt))
  have hdet : AnalyticAt ℂ (fun y => (pullback χ g y).det) x :=
    AnalyticMatrixInverse.analyticAt_det (pullback χ g) (pullback_analytic_at χ g x hχ hg)
  have hN : ({0}ᶜ : Set ℂ) ∈ 𝓝 ((pullback χ g x).det) :=
    isOpen_compl_singleton.mem_nhds
      (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hd)
  filter_upwards [hχ.eventually_analyticAt, hχ.continuousAt.tendsto.eventually hG,
    hχ.continuousAt.tendsto.eventually hs.eventually_nhds,
    hdet.continuousAt.tendsto.eventually hN] with y hχy hgy hsy hdy
  exact ⟨hχy, hgy, hsy, hdy⟩

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem covariantField_germ_congr (Γ : Point → Index → Index → Index → ℂ)
    (T U : Point → (σ → Index) → ℂ) (x : Point) (he : T =ᶠ[𝓝 x] U)
    (v : (Unit ⊕ σ) → Index) : covariantField Γ T x v = covariantField Γ U x v := by
  have hp := coordPartial_congr
    (he.mono (fun _ h => congrArg (fun F => F (fun s => v (.inr s))) h)) (v (.inl ()))
  unfold covariantField covariantDerivative
  rw [hp, he.self_of_nhds]

theorem covariantField_pullback_germ (χ : Point → Point) (g : MetricField)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x)) :
    covariantField (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
        (tensorPullback χ T) =ᶠ[𝓝 x]
      tensorPullback χ (covariantField (connection g (ordinaryMetricInverse g)) T) := by
  have hTa : ∀ᶠ z in 𝓝 (χ x), ∀ w, AnalyticAt ℂ (fun y => T y w) z :=
    eventually_all.mpr (fun w => (hT w).eventually_analyticAt)
  filter_upwards [coordinate_hypotheses χ g x hχ hg hs hd,
    hχ.continuousAt.tendsto.eventually hTa] with y hy hTy
  funext v
  exact covariantField_pullback χ g T y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 hTy v

/-- The first naturality identity is transported as a GERM before differentiating again. -/
theorem double_covariantField_pullback (χ : Point → Point) (g : MetricField)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x))
    (v : (Unit ⊕ (Unit ⊕ σ)) → Index) :
    covariantField (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
        (covariantField (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
          (tensorPullback χ T)) x v =
      tensorPullback χ (covariantField (connection g (ordinaryMetricInverse g))
        (covariantField (connection g (ordinaryMetricInverse g)) T)) x v := by
  have hΓ : ∀ a i m, AnalyticAt ℂ
      (fun y => connection g (ordinaryMetricInverse g) y a i m) (χ x) :=
    fun a i m => analyticAt_connection g (χ x) hg
      (ActualLCTransformation.pullback_det_factors χ g x hd).2 a i m
  have hDT := fun w => covariantField_analytic (connection g (ordinaryMetricInverse g))
    T (χ x) hΓ hT w
  exact (covariantField_germ_congr
    (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g))) _ _ x
    (covariantField_pullback_germ χ g T x hχ hg hs hd hT) v).trans
    (covariantField_pullback χ g (covariantField (connection g (ordinaryMetricInverse g)) T)
      x hχ hg hs hd hDT v)

def cons (a : Index) (v : σ → Index) : (Unit ⊕ σ) → Index :=
  Sum.elim (fun _ : Unit => a) v

omit [Fintype σ] in
private theorem cons_update_tail (b m : Index) (v : σ → Index) (s : σ) :
    Function.update (cons b v) (.inr s) m = cons b (Function.update v s m) := by
  funext t
  rcases t with u | t
  · cases u
    simp [cons]
  · simp [cons]

/-- Includes the connection correction on the newly introduced derivative slot. -/
theorem covariantField_second (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (x : Point) (a b : Index) (v : σ → Index) :
    covariantField Γ (covariantField Γ T) x (cons a (cons b v)) =
      secondCovariantDerivative Γ T a b x v := by
  have hC : connectionAction (Γ x a) (covariantField Γ T x) (cons b v) =
      (∑ m : Index, Γ x a b m * covariantDerivative Γ T m x v) +
      connectionAction (Γ x a) (fun w => covariantDerivative Γ T b x w) v := by
    unfold connectionAction
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [cons_update_tail]
    rfl
  change coordPartial a (fun y => covariantDerivative Γ T b y v) x -
    connectionAction (Γ x a) (covariantField Γ T x) (cons b v) = _
  rw [hC]
  unfold secondCovariantDerivative
  ring

theorem transform_second (M : Index → Point)
    (Γ : Point → Index → Index → Index → ℂ) (T : Point → (σ → Index) → ℂ)
    (x : Point) (a b : Index) (v : σ → Index) :
    FormalFiniteCovariantTensor.transform M (covariantField Γ (covariantField Γ T) x)
        (cons a (cons b v)) =
      ∑ q : Index, ∑ r : Index, M a q * M b r *
        FormalFiniteCovariantTensor.transform M
          (fun w => secondCovariantDerivative Γ T q r x w) v := by
  calc
    _ = ∑ q : Index, M a q * FormalFiniteCovariantTensor.transform M
        (fun w => covariantField Γ (covariantField Γ T) x (cons q w)) (cons b v) :=
      FormalFiniteCovariantTensor.transform_prepend M _ a (cons b v)
    _ = ∑ q : Index, M a q * (∑ r : Index, M b r *
        FormalFiniteCovariantTensor.transform M
          (fun w => covariantField Γ (covariantField Γ T) x (cons q (cons r w))) v) := by
      apply Finset.sum_congr rfl
      intro q _
      exact congrArg (fun z : ℂ => M a q * z)
        (FormalFiniteCovariantTensor.transform_prepend M _ b v)
    _ = _ := by
      simp_rw [covariantField_second, Finset.mul_sum, mul_assoc]

theorem second_covariant_pullback (χ : Point → Point) (g : MetricField)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x))
    (a b : Index) (v : σ → Index) :
    secondCovariantDerivative
        (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
        (tensorPullback χ T) a b x v =
      ∑ q : Index, ∑ r : Index, jacobian χ x q a * jacobian χ x r b *
        FormalFiniteCovariantTensor.transform (matrixFrame χ x)
          (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g))
            T q r (χ x) w) v :=
  (covariantField_second _ (tensorPullback χ T) x a b v).symm.trans
    ((double_covariantField_pullback χ g T x hχ hg hs hd hT (cons a (cons b v))).trans
      (transform_second (matrixFrame χ x) (connection g (ordinaryMetricInverse g)) T (χ x) a b v))

theorem commutator_pullback (χ : Point → Point) (g : MetricField)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x))
    (a b : Index) (v : σ → Index) :
    secondCovariantDerivative
        (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
        (tensorPullback χ T) a b x v -
      secondCovariantDerivative
        (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)))
        (tensorPullback χ T) b a x v =
      ∑ q : Index, ∑ r : Index, jacobian χ x q a * jacobian χ x r b *
        FormalFiniteCovariantTensor.transform (matrixFrame χ x)
          (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T q r (χ x) w -
            secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T r q (χ x) w) v := by
  let F := fun q r => FormalFiniteCovariantTensor.transform (matrixFrame χ x)
    (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T q r (χ x) w) v
  have hswap : (∑ q : Index, ∑ r : Index, jacobian χ x q b * jacobian χ x r a * F q r) =
      ∑ q : Index, ∑ r : Index, jacobian χ x q a * jacobian χ x r b * F r q := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [second_covariant_pullback χ g T x hχ hg hs hd hT a b v,
    second_covariant_pullback χ g T x hχ hg hs hd hT b a v, hswap,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [show (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T q r (χ x) w -
      secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T r q (χ x) w) =
      (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T q r (χ x) w) -
      (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T r q (χ x) w) from rfl,
    FormalFiniteCovariantTensor.transform_sub]
  ring

/-- Actual curvature action naturality, derived from BOTH genuine all-slot commutators. -/
theorem curvature_action_pullback (χ : Point → Point) (g : MetricField)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) (χ x))
    (a b : Index) (v : σ → Index) :
    connectionAction
        (raisedCurvature (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b)
        (tensorPullback χ T x) v =
      ∑ q : Index, ∑ r : Index, jacobian χ x q a * jacobian χ x r b *
        FormalFiniteCovariantTensor.transform (matrixFrame χ x)
          (connectionAction (raisedCurvature g (ordinaryMetricInverse g) (χ x) q r) (T (χ x))) v := by
  have hΓ : ∀ a i m, AnalyticAt ℂ
      (fun y => connection g (ordinaryMetricInverse g) y a i m) (χ x) :=
    fun a i m => analyticAt_connection g (χ x) hg
      (ActualLCTransformation.pullback_det_factors χ g x hd).2 a i m
  have hΓH : ∀ a i m, AnalyticAt ℂ
      (fun y => connection (pullback χ g) (ordinaryMetricInverse (pullback χ g)) y a i m) x :=
    fun a i m => analyticAt_connection (pullback χ g) x
      (pullback_analytic_at χ g x hχ hg) hd a i m
  have hSH : ∀ᶠ y in 𝓝 x, ∀ i j, pullback χ g y i j = pullback χ g y j i := by
    filter_upwards [hχ.continuousAt.tendsto.eventually hs] with y hy
    exact ActualNonlinearMetricPullback.pullback_symmetric_at χ g y hy
  have hCH := ActualCovariantSlotCommutator.all_covariant_slot_commutator
    (connection (pullback χ g) (ordinaryMetricInverse (pullback χ g))) (tensorPullback χ T) x
    hΓH (fun w => tensorPullback_analytic χ T x hχ hT w)
    (connection_torsion_free (pullback χ g) x hSH) a b v
  have hCG := fun q r w => ActualCovariantSlotCommutator.all_covariant_slot_commutator
    (connection g (ordinaryMetricInverse g)) T (χ x) hΓ hT
    (connection_torsion_free g (χ x) hs) q r w
  have hn (q r : Index) :
      FormalFiniteCovariantTensor.transform (matrixFrame χ x)
        (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T q r (χ x) w -
          secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T r q (χ x) w) v =
      -FormalFiniteCovariantTensor.transform (matrixFrame χ x)
        (connectionAction (raisedCurvature g (ordinaryMetricInverse g) (χ x) q r) (T (χ x))) v := by
    have hf : (fun w => secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T q r (χ x) w -
        secondCovariantDerivative (connection g (ordinaryMetricInverse g)) T r q (χ x) w) =
        fun w => -connectionAction (raisedCurvature g (ordinaryMetricInverse g) (χ x) q r) (T (χ x)) w := by
      funext w
      exact hCG q r w
    rw [hf]
    simp only [FormalFiniteCovariantTensor.transform, mul_neg, Finset.sum_neg_distrib]
  apply neg_injective
  exact hCH.symm.trans ((commutator_pullback χ g T x hχ hg hs hd hT a b v).trans (by
    simp_rw [hn, mul_neg, Finset.sum_neg_distrib]))

theorem unit_transform (M : Index → Point) (F : Index → ℂ) (v : Unit → Index) :
    FormalFiniteCovariantTensor.transform M (fun w : Unit → Index => F (w ())) v =
      ∑ p : Index, M (v ()) p * F p := by
  unfold FormalFiniteCovariantTensor.transform
  rw [FormalFiniteCovariantTensor.sum_unit_functions]
  simp only [Fintype.prod_unique]

def coordinateCovector (p : Index) : Point → (Unit → Index) → ℂ :=
  fun _ w => Pi.single (M := fun _ : Index => ℂ) p 1 (w ())

theorem unit_action (R : Index → Index → ℂ) (p : Index) (x : Point) (v : Unit → Index) :
    connectionAction R (coordinateCovector p x) v = R (v ()) p := by
  simp only [connectionAction, Fintype.sum_unique, coordinateCovector, Function.update_self]
  simp [Pi.single_apply]

theorem tensorPullback_coordinateCovector (χ : Point → Point) (p : Index) (x : Point)
    (v : Unit → Index) : tensorPullback χ (coordinateCovector p) x v = jacobian χ x p (v ()) := by
  have h := unit_transform (matrixFrame χ x)
    (fun s => Pi.single (M := fun _ : Index => ℂ) p 1 s) v
  exact h.trans (by simp [Pi.single_apply, matrixFrame])

/-- A constant coordinate covector separates the actual raised curvature output. -/
theorem raised_curvature_formula (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (a b c p : Index) :
    (∑ m : Index, raisedCurvature (pullback χ g) (ordinaryMetricInverse (pullback χ g))
        x a b c m * jacobian χ x p m) =
      ∑ q : Index, ∑ r : Index, jacobian χ x q a * jacobian χ x r b *
        (∑ s : Index, jacobian χ x s c * raisedCurvature g (ordinaryMetricInverse g) (χ x) q r s p) := by
  have hc := curvature_action_pullback χ g (coordinateCovector p) x hχ hg hs hd
    (fun _ => analyticAt_const) a b (fun _ : Unit => c)
  have hL : connectionAction
      (raisedCurvature (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b)
      (tensorPullback χ (coordinateCovector p) x) (fun _ : Unit => c) =
      ∑ m : Index, raisedCurvature (pullback χ g) (ordinaryMetricInverse (pullback χ g))
        x a b c m * jacobian χ x p m := by
    simp only [connectionAction, Fintype.sum_unique, tensorPullback_coordinateCovector,
      Function.update_self]
  have hR (q r : Index) : FormalFiniteCovariantTensor.transform (matrixFrame χ x)
      (connectionAction (raisedCurvature g (ordinaryMetricInverse g) (χ x) q r)
        (coordinateCovector p (χ x))) (fun _ : Unit => c) =
      ∑ s : Index, jacobian χ x s c * raisedCurvature g (ordinaryMetricInverse g) (χ x) q r s p := by
    have he : connectionAction (raisedCurvature g (ordinaryMetricInverse g) (χ x) q r)
        (coordinateCovector p (χ x)) =
        fun w : Unit → Index => raisedCurvature g (ordinaryMetricInverse g) (χ x) q r (w ()) p := by
      funext w
      exact unit_action _ p (χ x) w
    rw [he]
    exact unit_transform (matrixFrame χ x)
      (fun s => raisedCurvature g (ordinaryMetricInverse g) (χ x) q r s p) (fun _ : Unit => c)
  apply hL.symm.trans (hc.trans _)
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (fun z : ℂ => jacobian χ x q a * jacobian χ x r b * z) (hR q r)

/-- FULL actual Riemann, with the original last-slot metric lowering. -/
theorem full_curvature_formula (χ : Point → Point) (g : MetricField) (x : Point)
    (hχ : AnalyticAt ℂ χ x)
    (hg : ∀ p q, AnalyticAt ℂ (fun y => g y p q) (χ x))
    (hs : ∀ᶠ y in 𝓝 (χ x), ∀ p q, g y p q = g y q p)
    (hd : (pullback χ g x).det ≠ 0) (a b c d : Index) :
    curvature (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b c d =
      ∑ q : Index, ∑ r : Index, ∑ s : Index,
        (jacobian χ x q a * jacobian χ x r b * jacobian χ x s c) *
          (∑ t : Index, jacobian χ x t d * curvature g (ordinaryMetricInverse g) (χ x) q r s t) := by
  let J := jacobian χ x
  let W : Point := fun m =>
    raisedCurvature (pullback χ g) (ordinaryMetricInverse (pullback χ g)) x a b c m
  let V : Index → Index → Index → Point := fun q r s p =>
    raisedCurvature g (ordinaryMetricInverse g) (χ x) q r s p
  have hR : J *ᵥ W = ∑ q : Index, ∑ r : Index, ∑ s : Index,
      (J q a * J r b * J s c) • V q r s := by
    funext p
    have hr := raised_curvature_formula χ g x hχ hg hs hd a b c p
    have hl : (J *ᵥ W) p = ∑ m : Index, W m * J p m := by
      change (∑ m : Index, J p m * W m) = _
      apply Finset.sum_congr rfl
      intro m _
      exact mul_comm _ _
    apply hl.trans (hr.trans _)
    simp only [J, V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  calc
    _ = (pullback χ g x *ᵥ W) d := rfl
    _ = (J.transpose *ᵥ (g (χ x) *ᵥ (J *ᵥ W))) d := by
      simp only [pullback, J, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (J.transpose *ᵥ (g (χ x) *ᵥ (∑ q : Index, ∑ r : Index, ∑ s : Index,
        (J q a * J r b * J s c) • V q r s))) d :=
      congrArg (fun w : Point => (J.transpose *ᵥ (g (χ x) *ᵥ w)) d) hR
    _ = _ := by
      change (J.transpose.mulVecLin ((g (χ x)).mulVecLin
        (∑ q : Index, ∑ r : Index, ∑ s : Index, (J q a * J r b * J s c) • V q r s))) d = _
      simp only [map_sum, map_smul, Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl

end ProjectiveTwistorEinsteinGerms.ActualDoubleCovariantNaturality
