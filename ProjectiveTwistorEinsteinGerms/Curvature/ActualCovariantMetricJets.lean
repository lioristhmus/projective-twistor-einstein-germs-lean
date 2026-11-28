module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinSolder
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateCovariantJets
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NoncommRing
public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianCoordinateRicci
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateLinearization
public import ProjectiveTwistorEinsteinGerms.Curvature.FrameContraction
public import ProjectiveTwistorEinsteinGerms.Curvature.NativeAlgebraic
public import ProjectiveTwistorEinsteinGerms.Curvature.NativeBianchi
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import ProjectiveTwistorEinsteinGerms.Curvature.TensorFamily
public import ProjectiveTwistorEinsteinGerms.Curvature.NativeCompletion
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteRightHandSide
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCommutator
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Logic.Equiv.Prod
public import ProjectiveTwistorEinsteinGerms.Curvature.PolynomialCandidate
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalRealForm
public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveJacobian
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
Actual all-slot covariant calculus, full Riemann jets and metric identities.
The actual-metric callers retain every ordered slot. Immutable source candidates,
kernel feedback and subsequent proof repairs are tracked in the local notes.
These intermediate statements do not assert A.3 completion.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace ProjectiveTwistorEinsteinGerms.ActualCovariantSlotCommutator

open FixedTangent PlaneWaves CoordinateFields DirectionalDerivatives
open scoped BigOperators Topology
open Filter

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The row is the lower tensor input and the column is the inserted upper index. -/
def connectionAction (A : Index → Index → ℂ) (T : (σ → Index) → ℂ)
    (v : σ → Index) : ℂ :=
  ∑ s : σ, ∑ m : Index, A (v s) m * T (Function.update v s m)

def covariantDerivative (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (a : Index) (x : Point) (v : σ → Index) : ℂ :=
  coordPartial a (fun y => T y v) x - connectionAction (Γ x a) (T x) v

/-- Includes the correction on the NEW lower derivative slot b. -/
def secondCovariantDerivative (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (a b : Index) (x : Point) (v : σ → Index) : ℂ :=
  coordPartial a (fun y => covariantDerivative Γ T b y v) x -
    (∑ m : Index, Γ x a b m * covariantDerivative Γ T m x v) -
    connectionAction (Γ x a) (fun w => covariantDerivative Γ T b x w) v

/-- Literal order/sign of CoordinateFields.raisedCurvature. -/
def raisedConnectionCurvature (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (a b c m : Index) : ℂ :=
  coordPartial a (fun y => Γ y b c m) x -
    coordPartial b (fun y => Γ y a c m) x +
    ∑ n : Index, (Γ x a n m * Γ x b c n - Γ x b n m * Γ x a c n)

private def localAction (A : Index → Index → ℂ) (T : (σ → Index) → ℂ)
    (s : σ) (v : σ → Index) : ℂ :=
  ∑ m : Index, A (v s) m * T (Function.update v s m)

private def rowProduct (A B : Index → Index → ℂ) (c m : Index) : ℂ :=
  ∑ n : Index, A c n * B n m

private theorem action_matrix_sub (A B : Index → Index → ℂ)
    (T : (σ → Index) → ℂ) (v : σ → Index) :
    connectionAction (fun c m => A c m - B c m) T v =
      connectionAction A T v - connectionAction B T v := by
  simp only [connectionAction, sub_mul, Finset.sum_sub_distrib]

private theorem action_tensor_sub (A : Index → Index → ℂ)
    (T U : (σ → Index) → ℂ) (v : σ → Index) :
    connectionAction A (fun w => T w - U w) v =
      connectionAction A T v - connectionAction A U v := by
  simp only [connectionAction, mul_sub, Finset.sum_sub_distrib]

omit [Fintype σ] in
private theorem local_sum {τ : Type*} [Fintype τ]
    (A : Index → Index → ℂ) (T : τ → (σ → Index) → ℂ)
    (s : σ) (v : σ → Index) :
    localAction A (fun w => ∑ t : τ, T t w) s v =
      ∑ t : τ, localAction A (T t) s v := by
  simp only [localAction, Finset.mul_sum]
  exact Finset.sum_comm

omit [Fintype σ] in
private theorem local_same (A B : Index → Index → ℂ)
    (T : (σ → Index) → ℂ) (s : σ) (v : σ → Index) :
    localAction A (fun w => localAction B T s w) s v =
      localAction (rowProduct A B) T s v := by
  simp only [localAction, Function.update_self, Function.update_idem,
    Finset.mul_sum, rowProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  ring

omit [Fintype σ] in
private theorem local_distinct (A B : Index → Index → ℂ)
    (T : (σ → Index) → ℂ) (s t : σ) (v : σ → Index) (hst : s ≠ t) :
    localAction A (fun w => localAction B T t w) s v =
      localAction B (fun w => localAction A T s w) t v := by
  simp only [localAction, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [Function.update_of_ne hst.symm, Function.update_of_ne hst,
    Function.update_comm hst m n v]
  ring

private theorem action_twice (A B : Index → Index → ℂ)
    (T : (σ → Index) → ℂ) (v : σ → Index) :
    connectionAction A (fun w => connectionAction B T w) v =
      ∑ s : σ, ∑ t : σ, localAction A (fun w => localAction B T t w) s v := by
  change (∑ s : σ, localAction A (fun w => ∑ t : σ, localAction B T t w) s v) = _
  apply Finset.sum_congr rfl
  intro s _
  exact local_sum A (fun t w => localAction B T t w) s v

private theorem action_commutator (A B : Index → Index → ℂ)
    (T : (σ → Index) → ℂ) (v : σ → Index) :
    connectionAction A (fun w => connectionAction B T w) v -
        connectionAction B (fun w => connectionAction A T w) v =
      connectionAction (fun c m => rowProduct A B c m - rowProduct B A c m) T v := by
  have hSwap : (∑ t : σ, ∑ s : σ,
      localAction B (fun w => localAction A T s w) t v) =
      ∑ s : σ, ∑ t : σ, localAction B (fun w => localAction A T s w) t v :=
    Finset.sum_comm
  rw [action_twice A B, action_twice B A, hSwap, ← Finset.sum_sub_distrib]
  change (∑ s : σ,
      ((∑ t : σ, localAction A (fun w => localAction B T t w) s v) -
        ∑ t : σ, localAction B (fun w => localAction A T s w) t v)) =
    ∑ s : σ, localAction (fun c m => rowProduct A B c m - rowProduct B A c m) T s v
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_sub_distrib]
  calc
    (∑ t : σ, (localAction A (fun w => localAction B T t w) s v -
        localAction B (fun w => localAction A T s w) t v)) =
        localAction A (fun w => localAction B T s w) s v -
          localAction B (fun w => localAction A T s w) s v := by
      apply Finset.sum_eq_single s
      · intro t _ hts
        exact sub_eq_zero.mpr (local_distinct A B T s t v hts.symm)
      · intro hs
        exact False.elim (hs (Finset.mem_univ s))
    _ = _ := by
      rw [local_same, local_same]
      simp only [localAction, sub_mul, Finset.sum_sub_distrib]

private theorem partial_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a f x = directional (Pi.single a (1 : ℂ)) f x := by
  have he (z : ℂ) : x + z • Pi.single a (1 : ℂ) = shift x a z := by
    funext j
    by_cases hj : j = a
    · subst j; simp [shift]
    · simp [shift, hj]
  simpa only [he, coordPartial] using!
    line_deriv_eq_directional hf (Pi.single a (1 : ℂ))

private theorem analytic_partial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : coordPartial a f =ᶠ[𝓝 x] directional (Pi.single a (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy a)
  exact (analyticAt_directional hf (Pi.single a (1 : ℂ))).congr he.symm

private theorem partial_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have he (c : Index) : coordPartial c f =ᶠ[𝓝 x]
      directional (Pi.single c (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy c)
  rw [partial_directional (analytic_partial hf b) a,
    partial_directional (analytic_partial hf a) b]
  have hb := congrArg (fun D : Point →L[ℂ] ℂ => D (Pi.single a (1 : ℂ)))
    ((he b).fderiv_eq (𝕜 := ℂ))
  have ha := congrArg (fun D : Point →L[ℂ] ℂ => D (Pi.single b (1 : ℂ)))
    ((he a).fderiv_eq (𝕜 := ℂ))
  exact hb.trans ((directional_commute hf _ _).trans ha.symm)

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hf'.comp (f := shift x a) (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem analytic_action (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hΓ : ∀ a c m, AnalyticAt ℂ (fun y => Γ y a c m) x)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x) (b : Index) (v : σ → Index) :
    AnalyticAt ℂ (fun y => connectionAction (Γ y b) (T y) v) x := by
  unfold connectionAction
  apply Finset.analyticAt_fun_sum
  intro s _
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (hΓ b (v s) m).fun_mul (hT (Function.update v s m))

private theorem partial_action (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hΓ : ∀ a c m, AnalyticAt ℂ (fun y => Γ y a c m) x)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x) (a b : Index) (v : σ → Index) :
    coordPartial a (fun y => connectionAction (Γ y b) (T y) v) x =
      connectionAction (fun c m => coordPartial a (fun y => Γ y b c m) x) (T x) v +
      connectionAction (Γ x b) (fun w => coordPartial a (fun y => T y w) x) v := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun s _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun m _ =>
      (line_hasDerivAt (hΓ b (v s) m) a).fun_mul
        (line_hasDerivAt (hT (Function.update v s m)) a)))
  simpa only [connectionAction, coordPartial, shift_zero, Finset.sum_add_distrib] using! hd.deriv

private theorem partial_covariant (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hΓ : ∀ a c m, AnalyticAt ℂ (fun y => Γ y a c m) x)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x) (a b : Index) (v : σ → Index) :
    coordPartial a (fun y => covariantDerivative Γ T b y v) x =
      coordPartial a (coordPartial b (fun y => T y v)) x -
      connectionAction (fun c m => coordPartial a (fun y => Γ y b c m) x) (T x) v -
      connectionAction (Γ x b) (fun w => coordPartial a (fun y => T y w) x) v := by
  have hd := (line_hasDerivAt (analytic_partial (hT v) b) a).fun_sub
    (line_hasDerivAt (analytic_action Γ T x hΓ hT b v) a)
  have he : coordPartial a (fun y => covariantDerivative Γ T b y v) x =
      coordPartial a (coordPartial b (fun y => T y v)) x -
        coordPartial a (fun y => connectionAction (Γ y b) (T y) v) x := by
    simpa only [covariantDerivative, coordPartial] using! hd.deriv
  rw [he, partial_action Γ T x hΓ hT a b v]
  ring

private theorem second_expansion (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hΓ : ∀ a c m, AnalyticAt ℂ (fun y => Γ y a c m) x)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x) (a b : Index) (v : σ → Index) :
    secondCovariantDerivative Γ T a b x v =
      coordPartial a (coordPartial b (fun y => T y v)) x -
      connectionAction (fun c m => coordPartial a (fun y => Γ y b c m) x) (T x) v -
      connectionAction (Γ x b) (fun w => coordPartial a (fun y => T y w) x) v -
      (∑ m : Index, Γ x a b m * covariantDerivative Γ T m x v) -
      connectionAction (Γ x a) (fun w => coordPartial b (fun y => T y w) x) v +
      connectionAction (Γ x a) (fun w => connectionAction (Γ x b) (T x) w) v := by
  unfold secondCovariantDerivative
  rw [partial_covariant Γ T x hΓ hT a b v]
  rw [show (fun w => covariantDerivative Γ T b x w) =
      (fun w => coordPartial b (fun y => T y w) x - connectionAction (Γ x b) (T x) w) from rfl,
    action_tensor_sub]
  ring

private theorem curvature_action (Γ : Point → Index → Index → Index → ℂ)
    (T : (σ → Index) → ℂ) (x : Point) (a b : Index) (v : σ → Index) :
    connectionAction (raisedConnectionCurvature Γ x a b) T v =
      connectionAction (fun c m => coordPartial a (fun y => Γ y b c m) x) T v -
      connectionAction (fun c m => coordPartial b (fun y => Γ y a c m) x) T v -
      connectionAction (fun c m => rowProduct (Γ x a) (Γ x b) c m -
        rowProduct (Γ x b) (Γ x a) c m) T v := by
  have hR : raisedConnectionCurvature Γ x a b = fun c m =>
      (coordPartial a (fun y => Γ y b c m) x - coordPartial b (fun y => Γ y a c m) x) -
        (rowProduct (Γ x a) (Γ x b) c m - rowProduct (Γ x b) (Γ x a) c m) := by
    funext c m
    have hAB : (∑ n : Index, Γ x a n m * Γ x b c n) = rowProduct (Γ x b) (Γ x a) c m := by
      apply Finset.sum_congr rfl
      intro n _
      exact mul_comm _ _
    have hBA : (∑ n : Index, Γ x b n m * Γ x a c n) = rowProduct (Γ x a) (Γ x b) c m := by
      apply Finset.sum_congr rfl
      intro n _
      exact mul_comm _ _
    simp only [raisedConnectionCurvature, Finset.sum_sub_distrib, hAB, hBA]
    ring
  rw [hR, action_matrix_sub, action_matrix_sub]

/-- All finite covariant slots; only actual analytic entries and torsion-free
connection coefficients at the point are required. The empty slot type is allowed. -/
theorem all_covariant_slot_commutator
    (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (x : Point)
    (hΓ : ∀ a c m, AnalyticAt ℂ (fun y => Γ y a c m) x)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x)
    (hTor : ∀ a b m, Γ x a b m = Γ x b a m)
    (a b : Index) (v : σ → Index) :
    secondCovariantDerivative Γ T a b x v - secondCovariantDerivative Γ T b a x v =
      -(∑ s : σ, ∑ m : Index,
        raisedConnectionCurvature Γ x a b (v s) m * T x (Function.update v s m)) := by
  rw [second_expansion Γ T x hΓ hT a b v, second_expansion Γ T x hΓ hT b a v,
    partial_commute (hT v) a b]
  have ht : (∑ m : Index, Γ x a b m * covariantDerivative Γ T m x v) =
      ∑ m : Index, Γ x b a m * covariantDerivative Γ T m x v := by
    apply Finset.sum_congr rfl
    intro m _
    rw [hTor a b m]
  rw [ht]
  have hc := action_commutator (Γ x a) (Γ x b) (T x) v
  have hR := curvature_action Γ (T x) x a b v
  change _ = -connectionAction (raisedConnectionCurvature Γ x a b) (T x) v
  linear_combination hc + hR

/-- Add the next OUTER derivative direction, leaving all old derivative and
curvature slots in their original order. -/
def prepend {r : ℕ} (a : Index) (v : CoordinateCovariantJets.Slots r → Index) :
    CoordinateCovariantJets.Slots (r + 1) → Index :=
  Sum.elim (Fin.cases a (fun i => v (.inl i))) (fun k => v (.inr k))

private theorem prepend_zero {r : ℕ} (a : Index)
    (v : CoordinateCovariantJets.Slots r → Index) : prepend a v (.inl 0) = a := rfl

private theorem prepend_derivative {r : ℕ} (a : Index)
    (v : CoordinateCovariantJets.Slots r → Index) (i : Fin r) :
    prepend a v (.inl i.succ) = v (.inl i) := rfl

private theorem prepend_curvature {r : ℕ} (a : Index)
    (v : CoordinateCovariantJets.Slots r → Index) (k : Fin 4) :
    prepend a v (.inr k) = v (.inr k) := rfl

private theorem tail_prepend {r : ℕ} (a : Index) (v : CoordinateCovariantJets.Slots r → Index) :
    CoordinateCovariantJets.tail (prepend a v) = v := by
  funext s
  cases s with
  | inl i => rfl
  | inr k => rfl

theorem step_prepend (g inverse : MetricField) {r : ℕ}
    (T : CoordinateCovariantJets.Field r) (x : Point) (a : Index)
    (v : CoordinateCovariantJets.Slots r → Index) :
    CoordinateCovariantJets.step g inverse T x (prepend a v) =
      covariantDerivative (connection g inverse) T a x v := by
  unfold CoordinateCovariantJets.step
  rw [tail_prepend]
  rfl

private theorem update_prepend_zero {r : ℕ} (b m : Index)
    (v : CoordinateCovariantJets.Slots r → Index) :
    Function.update (prepend b v) (.inl (0 : Fin (r + 1))) m = prepend m v := by
  funext s
  cases s with
  | inl i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [prepend]
      · simp [prepend, Function.update]
  | inr k => simp [prepend, Function.update]

private theorem update_prepend_derivative {r : ℕ} (b m : Index)
    (v : CoordinateCovariantJets.Slots r → Index) (i : Fin r) :
    Function.update (prepend b v) (.inl i.succ) m =
      prepend b (Function.update v (.inl i) m) := by
  funext s
  cases s with
  | inl j =>
      refine Fin.cases ?_ (fun k => ?_) j
      · have hzero : (0 : Fin (r + 1)) ≠ i.succ := fun h =>
          Fin.succ_ne_zero i h.symm
        simp [prepend, Function.update, hzero]
      · by_cases h : k = i
        · subst k; simp [prepend]
        · have hki : k.succ ≠ i.succ := fun he => h (Fin.succ_injective r he)
          simp [prepend, Function.update, h, hki]
  | inr k => simp [prepend, Function.update]

private theorem update_prepend_curvature {r : ℕ} (b m : Index)
    (v : CoordinateCovariantJets.Slots r → Index) (k : Fin 4) :
    Function.update (prepend b v) (.inr k) m =
      prepend b (Function.update v (.inr k) m) := by
  funext s
  cases s with
  | inl j =>
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [prepend, Function.update]
      · simp [prepend, Function.update]
  | inr l =>
      by_cases h : l = k
      · subst l; simp [prepend]
      · simp [prepend, Function.update, h]

private theorem twice_step (g inverse : MetricField) {r : ℕ}
    (T : CoordinateCovariantJets.Field r) (x : Point) (a b : Index)
    (v : CoordinateCovariantJets.Slots r → Index) :
    CoordinateCovariantJets.step g inverse (CoordinateCovariantJets.step g inverse T)
      x (prepend a (prepend b v)) =
      secondCovariantDerivative (connection g inverse) T a b x v := by
  rw [step_prepend]
  have hD : (fun y => CoordinateCovariantJets.step g inverse T y (prepend b v)) =
      (fun y => covariantDerivative (connection g inverse) T b y v) := by
    funext y
    exact step_prepend g inverse T y b v
  have hSum : (∑ s : CoordinateCovariantJets.Slots (r + 1), ∑ m : Index,
      connection g inverse x a (prepend b v s) m *
        CoordinateCovariantJets.step g inverse T x (Function.update (prepend b v) s m)) =
      (∑ m : Index, connection g inverse x a b m *
        covariantDerivative (connection g inverse) T m x v) +
      ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        connection g inverse x a (v s) m *
          covariantDerivative (connection g inverse) T b x (Function.update v s m) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
    simp only [prepend_zero, prepend_derivative, prepend_curvature]
    rw [Fintype.sum_sum_type]
    simp_rw [update_prepend_zero, update_prepend_derivative, update_prepend_curvature, step_prepend]
    ring
  change coordPartial a
      (fun y => CoordinateCovariantJets.step g inverse T y (prepend b v)) x -
      (∑ s : CoordinateCovariantJets.Slots (r + 1), ∑ m : Index,
        connection g inverse x a (prepend b v s) m *
          CoordinateCovariantJets.step g inverse T x (Function.update (prepend b v) s m)) =
    coordPartial a (fun y => covariantDerivative (connection g inverse) T b y v) x -
      (∑ m : Index, connection g inverse x a b m *
        covariantDerivative (connection g inverse) T m x v) -
      (∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        connection g inverse x a (v s) m *
          covariantDerivative (connection g inverse) T b x (Function.update v s m))
  rw [hD, hSum]
  ring

/-- The actual existing step, with EVERY existing derivative and curvature slot.
The regularity hypotheses are on its computed actual connection and tensor
entries, not on a supplied commutator or a desired compatibility row. -/
theorem actual_step_commutator (g inverse : MetricField) {r : ℕ}
    (T : CoordinateCovariantJets.Field r) (x : Point)
    (hΓ : ∀ a c m, AnalyticAt ℂ (fun y => connection g inverse y a c m) x)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x)
    (hTor : ∀ a b m, connection g inverse x a b m = connection g inverse x b a m)
    (a b : Index) (v : CoordinateCovariantJets.Slots r → Index) :
    CoordinateCovariantJets.step g inverse (CoordinateCovariantJets.step g inverse T)
        x (prepend a (prepend b v)) -
      CoordinateCovariantJets.step g inverse (CoordinateCovariantJets.step g inverse T)
        x (prepend b (prepend a v)) =
      -(∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        raisedCurvature g inverse x a b (v s) m * T x (Function.update v s m)) := by
  rw [twice_step, twice_step]
  exact all_covariant_slot_commutator (connection g inverse) T x hΓ hT hTor a b v

end ProjectiveTwistorEinsteinGerms.ActualCovariantSlotCommutator

namespace ProjectiveTwistorEinsteinGerms.ActualMetricCovariantSlotCommutator

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature
open scoped BigOperators Topology
open Filter

/-- The actual ordinary matrix inverse, not componentwise inversion of a Pi type. -/
def ordinaryMetricInverse (g : MetricField) : MetricField := fun y =>
  @Inv.inv (Matrix Index Index ℂ) (Matrix.inv) (g y)

private theorem analytic_partial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : GaussianCoordinateConnection.chartPartial
      (GaussianCoordinateResidual.chartIndex.symm a) f = coordPartial a f := by
    funext y
    simp only [GaussianCoordinateConnection.chartPartial, Equiv.apply_symm_apply]
  rw [← he]
  exact GaussianCoordinateRicci.analyticAt_chartPartial hf
    (GaussianCoordinateResidual.chartIndex.symm a)

private theorem partial_congr {f F : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem metricFirst_symmetric (g : MetricField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c : Index) :
    metricFirst g x a b c = metricFirst g x a c b := by
  change coordPartial a (fun y => g y b c) x = coordPartial a (fun y => g y c b) x
  exact partial_congr (hsym.mono (fun y hy => hy b c)) a

/-- Analyticity of the SAME actual Levi-Civita coefficients from only the
metric's actual scalar analytic germs and its ordinary determinant unit. -/
theorem analyticAt_connection (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0) (a b m : Index) :
    AnalyticAt ℂ (fun y => connection g (ordinaryMetricInverse g) y a b m) x := by
  simp only [connection, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_fun_sum Finset.univ
  intro n _
  change AnalyticAt ℂ (fun y => ((g y : Matrix Index Index ℂ)⁻¹ m n) *
    lowerConnection (metricFirst g y) a b n) x
  apply (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m n).fun_mul
  change AnalyticAt ℂ (fun y =>
    (coordPartial a (fun z => g z b n) y + coordPartial b (fun z => g z a n) y -
      coordPartial n (fun z => g z a b) y) / 2) x
  exact (((analytic_partial (hg b n) a).fun_add
    (analytic_partial (hg a n) b)).fun_sub (analytic_partial (hg a b) n)).div_const

/-- Nearby symmetry is enough for actual torsion-free coefficients at x.
It is not strengthened to global symmetry, and no curvature row is assumed. -/
theorem connection_torsion_free (g : MetricField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b m : Index) :
    connection g (ordinaryMetricInverse g) x a b m =
      connection g (ordinaryMetricInverse g) x b a m := by
  simp only [connection, Matrix.mulVec, dotProduct, lowerConnection]
  apply Finset.sum_congr rfl
  intro n _
  rw [metricFirst_symmetric g x hsym n a b]
  ring

/-- Existing actual step, twice, for an actual analytic symmetric det-unit
metric and its ordinary inverse. No connection-analyticity, derivative,
commutator, curvature, Bianchi, or completion witness is an extra premise. -/
theorem metric_step_commutator (g : MetricField) {r : ℕ}
    (T : CoordinateCovariantJets.Field r) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x)
    (a b : Index) (v : CoordinateCovariantJets.Slots r → Index) :
    CoordinateCovariantJets.step g (ordinaryMetricInverse g)
        (CoordinateCovariantJets.step g (ordinaryMetricInverse g) T)
        x (ActualCovariantSlotCommutator.prepend a
          (ActualCovariantSlotCommutator.prepend b v)) -
      CoordinateCovariantJets.step g (ordinaryMetricInverse g)
        (CoordinateCovariantJets.step g (ordinaryMetricInverse g) T)
        x (ActualCovariantSlotCommutator.prepend b
          (ActualCovariantSlotCommutator.prepend a v)) =
      -(∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        raisedCurvature g (ordinaryMetricInverse g) x a b (v s) m *
          T x (Function.update v s m)) := by
  exact ActualCovariantSlotCommutator.actual_step_commutator g (ordinaryMetricInverse g) T x
    (fun a c m => analyticAt_connection g x hg hdet a c m) hT
    (fun a b m => connection_torsion_free g x hsym a b m) a b v

end ProjectiveTwistorEinsteinGerms.ActualMetricCovariantSlotCommutator

namespace ProjectiveTwistorEinsteinGerms.ActualFullRiemannJets

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

/-- FULL Riemann, with the actual last-slot lowering and ordinary matrix
inverse. No Ricci or scalar term is subtracted. -/
def riemannField (g : MetricField) : Field 0 := fun x v =>
  curvature g (ordinaryMetricInverse g) x
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

/-- The original all-covariant-slot step, with FULL Riemann as its base. -/
def riemannJet (g : MetricField) : (r : ℕ) → Field r
  | 0 => riemannField g
  | r + 1 => step g (ordinaryMetricInverse g) (riemannJet g r)

theorem riemannJet_zero (g : MetricField) : riemannJet g 0 = riemannField g := rfl

theorem riemannJet_succ (g : MetricField) (r : ℕ) :
    riemannJet g (r + 1) = step g (ordinaryMetricInverse g) (riemannJet g r) := rfl

private theorem analytic_partial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : GaussianCoordinateConnection.chartPartial
      (GaussianCoordinateResidual.chartIndex.symm a) f = coordPartial a f := by
    funext y
    simp only [GaussianCoordinateConnection.chartPartial, Equiv.apply_symm_apply]
  rw [← he]
  exact GaussianCoordinateRicci.analyticAt_chartPartial hf
    (GaussianCoordinateResidual.chartIndex.symm a)

private theorem analytic_raised (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0) (a b c m : Index) :
    AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y a b c m) x := by
  unfold raisedCurvature
  apply ((analytic_partial (analyticAt_connection g x hg hdet b c m) a).fun_sub
    (analytic_partial (analyticAt_connection g x hg hdet a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum Finset.univ
  intro n _
  exact ((analyticAt_connection g x hg hdet a n m).fun_mul
    (analyticAt_connection g x hg hdet b c n)).fun_sub
      ((analyticAt_connection g x hg hdet b n m).fun_mul
        (analyticAt_connection g x hg hdet a c n))

/-- Analyticity of the same actual FULL Riemann components. Metric symmetry
is not needed for this regularity assertion. -/
theorem analyticAt_curvature (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0) (a b c d : Index) :
    AnalyticAt ℂ (fun y => curvature g (ordinaryMetricInverse g) y a b c d) x := by
  unfold curvature
  exact Finset.analyticAt_fun_sum Finset.univ (fun m _ =>
    (hg d m).fun_mul (analytic_raised g x hg hdet a b c m))

private theorem analytic_step (g : MetricField) {r : ℕ}
    (T : Field r) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x)
    (v : Slots (r + 1) → Index) :
    AnalyticAt ℂ (fun y => step g (ordinaryMetricInverse g) T y v) x := by
  change AnalyticAt ℂ (fun y =>
    coordPartial (v (.inl 0)) (fun z => T z (tail v)) y -
      ∑ s : Slots r, ∑ m : Index,
        connection g (ordinaryMetricInverse g) y (v (.inl 0)) (tail v s) m *
          T y (Function.update (tail v) s m)) x
  apply (analytic_partial (hT (tail v)) (v (.inl 0))).fun_sub
  apply Finset.analyticAt_fun_sum
  intro s _
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (analyticAt_connection g x hg hdet _ _ m).fun_mul (hT _)

/-- Every finite ordered derivative/curvature slot component is analytic,
with no tensor-regularity witness in addition to the actual metric germ. -/
theorem analyticAt_riemannJet (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0) (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun y => riemannJet g r y v) x := by
  induction r with
  | zero =>
      exact analyticAt_curvature g x hg hdet
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | succ r ih =>
      change AnalyticAt ℂ (fun y => step g (ordinaryMetricInverse g) (riemannJet g r) y v) x
      exact analytic_step g (riemannJet g r) x hg hdet (fun w => ih w) v

/-- The two outer steps of the FULL Riemann jet commute by the actual
negative curvature action on ALL r derivative and four curvature slots.
The hT input of the metric caller is supplied by the preceding theorem. -/
theorem riemannJet_step_commutator (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (r : ℕ) (a b : Index) (v : Slots r → Index) :
    riemannJet g (r + 2) x (ActualCovariantSlotCommutator.prepend a
        (ActualCovariantSlotCommutator.prepend b v)) -
      riemannJet g (r + 2) x (ActualCovariantSlotCommutator.prepend b
        (ActualCovariantSlotCommutator.prepend a v)) =
      -(∑ s : Slots r, ∑ m : Index,
        raisedCurvature g (ordinaryMetricInverse g) x a b (v s) m *
          riemannJet g r x (Function.update v s m)) := by
  change step g (ordinaryMetricInverse g)
      (step g (ordinaryMetricInverse g) (riemannJet g r))
      x (ActualCovariantSlotCommutator.prepend a
        (ActualCovariantSlotCommutator.prepend b v)) -
    step g (ordinaryMetricInverse g)
      (step g (ordinaryMetricInverse g) (riemannJet g r))
      x (ActualCovariantSlotCommutator.prepend b
        (ActualCovariantSlotCommutator.prepend a v)) = _
  exact metric_step_commutator g (riemannJet g r) x hg hdet hsym
    (fun w => analyticAt_riemannJet g x hg hdet r w) a b v

end ProjectiveTwistorEinsteinGerms.ActualFullRiemannJets

namespace ProjectiveTwistorEinsteinGerms.FiniteCoordinateCurvatureAlgebraic

open FixedTangent CoordinateCurvature OrderZeroCurvature
open scoped BigOperators

private def inversePair (inverse : Matrix Index Index ℂ)
    (u v : Index → ℂ) : ℂ :=
  ∑ m : Index, ∑ n : Index, inverse m n * u m * v n

private theorem inversePair_symm (inverse : Matrix Index Index ℂ)
    (hI : ∀ m n, inverse m n = inverse n m) (u v : Index → ℂ) :
    inversePair inverse u v = inversePair inverse v u := by
  unfold inversePair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  rw [hI n m]
  ring

private theorem lowerConnection_symmetric (first : First)
    (hD : ∀ a b c, first a b c = first a c b) (a b m : Index) :
    lowerConnection first a b m = lowerConnection first b a m := by
  unfold lowerConnection
  rw [hD m b a]
  ring

private theorem quadratic_eq_pair (inverse : Matrix Index Index ℂ)
    (first : First) (a b c d : Index) :
    quadratic inverse first a b c d =
      inversePair inverse (fun m => lowerConnection first b d m)
        (fun n => lowerConnection first a c n) -
      inversePair inverse (fun m => lowerConnection first a d m)
        (fun n => lowerConnection first b c n) := by
  unfold quadratic inversePair
  simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]

private theorem linear_algebraic (second : Second)
    (hDDcomm : ∀ a b c d, second a b c d = second b a c d)
    (hDDsym : ∀ a b c d, second a b c d = second a b d c) :
    IsAlgebraic (linear second) := by
  constructor
  · intro a b c d
    unfold linear
    ring
  · intro a b c d
    unfold linear
    ring
  · intro a b c d
    unfold linear
    rw [hDDcomm c a d b, hDDcomm d b c a,
      hDDcomm c b d a, hDDcomm d a c b,
      hDDsym a c d b, hDDsym b d c a,
      hDDsym b c d a, hDDsym a d c b]
    ring
  · intro a b c d
    unfold linear
    rw [hDDcomm b a c d, hDDcomm c a b d, hDDcomm c b a d,
      hDDsym c d b a, hDDsym b d c a, hDDsym a d c b]
    ring

private theorem quadratic_algebraic (inverse : Matrix Index Index ℂ)
    (first : First) (hI : ∀ m n, inverse m n = inverse n m)
    (hD : ∀ a b c, first a b c = first a c b) :
    IsAlgebraic (quadratic inverse first) := by
  let B : Index → Index → (Index → ℂ) :=
    fun a b m => lowerConnection first a b m
  have hB (a b : Index) : B a b = B b a := by
    funext m
    exact lowerConnection_symmetric first hD a b m
  have hQ (a b c d : Index) :
      quadratic inverse first a b c d =
        inversePair inverse (B b d) (B a c) -
          inversePair inverse (B a d) (B b c) :=
    quadratic_eq_pair inverse first a b c d
  constructor
  · intro a b c d
    rw [hQ b a c d, hQ a b c d]
    ring
  · intro a b c d
    rw [hQ a b d c, hQ a b c d,
      inversePair_symm inverse hI (B b c) (B a d),
      inversePair_symm inverse hI (B a c) (B b d)]
    ring
  · intro a b c d
    rw [hQ c d a b, hQ a b c d,
      hB d b, hB c a, hB c b, hB d a,
      inversePair_symm inverse hI (B b c) (B a d)]
  · intro a b c d
    rw [hQ a b c d, hQ b c a d, hQ c a b d,
      hB b a, hB c a, hB c b]
    ring

/-- The actual finite connection-jet expression is algebraic when its inverse
array and actual metric derivative slots have precisely their symmetries.
No algebraic curvature witness or extra curvature array is supplied. -/
theorem fromLoweredConnection_isAlgebraic (inverse : Matrix Index Index ℂ)
    (first : First) (second : Second)
    (hI : ∀ m n, inverse m n = inverse n m)
    (hD : ∀ a b c, first a b c = first a c b)
    (hDDcomm : ∀ a b c d, second a b c d = second b a c d)
    (hDDsym : ∀ a b c d, second a b c d = second a b d c) :
    IsAlgebraic (fromLoweredConnection inverse first second) := by
  have hL : IsAlgebraic (linear second) := linear_algebraic second hDDcomm hDDsym
  have hQ : IsAlgebraic (quadratic inverse first) := quadratic_algebraic inverse first hI hD
  have hEq : fromLoweredConnection inverse first second =
      (fun a b c d => linear second a b c d + quadratic inverse first a b c d) := by
    funext a b c d
    exact fromLoweredConnection_eq inverse first second hD hDDcomm a b c d
  rw [hEq]
  constructor
  · intro a b c d
    rw [hL.first_swap a b c d, hQ.first_swap a b c d]
    ring
  · intro a b c d
    rw [hL.last_swap a b c d, hQ.last_swap a b c d]
    ring
  · intro a b c d
    rw [hL.pair_swap a b c d, hQ.pair_swap a b c d]
  · intro a b c d
    have hLs := hL.bianchi a b c d
    have hQs := hQ.bianchi a b c d
    linear_combination hLs + hQs

end ProjectiveTwistorEinsteinGerms.FiniteCoordinateCurvatureAlgebraic

namespace ProjectiveTwistorEinsteinGerms.ActualMetricCurvatureAlgebraic

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature
open DirectionalDerivatives ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private theorem partial_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a f x = directional (Pi.single a (1 : ℂ)) f x := by
  have he (z : ℂ) : x + z • Pi.single a (1 : ℂ) = shift x a z := by
    funext j
    by_cases hj : j = a
    · subst j
      simp [shift]
    · simp [shift, hj]
  simpa only [he, coordPartial] using!
    line_deriv_eq_directional hf (Pi.single a (1 : ℂ))

private theorem analytic_partial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : coordPartial a f =ᶠ[𝓝 x] directional (Pi.single a (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy a)
  exact (analyticAt_directional hf (Pi.single a (1 : ℂ))).congr he.symm

private theorem partial_congr {f F : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem partial_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have he (c : Index) : coordPartial c f =ᶠ[𝓝 x]
      directional (Pi.single c (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy c)
  calc
    _ = coordPartial a (directional (Pi.single b (1 : ℂ)) f) x := partial_congr (he b) a
    _ = directional (Pi.single a (1 : ℂ))
        (directional (Pi.single b (1 : ℂ)) f) x :=
      partial_directional (analyticAt_directional hf (Pi.single b (1 : ℂ))) a
    _ = directional (Pi.single b (1 : ℂ))
        (directional (Pi.single a (1 : ℂ)) f) x := directional_commute hf _ _
    _ = coordPartial b (directional (Pi.single a (1 : ℂ)) f) x :=
      (partial_directional (analyticAt_directional hf (Pi.single a (1 : ℂ))) b).symm
    _ = coordPartial b (coordPartial a f) x := (partial_congr (he a) b).symm

private theorem lineDifferentiable_of_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : LineDifferentiable a f x := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  change DifferentiableAt ℂ (fun z : ℂ => f (shift x a z)) 0
  exact (hAt.comp (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt

private theorem metricFirst_symmetric (g : MetricField) (x : Point)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c : Index) :
    metricFirst g x a b c = metricFirst g x a c b := by
  change coordPartial a (fun y => g y b c) x = coordPartial a (fun y => g y c b) x
  exact partial_congr (hSym.mono (fun y hy => hy b c)) a

private theorem metricSecond_symmetric (g : MetricField) (x : Point)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c d : Index) :
    metricSecond g x a b c d = metricSecond g x a b d c := by
  have hFirst : (fun y => metricFirst g y b c d) =ᶠ[𝓝 x]
      (fun y => metricFirst g y b d c) :=
    hSym.eventually_nhds.mono (fun y hy => metricFirst_symmetric g y hy b c d)
  exact partial_congr hFirst a

private theorem inverse_symmetric (g : MetricField) (x : Point)
    (hSym : ∀ i j, g x i j = g x j i) (m n : Index) :
    ordinaryMetricInverse g x m n = ordinaryMetricInverse g x n m := by
  have hgT : (g x).transpose = g x := by
    ext i j
    change g x j i = g x i j
    exact hSym j i
  have hiT : (ordinaryMetricInverse g x).transpose = ordinaryMetricInverse g x := by
    change (@Inv.inv (Matrix Index Index ℂ) Matrix.inv (g x)).transpose =
      @Inv.inv (Matrix Index Index ℂ) Matrix.inv (g x)
    rw [Matrix.transpose_nonsing_inv, hgT]
  have h := congrArg (fun A : Matrix Index Index ℂ => A n m) hiT
  change ordinaryMetricInverse g x m n = ordinaryMetricInverse g x n m at h
  exact h

private theorem inverse_identity_near (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, g y * ordinaryMetricInverse g y = 1 := by
  have hUnit : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  filter_upwards [hUnit] with y hy
  simpa only [ordinaryMetricInverse] using
    (Matrix.mul_nonsing_inv (g y) (isUnit_iff_ne_zero.mpr hy))

/-- Algebraic symmetries and first Bianchi of the SAME actual lowered FULL
Riemann curvature. The inverse is the computed ordinary matrix inverse.
Nearby symmetry is not strengthened to a global metric hypothesis. -/
theorem actual_curvature_isAlgebraic (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) :
    OrderZeroCurvature.IsAlgebraic (curvature g (ordinaryMetricInverse g) x) := by
  have hInverse := inverse_identity_near g x hg hdet
  have hLineMetric (i b c : Index) : LineDifferentiable i (fun y => g y b c) x :=
    lineDifferentiable_of_analytic (hg b c) i
  have hLineFirst (i j b c : Index) :
      LineDifferentiable i (fun y => metricFirst g y j b c) x :=
    lineDifferentiable_of_analytic (analytic_partial (hg b c) j) i
  have hInvAn (m n : Index) :
      AnalyticAt ℂ (fun y => ordinaryMetricInverse g y m n) x := by
    simpa only [ordinaryMetricInverse] using
      (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m n)
  have hLineInverse (i m n : Index) :
      LineDifferentiable i (fun y => ordinaryMetricInverse g y m n) x :=
    lineDifferentiable_of_analytic (hInvAn m n) i
  have hDDcomm (a b c d : Index) :
      metricSecond g x a b c d = metricSecond g x b a c d := by
    exact partial_commute (hg c d) a b
  have hEq : curvature g (ordinaryMetricInverse g) x =
      fromLoweredConnection (ordinaryMetricInverse g x) (metricFirst g x) (metricSecond g x) := by
    funext a b c d
    exact CoordinateFields.curvature_eq_fromLoweredConnection g (ordinaryMetricInverse g) x
      hInverse hLineMetric hLineFirst hLineInverse a b c d
  rw [hEq]
  exact FiniteCoordinateCurvatureAlgebraic.fromLoweredConnection_isAlgebraic
    (ordinaryMetricInverse g x) (metricFirst g x) (metricSecond g x)
    (inverse_symmetric g x hSym.self_of_nhds)
    (metricFirst_symmetric g x hSym) hDDcomm (metricSecond_symmetric g x hSym)

end ProjectiveTwistorEinsteinGerms.ActualMetricCurvatureAlgebraic

namespace ProjectiveTwistorEinsteinGerms.ActualMetricCompatibility

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private def matrixPartial (a : Index) (A : MetricField) (x : Point) :
    Matrix Index Index ℂ := Matrix.of (fun b c => coordPartial a (fun y => A y b c) x)

private def connectionMatrix (g : MetricField) (x : Point) (a : Index) :
    Matrix Index Index ℂ :=
  Matrix.of (fun b c => connection g (ordinaryMetricInverse g) x a c b)

private theorem partial_congr {f F : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem first_symmetric (g : MetricField) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ b c, g y b c = g y c b) (a b c : Index) :
    metricFirst g x a b c = metricFirst g x a c b := by
  change coordPartial a (fun y => g y b c) x = coordPartial a (fun y => g y c b) x
  exact partial_congr (hsym.mono (fun y hy => hy b c)) a

private theorem lowered_connection (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (a b c : Index) :
    (∑ m : Index, g x c m * connection g (ordinaryMetricInverse g) x a b m) =
      lowerConnection (metricFirst g x) a b c := by
  have hi : g x * ordinaryMetricInverse g x = 1 := by
    change g x * (g x)⁻¹ = 1
    exact Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)
  exact CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hi a b c

/-- Actual covariant metric compatibility in every original Index direction.
Nearby symmetry suffices; analyticity is not needed for this first identity. -/
theorem actual_metric_compatible (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ b c, g y b c = g y c b) (a b c : Index) :
    coordPartial a (fun y => g y b c) x =
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * g x m c) +
        ∑ m : Index, g x b m * connection g (ordinaryMetricInverse g) x a c m := by
  have hs0 : ∀ i j, g x i j = g x j i := hsym.self_of_nhds
  calc
    _ = metricFirst g x a b c := rfl
    _ = lowerConnection (metricFirst g x) a b c +
        lowerConnection (metricFirst g x) a c b := by
      simp only [lowerConnection]
      rw [first_symmetric g x hsym a c b]
      ring
    _ = (∑ m : Index, g x c m * connection g (ordinaryMetricInverse g) x a b m) +
        ∑ m : Index, g x b m * connection g (ordinaryMetricInverse g) x a c m := by
      rw [lowered_connection g x hdet, lowered_connection g x hdet]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro m _
      rw [hs0 c m]
      ring

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hf'.comp (f := shift x a) (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem partial_product (A B : MetricField) (x : Point) (a : Index)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) :
    matrixPartial a (fun y => A y * B y) x =
      matrixPartial a A x * B x + A x * matrixPartial a B x := by
  ext i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (line_hasDerivAt (hA i k) a).fun_mul (line_hasDerivAt (hB k j) a))
  simpa only [matrixPartial, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
    coordPartial, shift_zero, Finset.sum_add_distrib] using! h.deriv

private theorem partial_matrix_congr {A B : MetricField} {x : Point}
    (he : A =ᶠ[𝓝 x] B) (a : Index) : matrixPartial a A x = matrixPartial a B x := by
  ext b c
  exact partial_congr (he.mono (fun _ h => congrArg (fun M => M b c) h)) a

private theorem partial_metric_matrix (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ b c, g y b c = g y c b) (a : Index) :
    matrixPartial a g x =
      (connectionMatrix g x a).transpose * g x + g x * connectionMatrix g x a := by
  ext b c
  simpa only [matrixPartial, connectionMatrix, Matrix.of_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply] using!
      actual_metric_compatible g x hdet hsym a b c

private theorem partial_inverse_matrix (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ b c, g y b c = g y c b) (a : Index) :
    matrixPartial a (ordinaryMetricInverse g) x =
      -(connectionMatrix g x a * ordinaryMetricInverse g x) -
        ordinaryMetricInverse g x * (connectionMatrix g x a).transpose := by
  let I : MetricField := ordinaryMetricInverse g
  let B : Matrix Index Index ℂ := connectionMatrix g x a
  have hGI : g x * I x = 1 := by
    change g x * (g x)⁻¹ = 1
    exact Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)
  have hIG : I x * g x = 1 := by
    change (g x)⁻¹ * g x = 1
    exact Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hdet)
  have hNear : (fun y => I y * g y) =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [(AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet]
      with y hy
    change (g y)⁻¹ * g y = 1
    exact Matrix.nonsing_inv_mul (g y) (isUnit_iff_ne_zero.mpr hy)
  have hI (i j : Index) : AnalyticAt ℂ (fun y => I y i j) x := by
    change AnalyticAt ℂ (fun y => (g y)⁻¹ i j) x
    exact AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i j
  have hZero : matrixPartial a (fun y => I y * g y) x = 0 := by
    rw [partial_matrix_congr hNear a]
    ext i j
    simp [matrixPartial, coordPartial]
  have hProduct := partial_product I g x a hI hg
  rw [hZero] at hProduct
  have hRight := congrArg (fun M : Matrix Index Index ℂ => M * I x) hProduct.symm
  have hz : matrixPartial a I x + I x * matrixPartial a g x * I x = 0 := by
    simpa only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc, hGI, Matrix.mul_one] using hRight
  have hTerm : I x * matrixPartial a g x * I x = B * I x + I x * B.transpose := by
    rw [partial_metric_matrix g x hdet hsym a]
    change I x * (B.transpose * g x + g x * B) * I x = _
    calc
      _ = (I x * B.transpose) * (g x * I x) + (I x * g x) * (B * I x) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = I x * B.transpose + B * I x := by
        rw [hGI, hIG, Matrix.mul_one, Matrix.one_mul]
      _ = _ := add_comm _ _
  rw [hTerm] at hz
  ext i j
  have hij := congrArg (fun M : Matrix Index Index ℂ => M i j) hz
  change matrixPartial a I x i j + ((B * I x) i j + (I x * B.transpose) i j) = 0 at hij
  change matrixPartial a I x i j = -(B * I x) i j - (I x * B.transpose) i j
  linear_combination hij

/-- The SAME ordinary inverse is covariantly constant, proved by differentiating
I*g=1 on its actual det-unit germ and substituting actual metric compatibility. -/
theorem actual_inverse_metric_compatible (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ b c, g y b c = g y c b) (a b c : Index) :
    coordPartial a (fun y => ordinaryMetricInverse g y b c) x =
      -(∑ m : Index, connection g (ordinaryMetricInverse g) x a m b *
        ordinaryMetricInverse g x m c) -
      ∑ m : Index, connection g (ordinaryMetricInverse g) x a m c *
        ordinaryMetricInverse g x b m := by
  have h := congrArg (fun M : Matrix Index Index ℂ => M b c)
    (partial_inverse_matrix g x hg hdet hsym a)
  simpa only [matrixPartial, connectionMatrix, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, mul_comm] using! h

/-- Field-germ form: all identities and the needed actual analytic coefficients
hold on ONE nearby Point neighborhood. Nothing is inferred from a real slice. -/
theorem actual_compatibility_germ (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ b c, g y b c = g y c b) :
    ∀ᶠ y in 𝓝 x,
      (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) ∧ (g y).det ≠ 0 ∧
      (∀ i j, g y i j = g y j i) ∧
      (∀ i j, AnalyticAt ℂ (fun z => ordinaryMetricInverse g z i j) y) ∧
      (∀ a b c, AnalyticAt ℂ
        (fun z => connection g (ordinaryMetricInverse g) z a b c) y) ∧
      (∀ a b c, coordPartial a (fun z => g z b c) y =
        (∑ m : Index, connection g (ordinaryMetricInverse g) y a b m * g y m c) +
          ∑ m : Index, g y b m * connection g (ordinaryMetricInverse g) y a c m) ∧
      ∀ a b c, coordPartial a (fun z => ordinaryMetricInverse g z b c) y =
        -(∑ m : Index, connection g (ordinaryMetricInverse g) y a m b *
          ordinaryMetricInverse g y m c) -
        ∑ m : Index, connection g (ordinaryMetricInverse g) y a m c *
          ordinaryMetricInverse g y b m := by
  have hAn : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hg i j).eventually_analyticAt))
  have hUnit : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  filter_upwards [hAn, hUnit, hsym.eventually_nhds] with y hgy hdy hsy
  refine ⟨hgy, hdy, hsy.self_of_nhds, ?_, ?_, ?_, ?_⟩
  · intro i j
    change AnalyticAt ℂ (fun z => (g z)⁻¹ i j) y
    exact AnalyticMatrixInverse.analyticAt_inverse_component g hgy hdy i j
  · intro a b c
    exact ActualMetricCovariantSlotCommutator.analyticAt_connection g y hgy hdy a b c
  · intro a b c
    exact actual_metric_compatible g y hdy hsy a b c
  · intro a b c
    exact actual_inverse_metric_compatible g y hgy hdy hsy a b c

end ProjectiveTwistorEinsteinGerms.ActualMetricCompatibility

namespace ProjectiveTwistorEinsteinGerms.ActualMetricRiemannJetAlgebraic

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets OrderZeroCurvature
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private def joint {r : ℕ} (v : Fin r → Index) (b c d e : Index) : Slots r → Index :=
  Sum.elim v ![b, c, d, e]

private def slice {r : ℕ} (F : Field r) (x : Point) (v : Fin r → Index) : Tensor :=
  fun b c d e => F x (joint v b c d e)

private theorem algebraic_mul (z : ℂ) (T : Tensor) (h : IsAlgebraic T) :
    IsAlgebraic (fun b c d e => z * T b c d e) := by
  constructor
  · intro b c d e
    rw [h.first_swap b c d e]
    ring
  · intro b c d e
    rw [h.last_swap b c d e]
    ring
  · intro b c d e
    rw [h.pair_swap b c d e]
  · intro b c d e
    have ht := h.bianchi b c d e
    linear_combination z * ht

private theorem algebraic_sum {ι : Type*} [Fintype ι]
    (T : ι → Tensor) (h : ∀ i, IsAlgebraic (T i)) :
    IsAlgebraic (fun b c d e => ∑ i : ι, T i b c d e) := by
  constructor
  · intro b c d e
    calc
      _ = ∑ i : ι, -T i b c d e := by
        apply Finset.sum_congr rfl
        intro i _
        exact (h i).first_swap b c d e
      _ = _ := by simp only [Finset.sum_neg_distrib]
  · intro b c d e
    calc
      _ = ∑ i : ι, -T i b c d e := by
        apply Finset.sum_congr rfl
        intro i _
        exact (h i).last_swap b c d e
      _ = _ := by simp only [Finset.sum_neg_distrib]
  · intro b c d e
    apply Finset.sum_congr rfl
    intro i _
    exact (h i).pair_swap b c d e
  · intro b c d e
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    exact (h i).bianchi b c d e

/-- Natural action on the four curvature slots; this is not an assumed law. -/
private def curvatureAction (A : Index → Index → ℂ) (T : Tensor) : Tensor :=
  fun b c d e => ∑ m : Index,
    (A b m * T m c d e + A c m * T b m d e +
      A d m * T b c m e + A e m * T b c d m)

private theorem curvatureAction_algebraic (A : Index → Index → ℂ)
    (T : Tensor) (h : IsAlgebraic T) : IsAlgebraic (curvatureAction A T) := by
  constructor
  · intro b c d e
    unfold curvatureAction
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [h.first_swap b m d e, h.first_swap m c d e,
      h.first_swap b c m e, h.first_swap b c d m]
    ring
  · intro b c d e
    unfold curvatureAction
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [h.last_swap m c d e, h.last_swap b m d e,
      h.last_swap b c d m, h.last_swap b c m e]
    ring
  · intro b c d e
    unfold curvatureAction
    apply Finset.sum_congr rfl
    intro m _
    rw [h.pair_swap b c m e, h.pair_swap b c d m,
      h.pair_swap m c d e, h.pair_swap b m d e]
    ring
  · intro b c d e
    unfold curvatureAction
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro m _
    have h1 := h.bianchi m c d e
    have h2 := h.bianchi b m d e
    have h3 := h.bianchi b c m e
    have h4 := h.bianchi b c d m
    linear_combination A b m * h1 + A c m * h2 + A d m * h3 + A e m * h4

private theorem partial_congr {f H : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] H) (a : Index) : coordPartial a f x = coordPartial a H x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  exact (hAt.comp (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem partial_algebraic (F : Point → Tensor) (x : Point) (a : Index)
    (hF : ∀ b c d e, AnalyticAt ℂ (fun y => F y b c d e) x)
    (hAlg : ∀ᶠ y in 𝓝 x, IsAlgebraic (F y)) :
    IsAlgebraic (fun b c d e => coordPartial a (fun y => F y b c d e) x) := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  constructor
  · intro b c d e
    have he : (fun y : Point => F y c b d e) =ᶠ[𝓝 x]
        (fun y => -F y b c d e) := hAlg.mono (fun y hy => hy.first_swap b c d e)
    exact (line_hasDerivAt (hF c b d e) a).unique
      ((line_hasDerivAt (hF b c d e) a).fun_neg.congr_of_eventuallyEq (he.comp_tendsto ht))
  · intro b c d e
    have he : (fun y : Point => F y b c e d) =ᶠ[𝓝 x]
        (fun y => -F y b c d e) := hAlg.mono (fun y hy => hy.last_swap b c d e)
    exact (line_hasDerivAt (hF b c e d) a).unique
      ((line_hasDerivAt (hF b c d e) a).fun_neg.congr_of_eventuallyEq (he.comp_tendsto ht))
  · intro b c d e
    exact partial_congr (hAlg.mono (fun y hy => hy.pair_swap b c d e)) a
  · intro b c d e
    have he : (fun y => F y b c d e + F y c d b e + F y d b c e) =ᶠ[𝓝 x]
        (fun _ => (0 : ℂ)) := hAlg.mono (fun y hy => hy.bianchi b c d e)
    have hD := ((line_hasDerivAt (hF b c d e) a).fun_add
      (line_hasDerivAt (hF c d b e) a)).fun_add (line_hasDerivAt (hF d b c e) a)
    have hZero := hD.congr_of_eventuallyEq (he.comp_tendsto ht).symm
    exact hZero.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))

private theorem tail_joint_cons {r : ℕ} (v : Fin r → Index) (a b c d e : Index) :
    tail (joint (Fin.cases a v) b c d e) = joint v b c d e := by
  funext s
  cases s <;> rfl

private theorem update_joint_derivative {r : ℕ} (v : Fin r → Index)
    (b c d e : Index) (i : Fin r) (m : Index) :
    Function.update (joint v b c d e) (Sum.inl i) m =
      joint (Function.update v i m) b c d e := by
  funext s
  cases s with
  | inl j => simp [joint, Function.update_apply]
  | inr k => simp [joint]

private theorem update_joint_0 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 0) m = joint v m c d e := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_1 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 1) m = joint v b m d e := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_2 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 2) m = joint v b c m e := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_3 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 3) m = joint v b c d m := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem curvature_sum_eq_action {r : ℕ} (A : Index → Index → ℂ)
    (F : Field r) (x : Point) (v : Fin r → Index) (b c d e : Index) :
    (∑ k : Fin 4, ∑ m : Index, A (joint v b c d e (Sum.inr k)) m *
      F x (Function.update (joint v b c d e) (Sum.inr k) m)) =
      curvatureAction A (slice F x v) b c d e := by
  rw [Fin.sum_univ_four]
  simp only [update_joint_0, update_joint_1, update_joint_2, update_joint_3]
  change (∑ m : Index, A b m * slice F x v m c d e) +
    (∑ m : Index, A c m * slice F x v b m d e) +
    (∑ m : Index, A d m * slice F x v b c m e) +
    (∑ m : Index, A e m * slice F x v b c d m) = _
  simp only [curvatureAction, Finset.sum_add_distrib]

private theorem step_slice_value {r : ℕ} (g inverse : MetricField) (F : Field r)
    (x : Point) (a : Index) (v : Fin r → Index) (b c d e : Index) :
    slice (step g inverse F) x (Fin.cases a v) b c d e =
      (coordPartial a (fun y => slice F y v b c d e) x -
        ∑ i : Fin r, ∑ m : Index, connection g inverse x a (v i) m *
          slice F x (Function.update v i m) b c d e) -
        curvatureAction (connection g inverse x a) (slice F x v) b c d e := by
  change step g inverse F x (joint (Fin.cases a v) b c d e) = _
  unfold step
  rw [tail_joint_cons]
  change coordPartial a (fun y => F y (joint v b c d e)) x -
    (∑ s : Slots r, ∑ m : Index, connection g inverse x a (joint v b c d e s) m *
      F x (Function.update (joint v b c d e) s m)) = _
  rw [Fintype.sum_sum_type]
  have hD : (∑ i : Fin r, ∑ m : Index,
      connection g inverse x a (joint v b c d e (Sum.inl i)) m *
        F x (Function.update (joint v b c d e) (Sum.inl i) m)) =
      ∑ i : Fin r, ∑ m : Index, connection g inverse x a (v i) m *
        slice F x (Function.update v i m) b c d e := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro m _
    rw [update_joint_derivative]
    rfl
  rw [hD, curvature_sum_eq_action]
  change coordPartial a (fun y => slice F y v b c d e) x - (_ + _) = _
  ring

private theorem step_algebraic {r : ℕ} (g inverse : MetricField) (F : Field r)
    (x : Point)
    (hF : ∀ q, AnalyticAt ℂ (fun y => F y q) x)
    (hAlg : ∀ᶠ y in 𝓝 x, ∀ v : Fin r → Index, IsAlgebraic (slice F y v))
    (a : Index) (v : Fin r → Index) :
    IsAlgebraic (slice (step g inverse F) x (Fin.cases a v)) := by
  let D : Tensor := fun b c d e => coordPartial a (fun y => slice F y v b c d e) x
  let P : Tensor := fun b c d e => ∑ i : Fin r, ∑ m : Index,
    connection g inverse x a (v i) m * slice F x (Function.update v i m) b c d e
  have hD : IsAlgebraic D := partial_algebraic (fun y => slice F y v) x a
    (fun b c d e => hF (joint v b c d e)) (hAlg.mono (fun y hy => hy v))
  have hAt : ∀ w : Fin r → Index, IsAlgebraic (slice F x w) := hAlg.self_of_nhds
  have hP : IsAlgebraic P := algebraic_sum
    (fun i : Fin r => fun b c d e => ∑ m : Index,
      connection g inverse x a (v i) m * slice F x (Function.update v i m) b c d e)
    (fun i => algebraic_sum
      (fun m : Index => fun b c d e => connection g inverse x a (v i) m *
        slice F x (Function.update v i m) b c d e)
      (fun m => algebraic_mul (connection g inverse x a (v i) m)
        (slice F x (Function.update v i m)) (hAt (Function.update v i m))))
  have hC := curvatureAction_algebraic (connection g inverse x a) (slice F x v) (hAt v)
  have he : slice (step g inverse F) x (Fin.cases a v) =
      (D - P) - curvatureAction (connection g inverse x a) (slice F x v) := by
    funext b c d e
    exact step_slice_value g inverse F x a v b c d e
  rw [he]
  exact (hD.sub hP).sub hC

/-- Every finite original ordered covariant derivative prefix of the SAME
lowered full Riemann curvature satisfies the four algebraic curvature laws.
The public type contains no private component alias or algebraic-jet premise. -/
theorem actual_riemannJet_isAlgebraic (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (r : ℕ) (v : Fin r → Index) :
    IsAlgebraic (fun b c d e => ActualFullRiemannJets.riemannJet g r x
      (Sum.elim v ![b, c, d, e])) := by
  have hall : ∀ n : ℕ, ∀ y : Point,
      (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) → (g y).det ≠ 0 →
      (∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i) →
      ∀ w : Fin n → Index, IsAlgebraic (slice (ActualFullRiemannJets.riemannJet g n) y w) := by
    intro n
    induction n with
    | zero =>
        intro y hy hdy hsy w
        change IsAlgebraic (curvature g (ordinaryMetricInverse g) y)
        exact ActualMetricCurvatureAlgebraic.actual_curvature_isAlgebraic g y hy hdy hsy
    | succ n ih =>
        intro y hy hdy hsy w
        have hAnNear : ∀ᶠ z in 𝓝 y, ∀ i j, AnalyticAt ℂ (fun t => g t i j) z :=
          Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
            (fun j => (hy i j).eventually_analyticAt))
        have hUnitNear : ∀ᶠ z in 𝓝 y, (g z).det ≠ 0 :=
          (AnalyticMatrixInverse.analyticAt_det g hy).continuousAt.eventually_ne hdy
        have hAlgNear : ∀ᶠ z in 𝓝 y, ∀ u : Fin n → Index,
            IsAlgebraic (slice (ActualFullRiemannJets.riemannJet g n) z u) := by
          filter_upwards [hAnNear, hUnitNear, hsy.eventually_nhds] with z hz hdz hsz
          intro u
          exact ih z hz hdz hsz u
        let u : Fin n → Index := fun i => w i.succ
        have hw : w = Fin.cases (w 0) u := by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            rfl
        have hStep := step_algebraic g (ordinaryMetricInverse g)
          (ActualFullRiemannJets.riemannJet g n) y
          (fun q => ActualFullRiemannJets.analyticAt_riemannJet g y hy hdy n q)
          hAlgNear (w 0) u
        change IsAlgebraic (slice (step g (ordinaryMetricInverse g)
          (ActualFullRiemannJets.riemannJet g n)) y w)
        rw [hw]
        exact hStep
  exact hall r x hg hdet hSym v

end ProjectiveTwistorEinsteinGerms.ActualMetricRiemannJetAlgebraic

namespace ProjectiveTwistorEinsteinGerms.ActualMetricSecondBianchi

open FixedTangent PlaneWaves CoordinateFields DirectionalDerivatives
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open CoordinateCovariantJets
open scoped BigOperators Topology
open Filter

/-- Three lower and one upper correction, in the original raised-curvature order. -/
def covariantRaisedCurvatureDerivative (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (a b c d e : Index) : ℂ :=
  coordPartial a (fun y => raisedConnectionCurvature Γ y b c d e) x -
    (∑ n : Index, Γ x a b n * raisedConnectionCurvature Γ x n c d e) -
    (∑ n : Index, Γ x a c n * raisedConnectionCurvature Γ x b n d e) -
    (∑ n : Index, Γ x a d n * raisedConnectionCurvature Γ x b c n e) +
    (∑ n : Index, Γ x a n e * raisedConnectionCurvature Γ x b c d n)

/-- The actual all-lower derivative of FULL curvature, with every lower slot. -/
def covariantCurvatureDerivative (g : MetricField) (x : Point)
    (a b c d e : Index) : ℂ :=
  coordPartial a (fun y => curvature g (ordinaryMetricInverse g) y b c d e) x -
    (∑ n : Index, connection g (ordinaryMetricInverse g) x a b n *
      curvature g (ordinaryMetricInverse g) x n c d e) -
    (∑ n : Index, connection g (ordinaryMetricInverse g) x a c n *
      curvature g (ordinaryMetricInverse g) x b n d e) -
    (∑ n : Index, connection g (ordinaryMetricInverse g) x a d n *
      curvature g (ordinaryMetricInverse g) x b c n e) -
    (∑ n : Index, connection g (ordinaryMetricInverse g) x a e n *
      curvature g (ordinaryMetricInverse g) x b c d n)

private def dMatrix (a : Index) (F : MetricField) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun e d => coordPartial a (fun y => F y e d) x)

private def connectionField (Γ : Point → Index → Index → Index → ℂ)
    (a : Index) (x : Point) : Matrix Index Index ℂ := Matrix.of (fun e d => Γ x a d e)

private def raisedMatrix (Γ : Point → Index → Index → Index → ℂ)
    (a b : Index) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun e d => raisedConnectionCurvature Γ x a b d e)

private theorem partial_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a f x = directional (Pi.single a (1 : ℂ)) f x := by
  have he (z : ℂ) : x + z • Pi.single a (1 : ℂ) = shift x a z := by
    funext j
    by_cases hj : j = a
    · subst j; simp [shift]
    · simp [shift, hj]
  simpa only [he, coordPartial] using!
    line_deriv_eq_directional hf (Pi.single a (1 : ℂ))

private theorem analytic_partial {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : coordPartial a f =ᶠ[𝓝 x] directional (Pi.single a (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy a)
  exact (analyticAt_directional hf (Pi.single a (1 : ℂ))).congr he.symm

private theorem partial_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have he (c : Index) : coordPartial c f =ᶠ[𝓝 x]
      directional (Pi.single c (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono (fun _ hy => partial_directional hy c)
  rw [partial_directional (analytic_partial hf b) a,
    partial_directional (analytic_partial hf a) b]
  have hb := congrArg (fun D : Point →L[ℂ] ℂ => D (Pi.single a (1 : ℂ)))
    ((he b).fderiv_eq (𝕜 := ℂ))
  have ha := congrArg (fun D : Point →L[ℂ] ℂ => D (Pi.single b (1 : ℂ)))
    ((he a).fderiv_eq (𝕜 := ℂ))
  exact hb.trans ((directional_commute hf _ _).trans ha.symm)

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hf'.comp (f := shift x a) (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem curvature_matrix_formula (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (a b : Index) :
    raisedMatrix Γ a b x =
      dMatrix a (connectionField Γ b) x - dMatrix b (connectionField Γ a) x +
        connectionField Γ a x * connectionField Γ b x -
          connectionField Γ b x * connectionField Γ a x := by
  ext e d
  simp only [raisedMatrix, raisedConnectionCurvature, dMatrix, connectionField,
    Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib]
  ring

private theorem matrix_second_partial_commute (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (hΓ : ∀ a d e, AnalyticAt ℂ (fun y => Γ y a d e) x) (a b c : Index) :
    dMatrix a (fun y => dMatrix b (connectionField Γ c) y) x =
      dMatrix b (fun y => dMatrix a (connectionField Γ c) y) x := by
  ext e d
  exact partial_commute (hΓ c d e) a b

private theorem curvature_derivative (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (hΓ : ∀ a d e, AnalyticAt ℂ (fun y => Γ y a d e) x) (a b c : Index) :
    dMatrix a (raisedMatrix Γ b c) x =
      dMatrix a (fun y => dMatrix b (connectionField Γ c) y) x -
        dMatrix a (fun y => dMatrix c (connectionField Γ b) y) x +
        (dMatrix a (connectionField Γ b) x * connectionField Γ c x +
          connectionField Γ b x * dMatrix a (connectionField Γ c) x) -
        (dMatrix a (connectionField Γ c) x * connectionField Γ b x +
          connectionField Γ c x * dMatrix a (connectionField Γ b) x) := by
  ext e d
  have h := ((line_hasDerivAt (analytic_partial (hΓ c d e) b) a).fun_sub
      (line_hasDerivAt (analytic_partial (hΓ b d e) c) a)).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun n _ =>
      ((line_hasDerivAt (hΓ b n e) a).fun_mul (line_hasDerivAt (hΓ c d n) a)).fun_sub
      ((line_hasDerivAt (hΓ c n e) a).fun_mul (line_hasDerivAt (hΓ b d n) a))))
  have hD : coordPartial a (fun y => raisedMatrix Γ b c y e d) x =
      coordPartial a (coordPartial b (fun z => Γ z c d e)) x -
        coordPartial a (coordPartial c (fun z => Γ z b d e)) x +
        ∑ n : Index,
          ((coordPartial a (fun y => Γ y b n e) x * Γ x c d n +
            Γ x b n e * coordPartial a (fun y => Γ y c d n) x) -
           (coordPartial a (fun y => Γ y c n e) x * Γ x b d n +
            Γ x c n e * coordPartial a (fun y => Γ y b d n) x)) := by
    simpa only [raisedMatrix, Matrix.of_apply, raisedConnectionCurvature,
      coordPartial, shift_zero] using! h.deriv
  change coordPartial a (fun y => raisedMatrix Γ b c y e d) x = _
  rw [hD]
  simp only [dMatrix, connectionField, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem matrix_exterior_bianchi (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (hΓ : ∀ a d e, AnalyticAt ℂ (fun y => Γ y a d e) x) (a b c : Index) :
    (dMatrix a (raisedMatrix Γ b c) x +
      connectionField Γ a x * raisedMatrix Γ b c x -
        raisedMatrix Γ b c x * connectionField Γ a x) +
    (dMatrix b (raisedMatrix Γ c a) x +
      connectionField Γ b x * raisedMatrix Γ c a x -
        raisedMatrix Γ c a x * connectionField Γ b x) +
    (dMatrix c (raisedMatrix Γ a b) x +
      connectionField Γ c x * raisedMatrix Γ a b x -
        raisedMatrix Γ a b x * connectionField Γ c x) = 0 := by
  rw [curvature_derivative Γ x hΓ a b c, curvature_derivative Γ x hΓ b c a,
    curvature_derivative Γ x hΓ c a b]
  simp_rw [curvature_matrix_formula]
  rw [matrix_second_partial_commute Γ x hΓ a b c,
    matrix_second_partial_commute Γ x hΓ b c a,
    matrix_second_partial_commute Γ x hΓ c a b]
  noncomm_ring

/-- Exterior connection Bianchi. Torsion and a metric are not needed here. -/
theorem connection_exterior_bianchi (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (hΓ : ∀ a d e, AnalyticAt ℂ (fun y => Γ y a d e) x)
    (a b c d e : Index) :
    (coordPartial a (fun y => raisedConnectionCurvature Γ y b c d e) x +
      (∑ n : Index, Γ x a n e * raisedConnectionCurvature Γ x b c d n) -
      (∑ n : Index, Γ x a d n * raisedConnectionCurvature Γ x b c n e)) +
    (coordPartial b (fun y => raisedConnectionCurvature Γ y c a d e) x +
      (∑ n : Index, Γ x b n e * raisedConnectionCurvature Γ x c a d n) -
      (∑ n : Index, Γ x b d n * raisedConnectionCurvature Γ x c a n e)) +
    (coordPartial c (fun y => raisedConnectionCurvature Γ y a b d e) x +
      (∑ n : Index, Γ x c n e * raisedConnectionCurvature Γ x a b d n) -
      (∑ n : Index, Γ x c d n * raisedConnectionCurvature Γ x a b n e)) = 0 := by
  have h := congrArg (fun M : Matrix Index Index ℂ => M e d)
    (matrix_exterior_bianchi Γ x hΓ a b c)
  simp only [dMatrix, connectionField, raisedMatrix, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply] at h
  have hSwap (r s t : Index) :
      (∑ n : Index, raisedConnectionCurvature Γ x s t n e * Γ x r d n) =
        ∑ n : Index, Γ x r d n * raisedConnectionCurvature Γ x s t n e := by
    apply Finset.sum_congr rfl; intro n _; exact mul_comm _ _
  rw [hSwap a b c, hSwap b c a, hSwap c a b] at h
  exact h

private theorem raised_skew (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (a b d e : Index) :
    raisedConnectionCurvature Γ x a b d e = -raisedConnectionCurvature Γ x b a d e := by
  simp only [raisedConnectionCurvature, Finset.sum_sub_distrib]
  ring

/-- Pointwise torsion cancels the two connection-direction slot corrections. -/
theorem connection_differential_bianchi (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (hΓ : ∀ a d e, AnalyticAt ℂ (fun y => Γ y a d e) x)
    (hTor : ∀ a b m, Γ x a b m = Γ x b a m) (a b c d e : Index) :
    covariantRaisedCurvatureDerivative Γ x a b c d e +
      covariantRaisedCurvatureDerivative Γ x b c a d e +
      covariantRaisedCurvatureDerivative Γ x c a b d e = 0 := by
  have hEndo := connection_exterior_bianchi Γ x hΓ a b c d e
  have hCancel (n : Index) :
      Γ x a b n * raisedConnectionCurvature Γ x n c d e +
      Γ x a c n * raisedConnectionCurvature Γ x b n d e +
      Γ x b c n * raisedConnectionCurvature Γ x n a d e +
      Γ x b a n * raisedConnectionCurvature Γ x c n d e +
      Γ x c a n * raisedConnectionCurvature Γ x n b d e +
      Γ x c b n * raisedConnectionCurvature Γ x a n d e = 0 := by
    rw [hTor b a n, hTor c a n, hTor c b n,
      raised_skew Γ x c n d e, raised_skew Γ x n b d e, raised_skew Γ x a n d e]
    ring
  have hDir :
      (∑ n : Index, Γ x a b n * raisedConnectionCurvature Γ x n c d e) +
      (∑ n : Index, Γ x a c n * raisedConnectionCurvature Γ x b n d e) +
      (∑ n : Index, Γ x b c n * raisedConnectionCurvature Γ x n a d e) +
      (∑ n : Index, Γ x b a n * raisedConnectionCurvature Γ x c n d e) +
      (∑ n : Index, Γ x c a n * raisedConnectionCurvature Γ x n b d e) +
      (∑ n : Index, Γ x c b n * raisedConnectionCurvature Γ x a n d e) = 0 := by
    simpa only [Finset.sum_add_distrib] using
      (Finset.sum_eq_zero (fun n (_ : n ∈ (Finset.univ : Finset Index)) => hCancel n))
  unfold covariantRaisedCurvatureDerivative
  linear_combination hEndo - hDir

private theorem analytic_raised (Γ : Point → Index → Index → Index → ℂ) (x : Point)
    (hΓ : ∀ a d e, AnalyticAt ℂ (fun y => Γ y a d e) x) (a b d e : Index) :
    AnalyticAt ℂ (fun y => raisedConnectionCurvature Γ y a b d e) x := by
  change AnalyticAt ℂ (fun y => coordPartial a (fun z => Γ z b d e) y -
    coordPartial b (fun z => Γ z a d e) y +
      ∑ n : Index, (Γ y a n e * Γ y b d n - Γ y b n e * Γ y a d n)) x
  exact ((analytic_partial (hΓ b d e) a).fun_sub
    (analytic_partial (hΓ a d e) b)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ (fun n _ =>
        ((hΓ a n e).fun_mul (hΓ b d n)).fun_sub ((hΓ b n e).fun_mul (hΓ a d n))))

private theorem partial_product (A B : MetricField) (x : Point) (a : Index)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) :
    dMatrix a (fun y => A y * B y) x = dMatrix a A x * B x + A x * dMatrix a B x := by
  ext e d
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun n _ =>
    (line_hasDerivAt (hA e n) a).fun_mul (line_hasDerivAt (hB n d) a))
  simpa only [dMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply,
    coordPartial, shift_zero, Finset.sum_add_distrib] using! h.deriv

private def raisedDerivativeMatrix (Γ : Point → Index → Index → Index → ℂ)
    (a b c : Index) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun e d => covariantRaisedCurvatureDerivative Γ x a b c d e)

private theorem raised_derivative_matrix_formula (Γ : Point → Index → Index → Index → ℂ)
    (x : Point) (a b c : Index) :
    raisedDerivativeMatrix Γ a b c x =
      dMatrix a (raisedMatrix Γ b c) x +
        connectionField Γ a x * raisedMatrix Γ b c x -
        raisedMatrix Γ b c x * connectionField Γ a x -
        (∑ n : Index, Γ x a b n • raisedMatrix Γ n c x) -
        (∑ n : Index, Γ x a c n • raisedMatrix Γ b n x) := by
  ext e d
  simp only [raisedDerivativeMatrix, covariantRaisedCurvatureDerivative, dMatrix,
    raisedMatrix, connectionField, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  ring

private def loweredMatrix (g : MetricField) (a b : Index) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun e d => curvature g (ordinaryMetricInverse g) x a b d e)

private theorem lowered_matrix_formula (g : MetricField) (x : Point) (a b : Index) :
    loweredMatrix g a b x =
      g x * raisedMatrix (connection g (ordinaryMetricInverse g)) a b x := by
  ext e d
  rfl

private def loweredDerivativeMatrix (g : MetricField) (a b c : Index) (x : Point) :
    Matrix Index Index ℂ := Matrix.of (fun e d => covariantCurvatureDerivative g x a b c d e)

private theorem lowered_derivative_matrix_formula (g : MetricField) (x : Point)
    (a b c : Index) :
    loweredDerivativeMatrix g a b c x =
      dMatrix a (loweredMatrix g b c) x -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x a b n • loweredMatrix g n c x) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x a c n • loweredMatrix g b n x) -
        loweredMatrix g b c x * connectionField (connection g (ordinaryMetricInverse g)) a x -
        (connectionField (connection g (ordinaryMetricInverse g)) a x).transpose * loweredMatrix g b c x := by
  ext e d
  simp only [loweredDerivativeMatrix, covariantCurvatureDerivative, dMatrix, loweredMatrix,
    connectionField, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

private theorem metric_matrix_derivative (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a : Index) :
    dMatrix a g x =
      (connectionField (connection g (ordinaryMetricInverse g)) a x).transpose * g x +
        g x * connectionField (connection g (ordinaryMetricInverse g)) a x := by
  ext b c
  simpa only [dMatrix, connectionField, Matrix.of_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply] using!
      ActualMetricCompatibility.actual_metric_compatible g x hdet hsym a b c

private theorem lowering_covariant (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c d e : Index) :
    covariantCurvatureDerivative g x a b c d e =
      ∑ m : Index, g x e m *
        covariantRaisedCurvatureDerivative (connection g (ordinaryMetricInverse g)) x a b c d m := by
  let Γ := connection g (ordinaryMetricInverse g)
  have hΓ (r s t : Index) : AnalyticAt ℂ (fun y => Γ y r s t) x :=
    analyticAt_connection g x hg hdet r s t
  have hField : loweredMatrix g b c = (fun y => g y * raisedMatrix Γ b c y) := by
    funext y
    exact lowered_matrix_formula g y b c
  have hProduct : dMatrix a (loweredMatrix g b c) x =
      dMatrix a g x * raisedMatrix Γ b c x + g x * dMatrix a (raisedMatrix Γ b c) x := by
    rw [hField]
    exact partial_product g (raisedMatrix Γ b c) x a hg
      (fun r s => analytic_raised Γ x hΓ b c s r)
  have hMat : loweredDerivativeMatrix g a b c x = g x * raisedDerivativeMatrix Γ a b c x := by
    dsimp only [Γ] at hProduct ⊢
    rw [lowered_derivative_matrix_formula, raised_derivative_matrix_formula, hProduct,
      metric_matrix_derivative g x hdet hsym a]
    simp_rw [lowered_matrix_formula]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul,
      Finset.mul_sum, Matrix.mul_smul, Matrix.mul_assoc]
    noncomm_ring
  have h := congrArg (fun M : Matrix Index Index ℂ => M e d) hMat
  simpa only [loweredDerivativeMatrix, raisedDerivativeMatrix, Matrix.of_apply,
    Matrix.mul_apply] using! h

/-- Actual second Bianchi for the SAME fully lowered Riemann curvature.
All Γ analyticity/torsion/MC inputs are computed from g, its unit, and nearSym. -/
theorem actual_differential_bianchi (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c d e : Index) :
    covariantCurvatureDerivative g x a b c d e +
      covariantCurvatureDerivative g x b c a d e +
      covariantCurvatureDerivative g x c a b d e = 0 := by
  let Γ := connection g (ordinaryMetricInverse g)
  have hΓ (r s t : Index) : AnalyticAt ℂ (fun y => Γ y r s t) x :=
    analyticAt_connection g x hg hdet r s t
  have hTor (r s t : Index) : Γ x r s t = Γ x s r t :=
    connection_torsion_free g x hsym r s t
  rw [lowering_covariant g x hg hdet hsym a b c d e,
    lowering_covariant g x hg hdet hsym b c a d e,
    lowering_covariant g x hg hdet hsym c a b d e]
  calc
    _ = ∑ m : Index, g x e m *
        (covariantRaisedCurvatureDerivative Γ x a b c d m +
          covariantRaisedCurvatureDerivative Γ x b c a d m +
          covariantRaisedCurvatureDerivative Γ x c a b d m) := by
      simp only [Γ, mul_add, Finset.sum_add_distrib]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      rw [connection_differential_bianchi Γ x hΓ hTor a b c d m, mul_zero]

private def slots (b c d e : Index) : Slots 0 → Index :=
  Sum.elim Fin.elim0 ![b, c, d, e]

private theorem step_slots (g : MetricField) (x : Point) (a b c d e : Index) :
    step g (ordinaryMetricInverse g) (ActualFullRiemannJets.riemannField g)
      x (prepend a (slots b c d e)) = covariantCurvatureDerivative g x a b c d e := by
  rw [step_prepend]
  simp [covariantDerivative, connectionAction, ActualFullRiemannJets.riemannField,
    slots, covariantCurvatureDerivative, Fin.sum_univ_succ]
  ring

/-- The same identity stated with the ORIGINAL first all-covariant-slot step.
The fresh derivative slot is first; the four curvature slots keep their order. -/
theorem actual_riemann_step_bianchi (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c d e : Index) :
    let v : Index → Index → Index → Index → Slots 0 → Index :=
      fun r s t u => Sum.elim Fin.elim0 ![r, s, t, u]
    ActualFullRiemannJets.riemannJet g 1 x (prepend a (v b c d e)) +
      ActualFullRiemannJets.riemannJet g 1 x (prepend b (v c a d e)) +
      ActualFullRiemannJets.riemannJet g 1 x (prepend c (v a b d e)) = 0 := by
  dsimp only
  change step g (ordinaryMetricInverse g) (ActualFullRiemannJets.riemannField g)
      x (prepend a (slots b c d e)) +
    step g (ordinaryMetricInverse g) (ActualFullRiemannJets.riemannField g)
      x (prepend b (slots c a d e)) +
    step g (ordinaryMetricInverse g) (ActualFullRiemannJets.riemannField g)
      x (prepend c (slots a b d e)) = 0
  rw [step_slots, step_slots, step_slots]
  exact actual_differential_bianchi g x hg hdet hsym a b c d e

end ProjectiveTwistorEinsteinGerms.ActualMetricSecondBianchi

namespace ProjectiveTwistorEinsteinGerms.ActualMetricRiemannJetRicci

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets OrderZeroCurvature
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private def joint {r : ℕ} (v : Fin r → Index) (a b c d : Index) : Slots r → Index :=
  Sum.elim v ![a, b, c, d]

private def slice {r : ℕ} (F : Field r) (x : Point) (v : Fin r → Index) : Tensor :=
  fun a b c d => F x (joint v a b c d)

private def traceWith (I : Matrix Index Index ℂ) (T : Tensor) (b c : Index) : ℂ :=
  ∑ a : Index, ∑ d : Index, I a d * T a b c d

private def contracted {r : ℕ} (g : MetricField) (F : Field r)
    (x : Point) (v : Fin r → Index) (b c : Index) : ℂ :=
  traceWith (ordinaryMetricInverse g x) (slice F x v) b c

private theorem sum_rotate (f : Index → Index → Index → ℂ) :
    (∑ a : Index, ∑ d : Index, ∑ m : Index, f a d m) =
      ∑ m : Index, ∑ a : Index, ∑ d : Index, f a d m := by
  calc
    _ = ∑ a : Index, ∑ m : Index, ∑ d : Index, f a d m := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum_swap_outer (f : Index → Index → Index → ℂ) :
    (∑ a : Index, ∑ d : Index, ∑ m : Index, f a d m) =
      ∑ m : Index, ∑ d : Index, ∑ a : Index, f a d m := by
  rw [sum_rotate]
  apply Finset.sum_congr rfl
  intro m _
  exact Finset.sum_comm

private theorem trace_sub (I : Matrix Index Index ℂ) (T U : Tensor) (b c : Index) :
    traceWith I (T - U) b c = traceWith I T b c - traceWith I U b c := by
  simp only [traceWith, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem trace_sum {ι : Type*} [Fintype ι]
    (I : Matrix Index Index ℂ) (T : ι → Tensor) (b c : Index) :
    traceWith I (fun a b c d => ∑ i : ι, T i a b c d) b c =
      ∑ i : ι, traceWith I (T i) b c := by
  simp only [traceWith, Finset.mul_sum]
  calc
    _ = ∑ a : Index, ∑ i : ι, ∑ d : Index, I a d * T i a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem trace_mul (I : Matrix Index Index ℂ) (z : ℂ) (T : Tensor) (b c : Index) :
    traceWith I (fun a b c d => z * T a b c d) b c = z * traceWith I T b c := by
  simp only [traceWith, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  ring

private def curvatureAction (A : Index → Index → ℂ) (T : Tensor) : Tensor :=
  fun a b c d => ∑ m : Index,
    (A a m * T m b c d + A b m * T a m c d +
      A c m * T a b m d + A d m * T a b c m)

private def inverseAction (A : Index → Index → ℂ) (I : Matrix Index Index ℂ) :
    Matrix Index Index ℂ := Matrix.of (fun a d =>
  -(∑ m : Index, A m a * I m d) - ∑ m : Index, A m d * I a m)

/-- The two contracted lower-slot insertions are precisely the negative
inverse-metric action, with no curvature identities needed. -/
private theorem trace_action (A : Index → Index → ℂ) (I : Matrix Index Index ℂ)
    (T : Tensor) (b c : Index) :
    traceWith I (curvatureAction A T) b c =
      -traceWith (inverseAction A I) T b c +
        (∑ m : Index, A b m * traceWith I T m c) +
        ∑ m : Index, A c m * traceWith I T b m := by
  have hFirst :
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A a m * T m b c d)) =
        ∑ a : Index, ∑ d : Index, (∑ m : Index, A m a * I m d) * T a b c d := by
    simp only [Finset.sum_mul]
    rw [sum_swap_outer]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hLast :
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A d m * T a b c m)) =
        ∑ a : Index, ∑ d : Index, (∑ m : Index, A m d * I a m) * T a b c d := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hB :
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A b m * T a m c d)) =
        ∑ m : Index, A b m * traceWith I T m c := by
    rw [sum_rotate]
    simp only [traceWith, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hC :
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A c m * T a b m d)) =
        ∑ m : Index, A c m * traceWith I T b m := by
    rw [sum_rotate]
    simp only [traceWith, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hInv : traceWith (inverseAction A I) T b c =
      -(∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A a m * T m b c d)) -
        ∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A d m * T a b c m) := by
    rw [hFirst, hLast]
    simp only [traceWith, inverseAction, Matrix.of_apply, sub_mul, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hExpand : traceWith I (curvatureAction A T) b c =
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A a m * T m b c d)) +
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A b m * T a m c d)) +
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A c m * T a b m d)) +
      (∑ a : Index, ∑ d : Index, ∑ m : Index, I a d * (A d m * T a b c m)) := by
    simp only [traceWith, curvatureAction, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
  rw [hExpand, hB, hC]
  linear_combination hInv

private theorem partial_congr {f H : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] H) (a : Index) : coordPartial a f x = coordPartial a H x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  exact (hAt.comp (f := shift x a)
    (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem partial_trace {r : ℕ} (g : MetricField) (F : Field r) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hF : ∀ q, AnalyticAt ℂ (fun y => F y q) x) (t : Index)
    (v : Fin r → Index) (b c : Index) :
    coordPartial t (fun y => contracted g F y v b c) x =
      traceWith (Matrix.of (fun a d =>
        coordPartial t (fun y => ordinaryMetricInverse g y a d) x)) (slice F x v) b c +
      traceWith (ordinaryMetricInverse g x)
        (fun a b c d => coordPartial t (fun y => F y (joint v a b c d)) x) b c := by
  have hI (a d : Index) : AnalyticAt ℂ (fun y => ordinaryMetricInverse g y a d) x := by
    simpa only [ordinaryMetricInverse] using
      AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet a d
  have hD := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun d _ =>
      (line_hasDerivAt (hI a d) t).fun_mul
        (line_hasDerivAt (hF (joint v a b c d)) t)))
  simpa only [contracted, traceWith, slice, coordPartial, Matrix.of_apply,
    CoordinateFields.shift_zero, Finset.sum_add_distrib] using! hD.deriv

private theorem tail_joint_cons {r : ℕ} (v : Fin r → Index) (t a b c d : Index) :
    tail (joint (Fin.cases t v) a b c d) = joint v a b c d := by
  funext s
  cases s <;> rfl

private theorem update_joint_derivative {r : ℕ} (v : Fin r → Index)
    (a b c d : Index) (i : Fin r) (m : Index) :
    Function.update (joint v a b c d) (Sum.inl i) m =
      joint (Function.update v i m) a b c d := by
  funext s
  cases s with
  | inl j => simp [joint, Function.update_apply]
  | inr k => simp [joint]

private theorem update_joint_0 {r : ℕ} (v : Fin r → Index) (a b c d m : Index) :
    Function.update (joint v a b c d) (Sum.inr 0) m = joint v m b c d := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_1 {r : ℕ} (v : Fin r → Index) (a b c d m : Index) :
    Function.update (joint v a b c d) (Sum.inr 1) m = joint v a m c d := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_2 {r : ℕ} (v : Fin r → Index) (a b c d m : Index) :
    Function.update (joint v a b c d) (Sum.inr 2) m = joint v a b m d := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_3 {r : ℕ} (v : Fin r → Index) (a b c d m : Index) :
    Function.update (joint v a b c d) (Sum.inr 3) m = joint v a b c m := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem step_slice {r : ℕ} (g inverse : MetricField) (F : Field r)
    (x : Point) (t : Index) (v : Fin r → Index) :
    slice (step g inverse F) x (Fin.cases t v) =
      ((fun a b c d => coordPartial t (fun y => F y (joint v a b c d)) x) -
        (fun a b c d => ∑ i : Fin r, ∑ m : Index,
          connection g inverse x t (v i) m * slice F x (Function.update v i m) a b c d)) -
        curvatureAction (connection g inverse x t) (slice F x v) := by
  funext a b c d
  change step g inverse F x (joint (Fin.cases t v) a b c d) = _
  unfold step
  rw [tail_joint_cons]
  change coordPartial t (fun y => F y (joint v a b c d)) x -
    (∑ s : Slots r, ∑ m : Index,
      connection g inverse x t (joint v a b c d s) m *
        F x (Function.update (joint v a b c d) s m)) = _
  rw [Fintype.sum_sum_type]
  have hPrefix : (∑ i : Fin r, ∑ m : Index,
      connection g inverse x t (joint v a b c d (Sum.inl i)) m *
        F x (Function.update (joint v a b c d) (Sum.inl i) m)) =
      ∑ i : Fin r, ∑ m : Index,
        connection g inverse x t (v i) m * slice F x (Function.update v i m) a b c d := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro m _
    rw [update_joint_derivative]
    rfl
  rw [hPrefix, Fin.sum_univ_four]
  simp only [update_joint_0, update_joint_1, update_joint_2, update_joint_3]
  change _ - (_ + ((∑ m : Index, connection g inverse x t a m * slice F x v m b c d) +
    (∑ m : Index, connection g inverse x t b m * slice F x v a m c d) +
    (∑ m : Index, connection g inverse x t c m * slice F x v a b m d) +
    (∑ m : Index, connection g inverse x t d m * slice F x v a b c m))) = _
  simp only [Pi.sub_apply, curvatureAction, Finset.sum_add_distrib]
  ring

/-- The actual contraction COMMUTES with the actual all-slot covariant step.
Its right side is the component formula for the rank-(r+2) covariant step. -/
private theorem contraction_step {r : ℕ} (g : MetricField) (F : Field r) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hF : ∀ q, AnalyticAt ℂ (fun y => F y q) x)
    (t : Index) (v : Fin r → Index) (b c : Index) :
    contracted g (step g (ordinaryMetricInverse g) F) x (Fin.cases t v) b c =
      ((coordPartial t (fun y => contracted g F y v b c) x -
        ∑ i : Fin r, ∑ m : Index, connection g (ordinaryMetricInverse g) x t (v i) m *
          contracted g F x (Function.update v i m) b c) -
        ∑ m : Index, connection g (ordinaryMetricInverse g) x t b m *
          contracted g F x v m c) -
        ∑ m : Index, connection g (ordinaryMetricInverse g) x t c m *
          contracted g F x v b m := by
  let I : Matrix Index Index ℂ := ordinaryMetricInverse g x
  let A : Index → Index → ℂ := connection g (ordinaryMetricInverse g) x t
  let D : Tensor := fun a b c d => coordPartial t (fun y => F y (joint v a b c d)) x
  let T : Tensor := slice F x v
  have hInv : Matrix.of (fun a d => coordPartial t
      (fun y => ordinaryMetricInverse g y a d) x) = inverseAction A I := by
    ext a d
    exact ActualMetricCompatibility.actual_inverse_metric_compatible g x hg hdet hSym t a d
  have hD := partial_trace g F x hg hdet hF t v b c
  rw [hInv] at hD
  have hA := trace_action A I T b c
  have hStep := congrArg (fun U : Tensor => traceWith I U b c)
    (step_slice g (ordinaryMetricInverse g) F x t v)
  rw [trace_sub, trace_sub] at hStep
  simp only [trace_sum, trace_mul] at hStep
  change contracted g (step g (ordinaryMetricInverse g) F) x (Fin.cases t v) b c =
    traceWith I D b c -
      (∑ i : Fin r, ∑ m : Index, A (v i) m *
        contracted g F x (Function.update v i m) b c) -
      traceWith I (curvatureAction A T) b c at hStep
  rw [hStep, hA]
  change traceWith I D b c - _ - (-traceWith (inverseAction A I) T b c + _ + _) = _
  dsimp only [A, I, D, T, contracted] at hD ⊢
  linear_combination -hD

private theorem contraction_step_of_zero {r : ℕ} (g : MetricField) (F : Field r) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hF : ∀ q, AnalyticAt ℂ (fun y => F y q) x)
    (hZero : ∀ᶠ y in 𝓝 x, ∀ v : Fin r → Index, ∀ b c, contracted g F y v b c = 0)
    (t : Index) (v : Fin r → Index) (b c : Index) :
    contracted g (step g (ordinaryMetricInverse g) F) x (Fin.cases t v) b c = 0 := by
  have hD : coordPartial t (fun y => contracted g F y v b c) x = 0 := by
    have hEq : (fun y => contracted g F y v b c) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
      hZero.mono (fun y hy => hy v b c)
    have he := partial_congr hEq t
    simpa only [coordPartial, deriv_const] using he
  rw [contraction_step g F x hg hdet hSym hF, hD]
  simp only [hZero.self_of_nhds, mul_zero, Finset.sum_const_zero, sub_zero]

private theorem first_contraction_zero (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (t : Index) (v : Fin 0 → Index) (b c : Index) :
    contracted g (ActualFullRiemannJets.riemannJet g 1) x (Fin.cases t v) b c = 0 := by
  have hTrace : ∀ y (u : Fin 0 → Index) b c,
      contracted g (ActualFullRiemannJets.riemannJet g 0) y u b c =
        WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c := by
    intro y u b c
    rfl
  have hD : coordPartial t
      (fun y => contracted g (ActualFullRiemannJets.riemannJet g 0) y v b c) x =
        Λ * coordPartial t (fun y => g y b c) x := by
    have hEq : (fun y => contracted g (ActualFullRiemannJets.riemannJet g 0) y v b c)
        =ᶠ[𝓝 x] (fun y => Λ * g y b c) :=
      hEin.mono (fun y hy => (hTrace y v b c).trans (hy b c))
    rw [partial_congr hEq t,
      WaveMetricGeometry.coordPartial_const_mul]
  have hAt (u : Fin 0 → Index) (b c : Index) :
      contracted g (ActualFullRiemannJets.riemannJet g 0) x u b c = Λ * g x b c :=
    (hTrace x u b c).trans (hEin.self_of_nhds b c)
  change contracted g
    (step g (ordinaryMetricInverse g) (ActualFullRiemannJets.riemannJet g 0))
      x (Fin.cases t v) b c = 0
  rw [contraction_step g (ActualFullRiemannJets.riemannJet g 0) x hg hdet hSym
    (fun q => ActualFullRiemannJets.analyticAt_riemannJet g x hg hdet 0 q), hD]
  simp only [hAt, Fin.sum_univ_zero, sub_zero]
  rw [ActualMetricCompatibility.actual_metric_compatible g x hdet hSym t b c]
  simp only [mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro m _
  ring

/-- The SAME varying ordinary inverse contracts the first and last curvature
slots of every ordered full Riemann jet. At order zero the target is Λ*g;
every positive order is zero, conditional on the actual COMPLEX Einstein germ.
This is not yet the fixed-frame `TensorCurvature.ricciTarget` statement. -/
theorem actual_riemannJet_ricci (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (r : ℕ) (v : Fin r → Index) (b c : Index) :
    (∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
      ActualFullRiemannJets.riemannJet g r x (Sum.elim v ![a, b, c, d])) =
        if r = 0 then Λ * g x b c else 0 := by
  have hPositive : ∀ n : ℕ, ∀ y : Point,
      (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) → (g y).det ≠ 0 →
      (∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i) →
      (∀ᶠ z in 𝓝 y, ∀ b c,
        WaveMetricGeometry.ricci g (ordinaryMetricInverse g) z b c = Λ * g z b c) →
      ∀ w : Fin (n + 1) → Index, ∀ b c,
        contracted g (ActualFullRiemannJets.riemannJet g (n + 1)) y w b c = 0 := by
    intro n
    induction n with
    | zero =>
        intro y hy hdy hsy hey w b c
        have hw : w = Fin.cases (w 0) (fun i : Fin 0 => w i.succ) := by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            exact j.elim0
        rw [hw]
        exact first_contraction_zero g y Λ hy hdy hsy hey _ _ b c
    | succ n ih =>
        intro y hy hdy hsy hey w b c
        have hAn : ∀ᶠ z in 𝓝 y, ∀ i j, AnalyticAt ℂ (fun t => g t i j) z :=
          eventually_all.mpr (fun i => eventually_all.mpr
            (fun j => (hy i j).eventually_analyticAt))
        have hUnit : ∀ᶠ z in 𝓝 y, (g z).det ≠ 0 :=
          (AnalyticMatrixInverse.analyticAt_det g hy).continuousAt.eventually_ne hdy
        have hZero : ∀ᶠ z in 𝓝 y, ∀ u : Fin (n + 1) → Index, ∀ b c,
            contracted g (ActualFullRiemannJets.riemannJet g (n + 1)) z u b c = 0 := by
          filter_upwards [hAn, hUnit, hsy.eventually_nhds, hey.eventually_nhds]
            with z hz hdz hsz hez
          exact ih z hz hdz hsz hez
        let u : Fin (n + 1) → Index := fun i => w i.succ
        have hw : w = Fin.cases (w 0) u := by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            rfl
        change contracted g (step g (ordinaryMetricInverse g)
          (ActualFullRiemannJets.riemannJet g (n + 1))) y w b c = 0
        rw [hw]
        exact contraction_step_of_zero g _ y hy hdy hsy
          (fun q => ActualFullRiemannJets.analyticAt_riemannJet g y hy hdy (n + 1) q)
          hZero (w 0) u b c
  cases r with
  | zero =>
      change WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c
      exact hEin.self_of_nhds b c
  | succ n =>
      change contracted g (ActualFullRiemannJets.riemannJet g (n + 1)) x v b c = _
      simpa only [Nat.succ_ne_zero, ite_false] using hPositive n x hg hdet hSym hEin v b c

end ProjectiveTwistorEinsteinGerms.ActualMetricRiemannJetRicci

namespace ProjectiveTwistorEinsteinGerms.ActualMetricInnermostBianchi

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private abbrev FiveTensor := Index → Index → Index → Index → Index → ℂ

private def Cyclic (T : FiveTensor) : Prop :=
  ∀ a b c d e, T a b c d e + T b c a d e + T c a b d e = 0

private def joint {r : ℕ} (v : Fin r → Index) (b c d e : Index) : Slots r → Index :=
  Sum.elim v ![b, c, d, e]

private def slice {p : ℕ} (F : CoordinateCovariantJets.Field (p + 1))
    (x : Point) (v : Fin p → Index) : FiveTensor :=
  fun a b c d e => F x (joint (Fin.snoc v a) b c d e)

private theorem cyclic_sub {T H : FiveTensor} (hT : Cyclic T) (hH : Cyclic H) :
    Cyclic (T - H) := by
  intro a b c d e
  change (T a b c d e - H a b c d e) + (T b c a d e - H b c a d e) +
    (T c a b d e - H c a b d e) = 0
  linear_combination hT a b c d e - hH a b c d e

private theorem cyclic_mul (z : ℂ) {T : FiveTensor} (hT : Cyclic T) :
    Cyclic (fun a b c d e => z * T a b c d e) := by
  intro a b c d e
  linear_combination z * hT a b c d e

private theorem cyclic_sum {ι : Type*} [Fintype ι]
    (T : ι → FiveTensor) (hT : ∀ i, Cyclic (T i)) :
    Cyclic (fun a b c d e => ∑ i : ι, T i a b c d e) := by
  intro a b c d e
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  exact hT i a b c d e

/-- Natural action on ALL five inner slots, including the innermost derivative. -/
private def fiveAction (A : Index → Index → ℂ) (T : FiveTensor) : FiveTensor :=
  fun a b c d e => ∑ m : Index,
    (A a m * T m b c d e + A b m * T a m c d e + A c m * T a b m d e +
      A d m * T a b c m e + A e m * T a b c d m)

private theorem fiveAction_cyclic (A : Index → Index → ℂ) (T : FiveTensor)
    (hT : Cyclic T) : Cyclic (fiveAction A T) := by
  intro a b c d e
  unfold fiveAction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro m _
  linear_combination A a m * hT m b c d e + A b m * hT a m c d e +
    A c m * hT a b m d e + A d m * hT a b c m e + A e m * hT a b c d m

private theorem partial_congr {f H : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] H) (a : Index) : coordPartial a f x = coordPartial a H x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hf'.comp (f := shift x a) (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem partial_cyclic (F : Point → FiveTensor) (x : Point) (q : Index)
    (hF : ∀ a b c d e, AnalyticAt ℂ (fun y => F y a b c d e) x)
    (hC : ∀ᶠ y in 𝓝 x, Cyclic (F y)) :
    Cyclic (fun a b c d e => coordPartial q (fun y => F y a b c d e) x) := by
  intro a b c d e
  have h := ((line_hasDerivAt (hF a b c d e) q).fun_add
    (line_hasDerivAt (hF b c a d e) q)).fun_add (line_hasDerivAt (hF c a b d e) q)
  have hD : coordPartial q (fun y => F y a b c d e + F y b c a d e + F y c a b d e) x =
      coordPartial q (fun y => F y a b c d e) x +
        coordPartial q (fun y => F y b c a d e) x +
        coordPartial q (fun y => F y c a b d e) x := by
    simpa only [coordPartial] using! h.deriv
  rw [← hD]
  have he : (fun y => F y a b c d e + F y b c a d e + F y c a b d e) =ᶠ[𝓝 x]
      (fun _ => 0) := hC.mono (fun y hy => hy a b c d e)
  rw [partial_congr he q]
  simp [coordPartial]

private theorem tail_joint_cons {r : ℕ} (v : Fin r → Index) (q b c d e : Index) :
    tail (joint (Fin.cases q v) b c d e) = joint v b c d e := by
  funext s
  cases s <;> rfl

private theorem update_joint_derivative {r : ℕ} (v : Fin r → Index)
    (b c d e : Index) (i : Fin r) (m : Index) :
    Function.update (joint v b c d e) (Sum.inl i) m =
      joint (Function.update v i m) b c d e := by
  funext s
  cases s with
  | inl j => simp [joint, Function.update_apply]
  | inr k => simp [joint]

private theorem update_outer {p : ℕ} (v : Fin p → Index) (a b c d e : Index)
    (i : Fin p) (m : Index) :
    Function.update (joint (Fin.snoc v a) b c d e) (Sum.inl i.castSucc) m =
      joint (Fin.snoc (Function.update v i m) a) b c d e := by
  rw [update_joint_derivative, ← Fin.snoc_update]

private theorem update_inner {p : ℕ} (v : Fin p → Index) (a b c d e m : Index) :
    Function.update (joint (Fin.snoc v a) b c d e) (Sum.inl (Fin.last p)) m =
      joint (Fin.snoc v m) b c d e := by
  rw [update_joint_derivative, Fin.update_snoc_last]

private theorem update_joint_0 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 0) m = joint v m c d e := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_1 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 1) m = joint v b m d e := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_2 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 2) m = joint v b c m e := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem update_joint_3 {r : ℕ} (v : Fin r → Index) (b c d e m : Index) :
    Function.update (joint v b c d e) (Sum.inr 3) m = joint v b c d m := by
  funext s
  cases s with
  | inl i => simp [joint]
  | inr k => fin_cases k <;> simp [joint]

private theorem curvature_sum {r : ℕ} (A : Index → Index → ℂ)
    (F : CoordinateCovariantJets.Field r)
    (x : Point) (v : Fin r → Index) (b c d e : Index) :
    (∑ k : Fin 4, ∑ m : Index, A (joint v b c d e (Sum.inr k)) m *
      F x (Function.update (joint v b c d e) (Sum.inr k) m)) =
      ∑ m : Index, (A b m * F x (joint v m c d e) + A c m * F x (joint v b m d e) +
        A d m * F x (joint v b c m e) + A e m * F x (joint v b c d m)) := by
  rw [Fin.sum_univ_four]
  simp only [update_joint_0, update_joint_1, update_joint_2, update_joint_3]
  change (∑ m : Index, A b m * F x (joint v m c d e)) +
    (∑ m : Index, A c m * F x (joint v b m d e)) +
    (∑ m : Index, A d m * F x (joint v b c m e)) +
    (∑ m : Index, A e m * F x (joint v b c d m)) = _
  simp only [Finset.sum_add_distrib]

/-- Exact step decomposition: every outer prefix slot and all five inner slots. -/
private theorem step_slice_value {p : ℕ} (g inverse : MetricField)
    (F : CoordinateCovariantJets.Field (p + 1))
    (x : Point) (q : Index) (v : Fin p → Index) (a b c d e : Index) :
    slice (step g inverse F) x (Fin.cases q v) a b c d e =
      (coordPartial q (fun y => slice F y v a b c d e) x -
        ∑ i : Fin p, ∑ m : Index, connection g inverse x q (v i) m *
          slice F x (Function.update v i m) a b c d e) -
        fiveAction (connection g inverse x q) (slice F x v) a b c d e := by
  have hSnoc := (Fin.cons_snoc_eq_snoc_cons q v a).symm
  simp +unfoldPartialApp only [Fin.cons] at hSnoc
  change step g inverse F x (joint (Fin.snoc (Fin.cases q v) a) b c d e) = _
  rw [hSnoc]
  unfold step
  rw [tail_joint_cons]
  change coordPartial q (fun y => F y (joint (Fin.snoc v a) b c d e)) x -
    (∑ s : Slots (p + 1), ∑ m : Index,
      connection g inverse x q (joint (Fin.snoc v a) b c d e s) m *
        F x (Function.update (joint (Fin.snoc v a) b c d e) s m)) = _
  rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  have hOuter : (∑ i : Fin p, ∑ m : Index,
      connection g inverse x q (joint (Fin.snoc v a) b c d e (Sum.inl i.castSucc)) m *
        F x (Function.update (joint (Fin.snoc v a) b c d e) (Sum.inl i.castSucc) m)) =
      ∑ i : Fin p, ∑ m : Index, connection g inverse x q (v i) m *
        slice F x (Function.update v i m) a b c d e := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro m _
    rw [update_outer]
    simp only [joint, Fin.snoc_castSucc, slice, Sum.elim_inl]
  have hInner : (∑ m : Index,
      connection g inverse x q (joint (Fin.snoc v a) b c d e (Sum.inl (Fin.last p))) m *
        F x (Function.update (joint (Fin.snoc v a) b c d e) (Sum.inl (Fin.last p)) m)) =
      ∑ m : Index, connection g inverse x q a m * slice F x v m b c d e := by
    apply Finset.sum_congr rfl
    intro m _
    rw [update_inner]
    simp only [joint, Fin.snoc_last, slice, Sum.elim_inl]
  rw [hOuter, hInner, curvature_sum]
  simp only [fiveAction, slice, Finset.sum_add_distrib]
  ring

private theorem step_cyclic {p : ℕ} (g inverse : MetricField)
    (F : CoordinateCovariantJets.Field (p + 1))
    (x : Point) (hF : ∀ w, AnalyticAt ℂ (fun y => F y w) x)
    (hNear : ∀ᶠ y in 𝓝 x, ∀ v : Fin p → Index, Cyclic (slice F y v))
    (q : Index) (v : Fin p → Index) :
    Cyclic (slice (step g inverse F) x (Fin.cases q v)) := by
  let D : FiveTensor := fun a b c d e => coordPartial q (fun y => slice F y v a b c d e) x
  let P : FiveTensor := fun a b c d e => ∑ i : Fin p, ∑ m : Index,
    connection g inverse x q (v i) m * slice F x (Function.update v i m) a b c d e
  have hD : Cyclic D := partial_cyclic (fun y => slice F y v) x q
    (fun a b c d e => hF (joint (Fin.snoc v a) b c d e))
    (hNear.mono (fun y hy => hy v))
  have hAt : ∀ w : Fin p → Index, Cyclic (slice F x w) := hNear.self_of_nhds
  have hP : Cyclic P := cyclic_sum
    (fun i : Fin p => fun a b c d e => ∑ m : Index,
      connection g inverse x q (v i) m * slice F x (Function.update v i m) a b c d e)
    (fun i => cyclic_sum
      (fun m : Index => fun a b c d e => connection g inverse x q (v i) m *
        slice F x (Function.update v i m) a b c d e)
      (fun m => cyclic_mul (connection g inverse x q (v i) m) (hAt (Function.update v i m))))
  have hC := fiveAction_cyclic (connection g inverse x q) (slice F x v) (hAt v)
  have he : slice (step g inverse F) x (Fin.cases q v) =
      (D - P) - fiveAction (connection g inverse x q) (slice F x v) := by
    funext a b c d e
    exact step_slice_value g inverse F x q v a b c d e
  rw [he]
  exact cyclic_sub (cyclic_sub hD hP) hC

private theorem joint_zero_snoc (v : Fin 0 → Index) (a b c d e : Index) :
    joint (Fin.snoc v a) b c d e =
      prepend a (Sum.elim Fin.elim0 ![b, c, d, e]) := by
  funext s
  cases s with
  | inl i =>
      fin_cases i
      simp [joint, prepend, Fin.snoc]
  | inr k => rfl

/-- ALL ordered outer prefixes, with the cyclic derivative in the LAST position
Fin.snoc v a. All outer and all five inner connection corrections are retained.
The only final hypotheses are the SAME actual metric's analytic/unit/nearSym data. -/
theorem actual_riemannJet_innermost_bianchi (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (p : ℕ) (v : Fin p → Index) (a b c d e : Index) :
    ActualFullRiemannJets.riemannJet g (p + 1) x
        (Sum.elim (Fin.snoc v a) ![b, c, d, e]) +
      ActualFullRiemannJets.riemannJet g (p + 1) x
        (Sum.elim (Fin.snoc v b) ![c, a, d, e]) +
      ActualFullRiemannJets.riemannJet g (p + 1) x
        (Sum.elim (Fin.snoc v c) ![a, b, d, e]) = 0 := by
  have hall : ∀ n : ℕ, ∀ y : Point,
      (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) → (g y).det ≠ 0 →
      (∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i) →
      ∀ w : Fin n → Index,
        Cyclic (slice (ActualFullRiemannJets.riemannJet g (n + 1)) y w) := by
    intro n
    induction n with
    | zero =>
        intro y hy hdy hsy w a b c d e
        have hBase := ActualMetricSecondBianchi.actual_riemann_step_bianchi
          g y hy hdy hsy a b c d e
        dsimp only at hBase
        simpa only [slice, joint_zero_snoc] using! hBase
    | succ n ih =>
        intro y hy hdy hsy w
        have hAnNear : ∀ᶠ z in 𝓝 y, ∀ i j, AnalyticAt ℂ (fun t => g t i j) z :=
          eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hy i j).eventually_analyticAt))
        have hUnitNear : ∀ᶠ z in 𝓝 y, (g z).det ≠ 0 :=
          (AnalyticMatrixInverse.analyticAt_det g hy).continuousAt.eventually_ne hdy
        have hCyclicNear : ∀ᶠ z in 𝓝 y, ∀ u : Fin n → Index,
            Cyclic (slice (ActualFullRiemannJets.riemannJet g (n + 1)) z u) := by
          filter_upwards [hAnNear, hUnitNear, hsy.eventually_nhds] with z hz hdz hsz
          intro u
          exact ih z hz hdz hsz u
        let u : Fin n → Index := fun i => w i.succ
        have hw : w = Fin.cases (w 0) u := by
          funext i
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            rfl
        have hStep := step_cyclic g (ordinaryMetricInverse g)
          (ActualFullRiemannJets.riemannJet g (n + 1)) y
          (fun q => ActualFullRiemannJets.analyticAt_riemannJet g y hy hdy (n + 1) q)
          hCyclicNear (w 0) u
        change Cyclic (slice (step g (ordinaryMetricInverse g)
          (ActualFullRiemannJets.riemannJet g (n + 1))) y w)
        rw [hw]
        exact hStep
  exact hall p x hg hdet hsym v a b c d e

end ProjectiveTwistorEinsteinGerms.ActualMetricInnermostBianchi


/- Generic tensor calculus source: raw637aaa; root and independent source reviews retained. -/
namespace ProjectiveTwistorEinsteinGerms.ActualCovariantTensorLeibniz

open FixedTangent PlaneWaves CoordinateFields
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private def insert {σ : Type*} (v : σ → Index) (i j : Index) : σ ⊕ Fin 2 → Index :=
  Sum.elim v ![i, j]

private theorem insert_inl {σ : Type*} (v : σ → Index) (i j : Index) (s : σ) :
    insert v i j (Sum.inl s) = v s := rfl

private theorem insert_zero {σ : Type*} (v : σ → Index) (i j : Index) :
    insert v i j (Sum.inr 0) = i := rfl

private theorem insert_one {σ : Type*} (v : σ → Index) (i j : Index) :
    insert v i j (Sum.inr 1) = j := rfl

private theorem insert_update_outer {σ : Type*} [DecidableEq σ]
    (v : σ → Index) (i j : Index) (s : σ) (m : Index) :
    Function.update (insert v i j) (Sum.inl s) m =
      insert (Function.update v s m) i j := by
  funext t
  cases t with
  | inl t => by_cases h : t = s <;> simp [insert, h]
  | inr t => simp [insert]

private theorem insert_update_zero {σ : Type*} [DecidableEq σ]
    (v : σ → Index) (i j m : Index) :
    Function.update (insert v i j) (Sum.inr 0) m = insert v m j := by
  funext t
  cases t with
  | inl t => simp [insert]
  | inr t => fin_cases t <;> simp [insert]

private theorem insert_update_one {σ : Type*} [DecidableEq σ]
    (v : σ → Index) (i j m : Index) :
    Function.update (insert v i j) (Sum.inr 1) m = insert v i m := by
  funext t
  cases t with
  | inl t => simp [insert]
  | inr t => fin_cases t <;> simp [insert]

private def contractWith {σ : Type*} (I : Matrix Index Index ℂ)
    (T : ((σ ⊕ Fin 2) → Index) → ℂ) (v : σ → Index) : ℂ :=
  ∑ i : Index, ∑ j : Index, I i j * T (insert v i j)

private theorem contract_sub {σ : Type*} (I : Matrix Index Index ℂ)
    (T U : ((σ ⊕ Fin 2) → Index) → ℂ) (v : σ → Index) :
    contractWith I (fun w => T w - U w) v =
      contractWith I T v - contractWith I U v := by
  simp only [contractWith, mul_sub, Finset.sum_sub_distrib]

private theorem sum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) =
      ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc
    _ = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum_pair_swap {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
      ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  calc
    _ = ∑ a : α, ∑ c : γ, ∑ d : δ, ∑ b : β, f a b c d := by
      apply Finset.sum_congr rfl
      intro a _
      exact (sum_rotate (fun c d b => f a b c d)).symm
    _ = _ := (sum_rotate (fun c d a => ∑ b : β, f a b c d)).symm

private def inverseAction (A : Index → Index → ℂ) (I : Matrix Index Index ℂ) :
    Matrix Index Index ℂ := Matrix.of (fun i j =>
  -(∑ m : Index, A m i * I m j) - ∑ m : Index, A m j * I i m)

private theorem action_insert {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Index → Index → ℂ) (T : ((σ ⊕ Fin 2) → Index) → ℂ)
    (v : σ → Index) (i j : Index) :
    connectionAction A T (insert v i j) =
      (∑ s : σ, ∑ m : Index, A (v s) m * T (insert (Function.update v s m) i j)) +
      ∑ m : Index, (A i m * T (insert v m j) + A j m * T (insert v i m)) := by
  unfold connectionAction
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [insert_inl, insert_zero, insert_one, insert_update_outer,
    insert_update_zero, insert_update_one, Finset.sum_add_distrib]

private theorem inner_contraction {σ : Type*} (A : Index → Index → ℂ)
    (I : Matrix Index Index ℂ) (T : ((σ ⊕ Fin 2) → Index) → ℂ) (v : σ → Index) :
    (∑ i : Index, ∑ j : Index, I i j *
      ∑ m : Index, (A i m * T (insert v m j) + A j m * T (insert v i m))) =
      -contractWith (inverseAction A I) T v := by
  have hFirst :
      (∑ i : Index, ∑ j : Index, ∑ m : Index, I i j * (A i m * T (insert v m j))) =
        ∑ i : Index, ∑ j : Index, (∑ m : Index, A m i * I m j) * T (insert v i j) := by
    simp only [Finset.sum_mul]
    rw [sum_rotate]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hLast :
      (∑ i : Index, ∑ j : Index, ∑ m : Index, I i j * (A j m * T (insert v i m))) =
        ∑ i : Index, ∑ j : Index, (∑ m : Index, A m j * I i m) * T (insert v i j) := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hInv : contractWith (inverseAction A I) T v =
      -(∑ i : Index, ∑ j : Index, ∑ m : Index, I i j * (A i m * T (insert v m j))) -
        ∑ i : Index, ∑ j : Index, ∑ m : Index, I i j * (A j m * T (insert v i m)) := by
    rw [hFirst, hLast]
    simp only [contractWith, inverseAction, Matrix.of_apply, sub_mul, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  linear_combination hInv

private theorem outer_contraction {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Index → Index → ℂ) (I : Matrix Index Index ℂ)
    (T : ((σ ⊕ Fin 2) → Index) → ℂ) (v : σ → Index) :
    (∑ i : Index, ∑ j : Index, I i j *
      ∑ s : σ, ∑ m : Index, A (v s) m * T (insert (Function.update v s m) i j)) =
      connectionAction A (contractWith I T) v := by
  simp only [connectionAction, contractWith, Finset.mul_sum]
  rw [sum_pair_swap]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem action_contraction {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Index → Index → ℂ) (I : Matrix Index Index ℂ)
    (T : ((σ ⊕ Fin 2) → Index) → ℂ) (v : σ → Index) :
    contractWith I (fun w => connectionAction A T w) v =
      connectionAction A (contractWith I T) v - contractWith (inverseAction A I) T v := by
  change (∑ i : Index, ∑ j : Index, I i j * connectionAction A T (insert v i j)) = _
  simp only [action_insert, mul_add, Finset.sum_add_distrib]
  have hOuter := outer_contraction A I T v
  have hInner := inner_contraction A I T v
  simpa only [sub_eq_add_neg, mul_add, Finset.sum_add_distrib] using
    congrArg₂ (fun z t : ℂ => z + t) hOuter hInner

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hAt.comp (f := shift x a)
    (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem partial_contraction {σ : Type*} (g : MetricField)
    (T : Point → ((σ ⊕ Fin 2) → Index) → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x) (a : Index) (v : σ → Index) :
    coordPartial a (fun y => contractWith (ordinaryMetricInverse g y) (T y) v) x =
      contractWith (Matrix.of (fun i j =>
        coordPartial a (fun y => ordinaryMetricInverse g y i j) x)) (T x) v +
      contractWith (ordinaryMetricInverse g x)
        (fun w => coordPartial a (fun y => T y w) x) v := by
  have hI (i j : Index) : AnalyticAt ℂ (fun y => ordinaryMetricInverse g y i j) x := by
    simpa only [ordinaryMetricInverse] using
      AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i j
  have hD := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (line_hasDerivAt (hI i j) a).fun_mul (line_hasDerivAt (hT (insert v i j)) a)))
  simpa only [contractWith, coordPartial, Matrix.of_apply, shift_zero,
    Finset.sum_add_distrib] using! hD.deriv

/-- Contraction of ANY finite covariant slots with the SAME actual inverse
commutes with the actual connection derivative. Inverse-MC is derived inside. -/
theorem actual_inverse_contraction {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : MetricField) (T : Point → ((σ ⊕ Fin 2) → Index) → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x) (a : Index) (v : σ → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (fun y w => ∑ i : Index, ∑ j : Index,
        ordinaryMetricInverse g y i j * T y (Sum.elim w ![i, j])) a x v =
      ∑ i : Index, ∑ j : Index, ordinaryMetricInverse g x i j *
        covariantDerivative (connection g (ordinaryMetricInverse g)) T a x
          (Sum.elim v ![i, j]) := by
  let I : Matrix Index Index ℂ := ordinaryMetricInverse g x
  let A : Index → Index → ℂ := connection g (ordinaryMetricInverse g) x a
  let D : ((σ ⊕ Fin 2) → Index) → ℂ := fun w => coordPartial a (fun y => T y w) x
  have hInv : Matrix.of (fun i j =>
      coordPartial a (fun y => ordinaryMetricInverse g y i j) x) = inverseAction A I := by
    ext i j
    exact ActualMetricCompatibility.actual_inverse_metric_compatible g x hg hdet hSym a i j
  have hP : coordPartial a (fun y => contractWith (ordinaryMetricInverse g y) (T y) v) x =
      contractWith (inverseAction A I) (T x) v + contractWith I D v := by
    have h := partial_contraction g T x hg hdet hT a v
    rw [hInv] at h
    exact h
  change coordPartial a (fun y => contractWith (ordinaryMetricInverse g y) (T y) v) x -
      connectionAction A (contractWith I (T x)) v =
    contractWith I (fun w => D w - connectionAction A (T x) w) v
  rw [hP, contract_sub, action_contraction]
  ring

private def tensorProduct {σ τ : Type*}
    (T : (σ → Index) → ℂ) (U : (τ → Index) → ℂ) (v : (σ ⊕ τ) → Index) : ℂ :=
  T (fun s => v (Sum.inl s)) * U (fun t => v (Sum.inr t))

private theorem update_elim_left {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (v : σ → Index) (w : τ → Index) (s : σ) (m : Index) :
    Function.update (Sum.elim v w) (Sum.inl s) m = Sum.elim (Function.update v s m) w := by
  funext t
  cases t with
  | inl t => by_cases h : t = s <;> simp [h]
  | inr t => simp

private theorem update_elim_right {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (v : σ → Index) (w : τ → Index) (s : τ) (m : Index) :
    Function.update (Sum.elim v w) (Sum.inr s) m = Sum.elim v (Function.update w s m) := by
  funext t
  cases t with
  | inl t => simp
  | inr t => by_cases h : t = s <;> simp [h]

private theorem action_product {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (A : Index → Index → ℂ) (T : (σ → Index) → ℂ) (U : (τ → Index) → ℂ)
    (v : σ → Index) (w : τ → Index) :
    connectionAction A (tensorProduct T U) (Sum.elim v w) =
      connectionAction A T v * U w + T v * connectionAction A U w := by
  have hL (s : σ) (m : Index) :
      tensorProduct T U (Function.update (Sum.elim v w) (Sum.inl s) m) =
        T (Function.update v s m) * U w := by
    rw [update_elim_left]
    rfl
  have hR (s : τ) (m : Index) :
      tensorProduct T U (Function.update (Sum.elim v w) (Sum.inr s) m) =
        T v * U (Function.update w s m) := by
    rw [update_elim_right]
    rfl
  unfold connectionAction
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hL, hR, Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (fun z t : ℂ => z + t)
  · apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro m _
    ring
  · apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro m _
    ring

/-- The actual all-slot derivative obeys tensor-product Leibniz. No derivative
or regularity of Gamma is needed for this first derivative identity. -/
theorem tensor_product_leibniz {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (U : Point → (τ → Index) → ℂ) (x : Point)
    (hT : ∀ v, AnalyticAt ℂ (fun y => T y v) x)
    (hU : ∀ w, AnalyticAt ℂ (fun y => U y w) x)
    (a : Index) (v : σ → Index) (w : τ → Index) :
    covariantDerivative Γ (fun y z =>
      T y (fun s => z (Sum.inl s)) * U y (fun t => z (Sum.inr t))) a x (Sum.elim v w) =
      covariantDerivative Γ T a x v * U x w + T x v * covariantDerivative Γ U a x w := by
  have hD := (line_hasDerivAt (hT v) a).fun_mul (line_hasDerivAt (hU w) a)
  have hP : coordPartial a (fun y => tensorProduct (T y) (U y) (Sum.elim v w)) x =
      coordPartial a (fun y => T y v) x * U x w +
        T x v * coordPartial a (fun y => U y w) x := by
    simpa only [tensorProduct, Sum.elim_inl, Sum.elim_inr, coordPartial, shift_zero] using! hD.deriv
  change coordPartial a (fun y => tensorProduct (T y) (U y) (Sum.elim v w)) x -
      connectionAction (Γ x a) (tensorProduct (T x) (U x)) (Sum.elim v w) = _
  rw [hP, action_product]
  simp only [covariantDerivative]
  ring

private theorem action_reindex {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (A : Index → Index → ℂ) (T : (σ → Index) → ℂ) (v : τ → Index) :
    connectionAction A (fun w => T (fun s => w (e s))) v =
      connectionAction A T (fun s => v (e s)) := by
  unfold connectionAction
  symm
  apply Fintype.sum_equiv e
  intro s
  apply Finset.sum_congr rfl
  intro m _
  have hUpdate : (fun k => Function.update v (e s) m (e k)) =
      Function.update (fun k => v (e k)) s m := by
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using
      Function.update_comp_equiv v e (e s) m
  exact congrArg (fun w : (σ → Index) => A (v (e s)) m * T w) hUpdate.symm

/-- Constant finite slot reindexing commutes with the same actual derivative.
This is a bijection of tensor slots, not a coordinate or metric replacement. -/
theorem covariant_derivative_reindex {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (σ → Index) → ℂ) (a : Index) (x : Point) (v : τ → Index) :
    covariantDerivative Γ (fun y w => T y (fun s => w (e s))) a x v =
      covariantDerivative Γ T a x (fun s => v (e s)) := by
  simp only [covariantDerivative]
  rw [action_reindex]

end ProjectiveTwistorEinsteinGerms.ActualCovariantTensorLeibniz


/- Point Gram, actual Ricci target and all-slot native symmetries; immutable raw/reviews retained. -/
namespace ProjectiveTwistorEinsteinGerms.ActualPointMarkedContraction

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

/-- Column a is E(e_a), not its conjugate. No norm or adjoint is involved. -/
def frameMatrix (E : Point ≃ₗ[ℂ] Point) : Matrix Index Index ℂ :=
  LinearMap.toMatrix' E.toLinearMap

private theorem frameMatrix_apply (E : Point ≃ₗ[ℂ] Point) (i a : Index) :
    frameMatrix E i a = E (Pi.single a (1 : ℂ)) i := rfl

private theorem frame_inverse (E : Point ≃ₗ[ℂ] Point) :
    frameMatrix E * frameMatrix E.symm = 1 ∧ frameMatrix E.symm * frameMatrix E = 1 := by
  have hC : frameMatrix E = LinearMap.toMatrix' E.toLinearMap := rfl
  have hD : frameMatrix E.symm = LinearMap.toMatrix' E.symm.toLinearMap := rfl
  constructor
  · rw [hC, hD, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · rw [hD, hC, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]

/-- A genuine point Gram equality supplies the actual determinant unit and
ordinary inverse, including every explicit basis component. Transpose is literal. -/
theorem ordinary_inverse_of_point_gram (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (frameMatrix E).transpose * g x * frameMatrix E = FixedTangent.metric) :
    ordinaryMetricInverse g x = frameMatrix E * FixedTangent.metricInverse * (frameMatrix E).transpose ∧
      (g x).det ≠ 0 ∧
      ∀ i j, ordinaryMetricInverse g x i j =
        ∑ a : Index, ∑ d : Index, E (Pi.single a (1 : ℂ)) i *
          FixedTangent.metricInverse a d * E (Pi.single d (1 : ℂ)) j := by
  let C := frameMatrix E
  let D := frameMatrix E.symm
  obtain ⟨hCD, _hDC⟩ := frame_inverse E
  have hEta : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
    rw [FixedTangent.metricInverse_eq_metric, FixedTangent.metric_mul_self]
  have hProd : g x * (C * FixedTangent.metricInverse * C.transpose) = 1 := by
    calc
      _ = (D.transpose * C.transpose) * g x * (C * FixedTangent.metricInverse * C.transpose) := by
        rw [← Matrix.transpose_mul, hCD, Matrix.transpose_one, Matrix.one_mul]
      _ = D.transpose * (C.transpose * g x * C) * FixedTangent.metricInverse * C.transpose := by
        simp only [Matrix.mul_assoc]
      _ = D.transpose * FixedTangent.metric * FixedTangent.metricInverse * C.transpose := by rw [hGram]
      _ = D.transpose * (FixedTangent.metric * FixedTangent.metricInverse) * C.transpose := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hEta, Matrix.mul_one, ← Matrix.transpose_mul, hCD, Matrix.transpose_one]
  have hDet : (g x).det ≠ 0 := by
    have h := congrArg Matrix.det hProd
    rw [Matrix.det_mul, Matrix.det_one] at h
    intro hz
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hInv : ordinaryMetricInverse g x = C * FixedTangent.metricInverse * C.transpose :=
    Matrix.inv_eq_right_inv hProd
  refine ⟨hInv, hDet, ?_⟩
  intro i j
  change ordinaryMetricInverse g x i j =
    ∑ a : Index, ∑ d : Index, C i a * FixedTangent.metricInverse a d * C j d
  rw [hInv, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  ring

private def joint {r : ℕ} (v : Fin r → Index) (a b c d : Index) : Slots r → Index :=
  Sum.elim v ![a, b, c, d]

private abbrev Quad := Index × Index × Index × Index

private def assignments (r : ℕ) : (Slots r → Index) ≃ (Fin r → Index) × Quad where
  toFun q := ((fun i => q (.inl i)), q (.inr 0), q (.inr 1), q (.inr 2), q (.inr 3))
  invFun q := joint q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  left_inv q := by
    funext s
    cases s with
    | inl i => rfl
    | inr k => fin_cases k <;> rfl
  right_inv q := by rcases q with ⟨v, a, b, c, d⟩; rfl

private theorem sum_quad (F : Quad → ℂ) :
    (∑ q : Quad, F q) = ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index, F (i, j, k, l) := by
  calc
    _ = ∑ i : Index, ∑ q : Index × Index × Index, F (i, q) := Fintype.sum_prod_type _
    _ = ∑ i : Index, ∑ j : Index, ∑ q : Index × Index, F (i, j, q) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Fintype.sum_prod_type _

private theorem sum_assignments {r : ℕ} (F : (Slots r → Index) → ℂ) :
    (∑ q : Slots r → Index, F q) =
      ∑ v : Fin r → Index, ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        F (joint v i j k l) := by
  calc
    _ = ∑ q : (Fin r → Index) × Quad, F ((assignments r).symm q) :=
      ((assignments r).symm.sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      exact sum_quad (fun q => F (joint v q.1 q.2.1 q.2.2.1 q.2.2.2))

private theorem prod_joint {r : ℕ} (A : Index → Point) (v : Fin r → Index)
    (a b c d : Index) (q : Slots r → Index) :
    (∏ s : Slots r, A (joint v a b c d s) (q s)) =
      (∏ i : Fin r, A (v i) (q (.inl i))) *
        A a (q (.inr 0)) * A b (q (.inr 1)) * A c (q (.inr 2)) * A d (q (.inr 3)) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_four]
  simp only [joint, Sum.elim_inl, Sum.elim_inr]
  change (∏ i : Fin r, A (v i) (q (.inl i))) *
    (A a (q (.inr 0)) * A b (q (.inr 1)) * A c (q (.inr 2)) * A d (q (.inr 3))) = _
  ring

private theorem sum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc
    _ = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem sum_middle (f : Index → Index → Index → Index → ℂ) :
    (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index, f i j k l) =
      ∑ j : Index, ∑ k : Index, ∑ i : Index, ∑ l : Index, f i j k l := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

/-- Point naturality on ALL derivative and curvature slots. The retained
prefix and the two retained curvature arguments are transformed by the same E. -/
theorem fixed_metric_contraction (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point)
    (hGram : (frameMatrix E).transpose * g x * frameMatrix E = FixedTangent.metric)
    (r : ℕ) (T : (Slots r → Index) → ℂ) (v : Fin r → Index) (b c : Index) :
    (∑ a : Index, ∑ d : Index, FixedTangent.metricInverse a d *
      FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) T (Sum.elim v ![a, b, c, d])) =
      ∑ w : Fin r → Index, (∏ s : Fin r, E (Pi.single (v s) (1 : ℂ)) (w s)) *
        (∑ j : Index, ∑ k : Index, E (Pi.single b (1 : ℂ)) j * E (Pi.single c (1 : ℂ)) k *
          (∑ i : Index, ∑ l : Index, ordinaryMetricInverse g x i l * T (Sum.elim w ![i, j, k, l]))) := by
  let A : Index → Point := fun i => E (Pi.single i (1 : ℂ))
  let I := ordinaryMetricInverse g x
  have hCoeff (i l : Index) : I i l =
      ∑ a : Index, ∑ d : Index, A a i * FixedTangent.metricInverse a d * A d l :=
    (ordinary_inverse_of_point_gram g x E hGram).2.2 i l
  calc
    _ = ∑ q : Slots r → Index, ∑ a : Index, ∑ d : Index,
        FixedTangent.metricInverse a d *
          ((∏ s : Slots r, A (joint v a b c d s) (q s)) * T q) := by
      simp only [FrameContraction.transform, Finset.mul_sum]
      exact sum_rotate (fun a d q => FixedTangent.metricInverse a d *
        ((∏ s : Slots r, A (joint v a b c d s) (q s)) * T q))
    _ = ∑ q : Slots r → Index, I (q (.inr 0)) (q (.inr 3)) *
        ((∏ s : Fin r, A (v s) (q (.inl s))) *
          A b (q (.inr 1)) * A c (q (.inr 2)) * T q) := by
      apply Finset.sum_congr rfl
      intro q _
      simp_rw [prod_joint]
      calc
        _ = (∑ a : Index, ∑ d : Index,
            A a (q (.inr 0)) * FixedTangent.metricInverse a d * A d (q (.inr 3))) *
            ((∏ s : Fin r, A (v s) (q (.inl s))) *
              A b (q (.inr 1)) * A c (q (.inr 2)) * T q) := by
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro d _
          ring
        _ = _ := by rw [← hCoeff]
    _ = _ := by
      rw [sum_assignments]
      apply Finset.sum_congr rfl
      intro w _
      change (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        I i l * ((∏ s : Fin r, A (v s) (w s)) * A b j * A c k * T (joint w i j k l))) = _
      rw [sum_middle]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [A, I, joint]
      ring

private theorem point_gram_pair (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point)
    (hGram : (frameMatrix E).transpose * g x * frameMatrix E = FixedTangent.metric)
    (b c : Index) :
    (∑ i : Index, ∑ j : Index, E (Pi.single b (1 : ℂ)) i *
      E (Pi.single c (1 : ℂ)) j * g x i j) = FixedTangent.metric b c := by
  calc
    _ = ((frameMatrix E).transpose * g x * frameMatrix E) b c := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, frameMatrix_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := congrArg (fun M : Matrix Index Index ℂ => M b c) hGram

private theorem marked_riemann_ricci (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point)
    (Λ : ℂ) (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (hGram : (frameMatrix E).transpose * g x * frameMatrix E = FixedTangent.metric)
    (r : ℕ) (v : Fin r → Index) (b c : Index) :
    OrderZeroCurvature.ricci (fun a b c d =>
      FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
        (ActualFullRiemannJets.riemannJet g r x) (Sum.elim v ![a, b, c, d])) b c =
      if r = 0 then Λ * FixedTangent.metric b c else 0 := by
  have hdet : (g x).det ≠ 0 := (ordinary_inverse_of_point_gram g x E hGram).2.1
  have hR (w : Fin r → Index) (j k : Index) :
      (∑ i : Index, ∑ l : Index, ordinaryMetricInverse g x i l *
        ActualFullRiemannJets.riemannJet g r x (Sum.elim w ![i, j, k, l])) =
          if r = 0 then Λ * g x j k else 0 :=
    ActualMetricRiemannJetRicci.actual_riemannJet_ricci g x Λ hg hdet hSym hEin r w j k
  unfold OrderZeroCurvature.ricci
  rw [fixed_metric_contraction g x E hGram r (ActualFullRiemannJets.riemannJet g r x) v b c]
  simp_rw [hR]
  cases r with
  | zero =>
      simp only [ite_true, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
      calc
        _ = Λ * (∑ j : Index, ∑ k : Index,
            E (Pi.single b (1 : ℂ)) j * E (Pi.single c (1 : ℂ)) k * g x j k) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by rw [point_gram_pair g x E hGram b c]
  | succ n =>
      simp only [Nat.succ_ne_zero, ite_false, mul_zero, Finset.sum_const_zero]

/-- The SAME actual Riemann jets in the genuine point frame have exactly the
source's native fixed-eta Ricci target. E is neither a moving parallel frame nor
a full spin label. The original numeric Lambda and every derivative slot remain. -/
theorem actual_marked_ricciTarget (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point)
    (Λ : ℂ) (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (hGram : (frameMatrix E).transpose * g x * frameMatrix E = FixedTangent.metric) (r : ℕ) :
    TensorCurvature.ricciContraction
      (TensorCurvature.tensor (r := r) (fun (v : Fin r → Index) (a b c d : Index) =>
        FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
          (ActualFullRiemannJets.riemannJet g r x) (Sum.elim v ![a, b, c, d]))) =
      TensorCurvature.ricciTarget r Λ := by
  apply (TensorCurvature.nativeRicci_iff _ Λ).mpr
  intro v b c
  simpa only [TensorCurvature.components_tensor] using!
    marked_riemann_ricci g x E Λ hg hSym hEin hGram r v b c

end ProjectiveTwistorEinsteinGerms.ActualPointMarkedContraction


namespace ProjectiveTwistorEinsteinGerms.ActualPointMarkedNativeSymmetries

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private def unframed (g : MetricField) (x : Point) (r : ℕ) : TensorCurvature.Form r :=
  Spinor.coordinateForm ℂ (ActualFullRiemannJets.riemannJet g r x)

private theorem joint_restrictions {r : ℕ} (q : Slots r → Index) :
    Sum.elim (fun i => q (.inl i)) ![q (.inr 0), q (.inr 1), q (.inr 2), q (.inr 3)] = q := by
  funext s
  cases s with
  | inl i => rfl
  | inr k => fin_cases k <;> rfl

/-- Finite coordinate reconstruction identifies the actual full-slot transform
with uniform linear precomposition of the SAME unframed multilinear form. -/
private theorem framed_form_eq {r : ℕ} (E : Point ≃ₗ[ℂ] Point)
    (T : (Slots r → Index) → ℂ) :
    TensorCurvature.tensor (r := r) (fun (v : Fin r → Index) (a b c d : Index) =>
      FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ))) T
        (Sum.elim v ![a, b, c, d])) =
      (Spinor.coordinateForm ℂ T).compLinearMap (fun _ => E.toLinearMap) := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℂ Index)
  intro q
  simp only [Pi.basisFun_apply, TensorCurvature.tensor_basis, MultilinearMap.compLinearMap_apply]
  rw [joint_restrictions]
  simp only [FrameContraction.transform, Spinor.coordinateForm, sum_apply, smul_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    LinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro w _
  exact mul_comm _ _

private theorem native_algebraic_comp {r : ℕ} (E : Point ≃ₗ[ℂ] Point)
    (f : TensorCurvature.Form r) (h : TensorCurvature.NativeAlgebraic f) :
    TensorCurvature.NativeAlgebraic (f.compLinearMap (fun _ => E.toLinearMap)) := by
  constructor
  · ext u
    have he := congrArg (fun F : TensorCurvature.Form r => F (fun s => E (u s))) h.first_swap
    simpa only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
      _root_.neg_apply, Function.comp_def] using! he
  · ext u
    have he := congrArg (fun F : TensorCurvature.Form r => F (fun s => E (u s))) h.last_swap
    simpa only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
      _root_.neg_apply, Function.comp_def] using! he
  · ext u
    have he := congrArg (fun F : TensorCurvature.Form r => F (fun s => E (u s))) h.pair_swap
    simpa only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
      Function.comp_def] using! he
  · ext u
    have he := congrArg (fun F : TensorCurvature.Form r => F (fun s => E (u s))) h.bianchi
    simpa only [add_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
      _root_.zero_apply, Function.comp_def] using! he

private theorem native_innermost_comp {r : ℕ} (E : Point ≃ₗ[ℂ] Point)
    (f : TensorCurvature.Form r) (h : TensorCurvature.nativeInnermost r f) :
    TensorCurvature.nativeInnermost r (f.compLinearMap (fun _ => E.toLinearMap)) := by
  cases r with
  | zero => trivial
  | succ n =>
      change TensorCurvature.differentialCycle
        (f.compLinearMap (fun _ => E.toLinearMap)) (Fin.last n) = 0
      have h0 : TensorCurvature.differentialCycle f (Fin.last n) = 0 := h
      ext u
      have he := congrArg
        (fun F : TensorCurvature.Form (n + 1) => F (fun s => E (u s))) h0
      simpa only [TensorCurvature.differentialCycle, add_apply,
        MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
        _root_.zero_apply, Function.comp_def] using! he

private theorem unframed_algebraic (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (r : ℕ) :
    TensorCurvature.NativeAlgebraic (unframed g x r) := by
  apply (TensorCurvature.nativeAlgebraic_iff _).mpr
  intro v
  simpa +unfoldPartialApp only [TensorCurvature.components, unframed, Spinor.coordinateForm_basis,
    TensorCurvature.joint] using!
      ActualMetricRiemannJetAlgebraic.actual_riemannJet_isAlgebraic g x hg hdet hSym r v

private theorem unframed_innermost (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (r : ℕ) :
    TensorCurvature.nativeInnermost r (unframed g x r) := by
  cases r with
  | zero => trivial
  | succ n =>
      change TensorCurvature.differentialCycle (unframed g x (n + 1)) (Fin.last n) = 0
      apply (TensorCurvature.differentialCycle_zero_iff _ _).mpr
      intro w a b c d e
      have hu (z : Index) : Function.update w (Fin.last n) z = Fin.snoc (Fin.init w) z := by
        calc
          _ = Function.update (Fin.snoc (Fin.init w) (w (Fin.last n))) (Fin.last n) z :=
            congrArg (fun q : Fin (n + 1) → Index => Function.update q (Fin.last n) z)
              (Fin.snoc_init_self w).symm
          _ = _ := by rw [Fin.update_snoc_last]
      simp only [TensorCurvature.components, unframed, Spinor.coordinateForm_basis,
        TensorCurvature.joint]
      rw [hu a, hu b, hu c]
      exact ActualMetricInnermostBianchi.actual_riemannJet_innermost_bianchi
        g x hg hdet hSym n (Fin.init w) a b c d e

/-- Native algebraic and native INNERMOST differential Bianchi conditions of the
SAME actual full Riemann jets, transformed in ALL slots by the SAME point E.
No slot-permutation, parallel-frame, norm-one, or independent jet witness input. -/
theorem actual_marked_native_symmetries (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (r : ℕ) :
    let f : TensorCurvature.Form r :=
      TensorCurvature.tensor (r := r) (fun (v : Fin r → Index) (a b c d : Index) =>
        FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
          (ActualFullRiemannJets.riemannJet g r x) (Sum.elim v ![a, b, c, d]))
    TensorCurvature.NativeAlgebraic f ∧ TensorCurvature.nativeInnermost r f := by
  dsimp only
  simp only [framed_form_eq]
  exact ⟨native_algebraic_comp E _ (unframed_algebraic g x hg hdet hSym r),
    native_innermost_comp E _ (unframed_innermost g x hg hdet hSym r)⟩

end ProjectiveTwistorEinsteinGerms.ActualPointMarkedNativeSymmetries


/- Same Einstein scalar/Weyl projection and one-inverse bilinear calculus; raw reviews retained. -/
namespace ProjectiveTwistorEinsteinGerms.ActualEinsteinWeylDecomposition

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

/-- The actual metric scalar-curvature correction, with the original
last-slot lowering and the source's numerical Lambda/3. -/
def einsteinScalarField (g : MetricField) (Λ : ℂ) : CoordinateCovariantJets.Field 0 :=
  fun x v => (Λ / 3) *
    (g x (v (.inr 0)) (v (.inr 3)) * g x (v (.inr 1)) (v (.inr 2)) -
      g x (v (.inr 1)) (v (.inr 3)) * g x (v (.inr 0)) (v (.inr 2)))

/-- Actual all-covariant-slot derivatives, not a prescribed positive-order
zero array. Their vanishing is proved below from actual metric compatibility. -/
def einsteinScalarJet (g : MetricField) (Λ : ℂ) : (r : ℕ) → CoordinateCovariantJets.Field r
  | 0 => einsteinScalarField g Λ
  | r + 1 => step g (ordinaryMetricInverse g) (einsteinScalarJet g Λ r)

private def scalarComponent (g : MetricField) (Λ : ℂ) (x : Point)
    (a b c d : Index) : ℂ :=
  (Λ / 3) * (g x a d * g x b c - g x b d * g x a c)

private theorem partial_congr {f H : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] H) (a : Index) : coordPartial a f x = coordPartial a H x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun z : ℂ => f (shift x a z)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  exact (hAt.comp (f := shift x a)
    (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem inverse_metric_trace (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hSym : ∀ a b, g x a b = g x b a) :
    (∑ b : Index, ∑ c : Index, ordinaryMetricInverse g x b c * g x b c) = 4 := by
  have hi : ordinaryMetricInverse g x * g x = 1 := by
    simpa only [ordinaryMetricInverse] using
      Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hdet)
  have hRow (b : Index) :
      (∑ c : Index, ordinaryMetricInverse g x b c * g x b c) = 1 := by
    calc
      _ = ∑ c : Index, ordinaryMetricInverse g x b c * g x c b := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hSym b c]
      _ = 1 := by
        have hb := congrArg (fun M : Matrix Index Index ℂ => M b b) hi
        simpa [Matrix.mul_apply] using! hb
  simp only [hRow]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem scalarCurvature_einstein (g : MetricField) (x : Point) (Λ : ℂ)
    (hdet : (g x).det ≠ 0) (hSym : ∀ a b, g x a b = g x b a)
    (hEin : ∀ b c, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c) :
    WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x = 4 * Λ := by
  unfold WaveMetricGeometry.scalarCurvature
  simp only [hEin]
  calc
    _ = Λ * (∑ b : Index, ∑ c : Index, ordinaryMetricInverse g x b c * g x b c) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = 4 * Λ := by rw [inverse_metric_trace g x hdet hSym]; ring

private theorem curvature_sub_weyl (g : MetricField) (x : Point) (Λ : ℂ)
    (hdet : (g x).det ≠ 0) (hSym : ∀ a b, g x a b = g x b a)
    (hEin : ∀ b c, WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = Λ * g x b c)
    (a b c d : Index) :
    curvature g (ordinaryMetricInverse g) x a b c d -
      WaveMetricGeometry.weyl g (ordinaryMetricInverse g) x a b c d =
        scalarComponent g Λ x a b c d := by
  have hScalar := scalarCurvature_einstein g x Λ hdet hSym hEin
  have hSch (i j : Index) : WaveMetricGeometry.schouten g (ordinaryMetricInverse g) x i j =
      (Λ / 6) * g x i j := by
    unfold WaveMetricGeometry.schouten
    rw [hEin i j, hScalar]
    ring
  unfold WaveMetricGeometry.weyl
  simp only [hSch, scalarComponent]
  ring

private theorem analyticAt_scalarField (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (v : CoordinateCovariantJets.Slots 0 → Index) :
    AnalyticAt ℂ (fun y => einsteinScalarField g Λ y v) x := by
  have hFirst := (hg (v (.inr 0)) (v (.inr 3))).fun_mul
    (hg (v (.inr 1)) (v (.inr 2)))
  have hSecond := (hg (v (.inr 1)) (v (.inr 3))).fun_mul
    (hg (v (.inr 0)) (v (.inr 2)))
  exact analyticAt_const.fun_mul (hFirst.fun_sub hSecond)

private theorem scalar_parallel (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (t a b c d : Index) :
    coordPartial t (fun y => scalarComponent g Λ y a b c d) x =
      ∑ m : Index,
        (connection g (ordinaryMetricInverse g) x t a m * scalarComponent g Λ x m b c d +
          connection g (ordinaryMetricInverse g) x t b m * scalarComponent g Λ x a m c d +
          connection g (ordinaryMetricInverse g) x t c m * scalarComponent g Λ x a b m d +
          connection g (ordinaryMetricInverse g) x t d m * scalarComponent g Λ x a b c m) := by
  let A := connection g (ordinaryMetricInverse g) x t
  have hD := (((line_hasDerivAt (hg a d) t).fun_mul (line_hasDerivAt (hg b c) t)).fun_sub
    ((line_hasDerivAt (hg b d) t).fun_mul (line_hasDerivAt (hg a c) t))).const_mul (Λ / 3)
  have hPartial : coordPartial t (fun y => scalarComponent g Λ y a b c d) x =
      (Λ / 3) * ((coordPartial t (fun y => g y a d) x * g x b c +
        g x a d * coordPartial t (fun y => g y b c) x) -
        (coordPartial t (fun y => g y b d) x * g x a c +
          g x b d * coordPartial t (fun y => g y a c) x)) := by
    simpa only [coordPartial, scalarComponent, CoordinateFields.shift_zero] using! hD.deriv
  rw [ActualMetricCompatibility.actual_metric_compatible g x hdet hSym t a d,
    ActualMetricCompatibility.actual_metric_compatible g x hdet hSym t b c,
    ActualMetricCompatibility.actual_metric_compatible g x hdet hSym t b d,
    ActualMetricCompatibility.actual_metric_compatible g x hdet hSym t a c] at hPartial
  have hAction :
      (∑ m : Index, (A a m * scalarComponent g Λ x m b c d +
        A b m * scalarComponent g Λ x a m c d +
        A c m * scalarComponent g Λ x a b m d +
        A d m * scalarComponent g Λ x a b c m)) =
      (Λ / 3) * ((((∑ m : Index, A a m * g x m d) + ∑ m : Index, g x a m * A d m) * g x b c +
        g x a d * ((∑ m : Index, A b m * g x m c) + ∑ m : Index, g x b m * A c m)) -
        (((∑ m : Index, A b m * g x m d) + ∑ m : Index, g x b m * A d m) * g x a c +
          g x b d * ((∑ m : Index, A a m * g x m c) + ∑ m : Index, g x a m * A c m))) := by
    calc
      _ = ∑ m : Index, (Λ / 3) *
          (((A a m * g x m d + g x a m * A d m) * g x b c +
            g x a d * (A b m * g x m c + g x b m * A c m)) -
            ((A b m * g x m d + g x b m * A d m) * g x a c +
              g x b d * (A a m * g x m c + g x a m * A c m))) := by
        apply Finset.sum_congr rfl
        intro m _
        unfold scalarComponent
        ring
      _ = _ := by
        simp only [mul_add, mul_sub, add_mul, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
  exact hPartial.trans hAction.symm

private theorem scalar_first_zero (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (v : CoordinateCovariantJets.Slots 1 → Index) :
    einsteinScalarJet g Λ 1 x v = 0 := by
  let t := v (.inl 0)
  let a := v (.inr 0)
  let b := v (.inr 1)
  let c := v (.inr 2)
  let d := v (.inr 3)
  have h0 (m : Index) : einsteinScalarField g Λ x
      (Function.update (tail v) (.inr 0) m) = scalarComponent g Λ x m b c d := by rfl
  have h1 (m : Index) : einsteinScalarField g Λ x
      (Function.update (tail v) (.inr 1) m) = scalarComponent g Λ x a m c d := by rfl
  have h2 (m : Index) : einsteinScalarField g Λ x
      (Function.update (tail v) (.inr 2) m) = scalarComponent g Λ x a b m d := by rfl
  have h3 (m : Index) : einsteinScalarField g Λ x
      (Function.update (tail v) (.inr 3) m) = scalarComponent g Λ x a b c m := by rfl
  change coordPartial t (fun y => scalarComponent g Λ y a b c d) x -
    (∑ s : CoordinateCovariantJets.Slots 0, ∑ m : Index,
      connection g (ordinaryMetricInverse g) x t (tail v s) m *
        einsteinScalarField g Λ x (Function.update (tail v) s m)) = 0
  rw [Fintype.sum_sum_type, Fin.sum_univ_zero, zero_add, Fin.sum_univ_four]
  simp only [h0, h1, h2, h3]
  change coordPartial t (fun y => scalarComponent g Λ y a b c d) x -
    ((∑ m : Index, connection g (ordinaryMetricInverse g) x t a m * scalarComponent g Λ x m b c d) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x t b m * scalarComponent g Λ x a m c d) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x t c m * scalarComponent g Λ x a b m d) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x t d m * scalarComponent g Λ x a b c m)) = 0
  rw [scalar_parallel g x Λ hg hdet hSym t a b c d]
  simp only [Finset.sum_add_distrib]
  ring

private theorem step_germ_congr {r : ℕ} (g inverse : MetricField)
    {F H : CoordinateCovariantJets.Field r} {x : Point}
    (h : ∀ᶠ y in 𝓝 x, ∀ v, F y v = H y v) :
    ∀ᶠ y in 𝓝 x, ∀ v,
      step g inverse F y v = step g inverse H y v := by
  filter_upwards [h.eventually_nhds] with y hy
  intro v
  have hEq : (fun z => F z (tail v)) =ᶠ[𝓝 y] (fun z => H z (tail v)) :=
    hy.mono (fun z hz => hz (tail v))
  have hD := partial_congr hEq (v (.inl 0))
  unfold step
  rw [hD]
  simp only [hy.self_of_nhds]

private theorem step_sub_at {r : ℕ} (g inverse : MetricField)
    (F H : CoordinateCovariantJets.Field r) (x : Point)
    (hF : ∀ q, AnalyticAt ℂ (fun y => F y q) x)
    (hH : ∀ q, AnalyticAt ℂ (fun y => H y q) x)
    (v : CoordinateCovariantJets.Slots (r + 1) → Index) :
    step g inverse (F - H) x v = step g inverse F x v - step g inverse H x v := by
  have hD := (line_hasDerivAt (hF (tail v)) (v (.inl 0))).fun_sub
    (line_hasDerivAt (hH (tail v)) (v (.inl 0)))
  have hPartial : coordPartial (v (.inl 0)) (fun y => F y (tail v) - H y (tail v)) x =
      coordPartial (v (.inl 0)) (fun y => F y (tail v)) x -
        coordPartial (v (.inl 0)) (fun y => H y (tail v)) x := hD.deriv
  change coordPartial (v (.inl 0)) (fun y => F y (tail v) - H y (tail v)) x -
      (∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        connection g inverse x (v (.inl 0)) (tail v s) m *
          (F x (Function.update (tail v) s m) - H x (Function.update (tail v) s m))) = _
  rw [hPartial]
  simp only [step, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The actual scalar correction and its actual derivatives, together with
the full Riemann/Weyl relation. Each finite order has its own germ; there is
no asserted common all-order radius and no presumed scalar readout law. -/
theorem actual_scalar_and_weyl_jets (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c) :
    (∀ᶠ y in 𝓝 x, WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y = 4 * Λ ∧
      ∀ a b c d, curvature g (ordinaryMetricInverse g) y a b c d -
        WaveMetricGeometry.weyl g (ordinaryMetricInverse g) y a b c d =
          (Λ / 3) * (g y a d * g y b c - g y b d * g y a c)) ∧
    (∀ r : ℕ, ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots r → Index,
      einsteinScalarJet g Λ r y v = if r = 0 then
        (Λ / 3) * (g y (v (.inr 0)) (v (.inr 3)) * g y (v (.inr 1)) (v (.inr 2)) -
          g y (v (.inr 1)) (v (.inr 3)) * g y (v (.inr 0)) (v (.inr 2))) else 0) ∧
    ∀ r : ℕ, ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots r → Index,
      ActualFullRiemannJets.riemannJet g r y v -
        CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g) r y v =
          einsteinScalarJet g Λ r y v := by
  have hAn : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hg i j).eventually_analyticAt))
  have hUnit : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  have hDecomp : ∀ᶠ y in 𝓝 x,
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y = 4 * Λ ∧
      ∀ a b c d, curvature g (ordinaryMetricInverse g) y a b c d -
        WaveMetricGeometry.weyl g (ordinaryMetricInverse g) y a b c d =
          scalarComponent g Λ y a b c d := by
    filter_upwards [hUnit, hSym, hEin] with y hy hsy hey
    exact ⟨scalarCurvature_einstein g y Λ hy hsy hey,
      curvature_sub_weyl g y Λ hy hsy hey⟩
  have hBase : ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots 0 → Index,
      ActualFullRiemannJets.riemannJet g 0 y v -
        nativeJet g (ordinaryMetricInverse g) 0 y v = einsteinScalarField g Λ y v := by
    filter_upwards [hDecomp] with y hy
    intro v
    exact hy.2 (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  have hScalarFirst : ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots 1 → Index,
      einsteinScalarJet g Λ 1 y v = 0 := by
    filter_upwards [hAn, hUnit, hSym.eventually_nhds] with y hy hdy hsy
    exact scalar_first_zero g y Λ hy hdy hsy
  have hScalarPositive : ∀ n : ℕ, ∀ᶠ y in 𝓝 x,
      ∀ v : CoordinateCovariantJets.Slots (n + 1) → Index,
        einsteinScalarJet g Λ (n + 1) y v = 0 := by
    intro n
    induction n with
    | zero => exact hScalarFirst
    | succ n ih =>
        have hNext := step_germ_congr g (ordinaryMetricInverse g)
          (F := einsteinScalarJet g Λ (n + 1)) (H := 0) ih
        simpa only [einsteinScalarJet, CoordinateCovariantJets.step_zero, Pi.zero_apply] using! hNext
  have hPositiveDifference : ∀ n : ℕ, ∀ᶠ y in 𝓝 x,
      ∀ v : CoordinateCovariantJets.Slots (n + 1) → Index,
        ActualFullRiemannJets.riemannJet g (n + 1) y v -
          nativeJet g (ordinaryMetricInverse g) (n + 1) y v = 0 := by
    intro n
    induction n with
    | zero =>
        have hBaseEq : ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots 0 → Index,
            nativeJet g (ordinaryMetricInverse g) 0 y v =
              (ActualFullRiemannJets.riemannJet g 0 - einsteinScalarField g Λ) y v := by
          filter_upwards [hBase] with y hy
          intro v
          change nativeJet g (ordinaryMetricInverse g) 0 y v =
            ActualFullRiemannJets.riemannJet g 0 y v - einsteinScalarField g Λ y v
          linear_combination -(hy v)
        have hStep := step_germ_congr g (ordinaryMetricInverse g) hBaseEq
        filter_upwards [hStep, hAn, hUnit, hScalarFirst] with y he hy hdy hSc
        intro v
        have hLinear := step_sub_at g (ordinaryMetricInverse g)
          (ActualFullRiemannJets.riemannJet g 0) (einsteinScalarField g Λ) y
          (fun q => ActualFullRiemannJets.analyticAt_riemannJet g y hy hdy 0 q)
          (analyticAt_scalarField g y Λ hy) v
        change step g (ordinaryMetricInverse g) (ActualFullRiemannJets.riemannJet g 0) y v -
          step g (ordinaryMetricInverse g) (nativeJet g (ordinaryMetricInverse g) 0) y v = 0
        rw [he v, hLinear]
        change _ - (_ - einsteinScalarJet g Λ 1 y v) = 0
        rw [hSc v]
        ring
    | succ n ih =>
        have hEq : ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots (n + 1) → Index,
            ActualFullRiemannJets.riemannJet g (n + 1) y v =
              nativeJet g (ordinaryMetricInverse g) (n + 1) y v :=
          ih.mono (fun y hy v => sub_eq_zero.mp (hy v))
        have hNext := step_germ_congr g (ordinaryMetricInverse g) hEq
        filter_upwards [hNext] with y hy
        intro v
        exact sub_eq_zero.mpr (hy v)
  refine ⟨hDecomp, ?_, ?_⟩
  · intro r
    cases r with
    | zero => exact Filter.Eventually.of_forall (fun y v => rfl)
    | succ n =>
        simpa only [Nat.succ_ne_zero, ite_false] using hScalarPositive n
  · intro r
    cases r with
    | zero => exact hBase
    | succ n =>
        filter_upwards [hPositiveDifference n, hScalarPositive n] with y hy hs
        intro v
        exact (hy v).trans (hs v).symm

end ProjectiveTwistorEinsteinGerms.ActualEinsteinWeylDecomposition


namespace ProjectiveTwistorEinsteinGerms.ActualPointMarkedScalarProjection

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

private abbrev Quad := Index × Index × Index × Index

private def zeroJoint (a b c d : Index) : CoordinateCovariantJets.Slots 0 → Index :=
  Sum.elim Fin.elim0 ![a, b, c, d]

private def zeroAssignments : (CoordinateCovariantJets.Slots 0 → Index) ≃ Quad where
  toFun q := (q (.inr 0), q (.inr 1), q (.inr 2), q (.inr 3))
  invFun q := zeroJoint q.1 q.2.1 q.2.2.1 q.2.2.2
  left_inv q := by
    funext s
    cases s with
    | inl i => exact Fin.elim0 i
    | inr k => fin_cases k <;> rfl
  right_inv q := by rcases q with ⟨a, b, c, d⟩; rfl

private theorem sum_quad (F : Quad → ℂ) :
    (∑ q : Quad, F q) =
      ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index, F (i, j, k, l) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  exact Fintype.sum_prod_type _

private theorem sum_zero_assignments (F : (CoordinateCovariantJets.Slots 0 → Index) → ℂ) :
    (∑ q : CoordinateCovariantJets.Slots 0 → Index, F q) =
      ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index, F (zeroJoint i j k l) := by
  calc
    _ = ∑ q : Quad, F (zeroAssignments.symm q) :=
      (zeroAssignments.symm.sum_comp F).symm
    _ = _ := sum_quad _

private theorem prod_zero_slots (A : Index → Point)
    (v w : CoordinateCovariantJets.Slots 0 → Index) :
    (∏ s : CoordinateCovariantJets.Slots 0, A (v s) (w s)) =
      A (v (.inr 0)) (w (.inr 0)) * A (v (.inr 1)) (w (.inr 1)) *
        A (v (.inr 2)) (w (.inr 2)) * A (v (.inr 3)) (w (.inr 3)) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_zero, one_mul, Fin.prod_univ_four]

private theorem sum_rotate (F : Index → Index → Index → ℂ) :
    (∑ i : Index, ∑ j : Index, ∑ k : Index, F i j k) =
      ∑ j : Index, ∑ k : Index, ∑ i : Index, F i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

private theorem sum_pairs (P Q : Index → Index → ℂ) :
    (∑ i : Index, ∑ l : Index, P i l) * (∑ j : Index, ∑ k : Index, Q j k) =
      ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index, P i l * Q j k := by
  calc
    _ = ∑ i : Index, ∑ l : Index, ∑ j : Index, ∑ k : Index, P i l * Q j k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_rotate (fun l j k => P i l * Q j k)

private theorem gram_pair (M : Matrix Index Index ℂ) (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * M *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric) (a b : Index) :
    (∑ i : Index, ∑ j : Index,
      E (Pi.single a (1 : ℂ)) i * M i j * E (Pi.single b (1 : ℂ)) j) =
        FixedTangent.metric a b := by
  let C := ActualPointMarkedContraction.frameMatrix E
  change (∑ i : Index, ∑ j : Index, C i a * M i j * C j b) = _
  calc
    _ = ∑ j : Index, ∑ i : Index, C i a * M i j * C j b := Finset.sum_comm
    _ = (C.transpose * M * C) a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    _ = _ := congrFun (congrFun hGram a) b

private theorem transform_scalar_pair (g : MetricField) (x : Point) (Λ : ℂ)
    (A : Index → Point) (v : CoordinateCovariantJets.Slots 0 → Index) :
    FrameContraction.transform A (ActualEinsteinWeylDecomposition.einsteinScalarField g Λ x) v =
      (Λ / 3) *
        ((∑ i : Index, ∑ l : Index,
            A (v (.inr 0)) i * g x i l * A (v (.inr 3)) l) *
          (∑ j : Index, ∑ k : Index,
            A (v (.inr 1)) j * g x j k * A (v (.inr 2)) k) -
         (∑ j : Index, ∑ l : Index,
            A (v (.inr 1)) j * g x j l * A (v (.inr 3)) l) *
          (∑ i : Index, ∑ k : Index,
            A (v (.inr 0)) i * g x i k * A (v (.inr 2)) k)) := by
  let P : Index → Index → ℂ := fun i l => A (v (.inr 0)) i * g x i l * A (v (.inr 3)) l
  let Q : Index → Index → ℂ := fun j k => A (v (.inr 1)) j * g x j k * A (v (.inr 2)) k
  let R : Index → Index → ℂ := fun j l => A (v (.inr 1)) j * g x j l * A (v (.inr 3)) l
  let S : Index → Index → ℂ := fun i k => A (v (.inr 0)) i * g x i k * A (v (.inr 2)) k
  have hP := sum_pairs P Q
  have hN : (∑ j : Index, ∑ l : Index, R j l) * (∑ i : Index, ∑ k : Index, S i k) =
      ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index, R j l * S i k := by
    calc
      _ = ∑ j : Index, ∑ i : Index, ∑ k : Index, ∑ l : Index, R j l * S i k := sum_pairs R S
      _ = _ := Finset.sum_comm
  unfold FrameContraction.transform
  rw [sum_zero_assignments]
  simp_rw [prod_zero_slots]
  change (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
    (A (v (.inr 0)) i * A (v (.inr 1)) j * A (v (.inr 2)) k * A (v (.inr 3)) l) *
      ((Λ / 3) * (g x i l * g x j k - g x j l * g x i k))) =
    (Λ / 3) * ((∑ i : Index, ∑ l : Index, P i l) * (∑ j : Index, ∑ k : Index, Q j k) -
      (∑ j : Index, ∑ l : Index, R j l) * (∑ i : Index, ∑ k : Index, S i k))
  rw [hP, hN]
  calc
    _ = ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        (Λ / 3) * (P i l * Q j k - R j l * S i k) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [P, Q, R, S]
      ring
    _ = _ := by
      simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

/-- The rank-zero actual scalar correction becomes the original fixed-eta
scalarPart under the genuine point Gram, in the original four-slot order. -/
theorem framed_einstein_scalar (g : MetricField) (x : Point) (Λ : ℂ)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (v : CoordinateCovariantJets.Slots 0 → Index) :
    FrameContraction.transform (fun a => E (Pi.single a (1 : ℂ)))
      (ActualEinsteinWeylDecomposition.einsteinScalarField g Λ x) v =
        OrderZeroCurvature.scalarPart Λ (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) := by
  rw [transform_scalar_pair]
  simp only [gram_pair (g x) E hGram, OrderZeroCurvature.scalarPart]

private theorem transform_sub {r : ℕ} (A : Index → Point)
    (F H : (CoordinateCovariantJets.Slots r → Index) → ℂ)
    (v : CoordinateCovariantJets.Slots r → Index) :
    FrameContraction.transform A (F - H) v =
      FrameContraction.transform A F v - FrameContraction.transform A H v := by
  simp only [FrameContraction.transform, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem framed_scalarJet (g : MetricField) (x : Point) (Λ : ℂ)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (hScalar : ∀ r : ℕ, ∀ q : CoordinateCovariantJets.Slots r → Index,
      ActualEinsteinWeylDecomposition.einsteinScalarJet g Λ r x q = if r = 0 then
        (Λ / 3) * (g x (q (.inr 0)) (q (.inr 3)) * g x (q (.inr 1)) (q (.inr 2)) -
          g x (q (.inr 1)) (q (.inr 3)) * g x (q (.inr 0)) (q (.inr 2))) else 0)
    (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
      (ActualEinsteinWeylDecomposition.einsteinScalarJet g Λ r x) (Sum.elim v ![a, b, c, d]) =
        FiniteCurvature.scalarJet r Λ v a b c d := by
  cases r with
  | zero => exact framed_einstein_scalar g x Λ E hGram _
  | succ n =>
      have hZero : ActualEinsteinWeylDecomposition.einsteinScalarJet g Λ (n + 1) x = 0 := by
        funext q
        simpa only [Nat.succ_ne_zero, ite_false, Pi.zero_apply] using hScalar (n + 1) q
      simp only [hZero, FrameContraction.transform_zero, FiniteCurvature.scalarJet, Pi.zero_apply]

/-- The full Riemann tensor is corrected before either signed input is taken.
All derivative slots and all curvature slots use the same point frame. -/
theorem framed_scalar_subtraction (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric) (r : ℕ) :
    (fun v a b c d => FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
      (ActualFullRiemannJets.riemannJet g r x) (Sum.elim v ![a, b, c, d])) -
      FiniteCurvature.scalarJet r Λ =
    (fun v a b c d => FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
      (nativeJet g (ordinaryMetricInverse g) r x) (Sum.elim v ![a, b, c, d])) := by
  obtain ⟨_hCurvature, hScalarGerm, hDifferenceGerm⟩ :=
    ActualEinsteinWeylDecomposition.actual_scalar_and_weyl_jets g x Λ hg hdet hSym hEin
  have hScalar := fun n => (hScalarGerm n).self_of_nhds
  have hDifference := (hDifferenceGerm r).self_of_nhds
  have hField : ActualFullRiemannJets.riemannJet g r x -
      ActualEinsteinWeylDecomposition.einsteinScalarJet g Λ r x =
      nativeJet g (ordinaryMetricInverse g) r x := by
    funext q
    change ActualFullRiemannJets.riemannJet g r x q -
      ActualEinsteinWeylDecomposition.einsteinScalarJet g Λ r x q =
        nativeJet g (ordinaryMetricInverse g) r x q
    linear_combination (hDifference q)
  funext v a b c d
  change FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
      (ActualFullRiemannJets.riemannJet g r x) (Sum.elim v ![a, b, c, d]) -
      FiniteCurvature.scalarJet r Λ v a b c d = _
  rw [← framed_scalarJet g x Λ E hGram hScalar r v a b c d, ← transform_sub, hField]

/-- A literal ordered-word family made from a rank-indexed actual field.
The public body uses only public tensor/raw adapters, with no private helper. -/
def framedFamily (E : Point ≃ₗ[ℂ] Point)
    (J : (r : ℕ) → CoordinateCovariantJets.Field r) (x : Point) : OrderedCurvature.RawFamily :=
  TensorCurvature.rawOfFamily (fun r => TensorCurvature.tensor
    (fun v a b c d => FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
      (J r x) (Sum.elim v ![a, b, c, d])))

private theorem atOrder_framedFamily (E : Point ≃ₗ[ℂ] Point)
    (J : (r : ℕ) → CoordinateCovariantJets.Field r) (x : Point) (r : ℕ) :
    FiniteCurvature.atOrderJet r (framedFamily E J x) =
      (fun v a b c d => FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
        (J r x) (Sum.elim v ![a, b, c, d])) := by
  funext v a b c d
  simp only [FiniteCurvature.atOrderJet, framedFamily, TensorCurvature.rawOfFamily_ofFn,
    TensorCurvature.components_tensor]

/-- Exact original sourceProjection of the same framed full Riemann family.
The right side uses the same framed WEYL native family and both original inputs. -/
theorem sourceProjection_eq_weyl (g : MetricField) (x : Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric) (r : ℕ) :
    FiniteCurvature.sourceProjection r Λ (framedFamily E (ActualFullRiemannJets.riemannJet g) x) =
      (HighestCurvature.plusInput (FiniteCurvature.atOrderJet r
        (framedFamily E (nativeJet g (ordinaryMetricInverse g)) x)),
       HighestCurvature.minusInput (FiniteCurvature.atOrderJet r
        (framedFamily E (nativeJet g (ordinaryMetricInverse g)) x))) := by
  simp only [FiniteCurvature.sourceProjection, atOrder_framedFamily,
    framed_scalar_subtraction g x Λ hg hdet hSym hEin E hGram r]

end ProjectiveTwistorEinsteinGerms.ActualPointMarkedScalarProjection


namespace ProjectiveTwistorEinsteinGerms.ActualCovariantBilinearAction

open FixedTangent PlaneWaves CoordinateFields
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

/-- A literal permutation of product slots. The two contracted positions are
0 = S's acted slot and 1 = R's last curvature slot, so the inverse is I_(e,d). -/
def actionRouting {α β σ : Type*} [DecidableEq σ] (h : σ) :
    ((α ⊕ Fin 4) ⊕ (β ⊕ σ)) ≃ (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) ⊕ Fin 2 where
  toFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr k) =>
        (![.inl (.inr (.inr (.inl 0))), .inl (.inr (.inr (.inl 1))),
          .inl (.inr (.inr (.inr h))), .inr 1] :
          Fin 4 → (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) ⊕ Fin 2) k
    | .inr (.inl j) => .inl (.inr (.inl j))
    | .inr (.inr k) => if k = h then .inr 0 else .inl (.inr (.inr (.inr k)))
  invFun
    | .inl (.inl i) => .inl (.inl i)
    | .inl (.inr (.inl j)) => .inr (.inl j)
    | .inl (.inr (.inr (.inl k))) =>
        (![.inl (.inr 0), .inl (.inr 1)] : Fin 2 → (α ⊕ Fin 4) ⊕ (β ⊕ σ)) k
    | .inl (.inr (.inr (.inr k))) => if k = h then .inl (.inr 2) else .inr (.inr k)
    | .inr k =>
        (![.inr (.inr h), .inl (.inr 3)] : Fin 2 → (α ⊕ Fin 4) ⊕ (β ⊕ σ)) k
  left_inv q := by
    rcases q with q | q
    · rcases q with i | k
      · rfl
      · fin_cases k <;> simp
    · rcases q with j | k
      · rfl
      · by_cases hk : k = h
        · subst k
          simp
        · simp [hk]
  right_inv q := by
    rcases q with q | k
    · rcases q with i | q
      · rfl
      · rcases q with j | q
        · rfl
        · rcases q with k | k
          · fin_cases k <;> rfl
          · by_cases hk : k = h
            · subst k
              simp
            · simp [hk]
    · fin_cases k <;> simp

/-- Actual inverse contraction of R and S. Only sigma is acted upon; all alpha,
beta, and two curvature-direction inputs remain external covariant slots. -/
def bilinearAction {α β σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : MetricField) (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) :
    Point → ((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) → ℂ := fun x z =>
  -(∑ h : σ, ∑ e : Index, ∑ d : Index, ordinaryMetricInverse g x e d *
    (R x (Sum.elim (fun i => z (.inl i))
      ![z (.inr (.inr (.inl 0))), z (.inr (.inr (.inl 1))), z (.inr (.inr (.inr h))), d]) *
    S x (Sum.elim (fun j => z (.inr (.inl j)))
      (Function.update (fun k => z (.inr (.inr (.inr k)))) h e))))

private def productField {α β σ : Type*}
    (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) :
    Point → (((α ⊕ Fin 4) ⊕ (β ⊕ σ)) → Index) → ℂ := fun y w =>
  R y (fun i => w (.inl i)) * S y (fun j => w (.inr j))

private def routedProduct {α β σ : Type*} [DecidableEq σ] (h : σ)
    (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) :
    Point → (((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) ⊕ Fin 2) → Index) → ℂ := fun y w =>
  productField R S y (fun k => w (actionRouting (α := α) (β := β) h k))

private theorem routed_product_value {α β σ : Type*} [DecidableEq σ]
    (h : σ) (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) (y : Point)
    (z : (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) (e d : Index) :
    routedProduct h R S y (Sum.elim z ![e, d]) =
      R y (Sum.elim (fun i => z (.inl i))
        ![z (.inr (.inr (.inl 0))), z (.inr (.inr (.inl 1))), z (.inr (.inr (.inr h))), d]) *
      S y (Sum.elim (fun j => z (.inr (.inl j)))
        (Function.update (fun k => z (.inr (.inr (.inr k)))) h e)) := by
  have hR : (fun i : α ⊕ Fin 4 =>
      (Sum.elim z ![e, d]) (actionRouting (α := α) (β := β) h (.inl i))) =
      Sum.elim (fun i => z (.inl i))
        ![z (.inr (.inr (.inl 0))), z (.inr (.inr (.inl 1))), z (.inr (.inr (.inr h))), d] := by
    funext i
    cases i with
    | inl i => rfl
    | inr k => fin_cases k <;> rfl
  have hS : (fun j : β ⊕ σ =>
      (Sum.elim z ![e, d]) (actionRouting (α := α) (β := β) h (.inr j))) =
      Sum.elim (fun j => z (.inr (.inl j)))
        (Function.update (fun k => z (.inr (.inr (.inr k)))) h e) := by
    funext j
    cases j with
    | inl j => rfl
    | inr k => by_cases hk : k = h <;> simp [actionRouting, hk]
  change R y _ * S y _ = _
  rw [hR, hS]

private def contractedProduct {α β σ : Type*} [DecidableEq σ]
    (g : MetricField) (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) (h : σ) :
    Point → ((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) → ℂ := fun y z =>
  ∑ e : Index, ∑ d : Index, ordinaryMetricInverse g y e d *
    routedProduct h R S y (Sum.elim z ![e, d])

private theorem bilinear_eq_sum {α β σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : MetricField) (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) :
    bilinearAction g R S = fun y z => -(∑ h : σ, contractedProduct g R S h y z) := by
  funext y z
  simp only [bilinearAction, contractedProduct, routed_product_value]

private def derivativeField {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Point → Index → Index → Index → ℂ)
    (T : Point → (ι → Index) → ℂ) (a : Index) : Point → (ι → Index) → ℂ :=
  fun y w => covariantDerivative Γ T a y w

private theorem routed_product_derivative {α β σ : Type*}
    [Fintype α] [Fintype β] [Fintype σ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (Γ : Point → Index → Index → Index → ℂ)
    (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) (x : Point)
    (hR : ∀ v, AnalyticAt ℂ (fun y => R y v) x)
    (hS : ∀ v, AnalyticAt ℂ (fun y => S y v) x)
    (a : Index) (h : σ) (w : ((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) ⊕ Fin 2) → Index) :
    covariantDerivative Γ (routedProduct h R S) a x w =
      routedProduct h (derivativeField Γ R a) S x w +
        routedProduct h R (derivativeField Γ S a) x w := by
  let q : ((α ⊕ Fin 4) ⊕ (β ⊕ σ)) → Index :=
    fun k => w (actionRouting (α := α) (β := β) h k)
  let vR : (α ⊕ Fin 4) → Index := fun k => q (.inl k)
  let vS : (β ⊕ σ) → Index := fun k => q (.inr k)
  have hQ : q = Sum.elim vR vS := by
    funext k
    cases k <;> rfl
  calc
    _ = covariantDerivative Γ (productField R S) a x q :=
      ActualCovariantTensorLeibniz.covariant_derivative_reindex
        (actionRouting (α := α) (β := β) h) Γ (productField R S) a x w
    _ = covariantDerivative Γ (productField R S) a x (Sum.elim vR vS) :=
      congrArg (fun t => covariantDerivative Γ (productField R S) a x t) hQ
    _ = covariantDerivative Γ R a x vR * S x vS +
        R x vR * covariantDerivative Γ S a x vS := by
      simpa +unfoldPartialApp only [productField] using
        ActualCovariantTensorLeibniz.tensor_product_leibniz Γ R S x hR hS a vR vS
    _ = _ := rfl

private theorem contracted_product_derivative {α β σ : Type*}
    [Fintype α] [Fintype β] [Fintype σ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (g : MetricField) (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hR : ∀ v, AnalyticAt ℂ (fun y => R y v) x)
    (hS : ∀ v, AnalyticAt ℂ (fun y => S y v) x)
    (a : Index) (h : σ) (z : (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (contractedProduct g R S h) a x z =
    contractedProduct g (derivativeField (connection g (ordinaryMetricInverse g)) R a) S h x z +
      contractedProduct g R (derivativeField (connection g (ordinaryMetricInverse g)) S a) h x z := by
  let Γ := connection g (ordinaryMetricInverse g)
  have hP (w : ((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) ⊕ Fin 2) → Index) :
      AnalyticAt ℂ (fun y => routedProduct h R S y w) x :=
    (hR (fun i => w (actionRouting (α := α) (β := β) h (.inl i)))).fun_mul
      (hS (fun j => w (actionRouting (α := α) (β := β) h (.inr j))))
  have hContraction := ActualCovariantTensorLeibniz.actual_inverse_contraction
    g (routedProduct h R S) x hg hdet hSym hP a z
  change covariantDerivative Γ (contractedProduct g R S h) a x z = _
  calc
    _ = ∑ e : Index, ∑ d : Index, ordinaryMetricInverse g x e d *
        covariantDerivative Γ (routedProduct h R S) a x (Sum.elim z ![e, d]) := hContraction
    _ = ∑ e : Index, ∑ d : Index, ordinaryMetricInverse g x e d *
        (routedProduct h (derivativeField Γ R a) S x (Sum.elim z ![e, d]) +
          routedProduct h R (derivativeField Γ S a) x (Sum.elim z ![e, d])) := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      rw [routed_product_derivative Γ R S x hR hS a h]
    _ = _ := by simp only [contractedProduct, Γ, mul_add, Finset.sum_add_distrib]

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun t : ℂ => f (shift x a t)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hAt.comp (f := shift x a)
    (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem sum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc
    _ = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem action_sum {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (A : Index → Index → ℂ) (T : ι → (τ → Index) → ℂ) (v : τ → Index) :
    connectionAction A (fun w => ∑ i : ι, T i w) v =
      ∑ i : ι, connectionAction A (T i) v := by
  simp only [connectionAction, Finset.mul_sum]
  exact sum_rotate (fun s m i => A (v s) m * T i (Function.update v s m))

private theorem covariant_sum {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ) (T : ι → Point → (τ → Index) → ℂ) (x : Point)
    (hT : ∀ i w, AnalyticAt ℂ (fun y => T i y w) x) (a : Index) (v : τ → Index) :
    covariantDerivative Γ (fun y w => ∑ i : ι, T i y w) a x v =
      ∑ i : ι, covariantDerivative Γ (T i) a x v := by
  have hD := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => line_hasDerivAt (hT i v) a)
  have hP : coordPartial a (fun y => ∑ i : ι, T i y v) x =
      ∑ i : ι, coordPartial a (fun y => T i y v) x := by
    simpa only [coordPartial] using! hD.deriv
  simp only [covariantDerivative]
  rw [hP, action_sum]
  simp only [Finset.sum_sub_distrib]

private theorem covariant_neg {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ) (T : Point → (τ → Index) → ℂ) (x : Point)
    (hT : ∀ w, AnalyticAt ℂ (fun y => T y w) x) (a : Index) (v : τ → Index) :
    covariantDerivative Γ (fun y w => -T y w) a x v = -covariantDerivative Γ T a x v := by
  have hD := (line_hasDerivAt (hT v) a).fun_neg
  have hP : coordPartial a (fun y => -T y v) x = -coordPartial a (fun y => T y v) x := by
    simpa only [coordPartial] using! hD.deriv
  simp only [covariantDerivative, connectionAction]
  rw [hP]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- Covariant Leibniz for the ONE-inverse curvature action on the ORIGINAL
sigma slots. All alpha/beta/a/b/sigma slots receive connection corrections.
The actual inverse compatibility is supplied internally through A335. -/
theorem actual_bilinear_action_leibniz {α β σ : Type*}
    [Fintype α] [Fintype β] [Fintype σ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (g : MetricField) (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hR : ∀ v, AnalyticAt ℂ (fun y => R y v) x)
    (hS : ∀ v, AnalyticAt ℂ (fun y => S y v) x)
    (a : Index) (z : (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g)) (bilinearAction g R S) a x z =
      bilinearAction g
        (fun y q => covariantDerivative (connection g (ordinaryMetricInverse g)) R a y q) S x z +
      bilinearAction g R
        (fun y q => covariantDerivative (connection g (ordinaryMetricInverse g)) S a y q) x z := by
  let Γ := connection g (ordinaryMetricInverse g)
  have hC (h : σ) (w : (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) :
      AnalyticAt ℂ (fun y => contractedProduct g R S h y w) x := by
    unfold contractedProduct
    apply Finset.analyticAt_fun_sum
    intro e _
    apply Finset.analyticAt_fun_sum
    intro d _
    have hI : AnalyticAt ℂ (fun y => ordinaryMetricInverse g y e d) x := by
      simpa only [ordinaryMetricInverse] using
        AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet e d
    exact hI.fun_mul
      ((hR (fun i => (Sum.elim w ![e, d]) (actionRouting (α := α) (β := β) h (.inl i)))).fun_mul
        (hS (fun j => (Sum.elim w ![e, d]) (actionRouting (α := α) (β := β) h (.inr j)))))
  have hSum (w : (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) :
      AnalyticAt ℂ (fun y => ∑ h : σ, contractedProduct g R S h y w) x :=
    Finset.analyticAt_fun_sum Finset.univ (fun h _ => hC h w)
  have hEach (h : σ) :
      covariantDerivative Γ (contractedProduct g R S h) a x z =
        contractedProduct g (derivativeField Γ R a) S h x z +
          contractedProduct g R (derivativeField Γ S a) h x z :=
    contracted_product_derivative g R S x hg hdet hSym hR hS a h z
  change covariantDerivative Γ (bilinearAction g R S) a x z =
    bilinearAction g (derivativeField Γ R a) S x z + bilinearAction g R (derivativeField Γ S a) x z
  simp only [bilinear_eq_sum]
  rw [covariant_neg Γ (fun y w => ∑ h : σ, contractedProduct g R S h y w) x hSum a z,
    covariant_sum Γ (fun h => contractedProduct g R S h) x hC a z]
  simp_rw [hEach]
  rw [Finset.sum_add_distrib]
  ring

end ProjectiveTwistorEinsteinGerms.ActualCovariantBilinearAction


/- Full ordered prefix and point contraction calculus; immutable raw candidates/reviews retained. -/
namespace ProjectiveTwistorEinsteinGerms.ActualRaisedCurvatureFromLowered

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology
open Filter

/-- The actual connection curvature is the SAME full last-slot-lowered
curvature raised with the SAME ordinary matrix inverse. No An/symmetry or
desired inverse/curvature witness is needed beyond the point determinant unit. -/
theorem actual_raised_curvature_from_lowered (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (a b c e : Index) :
    raisedConnectionCurvature (connection g (ordinaryMetricInverse g)) x a b c e =
      ∑ d : Index, ordinaryMetricInverse g x e d *
        curvature g (ordinaryMetricInverse g) x a b c d := by
  have hi : ordinaryMetricInverse g x * g x = 1 := by
    simpa only [ordinaryMetricInverse] using
      Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hdet)
  symm
  change ((ordinaryMetricInverse g x).mulVec ((g x).mulVec
      (fun m : Index => raisedCurvature g (ordinaryMetricInverse g) x a b c m))) e =
    raisedCurvature g (ordinaryMetricInverse g) x a b c e
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]

/-- Actual empty-outer-prefix base in the ONE-inverse bilinear form used by
the ordered-prefix plan. The negative action still covers EVERY original
suffix derivative and all four curvature slots; the two a/b slots are outer. -/
theorem riemannJet_step_commutator_lowered (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (r : ℕ) (a b : Index) (v : CoordinateCovariantJets.Slots r → Index) :
    ActualFullRiemannJets.riemannJet g (r + 2) x (prepend a (prepend b v)) -
      ActualFullRiemannJets.riemannJet g (r + 2) x (prepend b (prepend a v)) =
      -(∑ s : CoordinateCovariantJets.Slots r, ∑ e : Index, ∑ d : Index,
        ordinaryMetricInverse g x e d *
          (curvature g (ordinaryMetricInverse g) x a b (v s) d *
            ActualFullRiemannJets.riemannJet g r x (Function.update v s e))) := by
  have hRaise (c e : Index) : raisedCurvature g (ordinaryMetricInverse g) x a b c e =
      ∑ d : Index, ordinaryMetricInverse g x e d *
        curvature g (ordinaryMetricInverse g) x a b c d :=
    actual_raised_curvature_from_lowered g x hdet a b c e
  rw [ActualFullRiemannJets.riemannJet_step_commutator g x hg hdet hSym r a b v]
  simp only [hRaise, Finset.sum_mul, mul_assoc]

end ProjectiveTwistorEinsteinGerms.ActualRaisedCurvatureFromLowered


namespace ProjectiveTwistorEinsteinGerms.OrderedQuadraticRouting

open FixedTangent OrderZeroCurvature OrderedCurvature
open scoped BigOperators

/-- Each position is routed left or right. Fin.succ preserves the old order;
the new outermost position 0 is prepended to exactly one factor. -/
def routes : (p : ℕ) → List (List (Fin p) × List (Fin p))
  | 0 => [([], [])]
  | p + 1 => (routes p).flatMap (fun lr =>
      [(0 :: lr.1.map Fin.succ, lr.2.map Fin.succ),
       (lr.1.map Fin.succ, 0 :: lr.2.map Fin.succ)])

/-- Assign letters to positions without sorting or deduplicating either word. -/
def routeWords {ι κ : Type*} (u : ι → κ) (lr : List ι × List ι) :
    List κ × List κ := (lr.1.map u, lr.2.map u)

theorem routeWords_id {ι : Type*} (lr : List ι × List ι) :
    routeWords (fun i : ι => i) lr = lr := by
  rcases lr with ⟨l, r⟩
  change (l.map id, r.map id) = (l, r)
  rw [List.map_id, List.map_id]

theorem routeWords_comp {ι κ γ : Type*} (u : ι → κ) (f : κ → γ)
    (lr : List ι × List ι) :
    routeWords (fun i => f (u i)) lr = routeWords f (routeWords u lr) := by
  rcases lr with ⟨l, r⟩
  simp only [routeWords, List.map_map, Function.comp_def]

private theorem map_flatMap_two {ι κ γ : Type*} (L : List ι)
    (f g : ι → κ) (k : κ → γ) :
    (L.flatMap (fun i => [f i, g i])).map k =
      L.flatMap (fun i => [k (f i), k (g i)]) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, ih]

private theorem flatMap_two_map {ι κ γ : Type*} (L : List ι)
    (k : ι → κ) (f g : κ → γ) :
    (L.map k).flatMap (fun i => [f i, g i]) =
      L.flatMap (fun i => [f (k i), g (k i)]) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      simp only [List.map_cons, List.flatMap_cons, ih]

/-- Naturality of the successor recursion. It remains a LIST identity when u
is not injective; equal resulting words still occur with their multiplicities. -/
theorem routes_succ_words {κ : Type*} (p : ℕ) (u : Fin (p + 1) → κ) :
    (routes (p + 1)).map (routeWords u) =
      ((routes p).map (routeWords (fun i => u i.succ))).flatMap
        (fun lr => [(u 0 :: lr.1, lr.2), (lr.1, u 0 :: lr.2)]) := by
  change
    ((routes p).flatMap (fun lr =>
      [(0 :: lr.1.map Fin.succ, lr.2.map Fin.succ),
       (lr.1.map Fin.succ, 0 :: lr.2.map Fin.succ)])).map (routeWords u) = _
  rw [map_flatMap_two, flatMap_two_map]
  apply congrArg (fun f : (List (Fin p) × List (Fin p)) → List (List κ × List κ) =>
    (routes p).flatMap f)
  funext lr
  rcases lr with ⟨l, r⟩
  simp only [routeWords, List.map_cons, List.map_map, Function.comp_def]

private def wordRoutes {ι : Type*} : List ι → List (List ι × List ι)
  | [] => [([], [])]
  | a :: rest => (wordRoutes rest).flatMap
      (fun lr => [(a :: lr.1, lr.2), (lr.1, a :: lr.2)])

private theorem wordRoutes_ofFn {κ : Type*} (p : ℕ) (u : Fin p → κ) :
    (routes p).map (routeWords u) = wordRoutes (List.ofFn u) := by
  induction p with
  | zero =>
      simp only [routes, List.ofFn_zero, wordRoutes, List.map_cons, List.map_nil,
        routeWords]
  | succ p ih =>
      rw [routes_succ_words, List.ofFn_succ]
      change ((routes p).map (routeWords (fun i => u i.succ))).flatMap
        (fun lr => [(u 0 :: lr.1, lr.2), (lr.1, u 0 :: lr.2)]) =
        (wordRoutes (List.ofFn (fun i => u i.succ))).flatMap
          (fun lr => [(u 0 :: lr.1, lr.2), (lr.1, u 0 :: lr.2)])
      rw [ih]

private theorem sum_flatMap_two {ι κ : Type*} (L : List ι)
    (f g : ι → κ) (P : κ → Poly) :
    ((L.flatMap (fun i => [f i, g i])).map P).sum =
      (L.map (fun i => P (f i) + P (g i))).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]

private theorem derivative_sum_map {ι : Type*} (a : Index) (L : List ι)
    (P : ι → Poly) :
    derivative a ((L.map P).sum) = (L.map (fun i => derivative a (P i))).sum := by
  induction L with
  | nil => exact map_zero (derivative a)
  | cons i L ih =>
      simp only [List.map_cons, List.sum_cons, map_add, ih]

private def productTerm (v w : List Index) (q z : Fin 4 → Index)
    (lr : List Index × List Index) : Poly :=
  symbol (lr.1 ++ v) q * symbol (lr.2 ++ w) z

private theorem derivative_productTerm (a : Index) (v w : List Index)
    (q z : Fin 4 → Index) (lr : List Index × List Index) :
    derivative a (productTerm v w q z lr) =
      productTerm v w q z (a :: lr.1, lr.2) +
      productTerm v w q z (lr.1, a :: lr.2) := by
  simp only [productTerm, Derivation.leibniz, smul_eq_mul, derivative_symbol,
    List.cons_append]
  ring

private theorem ordered_word_product (pre v w : List Index) (q z : Fin 4 → Index) :
    orderedDerivative pre (symbol v q * symbol w z) =
      ((wordRoutes pre).map (productTerm v w q z)).sum := by
  induction pre with
  | nil =>
      simp only [orderedDerivative, wordRoutes, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, productTerm, List.nil_append, add_zero]
  | cons a pre ih =>
      change derivative a (orderedDerivative pre (symbol v q * symbol w z)) =
        (((wordRoutes pre).flatMap
          (fun lr => [(a :: lr.1, lr.2), (lr.1, a :: lr.2)])).map
            (productTerm v w q z)).sum
      rw [ih, sum_flatMap_two, derivative_sum_map]
      apply congrArg (fun P : (List Index × List Index) → Poly =>
        ((wordRoutes pre).map P).sum)
      exact funext (fun lr => derivative_productTerm a v w q z lr)

/-- Exact ordered quadratic Leibniz formula in the original polynomial algebra.
Repeated directions are permitted and NO binomial multiplicity is discarded. -/
theorem orderedDerivative_quadratic (p : ℕ) (u : Fin p → Index)
    (v w : List Index) (q z : Fin 4 → Index) :
    orderedDerivative (List.ofFn u) (symbol v q * symbol w z) =
      ((routes p).map (fun lr =>
        symbol (lr.1.map u ++ v) q * symbol (lr.2.map u ++ w) z)).sum := by
  have h := ordered_word_product (List.ofFn u) v w q z
  rw [← wordRoutes_ofFn p u] at h
  simpa only [List.map_map, routeWords, productTerm, Function.comp_def] using h

private theorem derivative_const_mul (a : Index) (c : ℂ) (P : Poly) :
    derivative a (MvPolynomial.C c * P) = MvPolynomial.C c * derivative a P := by
  simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.derivation_C,
    mul_zero, add_zero]

theorem orderedDerivative_const_mul (pre : List Index) (c : ℂ) (P : Poly) :
    orderedDerivative pre (MvPolynomial.C c * P) =
      MvPolynomial.C c * orderedDerivative pre P := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
      change derivative a (orderedDerivative pre (MvPolynomial.C c * P)) =
        MvPolynomial.C c * derivative a (orderedDerivative pre P)
      rw [ih, derivative_const_mul]

theorem orderedDerivative_sum {ι : Type*} (pre : List Index) (s : Finset ι)
    (P : ι → Poly) :
    orderedDerivative pre (∑ i ∈ s, P i) = ∑ i ∈ s, orderedDerivative pre (P i) := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
      simp only [orderedDerivative, ih, map_sum]

theorem orderedDerivative_neg (pre : List Index) (P : Poly) :
    orderedDerivative pre (-P) = -orderedDerivative pre P := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp only [orderedDerivative, ih, map_neg]

theorem orderedDerivative_sub (pre : List Index) (P Q : Poly) :
    orderedDerivative pre (P - Q) = orderedDerivative pre P - orderedDerivative pre Q := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp only [orderedDerivative, ih, map_sub]

/-- Apply the routing formula to the ORIGINAL correction polynomial, preserving
its two negative slot sums, original suffix positions, and eta-inverse order e,d.
This is formal algebra only: no actual tensor/metric evaluation is identified. -/
theorem correction_routes (p : ℕ) (u : Fin p → Index) (suf : List Index)
    (a b : Index) (q : Fin 4 → Index) :
    correction (List.ofFn u) suf a b q =
      -(∑ i : Fin suf.length, ∑ e : Index, ∑ d : Index,
        MvPolynomial.C (metricInverse e d) *
          ((routes p).map (fun lr =>
            symbol (lr.1.map u) ![a, b, suf.get i, d] *
              symbol (lr.2.map u ++ suf.set i e) q)).sum) -
      ∑ k : Fin 4, ∑ e : Index, ∑ d : Index,
        MvPolynomial.C (metricInverse e d) *
          ((routes p).map (fun lr =>
            symbol (lr.1.map u) ![a, b, q k, d] *
              symbol (lr.2.map u ++ suf) (Function.update q k e))).sum := by
  have hExpand : slotAction suf a b q =
      -(∑ i : Fin suf.length, ∑ e : Index, ∑ d : Index,
        MvPolynomial.C (metricInverse e d) *
          (symbol [] ![a, b, suf.get i, d] * symbol (suf.set i e) q)) -
      ∑ k : Fin 4, ∑ e : Index, ∑ d : Index,
        MvPolynomial.C (metricInverse e d) *
          (symbol [] ![a, b, q k, d] * symbol suf (Function.update q k e)) := by
    simp only [slotAction, raised, Finset.sum_mul, mul_assoc]
  rw [correction, hExpand, orderedDerivative_sub, orderedDerivative_neg]
  simp only [orderedDerivative_sum, orderedDerivative_const_mul,
    orderedDerivative_quadratic, List.append_nil]

end ProjectiveTwistorEinsteinGerms.OrderedQuadraticRouting


namespace ProjectiveTwistorEinsteinGerms.ActualCovariantJetBilinearRecursion

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open ActualFullRiemannJets ActualCovariantBilinearAction
open scoped BigOperators Topology
open Filter

/-- ALL free prefix, two curvature-direction, and original suffix/curvature slots. -/
abbrev ActionSlots (l r s : ℕ) := Fin l ⊕ (Fin r ⊕ (Fin 2 ⊕ Slots s))

/-- Literal split of the RIGHT J_(r+s): first r derivative slots, then the
original s derivative and four curvature slots. This is a slot bijection only. -/
def rightSlots (r s : ℕ) : (Fin r ⊕ Slots s) ≃ Slots (r + s) :=
  (Equiv.sumAssoc (Fin r) (Fin s) (Fin 4)).symm.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 4)))

/-- The same split written as the actual native tuple, with append retaining
all r prefix directions before the ORIGINAL s suffix directions. -/
def nativeAssignment (r s : ℕ) (v : (Fin r ⊕ Slots s) → Index) :
    Slots (r + s) → Index :=
  Sum.elim (Fin.append (fun i => v (.inl i)) (fun j => v (.inr (.inl j))))
    (fun k => v (.inr (.inr k)))

/-- The actual full Riemann jet J_(r+s), not a separate field or chosen lift. -/
def rightJet (g : MetricField) (r s : ℕ) :
    Point → ((Fin r ⊕ Slots s) → Index) → ℂ := fun y v =>
  riemannJet g (r + s) y (nativeAssignment r s v)

/-- Actual K_(l,r;s) using the SAME ordinary inverse and full Riemann family.
The beta prefix Fin r is FREE and is not added to the sigma=Slots s action. -/
def actionJet (g : MetricField) (l r s : ℕ) :
    Point → (ActionSlots l r s → Index) → ℂ :=
  bilinearAction g (riemannJet g l) (rightJet g r s)

/-- Put the new OUTER derivative direction into the left factor's prefix. -/
def insertLeft {l r s : ℕ} (a : Index) (z : ActionSlots l r s → Index) :
    ActionSlots (l + 1) r s → Index :=
  Sum.elim (Fin.cons a (fun i => z (.inl i))) (fun j => z (.inr j))

/-- Put the same new OUTER derivative direction into the right prefix.
It remains an explicit output slot for every subsequent covariant derivative. -/
def insertRight {l r s : ℕ} (a : Index) (z : ActionSlots l r s → Index) :
    ActionSlots l (r + 1) s → Index :=
  Sum.elim (fun i => z (.inl i))
    (Sum.elim (Fin.cons a (fun j => z (.inr (.inl j))))
      (fun k => z (.inr (.inr k))))

private theorem native_assignment_equiv (r s : ℕ)
    (v : (Fin r ⊕ Slots s) → Index) :
    nativeAssignment r s v = fun k => v ((rightSlots r s).symm k) := by
  funext k
  obtain ⟨j, rfl⟩ := (rightSlots r s).surjective k
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl i =>
      change Fin.append (fun i => v (.inl i))
        (fun j => v (.inr (.inl j))) (Fin.castAdd s i) = v (.inl i)
      exact Fin.append_left _ _ i
  | inr j =>
      cases j with
      | inl j =>
          change Fin.append (fun i => v (.inl i))
            (fun j => v (.inr (.inl j))) (Fin.natAdd r j) = v (.inr (.inl j))
          exact Fin.append_right _ _ j
      | inr k => rfl

private theorem rightJet_reindex (g : MetricField) (r s : ℕ) :
    rightJet g r s = fun y v =>
      riemannJet g (r + s) y (fun k => v ((rightSlots r s).symm k)) := by
  funext y v
  change riemannJet g (r + s) y (nativeAssignment r s v) = _
  rw [native_assignment_equiv]

private theorem jet_derivative (g : MetricField) (n : ℕ) (x : Point)
    (a : Index) (v : Slots n → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (riemannJet g n) a x v = riemannJet g (n + 1) x (prepend a v) := by
  rw [riemannJet_succ]
  exact (step_prepend g (ordinaryMetricInverse g) (riemannJet g n) x a v).symm

/-- Pure dependent-index transport, NOT a derivative or comparison witness. -/
private theorem riemannJet_cast (g : MetricField) {m n : ℕ} (h : m = n)
    (x : Point) (u : Fin n → Index) (q : Fin 4 → Index) :
    riemannJet g m x (Sum.elim (fun i => u (Fin.cast h i)) q) =
      riemannJet g n x (Sum.elim u q) := by
  cases h
  rfl

private theorem rightJet_prepend (g : MetricField) (r s : ℕ) (x : Point)
    (a : Index) (v : (Fin r ⊕ Slots s) → Index) :
    rightJet g (r + 1) s x
      (Sum.elim (Fin.cons a (fun i => v (.inl i))) (fun j => v (.inr j))) =
      riemannJet g (r + s + 1) x (prepend a (nativeAssignment r s v)) := by
  change riemannJet g ((r + 1) + s) x
    (Sum.elim (Fin.append (Fin.cons a (fun i => v (.inl i)))
      (fun j => v (.inr (.inl j)))) (fun k => v (.inr (.inr k)))) =
    riemannJet g (r + s + 1) x
      (Sum.elim (Fin.cons a (Fin.append (fun i => v (.inl i))
        (fun j => v (.inr (.inl j))))) (fun k => v (.inr (.inr k))))
  rw [Fin.append_cons]
  exact riemannJet_cast g (Nat.add_right_comm r 1 s) x
    ((Fin.cons a (Fin.append (fun i => v (.inl i))
      (fun j => v (.inr (.inl j))))) : Fin (r + s + 1) → Index)
    (fun k => v (.inr (.inr k)))

private theorem rightJet_derivative (g : MetricField) (r s : ℕ) (x : Point)
    (a : Index) (v : (Fin r ⊕ Slots s) → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (rightJet g r s) a x v =
      rightJet g (r + 1) s x
        (Sum.elim (Fin.cons a (fun i => v (.inl i))) (fun j => v (.inr j))) := by
  let Γ := connection g (ordinaryMetricInverse g)
  calc
    _ = covariantDerivative Γ (riemannJet g (r + s)) a x
        (fun k => v ((rightSlots r s).symm k)) := by
      rw [rightJet_reindex]
      exact ActualCovariantTensorLeibniz.covariant_derivative_reindex
        (rightSlots r s).symm Γ (riemannJet g (r + s)) a x v
    _ = riemannJet g (r + s + 1) x (prepend a (nativeAssignment r s v)) := by
      rw [← native_assignment_equiv]
      exact jet_derivative g (r + s) x a (nativeAssignment r s v)
    _ = _ := (rightJet_prepend g r s x a v).symm

private theorem left_successor_value (g : MetricField) (l r s : ℕ)
    (x : Point) (a : Index) (z : ActionSlots l r s → Index) :
    bilinearAction g
      (fun y (v : Slots l → Index) => riemannJet g (l + 1) y (prepend a v))
      (rightJet g r s) x z =
      actionJet g (l + 1) r s x (insertLeft a z) := by
  rfl

private theorem right_successor_value (g : MetricField) (l r s : ℕ)
    (x : Point) (a : Index) (z : ActionSlots l r s → Index) :
    bilinearAction g (riemannJet g l)
      (fun y (v : (Fin r ⊕ Slots s) → Index) =>
        rightJet g (r + 1) s y
          (Sum.elim (Fin.cons a (fun i => v (.inl i))) (fun j => v (.inr j)))) x z =
      actionJet g l (r + 1) s x (insertRight a z) := by
  rfl

/-- TWO-term FULL covariant recurrence for the ACTUAL K_(l,r;s).
All output slots receive Gamma corrections. Only the ORIGINAL Slots s are
acted upon inside K; the right beta prefix never enlarges that action sum.
No recurrence, differentiated-jet, metric compatibility or routing witness is
an input: all are the same computed metric/jet fields and public calculus. -/
theorem actionJet_covariant_recurrence (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (l r s : ℕ) (a : Index) (z : ActionSlots l r s → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (actionJet g l r s) a x z =
      actionJet g (l + 1) r s x (insertLeft a z) +
        actionJet g l (r + 1) s x (insertRight a z) := by
  let Γ := connection g (ordinaryMetricInverse g)
  have hR (v : Slots l → Index) :
      AnalyticAt ℂ (fun y => riemannJet g l y v) x :=
    analyticAt_riemannJet g x hg hdet l v
  have hS (v : (Fin r ⊕ Slots s) → Index) :
      AnalyticAt ℂ (fun y => rightJet g r s y v) x :=
    analyticAt_riemannJet g x hg hdet (r + s) (nativeAssignment r s v)
  have hL : (fun y (v : Slots l → Index) =>
      covariantDerivative Γ (riemannJet g l) a y v) =
      (fun y v => riemannJet g (l + 1) y (prepend a v)) := by
    funext y v
    exact jet_derivative g l y a v
  have hRight : (fun y (v : (Fin r ⊕ Slots s) → Index) =>
      covariantDerivative Γ (rightJet g r s) a y v) =
      (fun y v => rightJet g (r + 1) s y
        (Sum.elim (Fin.cons a (fun i => v (.inl i))) (fun j => v (.inr j)))) := by
    funext y v
    exact rightJet_derivative g r s y a v
  calc
    _ = bilinearAction g
        (fun y (v : Slots l → Index) => covariantDerivative Γ (riemannJet g l) a y v)
        (rightJet g r s) x z +
      bilinearAction g (riemannJet g l)
        (fun y (v : (Fin r ⊕ Slots s) → Index) =>
          covariantDerivative Γ (rightJet g r s) a y v) x z :=
      actual_bilinear_action_leibniz g (riemannJet g l) (rightJet g r s)
        x hg hdet hSym hR hS a z
    _ = _ := by
      rw [hL, hRight, left_successor_value, right_successor_value]

end ProjectiveTwistorEinsteinGerms.ActualCovariantJetBilinearRecursion


namespace ProjectiveTwistorEinsteinGerms.ActualCertifiedPrefixRouting

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open ActualCovariantJetBilinearRecursion
open scoped BigOperators Topology
open Filter

/-- A computed split, carrying its actual inverse, with no input length or
partition proof witness. The order is certified by the recursion below. -/
abbrev Route (p : ℕ) := Σ l : ℕ, Σ r : ℕ, Fin p ≃ Fin l ⊕ Fin r

/-- New position 0 goes LEFT. Every old position is shifted by Fin.succ. -/
def leftStep {p : ℕ} (c : Route p) : Route (p + 1) :=
  ⟨c.1 + 1, c.2.1, {
    toFun := Fin.cons (.inl 0) (fun i =>
      match c.2.2 i with
      | .inl j => .inl j.succ
      | .inr j => .inr j)
    invFun := Sum.elim
      (Fin.cons 0 (fun j => (c.2.2.symm (.inl j)).succ))
      (fun j => (c.2.2.symm (.inr j)).succ)
    left_inv i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · cases h : c.2.2 j with
        | inl k =>
            simpa only [Fin.cons_succ, Sum.elim_inl, h] using
              congrArg Fin.succ (c.2.2.symm_apply_apply j)
        | inr k =>
            simpa only [Fin.cons_succ, Sum.elim_inr, h] using
              congrArg Fin.succ (c.2.2.symm_apply_apply j)
    right_inv v := by
      cases v with
      | inl i =>
          refine Fin.cases ?_ (fun j => ?_) i
          · rfl
          · simp only [Sum.elim_inl, Fin.cons_succ, Equiv.apply_symm_apply]
      | inr j => simp only [Sum.elim_inr, Fin.cons_succ, Equiv.apply_symm_apply] }⟩

/-- New position 0 goes RIGHT; old right positions also keep their order. -/
def rightStep {p : ℕ} (c : Route p) : Route (p + 1) :=
  ⟨c.1, c.2.1 + 1, {
    toFun := Fin.cons (.inr 0) (fun i =>
      match c.2.2 i with
      | .inl j => .inl j
      | .inr j => .inr j.succ)
    invFun := Sum.elim
      (fun j => (c.2.2.symm (.inl j)).succ)
      (Fin.cons 0 (fun j => (c.2.2.symm (.inr j)).succ))
    left_inv i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · cases h : c.2.2 j with
        | inl k =>
            simpa only [Fin.cons_succ, Sum.elim_inl, h] using
              congrArg Fin.succ (c.2.2.symm_apply_apply j)
        | inr k =>
            simpa only [Fin.cons_succ, Sum.elim_inr, h] using
              congrArg Fin.succ (c.2.2.symm_apply_apply j)
    right_inv v := by
      cases v with
      | inl j => simp only [Sum.elim_inl, Fin.cons_succ, Equiv.apply_symm_apply]
      | inr i =>
          refine Fin.cases ?_ (fun j => ?_) i
          · rfl
          · simp only [Sum.elim_inr, Fin.cons_succ, Equiv.apply_symm_apply] }⟩

/-- The empty route has the literal empty equivalence. Successor recursion is
interleaved LEFT/RIGHT in exactly the old routes-list order. -/
def routesWithEquiv : (p : ℕ) → List (Route p)
  | 0 => [⟨0, 0, {
      toFun := Fin.elim0
      invFun := Sum.elim Fin.elim0 Fin.elim0
      left_inv i := Fin.elim0 i
      right_inv v := by
        cases v with
        | inl i => exact Fin.elim0 i
        | inr i => exact Fin.elim0 i }⟩]
  | p + 1 => (routesWithEquiv p).flatMap (fun c => [leftStep c, rightStep c])

/-- Ordered positions are recovered from the actual inverse, never supplied
as an extra arbitrary list or asserted partition witness. -/
def positions {p : ℕ} (c : Route p) : List (Fin p) × List (Fin p) :=
  (List.ofFn (fun i : Fin c.1 => c.2.2.symm (.inl i)),
   List.ofFn (fun j : Fin c.2.1 => c.2.2.symm (.inr j)))

private theorem positions_left {p : ℕ} (c : Route p) :
    positions (leftStep c) =
      (0 :: (positions c).1.map Fin.succ, (positions c).2.map Fin.succ) := by
  change
    (List.ofFn (Fin.cons 0 (fun i : Fin c.1 => (c.2.2.symm (.inl i)).succ)),
     List.ofFn (fun j : Fin c.2.1 => (c.2.2.symm (.inr j)).succ)) = _
  simp only [positions, List.ofFn_cons, List.map_ofFn, Function.comp_def]

private theorem positions_right {p : ℕ} (c : Route p) :
    positions (rightStep c) =
      ((positions c).1.map Fin.succ, 0 :: (positions c).2.map Fin.succ) := by
  change
    (List.ofFn (fun i : Fin c.1 => (c.2.2.symm (.inl i)).succ),
     List.ofFn (Fin.cons 0 (fun j : Fin c.2.1 => (c.2.2.symm (.inr j)).succ))) = _
  simp only [positions, List.ofFn_cons, List.map_ofFn, Function.comp_def]

private theorem map_flatMap_two {ι κ γ : Type*} (L : List ι)
    (f g : ι → κ) (k : κ → γ) :
    (L.flatMap (fun i => [f i, g i])).map k =
      L.flatMap (fun i => [k (f i), k (g i)]) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, ih]

private theorem flatMap_two_map {ι κ γ : Type*} (L : List ι)
    (k : ι → κ) (f g : κ → γ) :
    (L.map k).flatMap (fun i => [f i, g i]) =
      L.flatMap (fun i => [f (k i), g (k i)]) := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.map_cons, List.flatMap_cons, ih]

/-- EXACT LIST equality with the original positional routes, including order
and multiplicity. There is no quotient by repeated direction values. -/
theorem positions_routesWithEquiv (p : ℕ) :
    (routesWithEquiv p).map positions = OrderedQuadraticRouting.routes p := by
  induction p with
  | zero =>
      simp only [routesWithEquiv, OrderedQuadraticRouting.routes, List.map_cons,
        List.map_nil, positions, List.ofFn_zero]
  | succ p ih =>
      change ((routesWithEquiv p).flatMap (fun c => [leftStep c, rightStep c])).map
          positions =
        (OrderedQuadraticRouting.routes p).flatMap (fun lr =>
          [(0 :: lr.1.map Fin.succ, lr.2.map Fin.succ),
           (lr.1.map Fin.succ, 0 :: lr.2.map Fin.succ)])
      rw [map_flatMap_two, ← ih, flatMap_two_map]
      apply congrArg (fun f : Route p → List (List (Fin (p + 1)) × List (Fin (p + 1))) =>
        (routesWithEquiv p).flatMap f)
      funext c
      rw [positions_left, positions_right]

/-- Original prefix order followed by the two curvature directions and ALL
original suffix/curvature slots. No direction is frozen as a scalar constant. -/
abbrev PrefixSlots (p s : ℕ) := Fin p ⊕ (Fin 2 ⊕ Slots s)

/-- Pull K's left/right factor blocks BACK to the original ordered prefix.
Only prefix slots are rearranged; a/b and every original suffix slot are fixed. -/
def outputSlots {p : ℕ} (c : Route p) (s : ℕ) :
    ActionSlots c.1 c.2.1 s ≃ PrefixSlots p s :=
  (Equiv.sumAssoc (Fin c.1) (Fin c.2.1) (Fin 2 ⊕ Slots s)).symm.trans
    (Equiv.sumCongr c.2.2.symm (Equiv.refl (Fin 2 ⊕ Slots s)))

/-- The new outer direction is an actual new PREFIX slot, also present in the
next covariant derivative's action. All old slots retain their original order. -/
def prefixPrepend {p s : ℕ} (a : Index) (z : PrefixSlots p s → Index) :
    PrefixSlots (p + 1) s → Index :=
  Sum.elim (Fin.cons a (fun i => z (.inl i))) (fun j => z (.inr j))

/-- The LEFT headstep routing agrees with the actual K insertLeft on EVERY
output slot, including both curvature directions and all original suffix slots. -/
theorem pullback_leftStep {p s : ℕ} (c : Route p) (a : Index)
    (z : PrefixSlots p s → Index) :
    (fun k => prefixPrepend a z (outputSlots (leftStep c) s k)) =
      insertLeft a (fun k => z (outputSlots c s k)) := by
  funext k
  cases k with
  | inl i =>
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  | inr k =>
      cases k with
      | inl j => rfl
      | inr k => rfl

/-- The RIGHT headstep routing has the corresponding all-slot commutative
square. The extra right prefix is NOT added to the original action sum. -/
theorem pullback_rightStep {p s : ℕ} (c : Route p) (a : Index)
    (z : PrefixSlots p s → Index) :
    (fun k => prefixPrepend a z (outputSlots (rightStep c) s k)) =
      insertRight a (fun k => z (outputSlots c s k)) := by
  funext k
  cases k with
  | inl i => rfl
  | inr k =>
      cases k with
      | inl j =>
          refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      | inr k => rfl

/-- Actual K for one computed routing, as a tensor on the ORIGINAL prefix
order. No separate field, metric, inverse or routing witness is chosen. -/
def routedAction {p : ℕ} (g : MetricField) (c : Route p) (s : ℕ) :
    Point → (PrefixSlots p s → Index) → ℂ := fun y z =>
  actionJet g c.1 c.2.1 s y (fun k => z (outputSlots c s k))

/-- One-step certified routing recurrence for actual FULL covariant tensors.
This is not yet the germ induction equating all prefix jets with the route sum. -/
theorem routedAction_covariant_recurrence {p : ℕ} (g : MetricField) (c : Route p)
    (s : ℕ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (a : Index) (z : PrefixSlots p s → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (routedAction g c s) a x z =
      routedAction g (leftStep c) s x (prefixPrepend a z) +
        routedAction g (rightStep c) s x (prefixPrepend a z) := by
  have hL : routedAction g (leftStep c) s x (prefixPrepend a z) =
      actionJet g (c.1 + 1) c.2.1 s x
        (insertLeft a (fun k => z (outputSlots c s k))) :=
    congrArg (fun v => actionJet g (c.1 + 1) c.2.1 s x v)
      (pullback_leftStep c a z)
  have hR : routedAction g (rightStep c) s x (prefixPrepend a z) =
      actionJet g c.1 (c.2.1 + 1) s x
        (insertRight a (fun k => z (outputSlots c s k))) :=
    congrArg (fun v => actionJet g c.1 (c.2.1 + 1) s x v)
      (pullback_rightStep c a z)
  calc
    _ = covariantDerivative (connection g (ordinaryMetricInverse g))
        (actionJet g c.1 c.2.1 s) a x (fun k => z (outputSlots c s k)) :=
      ActualCovariantTensorLeibniz.covariant_derivative_reindex
        (outputSlots c s) (connection g (ordinaryMetricInverse g))
        (actionJet g c.1 c.2.1 s) a x z
    _ = actionJet g (c.1 + 1) c.2.1 s x
          (insertLeft a (fun k => z (outputSlots c s k))) +
        actionJet g c.1 (c.2.1 + 1) s x
          (insertRight a (fun k => z (outputSlots c s k))) :=
      actionJet_covariant_recurrence g x hg hdet hSym c.1 c.2.1 s a _
    _ = _ := by rw [hL, hR]

end ProjectiveTwistorEinsteinGerms.ActualCertifiedPrefixRouting


namespace ProjectiveTwistorEinsteinGerms.ActualFiniteSlotFrameNaturality

open FixedTangent PlaneWaves CoordinateFields
open ActualMetricCovariantSlotCommutator
open scoped BigOperators

/-- The original finite component transform, now for ANY finite slot type.
At sigma = CoordinateCovariantJets.Slots r the old transform is rfl. -/
def transform {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Index → Point) (T : (σ → Index) → ℂ) (v : σ → Index) : ℂ :=
  ∑ w : σ → Index, (∏ s : σ, A (v s) (w s)) * T w

private theorem sum_assignments {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (F : ((σ ⊕ τ) → Index) → ℂ) :
    (∑ q : (σ ⊕ τ) → Index, F q) =
      ∑ v : σ → Index, ∑ w : τ → Index, F (Sum.elim v w) := by
  calc
    _ = ∑ q : (σ → Index) × (τ → Index),
        F ((Equiv.sumArrowEquivProdArrow σ τ Index).symm q) :=
      ((Equiv.sumArrowEquivProdArrow σ τ Index).symm.sum_comp F).symm
    _ = _ := Fintype.sum_prod_type _

/-- Tensor products commute with the same full-slot transform. Empty factors
are retained by the original empty product, not excluded by Nonempty inputs. -/
theorem transform_product {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (A : Index → Point) (T : (σ → Index) → ℂ) (U : (τ → Index) → ℂ)
    (v : σ → Index) (w : τ → Index) :
    transform A (fun z : (σ ⊕ τ) → Index =>
      T (fun s => z (.inl s)) * U (fun t => z (.inr t))) (Sum.elim v w) =
        transform A T v * transform A U w := by
  unfold transform
  rw [sum_assignments]
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  calc
    _ = ∑ q : σ → Index, ∑ z : τ → Index,
        ((∏ s : σ, A (v s) (q s)) * T q) * ((∏ t : τ, A (w t) (z t)) * U z) := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      symm
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum]

/-- Constant slot reindexing commutes with the SAME component transform.
The equivalence reorders slots only, with no coordinate/metric replacement. -/
theorem transform_reindex {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (e : σ ≃ τ) (A : Index → Point) (T : (σ → Index) → ℂ) (v : τ → Index) :
    transform A (fun w : τ → Index => T (fun s => w (e s))) v =
      transform A T (fun s => v (e s)) := by
  unfold transform
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Index))
  intro q
  change (∏ t : τ, A (v t) (q t)) * T (fun s => q (e s)) =
    (∏ s : σ, A (v (e s)) (q (e s))) * T (fun s => q (e s))
  exact congrArg (fun z : ℂ => z * T (fun s => q (e s)))
    (e.prod_comp (fun t : τ => A (v t) (q t))).symm

private def contractedAssignments {σ : Type*} :
    ((σ ⊕ Fin 2) → Index) ≃ (σ → Index) × (Index × Index) where
  toFun q := ((fun s => q (.inl s)), q (.inr 0), q (.inr 1))
  invFun q := Sum.elim q.1 ![q.2.1, q.2.2]
  left_inv q := by
    funext s
    cases s with
    | inl s => rfl
    | inr k => fin_cases k <;> rfl
  right_inv q := by rcases q with ⟨v, i, j⟩; rfl

private theorem sum_contracted_assignments {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : ((σ ⊕ Fin 2) → Index) → ℂ) :
    (∑ q : (σ ⊕ Fin 2) → Index, F q) =
      ∑ v : σ → Index, ∑ i : Index, ∑ j : Index, F (Sum.elim v ![i, j]) := by
  calc
    _ = ∑ q : (σ → Index) × (Index × Index),
        F ((contractedAssignments (σ := σ)).symm q) :=
      ((contractedAssignments (σ := σ)).symm.sum_comp F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro v _
      exact Fintype.sum_prod_type _

private theorem prod_contracted_slots {σ : Type*} [Fintype σ]
    (A : Index → Point) (v : σ → Index) (a b : Index)
    (q : (σ ⊕ Fin 2) → Index) :
    (∏ s : σ ⊕ Fin 2, A (Sum.elim v ![a, b] s) (q s)) =
      (∏ s : σ, A (v s) (q (.inl s))) * A a (q (.inr 0)) * A b (q (.inr 1)) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr]
  change (∏ s : σ, A (v s) (q (.inl s))) *
    (A a (q (.inr 0)) * A b (q (.inr 1))) = _
  ring

private theorem sum_rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) =
      ∑ c : γ, ∑ a : α, ∑ b : β, f a b c := by
  calc
    _ = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Point naturality of ANY two-slot contraction. ALL remaining sigma slots
are transformed by the same E. The actual ordinary inverse is derived from
C^T*g*C=eta, not supplied as a desired contraction/inverse witness. -/
theorem transform_inverse_contraction {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (T : ((σ ⊕ Fin 2) → Index) → ℂ) (v : σ → Index) :
    transform (fun a => E (Pi.single a (1 : ℂ)))
      (fun w => ∑ i : Index, ∑ j : Index, ordinaryMetricInverse g x i j *
        T (Sum.elim w ![i, j])) v =
      ∑ a : Index, ∑ b : Index, FixedTangent.metricInverse a b *
        transform (fun i => E (Pi.single i (1 : ℂ))) T (Sum.elim v ![a, b]) := by
  let A : Index → Point := fun a => E (Pi.single a (1 : ℂ))
  let I : Matrix Index Index ℂ := ordinaryMetricInverse g x
  have hCoeff (i j : Index) : I i j =
      ∑ a : Index, ∑ b : Index, A a i * FixedTangent.metricInverse a b * A b j :=
    (ActualPointMarkedContraction.ordinary_inverse_of_point_gram g x E hGram).2.2 i j
  symm
  calc
    _ = ∑ q : (σ ⊕ Fin 2) → Index, ∑ a : Index, ∑ b : Index,
        FixedTangent.metricInverse a b *
          ((∏ s : σ ⊕ Fin 2, A (Sum.elim v ![a, b] s) (q s)) * T q) := by
      simp only [transform, Finset.mul_sum]
      exact sum_rotate (fun a b q => FixedTangent.metricInverse a b *
        ((∏ s : σ ⊕ Fin 2, A (Sum.elim v ![a, b] s) (q s)) * T q))
    _ = ∑ q : (σ ⊕ Fin 2) → Index, I (q (.inr 0)) (q (.inr 1)) *
        ((∏ s : σ, A (v s) (q (.inl s))) * T q) := by
      apply Finset.sum_congr rfl
      intro q _
      simp_rw [prod_contracted_slots]
      calc
        _ = (∑ a : Index, ∑ b : Index,
            A a (q (.inr 0)) * FixedTangent.metricInverse a b * A b (q (.inr 1))) *
            ((∏ s : σ, A (v s) (q (.inl s))) * T q) := by
          simp only [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
        _ = _ := by rw [← hCoeff]
    _ = transform A (fun w => ∑ i : Index, ∑ j : Index,
        I i j * T (Sum.elim w ![i, j])) v := by
      rw [sum_contracted_assignments]
      unfold transform
      apply Finset.sum_congr rfl
      intro w _
      change (∑ i : Index, ∑ j : Index,
        I i j * ((∏ s : σ, A (v s) (w s)) * T (Sum.elim w ![i, j]))) =
          (∏ s : σ, A (v s) (w s)) *
            (∑ i : Index, ∑ j : Index, I i j * T (Sum.elim w ![i, j]))
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end ProjectiveTwistorEinsteinGerms.ActualFiniteSlotFrameNaturality


namespace ProjectiveTwistorEinsteinGerms.ActualPointMarkedBilinearAction

open FixedTangent PlaneWaves CoordinateFields
open ActualMetricCovariantSlotCommutator ActualCovariantBilinearAction
open ActualFiniteSlotFrameNaturality
open scoped BigOperators

private def routedProduct {α β σ : Type*} [DecidableEq σ] (h : σ)
    (R : ((α ⊕ Fin 4) → Index) → ℂ) (S : ((β ⊕ σ) → Index) → ℂ)
    (w : ((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) ⊕ Fin 2) → Index) : ℂ :=
  R (fun i => w (actionRouting (α := α) (β := β) h (.inl i))) *
    S (fun j => w (actionRouting (α := α) (β := β) h (.inr j)))

private theorem routed_value {α β σ : Type*} [DecidableEq σ]
    (h : σ) (R : ((α ⊕ Fin 4) → Index) → ℂ) (S : ((β ⊕ σ) → Index) → ℂ)
    (z : (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) (e d : Index) :
    routedProduct h R S (Sum.elim z ![e, d]) =
      R (Sum.elim (fun i => z (.inl i))
        ![z (.inr (.inr (.inl 0))), z (.inr (.inr (.inl 1))),
          z (.inr (.inr (.inr h))), d]) *
      S (Sum.elim (fun j => z (.inr (.inl j)))
        (Function.update (fun k => z (.inr (.inr (.inr k)))) h e)) := by
  have hR : (fun i : α ⊕ Fin 4 =>
      (Sum.elim z ![e, d]) (actionRouting (α := α) (β := β) h (.inl i))) =
      Sum.elim (fun i => z (.inl i))
        ![z (.inr (.inr (.inl 0))), z (.inr (.inr (.inl 1))),
          z (.inr (.inr (.inr h))), d] := by
    funext i
    cases i with
    | inl i => rfl
    | inr k => fin_cases k <;> rfl
  have hS : (fun j : β ⊕ σ =>
      (Sum.elim z ![e, d]) (actionRouting (α := α) (β := β) h (.inr j))) =
      Sum.elim (fun j => z (.inr (.inl j)))
        (Function.update (fun k => z (.inr (.inr (.inr k)))) h e) := by
    funext j
    cases j with
    | inl j => rfl
    | inr k => by_cases hk : k = h <;> simp [actionRouting, hk]
  change R _ * S _ = _
  rw [hR, hS]

private theorem transform_routed {α β σ : Type*}
    [Fintype α] [Fintype β] [Fintype σ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (h : σ) (A : Index → Point)
    (R : ((α ⊕ Fin 4) → Index) → ℂ) (S : ((β ⊕ σ) → Index) → ℂ)
    (w : ((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) ⊕ Fin 2) → Index) :
    transform A (routedProduct h R S) w =
      routedProduct h (transform A R) (transform A S) w := by
  let P : (((α ⊕ Fin 4) ⊕ (β ⊕ σ)) → Index) → ℂ :=
    fun q => R (fun i => q (.inl i)) * S (fun j => q (.inr j))
  let vR : (α ⊕ Fin 4) → Index :=
    fun i => w (actionRouting (α := α) (β := β) h (.inl i))
  let vS : (β ⊕ σ) → Index :=
    fun j => w (actionRouting (α := α) (β := β) h (.inr j))
  have hSplit : (fun k => w (actionRouting (α := α) (β := β) h k)) =
      Sum.elim vR vS := by
    funext k
    cases k <;> rfl
  calc
    _ = transform A P (fun k => w (actionRouting (α := α) (β := β) h k)) :=
      transform_reindex (actionRouting (α := α) (β := β) h) A P w
    _ = transform A P (Sum.elim vR vS) :=
      congrArg (fun q => transform A P q) hSplit
    _ = transform A R vR * transform A S vS := transform_product A R S vR vS
    _ = _ := rfl

private theorem transform_negative_sum {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ]
    (A : Index → Point) (F : τ → (σ → Index) → ℂ) (v : σ → Index) :
    transform A (fun w => -(∑ h : τ, F h w)) v =
      -(∑ h : τ, transform A (F h) v) := by
  unfold transform
  simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  exact congrArg (fun c : ℂ => -c) Finset.sum_comm

/-- Point frame naturality of the ACTUAL bilinear action. Every alpha/beta,
direction, and original sigma slot is transformed by SAME E. Only the ORIGINAL
sigma slots enter the negative action sum; the contraction is etaInv_(e,d).
The actual ordinary inverse is supplied internally by the finite-slot API. -/
theorem actual_bilinear_action_point_naturality {α β σ : Type*}
    [Fintype α] [Fintype β] [Fintype σ]
    [DecidableEq α] [DecidableEq β] [DecidableEq σ]
    (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (R : Point → ((α ⊕ Fin 4) → Index) → ℂ)
    (S : Point → ((β ⊕ σ) → Index) → ℂ)
    (z : (α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) :
    transform (fun a => E (Pi.single a (1 : ℂ))) (bilinearAction g R S x) z =
      -(∑ h : σ, ∑ e : Index, ∑ d : Index, FixedTangent.metricInverse e d *
        (transform (fun a => E (Pi.single a (1 : ℂ))) (R x)
          (Sum.elim (fun i => z (.inl i))
            ![z (.inr (.inr (.inl 0))), z (.inr (.inr (.inl 1))),
              z (.inr (.inr (.inr h))), d]) *
        transform (fun a => E (Pi.single a (1 : ℂ))) (S x)
          (Sum.elim (fun j => z (.inr (.inl j)))
            (Function.update (fun k => z (.inr (.inr (.inr k)))) h e)))) := by
  let A : Index → Point := fun a => E (Pi.single a (1 : ℂ))
  let C : σ → ((α ⊕ (β ⊕ (Fin 2 ⊕ σ))) → Index) → ℂ :=
    fun h w => ∑ e : Index, ∑ d : Index, ordinaryMetricInverse g x e d *
      routedProduct h (R x) (S x) (Sum.elim w ![e, d])
  have hRaw : bilinearAction g R S x = fun w => -(∑ h : σ, C h w) := by
    funext w
    simp only [bilinearAction, C, routed_value]
  change transform A (bilinearAction g R S x) z = _
  rw [hRaw, transform_negative_sum]
  apply congrArg (fun c : ℂ => -c)
  apply Finset.sum_congr rfl
  intro h _
  calc
    transform A (C h) z =
        ∑ e : Index, ∑ d : Index, FixedTangent.metricInverse e d *
          transform A (routedProduct h (R x) (S x)) (Sum.elim z ![e, d]) :=
      transform_inverse_contraction g x E hGram (routedProduct h (R x) (S x)) z
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      rw [transform_routed, routed_value]

end ProjectiveTwistorEinsteinGerms.ActualPointMarkedBilinearAction


/- First bounded actual full-prefix routing packet after R78 deadline. -/
namespace ProjectiveTwistorEinsteinGerms.ActualCovariantPrefixRouting

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator
open ActualFullRiemannJets ActualCovariantBilinearAction
open ActualCovariantJetBilinearRecursion ActualCertifiedPrefixRouting
open scoped BigOperators Topology
open Filter

/-- Computed OUTER covariant prefixes. The action at p+1 includes ALL old
Fin p prefix slots as well as every original tau slot. No scalar-evaluation
ordinary-derivative substitution is used. The new slot is genuinely retained. -/
def covariantPrefix {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ)
    (F : Point → (τ → Index) → ℂ) :
    (p : ℕ) → Point → ((Fin p ⊕ τ) → Index) → ℂ
  | 0 => fun y v => F y (fun t => v (.inr t))
  | p + 1 => fun y v =>
      covariantDerivative Γ (covariantPrefix Γ F p) (v (.inl 0)) y
        (Sum.elim (fun i => v (.inl i.succ)) (fun t => v (.inr t)))

/-- The SAME actual K_(0,0;s), with its two empty prefix blocks removed.
The two curvature directions and all original suffix/curvature slots remain. -/
def prefixBase (g : MetricField) (s : ℕ) :
    Point → ((Fin 2 ⊕ Slots s) → Index) → ℂ := fun y v =>
  actionJet g 0 0 s y (Sum.elim Fin.elim0 (Sum.elim Fin.elim0 v))

/-- Analyticity of every literal routed K component, supplied from the SAME
metric, ordinary inverse and FULL jets; no compatibility/recurrence witness. -/
theorem analyticAt_routedAction {p : ℕ} (g : MetricField) (c : Route p) (s : ℕ)
    (x : Point) (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0) (v : PrefixSlots p s → Index) :
    AnalyticAt ℂ (fun y => routedAction g c s y v) x := by
  unfold routedAction actionJet bilinearAction rightJet
  apply AnalyticAt.fun_neg
  apply Finset.analyticAt_fun_sum
  intro h _
  apply Finset.analyticAt_fun_sum
  intro e _
  apply Finset.analyticAt_fun_sum
  intro d _
  have hI : AnalyticAt ℂ (fun y => ordinaryMetricInverse g y e d) x := by
    simpa only [ordinaryMetricInverse] using
      AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet e d
  exact hI.fun_mul
    ((analyticAt_riemannJet g x hg hdet c.1 _).fun_mul
      (analyticAt_riemannJet g x hg hdet (c.2.1 + s) _))

private theorem partial_congr {f H : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] H) (a : Index) : coordPartial a f x = coordPartial a H x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem covariant_germ_congr {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ)
    {F H : Point → (τ → Index) → ℂ} {x : Point}
    (he : ∀ᶠ y in 𝓝 x, ∀ v, F y v = H y v) :
    ∀ᶠ y in 𝓝 x, ∀ a v,
      covariantDerivative Γ F a y v = covariantDerivative Γ H a y v := by
  filter_upwards [he.eventually_nhds] with y hy
  intro a v
  have hEq : (fun z => F z v) =ᶠ[𝓝 y] (fun z => H z v) :=
    hy.mono (fun z hz => hz v)
  have hAt : F y = H y := funext hy.self_of_nhds
  simp only [covariantDerivative, partial_congr hEq a, hAt]

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun t : ℂ => f (shift x a t)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  exact (hAt.comp (f := shift x a)
    (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem covariant_add {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ)
    (F H : Point → (τ → Index) → ℂ) (x : Point)
    (hF : ∀ v, AnalyticAt ℂ (fun y => F y v) x)
    (hH : ∀ v, AnalyticAt ℂ (fun y => H y v) x) (a : Index) (v : τ → Index) :
    covariantDerivative Γ (fun y w => F y w + H y w) a x v =
      covariantDerivative Γ F a x v + covariantDerivative Γ H a x v := by
  have hD : coordPartial a (fun y => F y v + H y v) x =
      coordPartial a (fun y => F y v) x + coordPartial a (fun y => H y v) x := by
    simpa only [coordPartial] using!
      ((line_hasDerivAt (hF v) a).fun_add (line_hasDerivAt (hH v) a)).deriv
  simp only [covariantDerivative, connectionAction, hD, mul_add, Finset.sum_add_distrib]
  ring

private theorem analytic_list_sum {ι : Type*} (L : List ι)
    (P : ι → Point → ℂ) (x : Point) :
    (∀ i ∈ L, AnalyticAt ℂ (P i) x) →
      AnalyticAt ℂ (fun y => (L.map (fun i => P i y)).sum) x := by
  induction L with
  | nil =>
      intro _
      simpa only [List.map_nil, List.sum_nil] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : Point => (0 : ℂ)) x)
  | cons i L ih =>
      intro h
      have hHead := h i (by simp)
      have hTail : ∀ j ∈ L, AnalyticAt ℂ (P j) x := by
        intro j hj
        exact h j (by simp only [List.mem_cons]; exact Or.inr hj)
      simpa only [List.map_cons, List.sum_cons] using hHead.fun_add (ih hTail)

private theorem covariant_list_sum {ι τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ) (L : List ι)
    (T : ι → Point → (τ → Index) → ℂ) (x : Point) :
    (∀ i ∈ L, ∀ v, AnalyticAt ℂ (fun y => T i y v) x) →
      ∀ (a : Index) (v : τ → Index),
      covariantDerivative Γ (fun y w => (L.map (fun i => T i y w)).sum) a x v =
        (L.map (fun i => covariantDerivative Γ (T i) a x v)).sum := by
  induction L with
  | nil =>
      intro _ a v
      change covariantDerivative Γ (fun (_ : Point) (_ : τ → Index) => (0 : ℂ)) a x v = 0
      simp only [covariantDerivative, coordPartial, deriv_const, connectionAction,
        mul_zero, Finset.sum_const_zero, sub_zero]
  | cons i L ih =>
      intro h a v
      have hHead : ∀ w, AnalyticAt ℂ (fun y => T i y w) x := h i (by simp)
      have hTail : ∀ j ∈ L, ∀ w, AnalyticAt ℂ (fun y => T j y w) x := by
        intro j hj w
        exact h j (by simp only [List.mem_cons]; exact Or.inr hj) w
      have hTailSum (w : τ → Index) :
          AnalyticAt ℂ (fun y => (L.map (fun j => T j y w)).sum) x :=
        analytic_list_sum L (fun j y => T j y w) x (fun j hj => hTail j hj w)
      change covariantDerivative Γ
        (fun y w => T i y w + (L.map (fun j => T j y w)).sum) a x v =
          covariantDerivative Γ (T i) a x v +
            (L.map (fun j => covariantDerivative Γ (T j) a x v)).sum
      rw [covariant_add Γ (T i) (fun y w => (L.map (fun j => T j y w)).sum)
        x hHead hTailSum a v, ih hTail a v]

private theorem sum_flatMap_two {ι κ : Type*} (L : List ι)
    (f g : ι → κ) (P : κ → ℂ) :
    ((L.flatMap (fun i => [f i, g i])).map P).sum =
      (L.map (fun i => P (f i) + P (g i))).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]

private theorem routed_sum_recurrence (g : MetricField) (p s : ℕ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (a : Index) (v : PrefixSlots p s → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (fun y w => ((routesWithEquiv p).map (fun c => routedAction g c s y w)).sum)
        a x v =
      ((routesWithEquiv (p + 1)).map
        (fun c => routedAction g c s x (prefixPrepend a v))).sum := by
  calc
    _ = ((routesWithEquiv p).map (fun c =>
        covariantDerivative (connection g (ordinaryMetricInverse g))
          (routedAction g c s) a x v)).sum :=
      covariant_list_sum (connection g (ordinaryMetricInverse g)) (routesWithEquiv p)
        (fun c => routedAction g c s) x
        (fun c _ w => analyticAt_routedAction g c s x hg hdet w) a v
    _ = ((routesWithEquiv p).map (fun c =>
        routedAction g (leftStep c) s x (prefixPrepend a v) +
          routedAction g (rightStep c) s x (prefixPrepend a v))).sum := by
      apply congrArg (fun P : Route p → ℂ => ((routesWithEquiv p).map P).sum)
      funext c
      exact routedAction_covariant_recurrence g c s x hg hdet hSym a v
    _ = _ := by
      change _ = (((routesWithEquiv p).flatMap (fun c => [leftStep c, rightStep c])).map
        (fun c => routedAction g c s x (prefixPrepend a v))).sum
      exact (sum_flatMap_two (routesWithEquiv p) leftStep rightStep
        (fun c => routedAction g c s x (prefixPrepend a v))).symm

private theorem prefixPrepend_tail {p s : ℕ} (v : PrefixSlots (p + 1) s → Index) :
    prefixPrepend (v (.inl 0))
      (Sum.elim (fun i => v (.inl i.succ)) (fun k => v (.inr k))) = v := by
  funext k
  cases k with
  | inl i => refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  | inr k => rfl

private theorem prefix_zero_routes (g : MetricField) (s : ℕ) (x : Point)
    (v : PrefixSlots 0 s → Index) :
    covariantPrefix (connection g (ordinaryMetricInverse g)) (prefixBase g s) 0 x v =
      ((routesWithEquiv 0).map (fun c => routedAction g c s x v)).sum := by
  simp only [covariantPrefix, routesWithEquiv, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  unfold prefixBase routedAction
  apply congrArg (fun w : ActionSlots 0 0 s → Index => actionJet g 0 0 s x w)
  funext k
  cases k with
  | inl i => exact Fin.elim0 i
  | inr k =>
      cases k with
      | inl i => exact Fin.elim0 i
      | inr k => rfl

private theorem metric_conditions_near (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) :
    ∀ᶠ y in 𝓝 x, (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) ∧
      (g y).det ≠ 0 ∧ (∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i) := by
  have hAnNear : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hg i j).eventually_analyticAt))
  have hUnitNear : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  filter_upwards [hAnNear, hUnitNear, hSym.eventually_nhds] with y hy hdy hsy
  exact ⟨hy, hdy, hsy⟩

private theorem prefix_routing_at (g : MetricField) (s : ℕ) :
    ∀ (p : ℕ) (x : Point),
      (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
      (∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) →
      ∀ v : PrefixSlots p s → Index,
      covariantPrefix (connection g (ordinaryMetricInverse g)) (prefixBase g s) p x v =
        ((routesWithEquiv p).map (fun c => routedAction g c s x v)).sum := by
  intro p
  induction p with
  | zero =>
      intro x _hg _hdet _hSym v
      exact prefix_zero_routes g s x v
  | succ p ih =>
      intro x hg hdet hSym v
      let Γ := connection g (ordinaryMetricInverse g)
      let a : Index := v (.inl 0)
      let w : PrefixSlots p s → Index :=
        Sum.elim (fun i => v (.inl i.succ)) (fun k => v (.inr k))
      have hEqNear : ∀ᶠ y in 𝓝 x, ∀ z : PrefixSlots p s → Index,
          covariantPrefix Γ (prefixBase g s) p y z =
            ((routesWithEquiv p).map (fun c => routedAction g c s y z)).sum := by
        filter_upwards [metric_conditions_near g x hg hdet hSym] with y hy
        exact ih y hy.1 hy.2.1 hy.2.2
      have hDNear : ∀ᶠ y in 𝓝 x, ∀ t z,
          covariantDerivative Γ (covariantPrefix Γ (prefixBase g s) p) t y z =
            covariantDerivative Γ
              (fun y w => ((routesWithEquiv p).map (fun c => routedAction g c s y w)).sum)
                t y z := covariant_germ_congr Γ hEqNear
      have hAt : ∀ t z,
          covariantDerivative Γ (covariantPrefix Γ (prefixBase g s) p) t x z =
            covariantDerivative Γ
              (fun y w => ((routesWithEquiv p).map (fun c => routedAction g c s y w)).sum)
                t x z := hDNear.self_of_nhds
      change covariantDerivative Γ (covariantPrefix Γ (prefixBase g s) p) a x w = _
      rw [hAt a w, routed_sum_recurrence g p s x hg hdet hSym a w]
      have hv : prefixPrepend a w = v := prefixPrepend_tail v
      rw [hv]

/-- For EACH finite p, a genuine FIELD GERM identity on ALL prefix/a/b/suffix
slots. The inverse-product jet analyticity and every differentiation step are
supplied internally. There is no common all-p radius or desired-prefix witness. -/
theorem covariantPrefix_routing_germ (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (s p : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ v : PrefixSlots p s → Index,
      covariantPrefix (connection g (ordinaryMetricInverse g)) (prefixBase g s) p y v =
        ((routesWithEquiv p).map (fun c => routedAction g c s y v)).sum := by
  filter_upwards [metric_conditions_near g x hg hdet hSym] with y hy
  exact prefix_routing_at g s p y hy.1 hy.2.1 hy.2.2

end ProjectiveTwistorEinsteinGerms.ActualCovariantPrefixRouting


/- Deferred original correction/native finite bridge after verified module94. -/
namespace ProjectiveTwistorEinsteinGerms.ActualCovariantPrefixCommutator

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualCovariantSlotCommutator ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open ActualCovariantBilinearAction ActualCovariantJetBilinearRecursion
open ActualCertifiedPrefixRouting ActualCovariantPrefixRouting
open ActualRaisedCurvatureFromLowered
open scoped BigOperators Topology
open Filter

/-- The two commutator directions followed by the ORIGINAL suffix slots.
Both inverses are computed; a/b are actual covariant slots, not scalar constants. -/
def baseSlots (s : ℕ) : (Fin 2 ⊕ Slots s) ≃ Slots (s + 2) where
  toFun := Sum.elim
    (Fin.cons (.inl 0) (Fin.cons (.inl 1) Fin.elim0))
    (Sum.elim (fun i => .inl i.succ.succ) (fun k => .inr k))
  invFun := Sum.elim
    (Fin.cons (.inl 0) (Fin.cons (.inl 1) (fun i => .inr (.inl i))))
    (fun k => .inr (.inr k))
  left_inv v := by
    cases v with
    | inl k => fin_cases k <;> rfl
    | inr k => cases k <;> rfl
  right_inv v := by
    cases v with
    | inl i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    | inr k => rfl

/-- Swap ONLY the two original commutator direction slots before the native
placement. All original suffix/curvature and future prefix slots are retained. -/
def reverseBaseSlots (s : ℕ) : (Fin 2 ⊕ Slots s) ≃ Slots (s + 2) :=
  (Equiv.sumCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Slots s))).trans (baseSlots s)

/-- SAME actual J_(p+n), with the ordered prefix followed by the base native
slots. This is constant tensor-slot reindexing, not a coordinate change. -/
def prefixJet {τ : Type*} [Fintype τ] [DecidableEq τ]
    (g : MetricField) (n : ℕ) (e : τ ≃ Slots n) (p : ℕ) :
    Point → ((Fin p ⊕ τ) → Index) → ℂ := fun y v =>
  rightJet g p n y
    (Sum.elim (fun i => v (.inl i)) (fun k => v (.inr (e.symm k))))

/-- The actual FULL-J base commutator field on a/b and ALL original suffix
slots, before adding any further covariant prefix. -/
def differenceField (g : MetricField) (s : ℕ) :
    Point → ((Fin 2 ⊕ Slots s) → Index) → ℂ := fun y v =>
  riemannJet g (s + 2) y
      (prepend (v (.inl 0)) (prepend (v (.inl 1)) (fun k => v (.inr k)))) -
    riemannJet g (s + 2) y
      (prepend (v (.inl 1)) (prepend (v (.inl 0)) (fun k => v (.inr k))))

private def consTuple {τ : Type*} {p : ℕ} (a : Index) (v : (Fin p ⊕ τ) → Index) :
    (Fin (p + 1) ⊕ τ) → Index :=
  Sum.elim (Fin.cons a (fun i => v (.inl i))) (fun k => v (.inr k))

private theorem consTuple_tail {τ : Type*} {p : ℕ} (v : (Fin (p + 1) ⊕ τ) → Index) :
    consTuple (v (.inl 0))
      (Sum.elim (fun i => v (.inl i.succ)) (fun k => v (.inr k))) = v := by
  funext k
  cases k with
  | inl i => refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  | inr k => rfl

private theorem native_assignment_equiv (r s : ℕ) (v : (Fin r ⊕ Slots s) → Index) :
    nativeAssignment r s v = fun k => v ((rightSlots r s).symm k) := by
  funext k
  obtain ⟨j, rfl⟩ := (rightSlots r s).surjective k
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl i =>
      change Fin.append (fun i => v (.inl i))
        (fun j => v (.inr (.inl j))) (Fin.castAdd s i) = v (.inl i)
      exact Fin.append_left _ _ i
  | inr j => cases j with
    | inl j =>
        change Fin.append (fun i => v (.inl i))
          (fun j => v (.inr (.inl j))) (Fin.natAdd r j) = v (.inr (.inl j))
        exact Fin.append_right _ _ j
    | inr k => rfl

private theorem jet_cast (g : MetricField) {m n : ℕ} (h : m = n)
    (x : Point) (u : Fin n → Index) (q : Fin 4 → Index) :
    riemannJet g m x (Sum.elim (fun i => u (Fin.cast h i)) q) =
      riemannJet g n x (Sum.elim u q) := by cases h; rfl

private theorem rightJet_zero (g : MetricField) (n : ℕ) (x : Point)
    (v : (Fin 0 ⊕ Slots n) → Index) :
    rightJet g 0 n x v = riemannJet g n x (fun k => v (.inr k)) := by
  have hEmpty : (fun i : Fin 0 => v (.inl i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  change riemannJet g (0 + n) x
    (Sum.elim (Fin.append (fun i => v (.inl i)) (fun j => v (.inr (.inl j))))
      (fun k => v (.inr (.inr k)))) = _
  rw [hEmpty, Fin.elim0_append]
  calc
    _ = riemannJet g n x (Sum.elim (fun j => v (.inr (.inl j)))
        (fun k => v (.inr (.inr k)))) := jet_cast g (Nat.zero_add n) x _ _
    _ = _ := by
      apply congrArg (riemannJet g n x)
      funext k
      cases k <;> rfl

private theorem rightJet_prepend (g : MetricField) (r n : ℕ) (x : Point)
    (a : Index) (v : (Fin r ⊕ Slots n) → Index) :
    rightJet g (r + 1) n x (consTuple a v) =
      riemannJet g (r + n + 1) x (prepend a (nativeAssignment r n v)) := by
  change riemannJet g ((r + 1) + n) x
    (Sum.elim (Fin.append (Fin.cons a (fun i => v (.inl i)))
      (fun j => v (.inr (.inl j)))) (fun k => v (.inr (.inr k)))) = _
  rw [Fin.append_cons]
  exact jet_cast g (Nat.add_right_comm r 1 n) x _ _

private theorem rightJet_derivative (g : MetricField) (r n : ℕ) (x : Point)
    (a : Index) (v : (Fin r ⊕ Slots n) → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g)) (rightJet g r n) a x v =
      rightJet g (r + 1) n x (consTuple a v) := by
  let Γ := connection g (ordinaryMetricInverse g)
  have hField : rightJet g r n = fun y w =>
      riemannJet g (r + n) y (fun k => w ((rightSlots r n).symm k)) := by
    funext y w
    change riemannJet g (r + n) y (nativeAssignment r n w) = _
    rw [native_assignment_equiv]
  calc
    _ = covariantDerivative Γ (riemannJet g (r + n)) a x
        (fun k => v ((rightSlots r n).symm k)) := by
      rw [hField]
      exact ActualCovariantTensorLeibniz.covariant_derivative_reindex
        (rightSlots r n).symm Γ (riemannJet g (r + n)) a x v
    _ = riemannJet g (r + n + 1) x (prepend a (nativeAssignment r n v)) := by
      rw [← native_assignment_equiv, riemannJet_succ]
      exact (step_prepend g (ordinaryMetricInverse g) (riemannJet g (r + n)) x a _).symm
    _ = _ := (rightJet_prepend g r n x a v).symm

private theorem prefixJet_derivative {τ : Type*} [Fintype τ] [DecidableEq τ]
    (g : MetricField) (n : ℕ) (e : τ ≃ Slots n) (p : ℕ) (x : Point)
    (a : Index) (v : (Fin p ⊕ τ) → Index) :
    covariantDerivative (connection g (ordinaryMetricInverse g))
      (prefixJet g n e p) a x v = prefixJet g n e (p + 1) x (consTuple a v) := by
  let E : (Fin p ⊕ τ) ≃ (Fin p ⊕ Slots n) := Equiv.sumCongr (Equiv.refl _) e
  let Γ := connection g (ordinaryMetricInverse g)
  have hField : prefixJet g n e p = fun y w =>
      rightJet g p n y (fun k => w (E.symm k)) := by rfl
  calc
    _ = covariantDerivative Γ (rightJet g p n) a x (fun k => v (E.symm k)) := by
      rw [hField]
      exact ActualCovariantTensorLeibniz.covariant_derivative_reindex
        E.symm Γ (rightJet g p n) a x v
    _ = rightJet g (p + 1) n x (consTuple a (fun k => v (E.symm k))) :=
      rightJet_derivative g p n x a _
    _ = _ := rfl

private theorem analytic_prefixJet {τ : Type*} [Fintype τ] [DecidableEq τ]
    (g : MetricField) (n : ℕ) (e : τ ≃ Slots n) (p : ℕ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (v : (Fin p ⊕ τ) → Index) : AnalyticAt ℂ (fun y => prefixJet g n e p y v) x :=
  analyticAt_riemannJet g x hg hdet (p + n) _

private theorem base_tuple (s : ℕ) (v : (Fin 2 ⊕ Slots s) → Index) :
    (fun k => v ((baseSlots s).symm k)) =
      prepend (v (.inl 0)) (prepend (v (.inl 1)) (fun k => v (.inr k))) := by
  funext k
  cases k with
  | inl i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  | inr k => rfl

private theorem reverse_tuple (s : ℕ) (v : (Fin 2 ⊕ Slots s) → Index) :
    (fun k => v ((reverseBaseSlots s).symm k)) =
      prepend (v (.inl 1)) (prepend (v (.inl 0)) (fun k => v (.inr k))) := by
  funext k
  cases k with
  | inl i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  | inr k => rfl

/-- Exact actual-J values: nativeAssignment is Fin.append of the original
prefix with a::b::suffix (respectively b::a::suffix), with curvature slots fixed.
The length p+(s+2) equals (p+s)+2 without changing any ordered slot. -/
theorem prefixJet_values (g : MetricField) (s p : ℕ) (x : Point)
    (v : PrefixSlots p s → Index) :
    (prefixJet g (s + 2) (baseSlots s) p x v =
      riemannJet g (p + (s + 2)) x
        (nativeAssignment p (s + 2) (Sum.elim (fun i => v (.inl i))
          (prepend (v (.inr (.inl 0))) (prepend (v (.inr (.inl 1)))
            (fun k => v (.inr (.inr k)))))))) ∧
    (prefixJet g (s + 2) (reverseBaseSlots s) p x v =
      riemannJet g (p + (s + 2)) x
        (nativeAssignment p (s + 2) (Sum.elim (fun i => v (.inl i))
          (prepend (v (.inr (.inl 1))) (prepend (v (.inr (.inl 0)))
            (fun k => v (.inr (.inr k)))))))) := by
  constructor
  · change riemannJet g (p + (s + 2)) x
      (nativeAssignment p (s + 2) (Sum.elim (fun i => v (.inl i))
        (fun k => v (.inr ((baseSlots s).symm k))))) = _
    rw [base_tuple s (fun k => v (.inr k))]
  · change riemannJet g (p + (s + 2)) x
      (nativeAssignment p (s + 2) (Sum.elim (fun i => v (.inl i))
        (fun k => v (.inr ((reverseBaseSlots s).symm k))))) = _
    rw [reverse_tuple s (fun k => v (.inr k))]

private theorem difference_as_reindexed (g : MetricField) (s : ℕ) :
    differenceField g s = fun y v =>
      riemannJet g (s + 2) y (fun k => v ((baseSlots s).symm k)) -
        riemannJet g (s + 2) y (fun k => v ((reverseBaseSlots s).symm k)) := by
  funext y v
  simp only [differenceField, base_tuple, reverse_tuple]

private theorem partial_congr {f H : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] H) (a : Index) : coordPartial a f x = coordPartial a H x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem covariant_germ_congr {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ)
    {F H : Point → (τ → Index) → ℂ} {x : Point}
    (he : ∀ᶠ y in 𝓝 x, ∀ v, F y v = H y v) :
    ∀ᶠ y in 𝓝 x, ∀ a v,
      covariantDerivative Γ F a y v = covariantDerivative Γ H a y v := by
  filter_upwards [he.eventually_nhds] with y hy
  intro a v
  have hEq : (fun z => F z v) =ᶠ[𝓝 y] (fun z => H z v) := hy.mono (fun z hz => hz v)
  have hAt : F y = H y := funext hy.self_of_nhds
  simp only [covariantDerivative, partial_congr hEq a, hAt]

/-- Whole-field germ congruence for the COMPUTED prefix operator, with no
regularity premise. It does not replace a metric/base identity by a witness. -/
theorem covariantPrefix_germ_congr {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ)
    {F H : Point → (τ → Index) → ℂ} {x : Point}
    (he : ∀ᶠ y in 𝓝 x, ∀ v, F y v = H y v) (p : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ v, covariantPrefix Γ F p y v = covariantPrefix Γ H p y v := by
  induction p with
  | zero =>
      filter_upwards [he] with y hy
      intro v
      exact hy (fun k => v (.inr k))
  | succ p ih =>
      have hNext : ∀ᶠ y in 𝓝 x, ∀ a v,
          covariantDerivative Γ (covariantPrefix Γ F p) a y v =
            covariantDerivative Γ (covariantPrefix Γ H p) a y v :=
        covariant_germ_congr Γ ih
      filter_upwards [hNext] with y hy
      intro v
      exact hy (v (.inl 0))
        (Sum.elim (fun i => v (.inl i.succ)) (fun k => v (.inr k)))

private theorem line_hasDerivAt {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun t : ℂ => f (shift x a t)) (coordPartial a f x) 0 := by
  have hAt : AnalyticAt ℂ f (shift x a 0) := by simpa only [shift_zero] using hf
  exact (hAt.comp (f := shift x a)
    (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt

private theorem covariant_sub {τ : Type*} [Fintype τ] [DecidableEq τ]
    (Γ : Point → Index → Index → Index → ℂ)
    (F H : Point → (τ → Index) → ℂ) (x : Point)
    (hF : ∀ v, AnalyticAt ℂ (fun y => F y v) x)
    (hH : ∀ v, AnalyticAt ℂ (fun y => H y v) x) (a : Index) (v : τ → Index) :
    covariantDerivative Γ (fun y w => F y w - H y w) a x v =
      covariantDerivative Γ F a x v - covariantDerivative Γ H a x v := by
  have hD : coordPartial a (fun y => F y v - H y v) x =
      coordPartial a (fun y => F y v) x - coordPartial a (fun y => H y v) x := by
    simpa only [coordPartial] using!
      ((line_hasDerivAt (hF v) a).fun_sub (line_hasDerivAt (hH v) a)).deriv
  simp only [covariantDerivative, connectionAction, hD, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem regular_near (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) ∧ (g y).det ≠ 0 := by
  have hAn : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr
      (fun j => (hg i j).eventually_analyticAt))
  have hUnit : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  filter_upwards [hAn, hUnit] with y hy hdy
  exact ⟨hy, hdy⟩

private theorem prefix_difference_at {τ : Type*} [Fintype τ] [DecidableEq τ]
    (g : MetricField) (n : ℕ) (e f : τ ≃ Slots n) :
    ∀ (p : ℕ) (x : Point),
      (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) → (g x).det ≠ 0 →
      ∀ v : (Fin p ⊕ τ) → Index,
      covariantPrefix (connection g (ordinaryMetricInverse g))
        (fun y w => riemannJet g n y (fun k => w (e.symm k)) -
          riemannJet g n y (fun k => w (f.symm k))) p x v =
        prefixJet g n e p x v - prefixJet g n f p x v := by
  intro p
  induction p with
  | zero =>
      intro x _hg _hdet v
      change _ = rightJet g 0 n x _ - rightJet g 0 n x _
      rw [rightJet_zero, rightJet_zero]
      rfl
  | succ p ih =>
      intro x hg hdet v
      let Γ := connection g (ordinaryMetricInverse g)
      let a : Index := v (.inl 0)
      let w : (Fin p ⊕ τ) → Index :=
        Sum.elim (fun i => v (.inl i.succ)) (fun k => v (.inr k))
      have hEqNear : ∀ᶠ y in 𝓝 x, ∀ z : (Fin p ⊕ τ) → Index,
          covariantPrefix Γ
            (fun y u => riemannJet g n y (fun k => u (e.symm k)) -
              riemannJet g n y (fun k => u (f.symm k))) p y z =
            prefixJet g n e p y z - prefixJet g n f p y z := by
        filter_upwards [regular_near g x hg hdet] with y hy
        exact ih y hy.1 hy.2
      have hDNear : ∀ᶠ y in 𝓝 x, ∀ t z,
          covariantDerivative Γ
            (covariantPrefix Γ
              (fun y u => riemannJet g n y (fun k => u (e.symm k)) -
                riemannJet g n y (fun k => u (f.symm k))) p) t y z =
            covariantDerivative Γ
              (fun y u => prefixJet g n e p y u - prefixJet g n f p y u) t y z :=
        covariant_germ_congr Γ hEqNear
      have hAt : ∀ t z,
          covariantDerivative Γ
            (covariantPrefix Γ
              (fun y u => riemannJet g n y (fun k => u (e.symm k)) -
                riemannJet g n y (fun k => u (f.symm k))) p) t x z =
            covariantDerivative Γ
              (fun y u => prefixJet g n e p y u - prefixJet g n f p y u) t x z :=
        hDNear.self_of_nhds
      change covariantDerivative Γ _ a x w = _
      rw [hAt a w, covariant_sub Γ (prefixJet g n e p) (prefixJet g n f p) x
        (fun z => analytic_prefixJet g n e p x hg hdet z)
        (fun z => analytic_prefixJet g n f p x hg hdet z) a w,
        prefixJet_derivative, prefixJet_derivative]
      have hv : consTuple a w = v := consTuple_tail v
      rw [hv]

/-- The actual p-prefix of D_s is the SAME J_(p+(s+2)) ordered difference.
No prefix/derivative witness is an input; regularity is supplied by actual g. -/
theorem prefix_difference_germ (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (s p : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ v : PrefixSlots p s → Index,
      covariantPrefix (connection g (ordinaryMetricInverse g)) (differenceField g s) p y v =
        prefixJet g (s + 2) (baseSlots s) p y v -
          prefixJet g (s + 2) (reverseBaseSlots s) p y v := by
  rw [difference_as_reindexed]
  filter_upwards [regular_near g x hg hdet] with y hy
  exact prefix_difference_at g (s + 2) (baseSlots s) (reverseBaseSlots s) p y hy.1 hy.2

private theorem prefixBase_value (g : MetricField) (s : ℕ) (x : Point)
    (v : (Fin 2 ⊕ Slots s) → Index) :
    prefixBase g s x v =
      -(∑ h : Slots s, ∑ e : Index, ∑ d : Index, ordinaryMetricInverse g x e d *
        (curvature g (ordinaryMetricInverse g) x (v (.inl 0)) (v (.inl 1)) (v (.inr h)) d *
          riemannJet g s x (Function.update (fun k => v (.inr k)) h e))) := by
  unfold prefixBase actionJet bilinearAction
  simp only [rightJet_zero, riemannJet_zero, riemannField]
  rfl

private theorem difference_base_germ (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (s : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ v, differenceField g s y v = prefixBase g s y v := by
  filter_upwards [regular_near g x hg hdet, hSym.eventually_nhds] with y hy hsy
  intro v
  rw [prefixBase_value]
  exact riemannJet_step_commutator_lowered g y hy.1 hy.2 hsy s
    (v (.inl 0)) (v (.inl 1)) (fun k => v (.inr k))

/-- Actual ALL-prefix commutator routing germ, with the SAME metric and FULL
Riemann fields. Original eta/formal-correction and point-mark transport remain
separate; no Einstein or normal-frame premise has been added. -/
theorem actual_prefix_commutator_routing_germ (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (s p : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ v : PrefixSlots p s → Index,
      prefixJet g (s + 2) (baseSlots s) p y v -
        prefixJet g (s + 2) (reverseBaseSlots s) p y v =
          ((routesWithEquiv p).map (fun c => routedAction g c s y v)).sum := by
  have hBase := covariantPrefix_germ_congr (connection g (ordinaryMetricInverse g))
    (difference_base_germ g x hg hdet hSym s) p
  have hDiff := prefix_difference_germ g x hg hdet s p
  have hRoutes := covariantPrefix_routing_germ g x hg hdet hSym s p
  filter_upwards [hBase, hDiff, hRoutes] with y hyBase hyDiff hyRoutes
  intro v
  exact (hyDiff v).symm.trans ((hyBase v).trans (hyRoutes v))

end ProjectiveTwistorEinsteinGerms.ActualCovariantPrefixCommutator


namespace ProjectiveTwistorEinsteinGerms.ActualPointMarkedCorrectionEvaluation

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open ActualFullRiemannJets ActualCovariantJetBilinearRecursion
open ActualCertifiedPrefixRouting ActualFiniteSlotFrameNaturality
open ActualPointMarkedBilinearAction ActualPointMarkedScalarProjection
open OrderedCurvature OrderedQuadraticRouting
open scoped BigOperators

private theorem transform_list_sum {ι τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Index → Point) (L : List ι) (T : ι → (τ → Index) → ℂ) (v : τ → Index) :
    transform A (fun w => (L.map (fun c => T c w)).sum) v =
      (L.map (fun c => transform A (T c) v)).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, transform, mul_zero, Finset.sum_const_zero]
  | cons c L ih =>
      simp only [List.map_cons, List.sum_cons, transform, mul_add, Finset.sum_add_distrib] at ih ⊢
      rw [ih]

private theorem list_sum_sub {ι : Type*} (L : List ι) (F G : ι → ℂ) :
    (L.map (fun c => F c - G c)).sum = (L.map F).sum - (L.map G).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, sub_self]
  | cons c L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_neg {ι : Type*} (L : List ι) (F : ι → ℂ) :
    (L.map (fun c => -F c)).sum = -(L.map F).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, neg_zero]
  | cons c L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_finite {ι κ : Type*} [Fintype κ]
    (L : List ι) (F : ι → κ → ℂ) :
    (L.map (fun c => ∑ k : κ, F c k)).sum =
      ∑ k : κ, (L.map (fun c => F c k)).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons c L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem list_sum_const_mul {ι : Type*} (L : List ι) (a : ℂ) (F : ι → ℂ) :
    (L.map (fun c => a * F c)).sum = a * (L.map F).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, mul_zero]
  | cons c L ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem evaluate_list_sum {ι : Type*} (Φ : RawFamily) (L : List ι)
    (P : ι → Poly) :
    evaluate Φ ((L.map P).sum) = (L.map (fun c => evaluate Φ (P c))).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil, map_zero]
  | cons c L ih => simp only [List.map_cons, List.sum_cons, map_add, ih]

private theorem evaluate_const (Φ : RawFamily) (a : ℂ) :
    evaluate Φ (MvPolynomial.C a) = a := by
  simp only [evaluate, MvPolynomial.aeval_C]
  rfl

/-- The evaluated summand for ONE ordered left/right word pair. The two
negative sums and e,d order are precisely the original slotAction convention. -/
private def wordTerm (Φ : RawFamily) (suf : List Index) (a b : Index)
    (q : Fin 4 → Index) (lr : List Index × List Index) : ℂ :=
  -(∑ i : Fin suf.length, ∑ e : Index, ∑ d : Index, metricInverse e d *
      (Φ lr.1 a b (suf.get i) d *
        Φ (lr.2 ++ suf.set i e) (q 0) (q 1) (q 2) (q 3))) -
    ∑ k : Fin 4, ∑ e : Index, ∑ d : Index, metricInverse e d *
      (Φ lr.1 a b (q k) d *
        Φ (lr.2 ++ suf) ((Function.update q k e) 0) ((Function.update q k e) 1)
          ((Function.update q k e) 2) ((Function.update q k e) 3))

private theorem evaluate_routes (Φ : RawFamily) (p : ℕ) (u : Fin p → Index)
    (suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    evaluate Φ (correction (List.ofFn u) suf a b q) =
      ((routes p).map (fun lr => wordTerm Φ suf a b q (routeWords u lr))).sum := by
  rw [correction_routes]
  simp only [map_sub, map_neg, map_sum, map_mul, evaluate_const,
    evaluate_list_sum, evaluate_symbol]
  symm
  simp only [wordTerm, routeWords, list_sum_sub, list_sum_neg,
    list_sum_finite, list_sum_const_mul]
  rfl

private theorem ofFn_update (n : ℕ) : ∀ (v : Fin n → Index) (i : Fin n) (e : Index),
    List.ofFn (Function.update v i e) = (List.ofFn v).set i e := by
  induction n with
  | zero => intro v i e; exact Fin.elim0 i
  | succ n ih =>
      intro v i e
      let t : Fin n → Index := fun j => v j.succ
      have hv : v = Fin.cons (v 0) t := by
        funext k
        exact Fin.cases rfl (fun j => rfl) k
      rw [hv]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.update_cons_zero, List.ofFn_cons, List.ofFn_cons]
        rfl
      · rw [← Fin.cons_update, List.ofFn_cons, List.ofFn_cons, ih]
        rfl

private theorem update_sum_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : α → Index) (v : β → Index) (i : α) (e : Index) :
    Function.update (Sum.elim u v) (.inl i) e = Sum.elim (Function.update u i e) v := by
  funext k
  cases k with
  | inl j => by_cases h : j = i <;> simp [Function.update, h]
  | inr j => simp [Function.update]

private theorem update_sum_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (u : α → Index) (v : β → Index) (i : β) (e : Index) :
    Function.update (Sum.elim u v) (.inr i) e = Sum.elim u (Function.update v i e) := by
  funext k
  cases k with
  | inl j => simp [Function.update]
  | inr j => by_cases h : j = i <;> simp [Function.update, h]

private theorem native_assignment_equiv (r s : ℕ)
    (v : (Fin r ⊕ Slots s) → Index) :
    nativeAssignment r s v = fun k => v ((rightSlots r s).symm k) := by
  funext k
  obtain ⟨j, rfl⟩ := (rightSlots r s).surjective k
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl i =>
      change Fin.append (fun i => v (.inl i))
        (fun j => v (.inr (.inl j))) (Fin.castAdd s i) = v (.inl i)
      exact Fin.append_left _ _ i
  | inr j =>
      cases j with
      | inl j =>
          change Fin.append (fun i => v (.inl i))
            (fun j => v (.inr (.inl j))) (Fin.natAdd r j) = v (.inr (.inl j))
          exact Fin.append_right _ _ j
      | inr k => rfl

private theorem transform_rightJet (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (x : Point) (r s : ℕ) (v : (Fin r ⊕ Slots s) → Index) :
    transform (fun a => E (Pi.single a (1 : ℂ))) (rightJet g r s x) v =
      transform (fun a => E (Pi.single a (1 : ℂ))) (riemannJet g (r + s) x)
        (nativeAssignment r s v) := by
  unfold rightJet
  simp_rw [native_assignment_equiv]
  exact transform_reindex (rightSlots r s).symm
    (fun a => E (Pi.single a (1 : ℂ))) (riemannJet g (r + s) x) v

private theorem framed_word (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (x : Point) (n : ℕ) (v : Fin n → Index) (q : Fin 4 → Index) :
    transform (fun a => E (Pi.single a (1 : ℂ))) (riemannJet g n x) (Sum.elim v q) =
      framedFamily E (riemannJet g) x (List.ofFn v) (q 0) (q 1) (q 2) (q 3) := by
  have hq : ![q 0, q 1, q 2, q 3] = q := by funext k; fin_cases k <;> rfl
  simp only [framedFamily, TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor,
    ActualFiniteSlotFrameNaturality.transform, FrameContraction.transform, hq]

private theorem framed_right_word (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (x : Point) (r s : ℕ) (u : Fin r → Index) (v : Fin s → Index) (q : Fin 4 → Index) :
    transform (fun a => E (Pi.single a (1 : ℂ))) (rightJet g r s x)
        (Sum.elim u (Sum.elim v q)) =
      framedFamily E (riemannJet g) x (List.ofFn u ++ List.ofFn v)
        (q 0) (q 1) (q 2) (q 3) := by
  rw [transform_rightJet]
  change transform _ (riemannJet g (r + s) x) (Sum.elim (Fin.append u v) q) = _
  rw [framed_word, List.ofFn_fin_append]

private theorem framed_actionJet (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (l r s : ℕ) (u : Fin l → Index) (v : Fin r → Index) (suf : Fin s → Index)
    (a b : Index) (q : Fin 4 → Index) :
    transform (fun i => E (Pi.single i (1 : ℂ))) (actionJet g l r s x)
        (Sum.elim u (Sum.elim v (Sum.elim ![a, b] (Sum.elim suf q)))) =
      wordTerm (framedFamily E (riemannJet g) x) (List.ofFn suf) a b q
        (List.ofFn u, List.ofFn v) := by
  have hB := actual_bilinear_action_point_naturality g x E hGram
    (riemannJet g l) (rightJet g r s)
    (Sum.elim u (Sum.elim v (Sum.elim ![a, b] (Sum.elim suf q))))
  change transform _ (ActualCovariantBilinearAction.bilinearAction g
      (riemannJet g l) (rightJet g r s) x) _ = _
  rw [hB]
  unfold wordTerm
  have hLen : (List.ofFn suf).length = s := List.length_ofFn
  have hCast {m n : ℕ} (hm : m = n) (hn : n = m) (j : Fin m) :
      Fin.cast hn (Fin.cast hm j) = j := by apply Fin.ext; rfl
  have h40 (A B C D : Index) : (![A, B, C, D] : Fin 4 → Index) 0 = A := rfl
  have h41 (A B C D : Index) : (![A, B, C, D] : Fin 4 → Index) 1 = B := rfl
  have h42 (A B C D : Index) : (![A, B, C, D] : Fin 4 → Index) 2 = C := rfl
  have h43 (A B C D : Index) : (![A, B, C, D] : Fin 4 → Index) 3 = D := rfl
  have h20 (A B : Index) : (![A, B] : Fin 2 → Index) 0 = A := rfl
  have h21 (A B : Index) : (![A, B] : Fin 2 → Index) 1 = B := rfl
  rw [← (finCongr hLen).symm.sum_comp]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    update_sum_left, update_sum_right, framed_word, framed_right_word,
    List.get_ofFn, finCongr_symm_apply, ofFn_update, hCast, Fin.val_cast,
    h40, h41, h42, h43, h20, h21]; ring

private theorem framed_routedAction {p : ℕ} (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (c : Route p) (s : ℕ) (u : Fin p → Index) (suf : Fin s → Index)
    (a b : Index) (q : Fin 4 → Index) :
    transform (fun i => E (Pi.single i (1 : ℂ))) (routedAction g c s x)
        (Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))) =
      wordTerm (framedFamily E (riemannJet g) x) (List.ofFn suf) a b q
        (List.ofFn (fun i => u (c.2.2.symm (.inl i))),
         List.ofFn (fun j => u (c.2.2.symm (.inr j)))) := by
  let z : PrefixSlots p s → Index := Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))
  have hSlots : (fun k => z (outputSlots c s k)) =
      Sum.elim (fun i => u (c.2.2.symm (.inl i)))
        (Sum.elim (fun j => u (c.2.2.symm (.inr j)))
          (Sum.elim ![a, b] (Sum.elim suf q))) := by
    funext k
    cases k with
    | inl i => rfl
    | inr k =>
        cases k with
        | inl j => rfl
        | inr k => rfl
  calc
    _ = transform (fun i => E (Pi.single i (1 : ℂ))) (actionJet g c.1 c.2.1 s x)
        (fun k => z (outputSlots c s k)) :=
      transform_reindex (outputSlots c s) (fun i => E (Pi.single i (1 : ℂ)))
        (actionJet g c.1 c.2.1 s x) z
    _ = _ := by
      rw [hSlots]
      exact framed_actionJet g x E hGram c.1 c.2.1 s _ _ suf a b q

private theorem route_words {p : ℕ} (c : Route p) (u : Fin p → Index) :
    (List.ofFn (fun i => u (c.2.2.symm (.inl i))),
     List.ofFn (fun j => u (c.2.2.symm (.inr j)))) = routeWords u (positions c) := by
  simp only [routeWords, positions, List.map_ofFn, Function.comp_def]

/-- The SAME transformed certified K list, preserving every positional
multiplicity and both original negative slot sums, evaluates EXACTLY to the
original correction polynomial in the SAME framed FULL Riemann RawFamily.
No analytic, Einstein, parallel-frame, or desired-evaluation premise. -/
theorem certified_route_sum_eq_correction (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (p s : ℕ) (u : Fin p → Index) (suf : Fin s → Index)
    (a b : Index) (q : Fin 4 → Index) :
    transform (fun i => E (Pi.single i (1 : ℂ)))
      (fun z => ((routesWithEquiv p).map (fun c => routedAction g c s x z)).sum)
      (Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))) =
      evaluate (framedFamily E (riemannJet g) x)
        (correction (List.ofFn u) (List.ofFn suf) a b q) := by
  let Φ : RawFamily := framedFamily E (riemannJet g) x
  let B : Route p → ℂ := fun c => wordTerm Φ (List.ofFn suf) a b q
    (List.ofFn (fun i => u (c.2.2.symm (.inl i))),
     List.ofFn (fun j => u (c.2.2.symm (.inr j))))
  calc
    _ = ((routesWithEquiv p).map (fun c =>
        transform (fun i => E (Pi.single i (1 : ℂ))) (routedAction g c s x)
          (Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))))).sum :=
      transform_list_sum _ (routesWithEquiv p) (fun c => routedAction g c s x) _
    _ = ((routesWithEquiv p).map B).sum := by
      apply congrArg (fun f : Route p → ℂ => ((routesWithEquiv p).map f).sum)
      funext c
      exact framed_routedAction g x E hGram c s u suf a b q
    _ = ((routes p).map (fun lr => wordTerm Φ (List.ofFn suf) a b q
        (routeWords u lr))).sum := by
      rw [← positions_routesWithEquiv p, List.map_map]
      apply congrArg (fun f : Route p → ℂ => ((routesWithEquiv p).map f).sum)
      funext c
      exact congrArg (wordTerm Φ (List.ofFn suf) a b q) (route_words c u)
    _ = _ := (evaluate_routes Φ p u (List.ofFn suf) a b q).symm

end ProjectiveTwistorEinsteinGerms.ActualPointMarkedCorrectionEvaluation


namespace ProjectiveTwistorEinsteinGerms.ActualPointMarkedNativeCommutator

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets OrderedCurvature
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open ActualCovariantJetBilinearRecursion ActualCertifiedPrefixRouting
open ActualCovariantPrefixCommutator ActualFiniteSlotFrameNaturality
open ActualPointMarkedScalarProjection ActualPointMarkedCorrectionEvaluation
open scoped BigOperators Topology
open Filter

/-- The SAME actual full Riemann tensors transformed in EVERY slot by one
constant point E. No fresh family, Weyl substitution, or full spin label. -/
def actualFamily (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point) :
    TensorCurvature.Family := fun r => TensorCurvature.tensor (r := r)
  (fun (v : Fin r → Index) (a b c d : Index) =>
    FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
      (riemannJet g r x) (Sum.elim v ![a, b, c, d]))

private def totalSlots {τ : Type*} (p n : ℕ) (e : τ ≃ Slots n) :
    Slots (p + n) ≃ (Fin p ⊕ τ) :=
  (rightSlots p n).symm.trans (Equiv.sumCongr (Equiv.refl (Fin p)) e.symm)

private theorem native_assignment_equiv (p n : ℕ)
    (v : (Fin p ⊕ Slots n) → Index) :
    nativeAssignment p n v = fun k => v ((rightSlots p n).symm k) := by
  funext k
  obtain ⟨j, rfl⟩ := (rightSlots p n).surjective k
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl i =>
      change Fin.append (fun i => v (.inl i))
        (fun j => v (.inr (.inl j))) (Fin.castAdd n i) = v (.inl i)
      exact Fin.append_left _ _ i
  | inr j => cases j with
    | inl j =>
        change Fin.append (fun i => v (.inl i))
          (fun j => v (.inr (.inl j))) (Fin.natAdd p j) = v (.inr (.inl j))
        exact Fin.append_right _ _ j
    | inr k => rfl

private theorem total_assignment {τ : Type*} (p n : ℕ) (e : τ ≃ Slots n)
    (v : (Fin p ⊕ τ) → Index) :
    (fun k => v (totalSlots p n e k)) =
      nativeAssignment p n
        (Sum.elim (fun i => v (.inl i)) (fun k => v (.inr (e.symm k)))) := by
  rw [native_assignment_equiv]
  funext k
  change v ((Equiv.sumCongr (Equiv.refl (Fin p)) e.symm)
      ((rightSlots p n).symm k)) =
    Sum.elim (fun i => v (.inl i)) (fun k => v (.inr (e.symm k)))
      ((rightSlots p n).symm k)
  cases (rightSlots p n).symm k <;> rfl

private theorem prefixJet_reindex {τ : Type*} [Fintype τ] [DecidableEq τ]
    (g : MetricField) (p n : ℕ) (e : τ ≃ Slots n) (x : Point) :
    prefixJet g n e p x = fun v =>
      riemannJet g (p + n) x (fun k => v (totalSlots p n e k)) := by
  funext v
  change riemannJet g (p + n) x _ = _
  exact congrArg (riemannJet g (p + n) x) (total_assignment p n e v).symm

private theorem transform_prefixJet {τ : Type*} [Fintype τ] [DecidableEq τ]
    (g : MetricField) (p n : ℕ) (e : τ ≃ Slots n) (x : Point)
    (A : Index → Point) (v : (Fin p ⊕ τ) → Index) :
    transform A (prefixJet g n e p x) v =
      transform A (riemannJet g (p + n) x)
        (nativeAssignment p n
          (Sum.elim (fun i => v (.inl i)) (fun k => v (.inr (e.symm k))))) := by
  calc
    _ = transform A (riemannJet g (p + n) x) (fun k => v (totalSlots p n e k)) := by
      rw [prefixJet_reindex]
      exact transform_reindex (totalSlots p n e) A (riemannJet g (p + n) x) v
    _ = _ := congrArg (transform A (riemannJet g (p + n) x)) (total_assignment p n e v)

private theorem transform_sub {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Index → Point) (F H : (τ → Index) → ℂ) (v : τ → Index) :
    transform A (fun z => F z - H z) v = transform A F v - transform A H v := by
  simp only [transform, mul_sub, Finset.sum_sub_distrib]

private theorem placed_tuples (s : ℕ) (suf : Fin s → Index)
    (a b : Index) (q : Fin 4 → Index) :
    ((fun k => (Sum.elim ![a, b] (Sum.elim suf q)) ((baseSlots s).symm k)) =
      Sum.elim (Fin.cons a (Fin.cons b suf)) q) ∧
    ((fun k => (Sum.elim ![a, b] (Sum.elim suf q)) ((reverseBaseSlots s).symm k)) =
      Sum.elim (Fin.cons b (Fin.cons a suf)) q) := by
  constructor
  · funext k
    cases k with
    | inl i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    | inr k => rfl
  · funext k
    cases k with
    | inl i =>
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
    | inr k => rfl

private theorem framed_word (g : MetricField) (E : Point ≃ₗ[ℂ] Point)
    (x : Point) (n : ℕ) (v : Fin n → Index) (q : Fin 4 → Index) :
    transform (fun i => E (Pi.single i (1 : ℂ))) (riemannJet g n x) (Sum.elim v q) =
      framedFamily E (riemannJet g) x (List.ofFn v) (q 0) (q 1) (q 2) (q 3) := by
  have hq : ![q 0, q 1, q 2, q 3] = q := by funext k; fin_cases k <;> rfl
  simp only [framedFamily, TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor,
    ActualFiniteSlotFrameNaturality.transform, FrameContraction.transform, hq]

private theorem transformed_prefix_words (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point) (p s : ℕ) (u : Fin p → Index) (suf : Fin s → Index)
    (a b : Index) (q : Fin 4 → Index) :
    (transform (fun i => E (Pi.single i (1 : ℂ)))
        (prefixJet g (s + 2) (baseSlots s) p x)
        (Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))) =
      framedFamily E (riemannJet g) x (List.ofFn u ++ (a :: b :: List.ofFn suf))
        (q 0) (q 1) (q 2) (q 3)) ∧
    (transform (fun i => E (Pi.single i (1 : ℂ)))
        (prefixJet g (s + 2) (reverseBaseSlots s) p x)
        (Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))) =
      framedFamily E (riemannJet g) x (List.ofFn u ++ (b :: a :: List.ofFn suf))
        (q 0) (q 1) (q 2) (q 3)) := by
  constructor
  · rw [transform_prefixJet]
    change transform _ (riemannJet g (p + (s + 2)) x)
      (nativeAssignment p (s + 2) (Sum.elim u
        (fun k => (Sum.elim ![a, b] (Sum.elim suf q)) ((baseSlots s).symm k)))) = _
    rw [(placed_tuples s suf a b q).1]
    change transform _ (riemannJet g (p + (s + 2)) x)
      (Sum.elim (Fin.append u (Fin.cons a (Fin.cons b suf))) q) = _
    rw [framed_word, List.ofFn_fin_append, List.ofFn_cons, List.ofFn_cons]
  · rw [transform_prefixJet]
    change transform _ (riemannJet g (p + (s + 2)) x)
      (nativeAssignment p (s + 2) (Sum.elim u
        (fun k => (Sum.elim ![a, b] (Sum.elim suf q)) ((reverseBaseSlots s).symm k)))) = _
    rw [(placed_tuples s suf a b q).2]
    change transform _ (riemannJet g (p + (s + 2)) x)
      (Sum.elim (Fin.append u (Fin.cons b (Fin.cons a suf))) q) = _
    rw [framed_word, List.ofFn_fin_append, List.ofFn_cons, List.ofFn_cons]

/-- Same actual framed FULL Riemann RawFamily, same ORIGINAL correction,
ALL finite prefix/suffix directions. The genuine point Gram supplies detunit. -/
theorem actual_marked_commutator_ofFn (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric)
    (p s : ℕ) (u : Fin p → Index) (suf : Fin s → Index)
    (a b : Index) (q : Fin 4 → Index) :
    framedFamily E (riemannJet g) x (List.ofFn u ++ (a :: b :: List.ofFn suf))
        (q 0) (q 1) (q 2) (q 3) -
      framedFamily E (riemannJet g) x (List.ofFn u ++ (b :: a :: List.ofFn suf))
        (q 0) (q 1) (q 2) (q 3) =
      evaluate (framedFamily E (riemannJet g) x)
        (correction (List.ofFn u) (List.ofFn suf) a b q) := by
  have hdet : (g x).det ≠ 0 :=
    (ActualPointMarkedContraction.ordinary_inverse_of_point_gram g x E hGram).2.1
  have hGerm : ∀ᶠ y in 𝓝 x, ∀ v : PrefixSlots p s → Index,
      prefixJet g (s + 2) (baseSlots s) p y v -
        prefixJet g (s + 2) (reverseBaseSlots s) p y v =
          ((routesWithEquiv p).map (fun c => routedAction g c s y v)).sum :=
    actual_prefix_commutator_routing_germ g x hg hdet hSym s p
  have hAt : ∀ v : PrefixSlots p s → Index,
      prefixJet g (s + 2) (baseSlots s) p x v -
        prefixJet g (s + 2) (reverseBaseSlots s) p x v =
          ((routesWithEquiv p).map (fun c => routedAction g c s x v)).sum :=
    hGerm.self_of_nhds
  let z : PrefixSlots p s → Index := Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))
  have hField : (fun v => prefixJet g (s + 2) (baseSlots s) p x v -
      prefixJet g (s + 2) (reverseBaseSlots s) p x v) =
      (fun v => ((routesWithEquiv p).map (fun c => routedAction g c s x v)).sum) :=
    funext hAt
  have hTr := congrArg (fun T : (PrefixSlots p s → Index) → ℂ =>
    transform (fun i => E (Pi.single i (1 : ℂ))) T z) hField
  rw [transform_sub] at hTr
  have hWords := transformed_prefix_words g x E p s u suf a b q
  change transform _ _ (Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))) -
    transform _ _ (Sum.elim u (Sum.elim ![a, b] (Sum.elim suf q))) = _ at hTr
  rw [hWords.1, hWords.2] at hTr
  exact hTr.trans (certified_route_sum_eq_correction g x E hGram p s u suf a b q)

/-- Arbitrary ORDERED lists, with no length bound or direction-distinctness
hypothesis. This is exactly the original RawFamily CommutatorIdentities. -/
theorem actual_marked_raw_commutators (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric) :
    CommutatorIdentities (framedFamily E (riemannJet g) x) := by
  intro r pre suf a b q _hr
  simpa only [List.ofFn_get] using
    actual_marked_commutator_ofFn g x E hg hSym hGram pre.length suf.length pre.get suf.get a b q

private theorem familyOfRaw_framed (g : MetricField) (x : Point) (E : Point ≃ₗ[ℂ] Point) :
    TensorCurvature.familyOfRaw (framedFamily E (riemannJet g) x) = actualFamily g x E := by
  change TensorCurvature.familyOfRaw (TensorCurvature.rawOfFamily (actualFamily g x E)) = _
  exact TensorCurvature.familyOfRaw_rawOfFamily _

/-- Whole-vector block commutator, obtained through the ORIGINAL basis
iff. The family remains the same full-slot transformed actual Riemann family. -/
theorem actual_marked_nativeCommutator (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric) (p s : ℕ) :
    TensorCurvature.NativeCommutator (actualFamily g x E) p s := by
  have h := (TensorCurvature.nativeCommutator_family_iff
    (framedFamily E (riemannJet g) x) p s).mpr
      (actual_marked_commutator_ofFn g x E hg hSym hGram p s)
  rw [familyOfRaw_framed] at h
  exact h

/-- The original all-order NativeCommutatorAt, using the ORIGINAL family/raw
iff, not an alternative commutator predicate. -/
theorem actual_marked_nativeCommutatorAt (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric) (r : ℕ) :
    TensorCurvature.NativeCommutatorAt r (actualFamily g x E) := by
  have h := (TensorCurvature.familyCommutator_iff (framedFamily E (riemannJet g) x) r).mpr
    (actual_marked_raw_commutators g x E hg hSym hGram r)
  rw [familyOfRaw_framed] at h
  exact h

/-- Nonlinear NativeFiniteCompletion for the SAME actual family, under the
legitimate SAME complex Einstein germ. It is NOT individual NativeCompatible:
Ricci remains the original Lambda*eta at r=0 and no derivative permutation is
asserted. No scalar-zero, parallel frame, normal-coordinate or extra witness. -/
theorem actual_marked_nativeFiniteCompletion (g : MetricField) (x : Point)
    (E : Point ≃ₗ[ℂ] Point) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g x *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric) (N : ℕ) :
    TensorCurvature.NativeFiniteCompletion N Λ (actualFamily g x E) := by
  have hdet : (g x).det ≠ 0 :=
    (ActualPointMarkedContraction.ordinary_inverse_of_point_gram g x E hGram).2.1
  intro r _hr
  have hSymmetries : TensorCurvature.NativeAlgebraic (actualFamily g x E r) ∧
      TensorCurvature.nativeInnermost r (actualFamily g x E r) := by
    simpa only [actualFamily] using!
      ActualPointMarkedNativeSymmetries.actual_marked_native_symmetries g x E hg hdet hSym r
  have hRicci : TensorCurvature.ricciContraction (actualFamily g x E r) =
      TensorCurvature.ricciTarget r Λ := by
    simpa only [actualFamily] using!
      ActualPointMarkedContraction.actual_marked_ricciTarget g x E Λ hg hSym hEin hGram r
  exact { algebraic := hSymmetries.1
          ricci := hRicci
          bianchi := hSymmetries.2
          commutator := actual_marked_nativeCommutatorAt g x E hg hSym hGram r }

end ProjectiveTwistorEinsteinGerms.ActualPointMarkedNativeCommutator


/- Original record algebra prerequisites; fixed source candidates, awaiting kernel audit. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalCandidateAffineCurrentInput

open FixedTangent Spinor OrderZeroCurvature HighestCurvature OrderedCurvature
open FiniteCurvature

private def inputRows (r : ℕ) (U : FreePlus ℂ r) (V : FreeMinus ℂ r) : Row r → ℂ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl _))) => 0
  | .inr (.inr (.inr (.inr (t, k)))) =>
      if t != 0 then mixedComponent ℂ r (r + 4) k.2 k.1 V
      else mixedComponent ℂ (r + 4) r k.1 k.2 U

/-- The existing homogeneous inverse has zero non-projection rows. In
particular its ordered commutator rows vanish by ACTUAL derivative symmetry. -/
private theorem coefficientMap_ofInputs (r : ℕ) (U : FreePlus ℂ r)
    (V : FreeMinus ℂ r) :
    coefficientMap r (ofInputs U V) = inputRows r U V := by
  classical
  let J : Jet r := ofInputs U V
  have hJ : Compatible J := ofInputs_compatible U V
  funext row
  rcases row with ⟨t, v, q⟩ | row
  · fin_cases t
    · change J v (q 1) (q 0) (q 2) (q 3) + J v (q 0) (q 1) (q 2) (q 3) = 0
      rw [(hJ.algebraic v).first_swap, neg_add_cancel]
    · change J v (q 0) (q 1) (q 3) (q 2) + J v (q 0) (q 1) (q 2) (q 3) = 0
      rw [(hJ.algebraic v).last_swap, neg_add_cancel]
    · change J v (q 2) (q 3) (q 0) (q 1) - J v (q 0) (q 1) (q 2) (q 3) = 0
      rw [(hJ.algebraic v).pair_swap, sub_self]
    · change J v (q 0) (q 1) (q 2) (q 3) + J v (q 1) (q 2) (q 0) (q 3) +
          J v (q 2) (q 0) (q 1) (q 3) = 0
      exact (hJ.algebraic v).bianchi _ _ _ _
  rcases row with ⟨v, b, c⟩ | row
  · change coefficientMap r J (.inr (.inl (v, b, c))) = 0
    rw [coefficientMap_ricci]
    exact hJ.ricci_zero v b c
  rcases row with ⟨i, v, q⟩ | row
  · change J (Function.update v i.val (q 0)) (q 1) (q 2) (q 3) (q 4) +
        J (Function.update v i.val (q 1)) (q 2) (q 0) (q 3) (q 4) +
        J (Function.update v i.val (q 2)) (q 0) (q 1) (q 3) (q 4) = 0
    exact hJ.bianchi i.val v (q 0) (q 1) (q 2) (q 3) (q 4)
  rcases row with ⟨_ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · change wordCoordinate (List.ofFn pre ++ a :: b :: List.ofFn suf) q J -
        wordCoordinate (List.ofFn pre ++ b :: a :: List.ofFn suf) q J = 0
    rw [wordCoordinate_apply, wordCoordinate_apply]
    apply sub_eq_zero.mpr
    have hp : (List.ofFn pre ++ a :: b :: List.ofFn suf).Perm
        (List.ofFn pre ++ b :: a :: List.ofFn suf) :=
      ((List.Perm.swap a b (List.ofFn suf)).append_left (List.ofFn pre)).symm
    exact congrArg (fun T : Tensor => T (q 0) (q 1) (q 2) (q 3)) (liftTop_perm hJ hp)
  · fin_cases t
    · change coefficientMap r (ofInputs U V) (.inr (.inr (.inr (.inr (0, k))))) = _
      rw [coefficientMap_projection_plus, plusInput_ofInputs]
      rfl
    · change coefficientMap r (ofInputs U V) (.inr (.inr (.inr (.inr (1, k))))) = _
      rw [coefficientMap_projection_minus, minusInput_ofInputs]
      rfl

private theorem rightHandSide_add_inputs (r : ℕ) (Λ : ℂ) (F : RawFamily)
    (U A : FreePlus ℂ r) (V B : FreeMinus ℂ r) :
    rightHandSide r Λ F (U + A) (V + B) =
      rightHandSide r Λ F U V + inputRows r A B := by
  funext row
  rcases row with ar | row
  · simp only [rightHandSide, inputRows, Pi.add_apply, add_zero]
  rcases row with ⟨v, b, c⟩ | row
  · simp only [rightHandSide, inputRows, Pi.add_apply, add_zero]
  rcases row with br | row
  · simp only [rightHandSide, inputRows, Pi.add_apply, add_zero]
  rcases row with cr | ⟨t, k⟩
  · rcases cr with ⟨ps, pre, suf, a, b, q⟩
    simp only [rightHandSide, inputRows, Pi.add_apply, add_zero]
  · simp only [rightHandSide, inputRows, Pi.add_apply]
    split_ifs <;> simp only [map_add] <;> ring

/-- EXACT affine dependence of the original left-inverse candidate on the
current source inputs, even when its lower data have not been proved consistent. -/
theorem affineCandidate_add_inputs (r : ℕ) (Λ : ℂ) (F : RawFamily)
    (U A : FreePlus ℂ r) (V B : FreeMinus ℂ r) :
    affineCandidate r Λ F (U + A) (V + B) =
      affineCandidate r Λ F U V + ofInputs A B := by
  unfold affineCandidate
  rw [rightHandSide_add_inputs, map_add, ← coefficientMap_ofInputs,
    constantLeftInverse_apply]

/-- The actual lower-input remainder; no existence field or alternative
candidate is introduced. At r=0 its numerical Lambda contribution is retained. -/
def lowerRemainder (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) : Jet r :=
  affineCandidate r Λ (candidateStage U Λ r) 0 0

theorem candidateJet_eq_lower_add_inputs (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    candidateJet U Λ r = lowerRemainder U Λ r + ofInputs (U r).1 (U r).2 := by
  change affineCandidate r Λ (candidateStage U Λ r) (U r).1 (U r).2 =
    affineCandidate r Λ (candidateStage U Λ r) 0 0 + ofInputs (U r).1 (U r).2
  simpa only [zero_add] using affineCandidate_add_inputs r Λ (candidateStage U Λ r)
    (0 : FreePlus ℂ r) (U r).1 (0 : FreeMinus ℂ r) (U r).2

/-- Only the STRICT lower input prefix and the same Lambda enter the remainder. -/
theorem lowerRemainder_eq_of_prefix (U V : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (h : ∀ j, j < r → U j = V j) :
    lowerRemainder U Λ r = lowerRemainder V Λ r := by
  unfold lowerRemainder
  rw [candidateStage_eq_of_prefix U V Λ r h]

private theorem kernel_inputs_sub (r : ℕ) (U A : FreePlus ℂ r)
    (V B : FreeMinus ℂ r) :
    ofInputs (U - A) (V - B) = ofInputs U V - ofInputs A B := by
  have h := congrArg (fun W : compatibleSubmodule r => W.val)
    ((inputToKernel r).map_sub (U, V) (A, B))
  change ofInputs (U - A) (V - B) = ofInputs U V - ofInputs A B at h
  exact h

/-- For arbitrary independent current inputs with the SAME lower prefix, the
top difference is precisely the ORIGINAL highest-kernel inverse. -/
theorem candidateJet_sub_of_same_lower (U V : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (h : ∀ j, j < r → U j = V j) :
    candidateJet U Λ r - candidateJet V Λ r =
      ofInputs ((U r).1 - (V r).1) ((U r).2 - (V r).2) := by
  rw [candidateJet_eq_lower_add_inputs U Λ r, candidateJet_eq_lower_add_inputs V Λ r,
    lowerRemainder_eq_of_prefix U V Λ r h, kernel_inputs_sub]
  funext v a b c d
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

private theorem rightHandSide_one (Λ : ℂ) (F : RawFamily)
    (U : FreePlus ℂ 1) (V : FreeMinus ℂ 1) :
    rightHandSide 1 Λ F U V = inputRows 1 U V := by
  funext row
  rcases row with ar | row
  · rfl
  rcases row with ⟨v, b, c⟩ | row
  · simp only [rightHandSide, inputRows, Nat.one_ne_zero, ite_false]
  rcases row with br | row
  · rfl
  rcases row with ⟨ps, _pre, _suf, _a, _b, _q⟩ | ⟨t, k⟩
  · have hh := ps.property
    omega
  · simp only [rightHandSide, inputRows, scalarJet, map_zero, Pi.zero_apply, add_zero]

/-- There is NO lower correction at rank one: its commutator row type is empty,
its Ricci right-hand side and scalarJet vanish, and its source rows are unchanged. -/
theorem affineCandidate_one (Λ : ℂ) (F : RawFamily)
    (U : FreePlus ℂ 1) (V : FreeMinus ℂ 1) :
    affineCandidate 1 Λ F U V = ofInputs U V := by
  change constantLeftInverse 1 (rightHandSide 1 Λ F U V) = ofInputs U V
  rw [rightHandSide_one, ← coefficientMap_ofInputs, constantLeftInverse_apply]

theorem candidateJet_one (U : FreeLists ℂ) (Λ : ℂ) :
    candidateJet U Λ 1 = ofInputs (U 1).1 (U 1).2 :=
  affineCandidate_one Λ (candidateStage U Λ 1) (U 1).1 (U 1).2

theorem lowerRemainder_one (U : FreeLists ℂ) (Λ : ℂ) :
    lowerRemainder U Λ 1 = 0 := by
  change affineCandidate 1 Λ (candidateStage U Λ 1) 0 0 = 0
  rw [affineCandidate_one, ofInputs_zero]

end ProjectiveTwistorEinsteinGerms.OriginalCandidateAffineCurrentInput


namespace ProjectiveTwistorEinsteinGerms.OriginalCandidateConsistencyFromRealWitnesses

open FixedTangent Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open TensorCurvature FiniteCurvature
open scoped BigOperators

/-- A genuine finite source witness first agrees with the actual recursive
candidate, and then supplies its row equations. No row consistency assumption. -/
theorem candidate_rows_of_native_witness (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ)
    (Φ : Family) (hΦ : NativeFiniteCompletion N Λ Φ)
    (hP : ∀ r, r ≤ N → sourceProjection r Λ (rawOfFamily Φ) = U r) :
    ∀ r, r ≤ N → coefficientMap r (candidateJet U Λ r) =
      rightHandSide r Λ (candidateStage U Λ r) (U r).1 (U r).2 := by
  let F : RawFamily := rawOfFamily Φ
  have hF : FiniteCompletion N Λ F := (nativeFinite_iff_raw Φ N Λ).mp hΦ
  have hJ : ∀ r, r ≤ N → atOrderJet r F = candidateJet U Λ r :=
    source_prefix_eq_candidate U Λ N F hF hP
  have hSame : SameThrough N F (candidateRaw U Λ) := by
    intro w hw
    have he : atOrderJet w.length F = atOrderJet w.length (candidateRaw U Λ) :=
      (hJ w.length hw).trans (atOrderJet_candidateRaw U Λ w.length).symm
    have hv := congrFun he w.get
    simpa only [atOrderJet, List.ofFn_get] using hv
  have hCandidate : FiniteCompletion N Λ (candidateRaw U Λ) :=
    finiteCompletion_congr hSame hF
  have hProjection : ∀ r, r ≤ N → sourceProjection r Λ (candidateRaw U Λ) = U r := by
    intro r hr
    calc
      _ = sourceProjection r Λ F := by
        unfold sourceProjection
        rw [atOrderJet_candidateRaw, ← hJ r hr]
      _ = U r := hP r hr
  exact (candidateFinite_iff U Λ N).mpr ⟨hCandidate, hProjection⟩

private def jetBasis (r : ℕ) (v : Fin r → Index) (a b c d : Index) : Jet r := by
  classical
  exact Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ)))))

/-- Finite coordinates of the EXISTING actual coefficientMap, not a new row
system or a supplied polynomiality witness. No matrix is enumerated. -/
private theorem coefficient_coordinates (r : ℕ) (J : Jet r) (row : Row r) :
    coefficientMap r J row =
      ∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
        J v a b c d * coefficientMap r (jetBasis r v a b c d) row := by
  classical
  have hJ : (∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
      J v a b c d • jetBasis r v a b c d) = J := by
    have hApplyIte {A B : Type} (p : Prop) [Decidable p]
        (f g : A → B) (x : A) :
        (if p then f else g) x = if p then f x else g x := by
      by_cases hp : p
      · simp [hp]
      · simp [hp]
    funext w i j k l
    simp [jetBasis, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, hApplyIte, smul_eq_mul]
  calc
    _ = coefficientMap r
        (∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
          J v a b c d • jetBasis r v a b c d) row := by rw [hJ]
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private def polynomialCoefficient (r : ℕ) (J : PolynomialJet r)
    (row : Row r) : RecordPolynomial :=
  ∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
    J v a b c d * MvPolynomial.C (coefficientMap r (jetBasis r v a b c d) row)

private theorem record_const (U : FreeLists ℂ) (Λ c : ℂ) :
    recordEvaluation U Λ (MvPolynomial.C c) = c := by
  simp only [recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

private theorem evaluate_polynomialCoefficient (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (J : PolynomialJet r) (row : Row r) :
    recordEvaluation U Λ (polynomialCoefficient r J row) =
      coefficientMap r (evaluatePolynomialJet U Λ J) row := by
  rw [coefficient_coordinates]
  simp only [polynomialCoefficient, map_sum, map_mul, record_const, evaluatePolynomialJet]

/-- A concrete finite-parameter residual of the ORIGINAL computed row system.
Its Lambda variable and both original chiral records remain independent. -/
private def rowResidual (r : ℕ) (row : Row r) : PrefixPolynomial r :=
  restrictPolynomial r (polynomialCoefficient r (polynomialCandidate r) row -
    polynomialRightHandSide r (polynomialStage r) row)

private theorem evaluate_rowResidual (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (row : Row r) :
    prefixEvaluation U Λ r (rowResidual r row) =
      coefficientMap r (candidateJet U Λ r) row -
        rightHandSide r Λ (candidateStage U Λ r) (U r).1 (U r).2 row := by
  unfold rowResidual
  rw [prefixEvaluation_restrictPolynomial, map_sub, evaluate_polynomialCoefficient,
    evaluate_polynomialCandidate, candidateJet_truncateLists]
  have hR : recordEvaluation (truncateLists U r) Λ
      (polynomialRightHandSide r (polynomialStage r) row) =
      rightHandSide r Λ (candidateStage (truncateLists U r) Λ r)
        (truncateLists U r r).1 (truncateLists U r r).2 row := by
    have he := congrFun (evaluate_polynomialRightHandSide (truncateLists U r) Λ r
      (polynomialStage r)) row
    simpa only [evaluate_polynomialStage] using he
  have hStage : candidateStage (truncateLists U r) Λ r = candidateStage U Λ r :=
    candidateStage_eq_of_prefix (truncateLists U r) U Λ r
      (fun j hj => truncateLists_of_le U r j (Nat.le_of_lt hj))
  rw [hR, hStage, truncateLists_of_le U r r (Nat.le_refl r)]

/-- Real Lorentz finite NATIVE witnesses, NOT candidate consistency, force
every original candidate row for ALL independent complex U/Lambda. Each r uses
only its own finite prefix r; no all-prefix geometric witness is selected. -/
theorem candidate_all_rows_of_real_native_witnesses
    (hWitness : ∀ (N : ℕ) (U : FreeLists ℂ), LorentzRealPrefix N U → ∀ t : ℝ,
      ∃ Φ : Family, NativeFiniteCompletion N (t : ℂ) Φ ∧
        ∀ r, r ≤ N → sourceProjection r (t : ℂ) (rawOfFamily Φ) = U r) :
    ∀ (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ),
      coefficientMap r (candidateJet U Λ r) =
        rightHandSide r Λ (candidateStage U Λ r) (U r).1 (U r).2 := by
  intro U Λ r
  funext row
  have hZero : rowResidual r row = 0 := by
    apply eq_zero_of_original_real_prefix r (rowResidual r row)
    intro V hV t
    obtain ⟨Φ, hΦ, hP⟩ := hWitness r V hV t
    have hRows := candidate_rows_of_native_witness V (t : ℂ) r Φ hΦ hP r (Nat.le_refl r)
    rw [evaluate_rowResidual]
    exact sub_eq_zero.mpr (congrFun hRows row)
  have he := congrArg (prefixEvaluation U Λ r) hZero
  rw [evaluate_rowResidual, map_zero] at he
  exact sub_eq_zero.mp he

/-- The SAME entire computed candidate family is an original nonlinear native
finite completion at every finite N, with its SAME prescribed sourceProjection.
This does not identify individual full jets with the homogeneous kernel. -/
theorem candidate_nativeFinite_of_real_native_witnesses
    (hWitness : ∀ (N : ℕ) (U : FreeLists ℂ), LorentzRealPrefix N U → ∀ t : ℝ,
      ∃ Φ : Family, NativeFiniteCompletion N (t : ℂ) Φ ∧
        ∀ r, r ≤ N → sourceProjection r (t : ℂ) (rawOfFamily Φ) = U r)
    (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) :
    NativeFiniteCompletion N Λ (candidateFamily U Λ) ∧
      ∀ r, r ≤ N → sourceProjection r Λ (candidateRaw U Λ) = U r := by
  apply (candidateNativeFinite_iff U Λ N).mpr
  intro r _hr
  exact candidate_all_rows_of_real_native_witnesses hWitness U Λ r

end ProjectiveTwistorEinsteinGerms.OriginalCandidateConsistencyFromRealWitnesses


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordPolynomialIdentities

open FixedTangent Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open TensorCurvature FiniteCurvature
open scoped BigOperators

/-- Independent ORIGINAL chiral inputs realizing an arbitrary record assignment.
The negative inverse has ranks (r,r+4), so its coordinate pair is flipped back
to the ORIGINAL projection row (t,(a,j)) of ranks (r+4,r). No conjugation. -/
def assignmentLists (x : RecordVariable → ℂ) : FreeLists ℂ := fun r =>
  ((mixedRecordLinearEquiv ℂ (r + 4) r).symm
      (fun k => x (.inr ⟨r, ((0 : Fin 2), (k.1, k.2))⟩)),
    (mixedRecordLinearEquiv ℂ r (r + 4)).symm
      (fun k => x (.inr ⟨r, ((1 : Fin 2), (k.2, k.1))⟩)))

/-- Surjectivity of the ACTUAL original assignment, with computed U and Lambda. -/
theorem recordAssignment_assignmentLists (x : RecordVariable → ℂ) :
    recordAssignment (assignmentLists x) (x (.inl ())) = x := by
  funext z
  rcases z with u | ⟨r, t, a, j⟩
  · cases u
    rfl
  · fin_cases t
    · change mixedComponent ℂ (r + 4) r a j
        ((mixedRecordLinearEquiv ℂ (r + 4) r).symm
          (fun k => x (.inr ⟨r, ((0 : Fin 2), (k.1, k.2))⟩))) =
        x (.inr ⟨r, ((0 : Fin 2), (a, j))⟩)
      exact mixedComponent_inverse ℂ (r + 4) r _ a j
    · change mixedComponent ℂ r (r + 4) j a
        ((mixedRecordLinearEquiv ℂ r (r + 4)).symm
          (fun k => x (.inr ⟨r, ((1 : Fin 2), (k.2, k.1))⟩))) =
        x (.inr ⟨r, ((1 : Fin 2), (a, j))⟩)
      exact mixedComponent_inverse ℂ r (r + 4) _ j a

/-- Original numerical evaluation realizes EVERY unrestricted assignment. -/
theorem recordEvaluation_assignmentLists (x : RecordVariable → ℂ) (p : RecordPolynomial) :
    recordEvaluation (assignmentLists x) (x (.inl ())) p = MvPolynomial.eval x p := by
  simp only [recordEvaluation, recordAssignment_assignmentLists, MvPolynomial.aeval_eq_eval]

/-- Extensionality in the ORIGINAL, unrestricted polynomial algebra. Neither
finite-prefix support nor Lorentz reality is an extra premise. -/
theorem recordEvaluation_ext {p q : RecordPolynomial}
    (h : ∀ (U : FreeLists ℂ) (Λ : ℂ), recordEvaluation U Λ p = recordEvaluation U Λ q) :
    p = q := by
  apply MvPolynomial.funext
  intro x
  calc
    _ = recordEvaluation (assignmentLists x) (x (.inl ())) p :=
      (recordEvaluation_assignmentLists x p).symm
    _ = recordEvaluation (assignmentLists x) (x (.inl ())) q :=
      h (assignmentLists x) (x (.inl ()))
    _ = _ := recordEvaluation_assignmentLists x q

/-- The SAME actual coefficientMap, extended by its finite coordinate basis.
Its public computed body inlines the basis jet, with no private computed helper.
No coefficient matrix is enumerated and no alternative row system is chosen. -/
def coefficientMapPolynomial (r : ℕ) (J : PolynomialJet r) : Row r → RecordPolynomial := by
  classical
  exact fun row => ∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
    J v a b c d * MvPolynomial.C
      (coefficientMap r
        (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ)))))) row)

private theorem coefficient_coordinates (r : ℕ) (J : Jet r) (row : Row r) :
    coefficientMap r J row =
      ∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
        J v a b c d * coefficientMap r
          (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ)))))) row := by
  classical
  have hJ : (∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
      J v a b c d •
        (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ))))))) = J := by
    have hApplyIte {A B : Type} (p : Prop) [Decidable p]
        (f g : A → B) (x : A) :
        (if p then f else g) x = if p then f x else g x := by
      by_cases hp : p
      · simp [hp]
      · simp [hp]
    funext w i j k l
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, hApplyIte, smul_eq_mul]
  calc
    _ = coefficientMap r
        (∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
          J v a b c d •
            (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ))))))) row := by
      rw [hJ]
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem recordEvaluation_C (U : FreeLists ℂ) (Λ c : ℂ) :
    recordEvaluation U Λ (MvPolynomial.C c) = c := by
  simp only [recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

/-- Coefficient extension commutes with actual original evaluation, for EVERY
row, every polynomial Jet and every independent pair of complex free lists. -/
theorem evaluate_coefficientMapPolynomial (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (J : PolynomialJet r) (row : Row r) :
    recordEvaluation U Λ (coefficientMapPolynomial r J row) =
      coefficientMap r (evaluatePolynomialJet U Λ J) row := by
  rw [coefficient_coordinates]
  simp only [coefficientMapPolynomial, map_sum, map_mul, recordEvaluation_C,
    evaluatePolynomialJet]

/-- GENUINE real native witnesses imply an UNRESTRICTED formal identity of
ALL original rows. The only upstream premise is the same genuine finite native
witness interface; candidate consistency, support and H-intertwining are not
assumed. A318's compact theorem is intended to supply this premise. -/
theorem polynomialCandidate_all_rows
    (hWitness : ∀ (N : ℕ) (U : FreeLists ℂ), LorentzRealPrefix N U → ∀ t : ℝ,
      ∃ Φ : Family, NativeFiniteCompletion N (t : ℂ) Φ ∧
        ∀ r, r ≤ N → sourceProjection r (t : ℂ) (rawOfFamily Φ) = U r)
    (r : ℕ) :
    coefficientMapPolynomial r (polynomialCandidate r) =
      polynomialRightHandSide r (polynomialStage r) := by
  funext row
  apply recordEvaluation_ext
  intro U Λ
  rw [evaluate_coefficientMapPolynomial, evaluate_polynomialCandidate]
  have hR := congrFun
    (evaluate_polynomialRightHandSide U Λ r (polynomialStage r)) row
  rw [evaluate_polynomialStage] at hR
  rw [hR]
  exact congrFun
    (OriginalCandidateConsistencyFromRealWitnesses.candidate_all_rows_of_real_native_witnesses
      hWitness U Λ r) row

end ProjectiveTwistorEinsteinGerms.OriginalRecordPolynomialIdentities


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordCoefficientMapDerivation

open FixedTangent Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open TensorCurvature FiniteCurvature OriginalRecordPolynomialIdentities
open scoped BigOperators

/-- Injectivity of the SAME polynomial coefficient map, transported through
actual evaluation and the original numerical coefficientMap_injective. -/
theorem coefficientMapPolynomial_injective (r : ℕ) :
    Function.Injective (coefficientMapPolynomial r) := by
  intro J K hJK
  have hEval (U : FreeLists ℂ) (Λ : ℂ) :
      evaluatePolynomialJet U Λ J = evaluatePolynomialJet U Λ K := by
    apply coefficientMap_injective r
    funext row
    calc
      coefficientMap r (evaluatePolynomialJet U Λ J) row =
          recordEvaluation U Λ (coefficientMapPolynomial r J row) :=
        (evaluate_coefficientMapPolynomial U Λ r J row).symm
      _ = recordEvaluation U Λ (coefficientMapPolynomial r K row) :=
        congrArg (fun P : RecordPolynomial => recordEvaluation U Λ P) (congrFun hJK row)
      _ = coefficientMap r (evaluatePolynomialJet U Λ K) row :=
        evaluate_coefficientMapPolynomial U Λ r K row
  funext v a b c d
  apply recordEvaluation_ext
  intro U Λ
  exact congrFun (congrFun (congrFun (congrFun (congrFun (hEval U Λ) v) a) b) c) d

private theorem derivation_C (D : Derivation ℂ RecordPolynomial RecordPolynomial) (c : ℂ) :
    D (MvPolynomial.C c) = 0 := by
  change D (algebraMap ℂ RecordPolynomial c) = 0
  exact D.map_algebraMap c

private theorem derivation_mul_C (D : Derivation ℂ RecordPolynomial RecordPolynomial)
    (P : RecordPolynomial) (c : ℂ) :
    D (P * MvPolynomial.C c) = D P * MvPolynomial.C c := by
  rw [D.leibniz, derivation_C]
  simp only [smul_eq_mul, mul_zero, zero_add, mul_comm]

/-- EVERY actual complex derivation commutes with the original constant finite
coefficient map. Only the polynomial components are differentiated; the actual
complex coefficient constants are killed by D.map_algebraMap. -/
theorem derivation_coefficientMapPolynomial
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (r : ℕ) (J : PolynomialJet r) :
    (fun row => D (coefficientMapPolynomial r J row)) =
      coefficientMapPolynomial r (fun v a b c d => D (J v a b c d)) := by
  classical
  funext row
  simp only [coefficientMapPolynomial, map_sum, derivation_mul_C]

end ProjectiveTwistorEinsteinGerms.OriginalRecordCoefficientMapDerivation


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordHorizontal

open FixedTangent Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities

/-- The original horizontal generator candidate: Lambda is independently fixed;
the rank-r record generator is the SAME projection row applied to the next
completed polynomial jet with a fresh OUTERMOST direction. No private computed
helper occurs in this public body. All factors are those of coefficientMap. -/
def HRecord (a : Index) : Derivation ℂ RecordPolynomial RecordPolynomial :=
  MvPolynomial.mkDerivation ℂ (fun x => match x with
    | .inl _ => 0
    | .inr ⟨r, q⟩ => coefficientMapPolynomial r
        (fun v => polynomialCandidate (r + 1) (Fin.cons a v))
        (.inr (.inr (.inr (.inr q)))))

/-- Fixes the INDEPENDENT cosmological X variable, not just the coefficient C c. -/
theorem HRecord_cosmologicalVariable (a : Index) :
    HRecord a cosmologicalVariable = 0 := by
  simp only [HRecord, cosmologicalVariable, MvPolynomial.mkDerivation_X]

/-- Exact lookup in the ORIGINAL row coordinates. In particular the minus
factor flip and both factorial averages remain inside the SAME coefficientMap. -/
theorem HRecord_originalRecordVariable (a : Index) (r : ℕ) (q : ProjectionRow r) :
    HRecord a (originalRecordVariable r q) =
      coefficientMapPolynomial r
        (fun v => polynomialCandidate (r + 1) (Fin.cons a v))
        (.inr (.inr (.inr (.inr q)))) := by
  simp only [HRecord, originalRecordVariable, MvPolynomial.mkDerivation_X]

/-- Formal stage agreement at every STRICTLY lower word. Unrestricted original
recordEvaluation_ext is applied, never an inverse of restrictPolynomial. This
uses the computed stage/candidate API only, without candidate consistency. -/
theorem polynomialStage_lower (r : ℕ) (w : List Index) (hw : w.length < r) :
    polynomialStage r w = polynomialCandidate w.length w.get := by
  funext a b c d
  apply recordEvaluation_ext
  intro U Λ
  have hLower : candidateStage U Λ r w = candidateJet U Λ w.length w.get := by
    have h := congrFun (candidateStage_lower U Λ r w.length hw) w.get
    simpa only [atOrderJet, List.ofFn_get] using h
  calc
    _ = candidateStage U Λ r w a b c d := by
      change evaluatePolynomialRaw U Λ (polynomialStage r) w a b c d = _
      exact congrArg (fun F : OrderedCurvature.RawFamily => F w a b c d)
        (evaluate_polynomialStage U Λ r)
    _ = candidateJet U Λ w.length w.get a b c d :=
      congrArg (fun T : OrderZeroCurvature.Tensor => T a b c d) hLower
    _ = _ := by
      change candidateJet U Λ w.length w.get a b c d =
        evaluatePolynomialJet U Λ (polynomialCandidate w.length) w.get a b c d
      exact (congrArg (fun J : HighestCurvature.Jet w.length => J w.get a b c d)
        (evaluate_polynomialCandidate U Λ w.length)).symm

end ProjectiveTwistorEinsteinGerms.OriginalRecordHorizontal


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordBoundedChainRule

open FixedTangent OrderedCurvature FiniteCurvature

theorem substituteRaw_symbol (CF : PolynomialRawFamily)
    (w : List Index) (q : Fin 4 → Index) :
    substituteRaw CF (symbol w q) = CF w (q 0) (q 1) (q 2) (q 3) := by
  simp only [substituteRaw, symbol, MvPolynomial.aeval_X]

/-- Only words of length at most n are used from the generator hypothesis.
The raw derivative PREPENDS a; the new head is retained even at n=0. -/
theorem bounded_substituteRaw_chainrule (CF : PolynomialRawFamily)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (a : Index) (n : ℕ)
    (hGenerator : ∀ (w : List Index), w.length ≤ n → ∀ b c d e : Index,
      D (CF w b c d e) = CF (a :: w) b c d e)
    (P : Poly) (hP : P ∈ bounded n) :
    D (substituteRaw CF P) = substituteRaw CF (derivative a P) := by
  induction hP using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with ⟨x, hx, rfl⟩
    change D (substituteRaw CF (symbol x.derivatives x.slots)) =
      substituteRaw CF (derivative a (symbol x.derivatives x.slots))
    rw [substituteRaw_symbol, derivative_symbol, substituteRaw_symbol]
    exact hGenerator x.derivatives hx (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3)
  | algebraMap c =>
    rw [(substituteRaw CF).commutes, D.map_algebraMap,
      (derivative a).map_algebraMap, map_zero]
  | add p q _hp _hq ihp ihq =>
    simp only [map_add, ihp, ihq]
  | mul p q _hp _hq ihp ihq =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ihp, ihq]

end ProjectiveTwistorEinsteinGerms.OriginalRecordBoundedChainRule


namespace ProjectiveTwistorEinsteinGerms.RawPositiveVerticalMixedBracket

open FixedTangent PlaneWaves OrderedCurvature
open scoped BigOperators

/-- Positive B insertion in EVERY derivative-word position and EVERY one of
four curvature positions. The public computed body uses no private helper. -/
def verticalRaw (B : Point →ₗ[ℂ] Point) : Derivation ℂ Poly Poly :=
  MvPolynomial.mkDerivation ℂ (fun x =>
    (∑ i : Fin x.derivatives.length, ∑ e : Index,
      MvPolynomial.C (B (Pi.single (x.derivatives.get i) (1 : ℂ)) e) *
        symbol (x.derivatives.set i e) x.slots) +
    ∑ k : Fin 4, ∑ e : Index,
      MvPolynomial.C (B (Pi.single (x.slots k) (1 : ℂ)) e) *
        symbol x.derivatives (Function.update x.slots k e))

private def wordTerms (B : Point →ₗ[ℂ] Point) (v : List Index) (q : Fin 4 → Index) : Poly :=
  ∑ i : Fin v.length, ∑ e : Index,
    MvPolynomial.C (B (Pi.single (v.get i) (1 : ℂ)) e) * symbol (v.set i e) q

private def curvatureTerms (B : Point →ₗ[ℂ] Point) (v : List Index)
    (q : Fin 4 → Index) : Poly :=
  ∑ k : Fin 4, ∑ e : Index,
    MvPolynomial.C (B (Pi.single (q k) (1 : ℂ)) e) * symbol v (Function.update q k e)

private theorem vertical_symbol (B : Point →ₗ[ℂ] Point) (v : List Index)
    (q : Fin 4 → Index) :
    verticalRaw B (symbol v q) = wordTerms B v q + curvatureTerms B v q := by
  simp only [verticalRaw, symbol, MvPolynomial.mkDerivation_X, wordTerms, curvatureTerms]

private theorem derivation_C (D : Derivation ℂ Poly Poly) (c : ℂ) :
    D (MvPolynomial.C c) = 0 := by
  change D (algebraMap ℂ Poly c) = 0
  exact D.map_algebraMap c

private theorem derivation_const_mul (D : Derivation ℂ Poly Poly) (c : ℂ) (P : Poly) :
    D (MvPolynomial.C c * P) = MvPolynomial.C c * D P := by
  rw [D.leibniz]
  simp only [derivation_C, smul_eq_mul, mul_zero, add_zero]

private theorem wordTerms_cons (B : Point →ₗ[ℂ] Point) (a : Index)
    (v : List Index) (q : Fin 4 → Index) :
    wordTerms B (a :: v) q =
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * symbol (e :: v) q) +
        derivative a (wordTerms B v q) := by
  have hD : derivative a (wordTerms B v q) =
      ∑ i : Fin v.length, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (v.get i) (1 : ℂ)) e) *
          symbol (a :: v.set i e) q := by
    simp only [wordTerms, map_sum, derivation_const_mul, derivative_symbol]
  calc
    _ = (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * symbol (e :: v) q) +
        ∑ i : Fin v.length, ∑ e : Index,
          MvPolynomial.C (B (Pi.single (v.get i) (1 : ℂ)) e) *
            symbol (a :: v.set i e) q := by
      unfold wordTerms
      change (∑ i : Fin (v.length + 1), ∑ e : Index,
        MvPolynomial.C (B (Pi.single ((a :: v).get i) (1 : ℂ)) e) *
          symbol ((a :: v).set i e) q) = _
      calc
        _ = (∑ e : Index, MvPolynomial.C
              (B (Pi.single ((a :: v).get (0 : Fin (v.length + 1))) (1 : ℂ)) e) *
                symbol ((a :: v).set (0 : Fin (v.length + 1)) e) q) +
            ∑ i : Fin v.length, ∑ e : Index,
              MvPolynomial.C (B (Pi.single ((a :: v).get i.succ) (1 : ℂ)) e) *
                symbol ((a :: v).set i.succ e) q := Fin.sum_univ_succ _
        _ = _ := rfl
    _ = _ := by rw [hD]

private theorem curvatureTerms_cons (B : Point →ₗ[ℂ] Point) (a : Index)
    (v : List Index) (q : Fin 4 → Index) :
    curvatureTerms B (a :: v) q = derivative a (curvatureTerms B v q) := by
  simp only [curvatureTerms, map_sum, derivation_const_mul, derivative_symbol]

private theorem vertical_prepend (B : Point →ₗ[ℂ] Point) (a : Index)
    (v : List Index) (q : Fin 4 → Index) :
    verticalRaw B (symbol (a :: v) q) =
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * symbol (e :: v) q) +
        derivative a (verticalRaw B (symbol v q)) := by
  simp only [vertical_symbol]
  rw [wordTerms_cons, curvatureTerms_cons, map_add]
  ring

private theorem mixed_symbol (B : Point →ₗ[ℂ] Point) (a : Index)
    (v : List Index) (q : Fin 4 → Index) :
    verticalRaw B (derivative a (symbol v q)) -
      derivative a (verticalRaw B (symbol v q)) =
      ∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) *
        derivative e (symbol v q) := by
  rw [derivative_symbol, vertical_prepend]
  simp only [derivative_symbol]
  ring

/-- An actual derivation constructed from two actual derivations. Its product
rule is proved; no bracket/Leibniz witness is a premise. No Lie import is needed. -/
private def commutator (D E : Derivation ℂ Poly Poly) : Derivation ℂ Poly Poly where
  toLinearMap := D.toLinearMap.comp E.toLinearMap - E.toLinearMap.comp D.toLinearMap
  map_one_eq_zero' := by
    change D (E 1) - E (D 1) = 0
    simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
  leibniz' P Q := by
    change D (E (P * Q)) - E (D (P * Q)) =
      P * (D (E Q) - E (D Q)) + Q * (D (E P) - E (D P))
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring

private theorem commutator_apply (D E : Derivation ℂ Poly Poly) (P : Poly) :
    commutator D E P = D (E P) - E (D P) := rfl

private theorem weighted_derivative_apply (c : Index → ℂ) (P : Poly) :
    (∑ e : Index, c e • derivative e) P =
      ∑ e : Index, MvPolynomial.C (c e) * derivative e P := by
  simp only [_root_.sum_apply, Derivation.smul_apply, Algebra.smul_def]
  rfl

/-- Lambda as a coefficient is fixed. This is not yet the independent
RecordPolynomial.cosmologicalVariable clause on a completed record algebra. -/
theorem coefficient_constants_fixed (B : Point →ₗ[ℂ] Point) (a : Index) (Λ : ℂ) :
    verticalRaw B (MvPolynomial.C Λ) = 0 ∧ derivative a (MvPolynomial.C Λ) = 0 :=
  ⟨derivation_C _ _, derivation_C _ _⟩

/-- The original POSITIVE changed-frame mixed bracket on the SAME raw Poly.
All derivative and curvature slots are inserted; the fresh head term has +1.
No HH/VV/Einstein/completion/record-ideal assertion is part of this theorem. -/
theorem verticalRaw_horizontal (B : Point →ₗ[ℂ] Point) (a : Index) (P : Poly) :
    verticalRaw B (derivative a P) - derivative a (verticalRaw B P) =
      ∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * derivative e P := by
  have hDer : commutator (verticalRaw B) (derivative a) =
      ∑ e : Index, B (Pi.single a (1 : ℂ)) e • derivative e := by
    apply MvPolynomial.derivation_ext
    intro x
    change commutator (verticalRaw B) (derivative a) (symbol x.derivatives x.slots) = _
    rw [commutator_apply, weighted_derivative_apply]
    exact mixed_symbol B a x.derivatives x.slots
  calc
    _ = commutator (verticalRaw B) (derivative a) P := rfl
    _ = (∑ e : Index, B (Pi.single a (1 : ℂ)) e • derivative e) P :=
      congrArg (fun D : Derivation ℂ Poly Poly => D P) hDer
    _ = _ := weighted_derivative_apply _ P

end ProjectiveTwistorEinsteinGerms.RawPositiveVerticalMixedBracket


namespace ProjectiveTwistorEinsteinGerms.RawPositiveVerticalLieBracket

open FixedTangent PlaneWaves OrderedCurvature RawPositiveVerticalMixedBracket
open scoped BigOperators

private def coef (B : Point →ₗ[ℂ] Point) (i e : Index) : Poly :=
  MvPolynomial.C (B (Pi.single i (1 : ℂ)) e)

private def insert {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) : Poly :=
  ∑ s : σ, ∑ e : Index, coef B (v s) e * X (Function.update v s e)

/-- C acts first; the value used by B at the second slot is the UPDATED value. -/
private def twice {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B C : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) : Poly :=
  ∑ s : σ, ∑ t : σ, ∑ e : Index, ∑ f : Index,
    coef C (v s) e * coef B (Function.update v s e t) f *
      X (Function.update (Function.update v s e) t f)

private def diagonal {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B C : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) : Poly :=
  ∑ s : σ, ∑ e : Index, ∑ f : Index,
    coef C (v s) e * coef B e f * X (Function.update v s f)

private def cross {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B C : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) : Poly :=
  ∑ s : σ, ∑ t : σ, if s = t then 0 else
    ∑ e : Index, ∑ f : Index,
      coef C (v s) e * coef B (v t) f *
        X (Function.update (Function.update v s e) t f)

private theorem twice_split {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B C : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) :
    twice B C X v = diagonal B C X v + cross B C X v := by
  classical
  have hterm (s t : σ) :
      (∑ e : Index, ∑ f : Index,
        coef C (v s) e * coef B (Function.update v s e t) f *
          X (Function.update (Function.update v s e) t f)) =
      (if s = t then ∑ e : Index, ∑ f : Index,
        coef C (v s) e * coef B e f * X (Function.update v s f) else 0) +
      (if s = t then 0 else ∑ e : Index, ∑ f : Index,
        coef C (v s) e * coef B (v t) f *
          X (Function.update (Function.update v s e) t f)) := by
    by_cases h : s = t
    · subst t
      simp
    · simp only [ite_eq_right h, Function.update_of_ne (Ne.symm h), zero_add]
  calc
    _ = ∑ s : σ, ∑ t : σ,
        ((if s = t then ∑ e : Index, ∑ f : Index,
          coef C (v s) e * coef B e f * X (Function.update v s f) else 0) +
        (if s = t then 0 else ∑ e : Index, ∑ f : Index,
          coef C (v s) e * coef B (v t) f *
            X (Function.update (Function.update v s e) t f))) := by
      unfold twice
      exact Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => hterm s t))
    _ = _ := by simp [Finset.sum_add_distrib, diagonal, cross]

/-- Different positions commute, including every word/curvature cross term. -/
private theorem cross_swap {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B C : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) :
    cross B C X v = cross C B X v := by
  classical
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s = t
  · subst t
    simp
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro e _
    rw [Function.update_comm h]
    ring

private theorem basis_expansion (z : Point) :
    z = ∑ e : Index, z e • Pi.single e (1 : ℂ) := by
  classical
  funext d
  simp [Finset.sum_apply, Pi.single_apply]

/-- Direct generator computation fixes the sign: C's coefficients are read
first, then B is applied to that basis vector, hence B.comp C. -/
private theorem comp_entry (B C : Point →ₗ[ℂ] Point) (i f : Index) :
    (B.comp C) (Pi.single i (1 : ℂ)) f =
      ∑ e : Index, C (Pi.single i (1 : ℂ)) e * B (Pi.single e (1 : ℂ)) f := by
  calc
    _ = B (∑ e : Index, C (Pi.single i (1 : ℂ)) e • Pi.single e (1 : ℂ)) f := by
      change B (C (Pi.single i (1 : ℂ))) f = _
      exact congrArg (fun z : Point => B z f) (basis_expansion (C (Pi.single i (1 : ℂ))))
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem coef_bracket (B C : Point →ₗ[ℂ] Point) (i f : Index) :
    coef (B.comp C - C.comp B) i f =
      (∑ e : Index, coef C i e * coef B e f) -
        (∑ e : Index, coef B i e * coef C e f) := by
  change MvPolynomial.C
    ((B.comp C) (Pi.single i (1 : ℂ)) f -
      (C.comp B) (Pi.single i (1 : ℂ)) f) = _
  rw [map_sub, comp_entry B C, comp_entry C B]
  simp only [map_sum, map_mul, coef]

private theorem diagonal_difference {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B C : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) :
    diagonal B C X v - diagonal C B X v = insert (B.comp C - C.comp B) X v := by
  have hdiag (D F : Point →ₗ[ℂ] Point) :
      diagonal D F X v = ∑ s : σ, ∑ f : Index,
        (∑ e : Index, coef F (v s) e * coef D e f) * X (Function.update v s f) := by
    unfold diagonal
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [hdiag B C, hdiag C B]
  unfold insert
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [← sub_mul, ← coef_bracket]

private theorem twice_difference {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B C : Point →ₗ[ℂ] Point) (X : (σ → Index) → Poly) (v : σ → Index) :
    twice B C X v - twice C B X v = insert (B.comp C - C.comp B) X v := by
  rw [twice_split, twice_split, cross_swap B C]
  calc
    _ = diagonal B C X v - diagonal C B X v := by ring
    _ = _ := diagonal_difference B C X v

private abbrev WordSlots (n : ℕ) := Fin n ⊕ Fin 4

private def rawSymbol (n : ℕ) (v : WordSlots n → Index) : Poly :=
  symbol (List.ofFn (fun i => v (.inl i))) (fun k => v (.inr k))

private theorem ofFn_update (n : ℕ) :
    ∀ (v : Fin n → Index) (i : Fin n) (e : Index),
      List.ofFn (Function.update v i e) = (List.ofFn v).set i e := by
  induction n with
  | zero => intro v i e; exact Fin.elim0 i
  | succ n ih =>
    intro v i e
    let t : Fin n → Index := fun j => v j.succ
    have hv : v = Fin.cons (v 0) t := by
      funext k
      exact Fin.cases rfl (fun j => rfl) k
    rw [hv]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.update_cons_zero, List.ofFn_cons, List.ofFn_cons]; rfl
    · rw [← Fin.cons_update, List.ofFn_cons, List.ofFn_cons, ih]; rfl

private theorem rawSymbol_update_left (n : ℕ) (v : WordSlots n → Index)
    (s : Fin n) (e : Index) :
    rawSymbol n (Function.update v (.inl s) e) =
      symbol ((List.ofFn (fun i => v (.inl i))).set s e) (fun k => v (.inr k)) := by
  have hL : (fun i => Function.update v (.inl s) e (.inl i)) =
      Function.update (fun i => v (.inl i)) s e := by
    funext i
    by_cases h : i = s <;> simp [h]
  have hR : (fun k => Function.update v (.inl s) e (.inr k)) =
      (fun k => v (.inr k)) := by funext k; simp
  unfold rawSymbol
  rw [hL, hR, ofFn_update]

private theorem rawSymbol_update_right (n : ℕ) (v : WordSlots n → Index)
    (s : Fin 4) (e : Index) :
    rawSymbol n (Function.update v (.inr s) e) =
      symbol (List.ofFn (fun i => v (.inl i)))
        (Function.update (fun k => v (.inr k)) s e) := by
  have hL : (fun i => Function.update v (.inr s) e (.inl i)) =
      (fun i => v (.inl i)) := by funext i; simp
  have hR : (fun k => Function.update v (.inr s) e (.inr k)) =
      Function.update (fun k => v (.inr k)) s e := by
    funext k
    by_cases h : k = s <;> simp [h]
  unfold rawSymbol
  rw [hL, hR]

private theorem vertical_all_slots (B : Point →ₗ[ℂ] Point) (n : ℕ)
    (v : WordSlots n → Index) :
    verticalRaw B (rawSymbol n v) = insert B (rawSymbol n) v := by
  classical
  unfold insert
  rw [Fintype.sum_sum_type]
  simp only [rawSymbol_update_left, rawSymbol_update_right]
  simp only [verticalRaw, rawSymbol, symbol, MvPolynomial.mkDerivation_X,
    List.get_ofFn, coef]
  apply congrArg (fun P : Poly => P +
    ∑ k : Fin 4, ∑ e : Index,
      MvPolynomial.C (B (Pi.single (v (.inr k)) (1 : ℂ)) e) *
        symbol (List.ofFn (fun j : Fin n => v (.inl j)))
          (Function.update (fun l => v (.inr l)) k e))
  have hLen : (List.ofFn (fun j : Fin n => v (.inl j))).length = n :=
    List.length_ofFn
  let wordEquiv :
      Fin ((List.ofFn (fun j : Fin n => v (.inl j))).length) ≃ Fin n :=
    { toFun := Fin.cast hLen
      invFun := Fin.cast hLen.symm
      left_inv := by intro i; exact Fin.ext rfl
      right_inv := by intro i; exact Fin.ext rfl }
  apply Fintype.sum_equiv wordEquiv
  intro i
  apply Finset.sum_congr rfl
  intro e _
  apply congrArg (fun j : Fin n =>
    MvPolynomial.C (B (Pi.single (v (.inl j)) (1 : ℂ)) e) *
      symbol ((List.ofFn (fun k : Fin n => v (.inl k))).set i e)
        (fun k => v (.inr k)))
  exact Fin.ext rfl

private theorem derivation_C (D : Derivation ℂ Poly Poly) (c : ℂ) :
    D (MvPolynomial.C c) = 0 := by
  change D (algebraMap ℂ Poly c) = 0
  exact D.map_algebraMap c

private theorem derivation_const_mul (D : Derivation ℂ Poly Poly) (c : ℂ) (P : Poly) :
    D (MvPolynomial.C c * P) = MvPolynomial.C c * D P := by
  rw [D.leibniz]
  simp only [derivation_C, smul_eq_mul, mul_zero, add_zero]

private theorem vertical_twice (B C : Point →ₗ[ℂ] Point) (n : ℕ)
    (v : WordSlots n → Index) :
    verticalRaw B (verticalRaw C (rawSymbol n v)) = twice B C (rawSymbol n) v := by
  rw [vertical_all_slots]
  unfold insert
  simp only [map_sum, coef, derivation_const_mul, vertical_all_slots]
  unfold insert twice
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [coef, mul_assoc]

private theorem rawSymbol_of_list (v : List Index) (q : Fin 4 → Index) :
    rawSymbol v.length (Sum.elim v.get q) = symbol v q := by
  simp only [rawSymbol, Sum.elim_inl, Sum.elim_inr, List.ofFn_get]

/-- The algebraic commutator is itself an ACTUAL derivation. -/
private def commutator (D E : Derivation ℂ Poly Poly) : Derivation ℂ Poly Poly where
  toLinearMap := D.toLinearMap.comp E.toLinearMap - E.toLinearMap.comp D.toLinearMap
  map_one_eq_zero' := by
    change D (E 1) - E (D 1) = 0
    simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
  leibniz' P Q := by
    change D (E (P * Q)) - E (D (P * Q)) =
      P * (D (E Q) - E (D Q)) + Q * (D (E P) - E (D P))
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring

/-- Positive changed-frame VV bracket, with ALL ordered word positions and all
four curvature positions. Composition/sign is fixed on generators, not inferred
from a group-action convention. No HH or FreeLists-ideal conclusion is made. -/
theorem verticalRaw_verticalRaw (B C : Point →ₗ[ℂ] Point) (P : Poly) :
    verticalRaw B (verticalRaw C P) - verticalRaw C (verticalRaw B P) =
      verticalRaw (B.comp C - C.comp B) P := by
  have hDer : commutator (verticalRaw B) (verticalRaw C) =
      verticalRaw (B.comp C - C.comp B) := by
    apply MvPolynomial.derivation_ext
    intro x
    change verticalRaw B (verticalRaw C (symbol x.derivatives x.slots)) -
      verticalRaw C (verticalRaw B (symbol x.derivatives x.slots)) =
        verticalRaw (B.comp C - C.comp B) (symbol x.derivatives x.slots)
    have hslot (n : ℕ) (v : WordSlots n → Index) :
        verticalRaw B (verticalRaw C (rawSymbol n v)) -
          verticalRaw C (verticalRaw B (rawSymbol n v)) =
            verticalRaw (B.comp C - C.comp B) (rawSymbol n v) := by
      rw [vertical_twice, vertical_twice, twice_difference, vertical_all_slots]
    simpa only [rawSymbol_of_list] using
      hslot x.derivatives.length (Sum.elim x.derivatives.get x.slots)
  exact congrArg (fun D : Derivation ℂ Poly Poly => D P) hDer

end ProjectiveTwistorEinsteinGerms.RawPositiveVerticalLieBracket


/- SAME actual complex-germ witness and original candidate consistency. -/
namespace ProjectiveTwistorEinsteinGerms.ActualGaussianPrimitivePointFrame

open FixedTangent PlaneWaves CoordinateFields MetricFrameOperations IndefiniteMetricFrame
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualTTGaussianFrameEquiv
open scoped BigOperators Topology

/-- Computed from the SAME primitive's hD/hSym and its identity full-spin label.
This vector equivalence is not a replacement for the separately retained label. -/
def modelFrame (N : Nat)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : ActualGaussianFiniteCKAdapter.Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a) : Point ≃ₗ[ℂ] Point :=
  FullSpinSolder.tensorEquiv.symm.trans (originSpinEquiv N VG p hD hSym 1)

/-- Exact vector lookup; putting u=Pi.single a 1 gives the actual frame column.
movingSolder takes a tangent vector, not a spacetime-point argument. -/
theorem modelFrame_apply (N : Nat)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : ActualGaussianFiniteCKAdapter.Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a) (u : Point) :
    modelFrame N VG p hD hSym u = movingSolder N VG p u := by
  change S (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym 1
    (FullSpinSolder.tensorEquiv.symm u)) = S (MetricSolder.solder (originGram N VG p) u)
  apply congrArg S
  change MetricFrameBasis.frameEquiv (originGram N VG p) hD hSym
    (FullSpinGroup.vectorAction 1 (FullSpinSolder.tensorEquiv (FullSpinSolder.tensorEquiv.symm u))) = _
  rw [LinearEquiv.apply_symm_apply, map_one]
  change MetricFrameBasis.frameEquiv (originGram N VG p) hD hSym u =
    MetricSolder.solder (originGram N VG p) u
  exact MetricSolder.frameEquiv_apply (originGram N VG p) hD hSym u

private theorem pair_basis (G : Matrix Index Index ℂ) (a b : Index) :
    pair G (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) = G a b := by
  simp [pair, Pi.single_apply]

private theorem matrix_pair (G : Matrix Index Index ℂ) (E : Point ≃ₗ[ℂ] Point) (a b : Index) :
    ((ActualPointMarkedContraction.frameMatrix E).transpose * G *
      ActualPointMarkedContraction.frameMatrix E) a b =
        pair G (E (Pi.single a (1 : ℂ))) (E (Pi.single b (1 : ℂ))) := by
  have hc (i j : Index) : ActualPointMarkedContraction.frameMatrix E i j =
      E (Pi.single j (1 : ℂ)) i := rfl
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, pair, hc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Small attachment to the primitive's published hMarks clause. Its label-one
pair supplies Gram; all original hMarks/central data stay available upstream.
No independent Gram/analytic/frame/inverse witness and no second family choice. -/
theorem point_frame_of_primitive_marks (N : Nat)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : ActualGaussianFiniteCKAdapter.Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (g : MetricField)
    (hMarks : ∀ label : FullSpinGroup.Spin,
      (markedFrame N VG p hD hSym label).1 = label ∧
      (∀ t : FullSpinSolder.TensorSpace,
        (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
      ∀ t v : FullSpinSolder.TensorSpace,
        pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
          ((markedFrame N VG p hD hSym label).2 v) =
        pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v)) :
    (ActualPointMarkedContraction.frameMatrix (modelFrame N VG p hD hSym)).transpose *
        g 0 * ActualPointMarkedContraction.frameMatrix (modelFrame N VG p hD hSym) =
      FixedTangent.metric ∧
    ∀ u : Point, modelFrame N VG p hD hSym u = movingSolder N VG p u := by
  have hPair (u v : Point) :
      pair (g 0) (modelFrame N VG p hD hSym u) (modelFrame N VG p hD hSym v) =
        pair FixedTangent.metric u v := by
    have h := (hMarks (1 : FullSpinGroup.Spin)).2.2
      (FullSpinSolder.tensorEquiv.symm u) (FullSpinSolder.tensorEquiv.symm v)
    simpa only [modelFrame, markedFrame, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using! h
  refine ⟨?_, modelFrame_apply N VG p hD hSym⟩
  ext a b
  calc
    _ = pair (g 0) (modelFrame N VG p hD hSym (Pi.single a (1 : ℂ)))
        (modelFrame N VG p hD hSym (Pi.single b (1 : ℂ))) :=
      matrix_pair (g 0) (modelFrame N VG p hD hSym) a b
    _ = pair FixedTangent.metric (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) := hPair _ _
    _ = _ := pair_basis FixedTangent.metric a b

end ProjectiveTwistorEinsteinGerms.ActualGaussianPrimitivePointFrame


namespace ProjectiveTwistorEinsteinGerms.ActualModelNativeFiniteWitness

open Module FixedTangent PlaneWaves LorentzWavePair ComplexConjugate CoordinateFields
open Spinor OrderZeroCurvature HighestSpinor
open ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualSelectedGaussianRealSlice
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge MetricSolderLorentzReality
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open ActualGaussianPrimitivePointFrame ActualPointMarkedScalarProjection
open ActualGaussianRealFiniteSupport
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem inverse_eq (g : MetricField) :
    ordinaryMetricInverse g = CoordinateMetricNegation.ordinaryInverse g := by
  funext x
  change @Inv.inv (Matrix Index Index ℂ) Matrix.inv (g x) =
    @Inv.inv (Matrix Index Index ℂ) Matrix.inv (g x)
  rfl

universe u v

/-- Pure conjunction projection. The native-cast tail is independent of the
existential real Lorentz basis. No geometry or actual expression is unfolded. -/
private theorem extract_native_cast
    {H1 H2 H3 H4 H5 Cast Last : Prop} {I : Sort u}
    {P Q R S : I → Prop}
    (h : H1 ∧ H2 ∧ H3 ∧ H4 ∧ H5 ∧ ∃ i : I,
      P i ∧ Q i ∧ R i ∧ S i ∧ Cast ∧ Last) : Cast := by
  obtain ⟨_h1, _h2, _h3, _h4, _h5, _i, _hP, _hQ, _hR, _hS, hCast, _hLast⟩ := h
  exact hCast

private theorem atOrder_framed (E : Point ≃ₗ[ℂ] Point)
    (J : (r : ℕ) → CoordinateCovariantJets.Field r) (x : Point) (r : ℕ) :
    FiniteCurvature.atOrderJet r (framedFamily E J x) =
      fun D a b c d => FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
        (J r x) (Sum.elim D ![a, b, c, d]) := by
  funext D a b c d
  simp only [FiniteCurvature.atOrderJet, framedFamily, TensorCurvature.rawOfFamily_ofFn,
    TensorCurvature.components_tensor]

/-- The actual REAL-native cast at zero and the SAME hD/hSym frame lookup are
supplied by primitive199/Gram109 in the final caller, never as final inputs. -/
private theorem real_tensor_framed (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (s : ℝ) (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (hCast : ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric
          (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0 v : ℂ) =
      CoordinateCovariantJets.nativeJet
        (metricDilation (s : ℂ) (-(metricFamily N VG p)))
        (ordinaryInverse (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0 v)
    (k : ℕ) (D : Fin k → Index) :
    ActualGaussianRealFiniteSupport.realTensor N VG s p k D = fun a b c d =>
      FrameContraction.transform
        (fun i => modelFrame N VG p hD hSym (Pi.single i (1 : ℂ)))
        (CoordinateCovariantJets.nativeJet
          (metricDilation (s : ℂ) (-(metricFamily N VG p)))
          (ordinaryMetricInverse (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0)
        (Sum.elim D ![a, b, c, d]) := by
  let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
  have hField : (fun v : CoordinateCovariantJets.Slots k → Index =>
      (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric g) k 0 v : ℂ)) =
      CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g) k 0 := by
    funext v
    simpa only [inverse_eq] using hCast k v
  have hFrame : (fun i => movingSolder N VG p (Pi.single i (1 : ℂ))) =
      (fun i => modelFrame N VG p hD hSym (Pi.single i (1 : ℂ))) := by
    funext i
    exact (modelFrame_apply N VG p hD hSym _).symm
  funext a b c d
  unfold ActualGaussianRealFiniteSupport.realTensor
  rw [hField, hFrame]

private theorem actual_family_raw (g : MetricField) (E : Point ≃ₗ[ℂ] Point) :
    TensorCurvature.familyOfRaw (framedFamily E (riemannJet g) 0) =
      ActualPointMarkedNativeCommutator.actualFamily g 0 E := by
  change TensorCurvature.familyOfRaw
    (TensorCurvature.rawOfFamily (ActualPointMarkedNativeCommutator.actualFamily g 0 E)) = _
  exact TensorCurvature.familyOfRaw_rawOfFamily _

/-- One N-only primitive choice, then one delta=1 choice for each original
model Lorentz-real finite prefix and real physical Lambda. All old geometry,
full labels/central data and original signed records are retained. -/
theorem exists_same_model_native_finite_witness (N : ℕ) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ U : FreeLists ℂ, FiniteCurvature.LorentzRealPrefix N U → ∀ Lambda : ℝ,
      ∃ s : ℝ, 1 < s ∧ ∃ u : SelectedLorentzPrefix.Parameters N × ℝ,
      let p := realParameter N u
      let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
      u ∈ Metric.ball 0 rho ∧ p ∈ Metric.ball 0 rho ∧
      u ∈ Metric.ball 0 (1 : ℝ) ∧ p ∈ Metric.ball 0 (1 : ℝ) ∧
      g 0 = -(metricFamily N VG p 0) ∧
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
      sigmaMatrix (originGram N VG p) = originGram N VG p ∧
      (∀ x : Point, kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x)) ∧
      (∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label ∧
        (∀ t : FullSpinSolder.TensorSpace,
          (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
        ∀ t v : FullSpinSolder.TensorSpace,
          pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
            ((markedFrame N VG p hD hSym label).2 v) =
          pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v)) ∧
      (markedFrame N VG p hD hSym FullSpinGroup.central).2 =
        (markedFrame N VG p hD hSym 1).2 ∧
      markedFrame N VG p hD hSym FullSpinGroup.central ≠ markedFrame N VG p hD hSym 1 ∧
      (∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) epsilon,
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateMetricRestriction.metric g y a b) x) ∧
        (∀ a b, RealCoordinateMetricRestriction.metric g x a b =
          RealCoordinateMetricRestriction.metric g x b a) ∧
        (RealCoordinateMetricRestriction.metric g x).det ≠ 0 ∧
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateCurvatureRestriction.ricci
          (RealCoordinateMetricRestriction.metric g) y a b) x) ∧
        (∀ a b, RealCoordinateCurvatureRestriction.ricci (RealCoordinateMetricRestriction.metric g) x a b =
          Lambda * RealCoordinateMetricRestriction.metric g x a b) ∧
        ∃ B : Basis (Fin 4) ℝ (Index → ℝ),
          (∀ j, RealCoordinateMetricRestriction.embed (B j) =
            S (MetricSolder.solder (physicalGram (g (RealCoordinateMetricRestriction.embed x)))
              (PhysicalFrame.frame j))) ∧
          (∀ j l : Fin 4, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) (B j) (B l) =
            if j = l then (if j = 0 then 1 else -1) else 0) ∧
          (∀ a : Index → ℝ, (∀ b, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → a = 0) ∧
          (∀ b : Index → ℝ, (∀ a, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → b = 0) ∧
          (∀ k (v : CoordinateCovariantJets.Slots k → Index),
            (RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k x v : ℂ) =
              CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (RealCoordinateMetricRestriction.embed x) v) ∧
          ∀ k (v : CoordinateCovariantJets.Slots k → Index), AnalyticAt ℝ (fun y =>
            RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k y v) x) ∧
      (∃ epsilonC : ℝ, 0 < epsilonC ∧
        ∀ x ∈ Metric.ball (0 : Point) epsilonC,
          (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0 ∧
          (∀ a b, g x a b = g x b a) ∧
          ∀ a b, WaveMetricGeometry.ricci g (ordinaryInverse g) x a b =
            (Lambda : ℂ) * g x a b) ∧
      let E := modelFrame N VG p hD hSym;
      let Phi := framedFamily E (riemannJet g) 0;
      TensorCurvature.NativeFiniteCompletion N (Lambda : ℂ)
        (TensorCurvature.familyOfRaw Phi) ∧
      ∀ k : Fin (N + 1),
      let AP : HighestSpinor.Array k.val := fun v w =>
        readPlus (realTensor N VG s p k.val (fun i => (v (.inl i), w i)))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      let AM : HighestSpinor.Array k.val := fun v w =>
        readMinus (realTensor N VG s p k.val (fun i => (w i, v (.inl i))))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      record (average AP) = mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 ∧
      record (average AM) = (fun a =>
        conj (mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 a)) ∧
      plusProjection AP = (U k.val).1 ∧ minusProjection AM = (U k.val).2 ∧
      FiniteCurvature.sourceProjection k.val (Lambda : ℂ) Phi = U k.val := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho, hRhor, hChoose⟩ :=
    ActualGaussianRealFiniteSupport.exists_real_and_complex_finite_support N
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho, hRhor, ?_⟩
  intro U hU Lambda
  let R : SelectedWaveReadouts.Records N := fun k =>
    mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1
  obtain ⟨s, hs, u, huRho, hpRho, huOne, hpOne, hOrigin, hD, hSym, hRealGram,
    hIntertwine, hMarks, hCenterEq, hCenterNe, hRealBall, hComplexBall, hRecords⟩ :=
    hChoose 1 zero_lt_one R Lambda
  let p := realParameter N u
  let g : MetricField := metricDilation (s : ℂ) (-(metricFamily N VG p))
  let E : Point ≃ₗ[ℂ] Point := modelFrame N VG p hD hSym
  let Phi := framedFamily E (riemannJet g) 0
  have hRealPreserved := hRealBall
  have hComplexPreserved := hComplexBall
  obtain ⟨_epsilonR, hEpsilonR, hRealGeometry⟩ := hRealBall
  have hCastAtZero : ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric g) k 0 v : ℂ) =
      CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k 0 v := by
    have hCast := extract_native_cast
      (hRealGeometry 0 (Metric.mem_ball_self hEpsilonR))
    simpa only [map_zero] using hCast
  obtain ⟨epsilonC, hEpsilonC, hGeometry⟩ := hComplexBall
  have hAt0 := hGeometry 0 (Metric.mem_ball_self hEpsilonC)
  have hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (0 : Point) := hAt0.1
  have hd : (g 0).det ≠ 0 := hAt0.2.1
  have hLocal : ∀ᶠ y : Point in 𝓝 0, y ∈ Metric.ball (0 : Point) epsilonC :=
    Metric.ball_mem_nhds (0 : Point) hEpsilonC
  have hSymGerm : ∀ᶠ y : Point in 𝓝 0, ∀ a b, g y a b = g y b a := by
    filter_upwards [hLocal] with y hy
    exact (hGeometry y hy).2.2.1
  have hEinstein : ∀ᶠ y : Point in 𝓝 0, ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y a b = (Lambda : ℂ) * g y a b := by
    filter_upwards [hLocal] with y hy
    intro a b
    simpa only [inverse_eq] using (hGeometry y hy).2.2.2 a b
  have hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g 0 *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric :=
    (point_frame_of_primitive_marks N VG p hD hSym g hMarks).1
  let AP : (k : Fin (N + 1)) → HighestSpinor.Array k.val := fun k v w =>
    readPlus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (v (.inl i), w i)))
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  let AM : (k : Fin (N + 1)) → HighestSpinor.Array k.val := fun k v w =>
    readMinus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (w i, v (.inl i))))
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  have hSigned : ∀ k : Fin (N + 1), plusProjection (AP k) = (U k.val).1 ∧
      minusProjection (AM k) = (U k.val).2 :=
    OriginalFreeListsFiniteAdapter.signed_prefix_inputs_eq N U hU AP AM
      (fun k => (hRecords k).1) (fun k => (hRecords k).2)
  have hTensor (k : ℕ) (D : Fin k → Index) :
      ActualGaussianRealFiniteSupport.realTensor N VG s p k D = fun a b c d =>
        FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
          (CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g) k 0)
          (Sum.elim D ![a, b, c, d]) :=
    real_tensor_framed N VG s p hD hSym hCastAtZero k D
  have hWeylJet (k : ℕ) :
      FiniteCurvature.atOrderJet k
        (framedFamily E (CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g)) 0) =
        ActualGaussianRealFiniteSupport.realTensor N VG s p k := by
    rw [atOrder_framed]
    funext D a b c d
    exact (congrArg (fun T : OrderZeroCurvature.Tensor => T a b c d) (hTensor k D)).symm
  have hWeylInputs (k : Fin (N + 1)) :
      HighestCurvature.plusInput (FiniteCurvature.atOrderJet k.val
        (framedFamily E (CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g)) 0)) =
          (U k.val).1 ∧
      HighestCurvature.minusInput (FiniteCurvature.atOrderJet k.val
        (framedFamily E (CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g)) 0)) =
          (U k.val).2 := by
    rw [hWeylJet]
    exact hSigned k
  have hSource (k : Fin (N + 1)) :
      FiniteCurvature.sourceProjection k.val (Lambda : ℂ) Phi = U k.val := by
    rw [sourceProjection_eq_weyl g 0 (Lambda : ℂ) hg hd hSymGerm hEinstein E hGram k.val]
    exact Prod.ext (hWeylInputs k).1 (hWeylInputs k).2
  have hFinite : TensorCurvature.NativeFiniteCompletion N (Lambda : ℂ)
      (TensorCurvature.familyOfRaw Phi) := by
    change TensorCurvature.NativeFiniteCompletion N (Lambda : ℂ)
      (TensorCurvature.familyOfRaw (framedFamily E (riemannJet g) 0))
    rw [actual_family_raw]
    exact ActualPointMarkedNativeCommutator.actual_marked_nativeFiniteCompletion
      g 0 E (Lambda : ℂ) hg hSymGerm hEinstein hGram N
  have hFinal : ∀ k : Fin (N + 1),
      record (average (AP k)) = mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 ∧
      record (average (AM k)) = (fun a =>
        conj (mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 a)) ∧
      plusProjection (AP k) = (U k.val).1 ∧ minusProjection (AM k) = (U k.val).2 ∧
      FiniteCurvature.sourceProjection k.val (Lambda : ℂ) Phi = U k.val := by
    intro k
    exact ⟨(hRecords k).1, (hRecords k).2, (hSigned k).1, (hSigned k).2, hSource k⟩
  exact ⟨s, hs, u, huRho, hpRho, huOne, hpOne, hOrigin, hD, hSym, hRealGram,
    hIntertwine, hMarks, hCenterEq, hCenterNe, hRealPreserved, hComplexPreserved,
    hFinite, hFinal⟩


/-- Logical projection only, keeping the SAME dependent hD/hSym witnesses.
Heavy metric/record definitions remain opaque to this conjunction elimination. -/
private theorem retain_native_tail
    {A B C D O : Prop} {I : Sort u} {J : I → Sort v}
    {P Q R S T G H Last : (i : I) → J i → Prop}
    (h : A ∧ B ∧ C ∧ D ∧ O ∧ ∃ i : I, ∃ j : J i,
      P i j ∧ Q i j ∧ R i j ∧ S i j ∧ T i j ∧ G i j ∧ H i j ∧ Last i j) :
    ∃ i : I, ∃ j : J i, Last i j := by
  obtain ⟨_hA, _hB, _hC, _hD, _hO, i, j, _hP, _hQ, _hR, _hS, _hT, _hG, _hH, hLast⟩ := h
  exact ⟨i, j, hLast⟩

/-- Compact ORIGINAL-model witness interface for the algebraic residual layer.
The N-only family is chosen ONCE before all U and real physical Lambda. This
corollary does not add a candidate-consistency or analytic-existence premise. -/
theorem exists_original_real_native_witness (N : ℕ) :
    ∀ U : FreeLists ℂ, FiniteCurvature.LorentzRealPrefix N U → ∀ Lambda : ℝ,
    ∃ Phi : TensorCurvature.Family,
      TensorCurvature.NativeFiniteCompletion N (Lambda : ℂ) Phi ∧
      ∀ r : ℕ, r ≤ N →
        FiniteCurvature.sourceProjection r (Lambda : ℂ) (TensorCurvature.rawOfFamily Phi) = U r := by
  obtain ⟨_rB, _hrB, _VC, _r, _hr, _hrrB, VG, _hContract,
    _rho, _hRho, _hRhor, hChoose⟩ := exists_same_model_native_finite_witness N
  intro U hU Lambda
  obtain ⟨s, _hs, u, hSupport⟩ := hChoose U hU Lambda
  obtain ⟨hD, hSym, hFinite, hFinal⟩ := retain_native_tail hSupport
  let p := realParameter N u
  let g : MetricField := metricDilation (s : ℂ) (-(metricFamily N VG p))
  let E : Point ≃ₗ[ℂ] Point := modelFrame N VG p hD hSym
  let F := framedFamily E (riemannJet g) 0
  refine ⟨TensorCurvature.familyOfRaw F, hFinite, ?_⟩
  intro r hr
  let k : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hSource : FiniteCurvature.sourceProjection r (Lambda : ℂ) F = U r :=
    (hFinal k).2.2.2.2
  simpa only [TensorCurvature.rawOfFamily_familyOfRaw] using hSource

end ProjectiveTwistorEinsteinGerms.ActualModelNativeFiniteWitness


namespace ProjectiveTwistorEinsteinGerms.ActualOriginalCandidateConsistency

open Spinor TensorCurvature FiniteCurvature

/-- All ORIGINAL unrestricted polynomial rows, with the sole genuine witness
supplied by the computed SAME-model geometric endpoint, not by a hypothesis. -/
theorem polynomialCandidate_all_rows (r : ℕ) :
    OriginalRecordPolynomialIdentities.coefficientMapPolynomial r (polynomialCandidate r) =
      polynomialRightHandSide r (polynomialStage r) := by
  exact OriginalRecordPolynomialIdentities.polynomialCandidate_all_rows
    ActualModelNativeFiniteWitness.exists_original_real_native_witness r

/-- The SAME computed candidate is an original nonlinear finite completion for
ALL independent complex inputs and Lambda, with its ORIGINAL sourceProjection.
No individual homogeneous NativeCompatible conclusion is substituted. -/
theorem candidate_nativeFiniteCompletion (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) :
    NativeFiniteCompletion N Λ (candidateFamily U Λ) ∧
      ∀ r, r ≤ N → sourceProjection r Λ (candidateRaw U Λ) = U r := by
  exact OriginalCandidateConsistencyFromRealWitnesses.candidate_nativeFinite_of_real_native_witnesses
    ActualModelNativeFiniteWitness.exists_original_real_native_witness U Λ N

end ProjectiveTwistorEinsteinGerms.ActualOriginalCandidateConsistency


/- Original whole-H, full formal uniqueness and nonzero frame calculus. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalRecordHorizontalIntertwining

open FixedTangent Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities
open OriginalRecordCoefficientMapDerivation OriginalRecordHorizontal
open OriginalRecordBoundedChainRule
open scoped BigOperators

private def preJet {r : ℕ} (h : Index) (J : PolynomialJet (r + 1)) :
    PolynomialJet r := fun v a b c d => J (Fin.cons h v) a b c d

private def completed : PolynomialRawFamily :=
  fun w => polynomialCandidate w.length w.get

private theorem completed_cons (h : Index) (w : List Index) (a b c d : Index) :
    completed (h :: w) a b c d =
      polynomialCandidate (w.length + 1) (Fin.cons h w.get) a b c d := by
  have ht : (h :: w).get = Fin.cons h w.get := by
    apply List.ofFn_injective
    rw [List.ofFn_get, List.ofFn_cons, List.ofFn_get]
  change polynomialCandidate (w.length + 1) (h :: w).get a b c d = _
  exact congrArg
    (fun v : Fin (w.length + 1) → Index =>
      polynomialCandidate (w.length + 1) v a b c d) ht

private theorem substitute_stage {n r : ℕ} (hn : n < r)
    (P : Poly) (hP : P ∈ bounded n) :
    substituteRaw (polynomialStage r) P = substituteRaw completed P := by
  have he : Set.EqOn (substituteRaw (polynomialStage r))
      (substituteRaw completed) (bounded n) := by
    apply AlgHom.eqOn_adjoin_iff.mpr
    rintro _ ⟨z, hz, rfl⟩
    change substituteRaw (polynomialStage r) (symbol z.derivatives z.slots) =
      substituteRaw completed (symbol z.derivatives z.slots)
    rw [substituteRaw_symbol, substituteRaw_symbol]
    exact congrArg (fun T => T (z.slots 0) (z.slots 1) (z.slots 2) (z.slots 3))
      (polynomialStage_lower r z.derivatives (lt_of_le_of_lt hz hn))
  exact he hP

private theorem derivation_C (D : Derivation ℂ RecordPolynomial RecordPolynomial)
    (c : ℂ) : D (MvPolynomial.C c) = 0 := by
  change D (algebraMap ℂ RecordPolynomial c) = 0
  exact D.map_algebraMap c

private theorem H_cosmological_mul_C (h : Index) (c : ℂ) :
    HRecord h (cosmologicalVariable * MvPolynomial.C c) = 0 := by
  rw [(HRecord h).leibniz, HRecord_cosmologicalVariable, derivation_C]
  simp only [smul_eq_mul, mul_zero, add_zero]

private theorem correction_chain (r : ℕ) (h : Index)
    (ih : ∀ k, k < r → ∀ (v : Fin k → Index) a b c d,
      HRecord h (polynomialCandidate k v a b c d) =
        polynomialCandidate (k + 1) (Fin.cons h v) a b c d)
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index)
    (hr : pre.length + suf.length + 2 = r) :
    HRecord h (substituteRaw (polynomialStage r) (correction pre suf a b q)) =
      substituteRaw (polynomialStage (r + 1)) (correction (h :: pre) suf a b q) := by
  let n := suf.length + pre.length
  have hn : n < r := by dsimp [n]; omega
  have hn' : n + 1 < r + 1 := by omega
  have hP : correction pre suf a b q ∈ bounded n :=
    correction_mem_bounded pre suf a b q
  have hGenerator (w : List Index) (hw : w.length ≤ n) (c d e f : Index) :
      HRecord h (completed w c d e f) = completed (h :: w) c d e f := by
    rw [completed_cons]
    exact ih w.length (lt_of_le_of_lt hw hn) w.get c d e f
  calc
    _ = HRecord h (substituteRaw completed (correction pre suf a b q)) :=
      congrArg (HRecord h) (substitute_stage hn _ hP)
    _ = substituteRaw completed (derivative h (correction pre suf a b q)) :=
      bounded_substituteRaw_chainrule completed (HRecord h) h n hGenerator _ hP
    _ = substituteRaw (polynomialStage (r + 1))
        (derivative h (correction pre suf a b q)) :=
      (substitute_stage hn' _ (derivative_mem_bounded h hP)).symm
    _ = _ := rfl

private theorem prepend_algebraic (r : ℕ) (h : Index)
    (J : PolynomialJet (r + 1)) (t : Fin 4)
    (v : Fin r → Index) (q : Fin 4 → Index) :
    coefficientMapPolynomial r (preJet h J) (.inl (t, v, q)) =
      coefficientMapPolynomial (r + 1) J (.inl (t, Fin.cons h v, q)) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [evaluate_coefficientMapPolynomial, evaluate_coefficientMapPolynomial]
  fin_cases t <;> rfl

private theorem prepend_ricci (r : ℕ) (h : Index)
    (J : PolynomialJet (r + 1)) (v : Fin r → Index) (b c : Index) :
    coefficientMapPolynomial r (preJet h J) (.inr (.inl (v, b, c))) =
      coefficientMapPolynomial (r + 1) J (.inr (.inl (Fin.cons h v, b, c))) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [evaluate_coefficientMapPolynomial, evaluate_coefficientMapPolynomial]
  rw [coefficientMap_ricci, coefficientMap_ricci]
  rfl

private def nextBianchi {r : ℕ} (i : {i : Fin r // i.val + 1 = r}) :
    {j : Fin (r + 1) // j.val + 1 = r + 1} :=
  ⟨i.val.succ, by have hi := i.property; simp only [Fin.val_succ]; omega⟩

private theorem prepend_bianchi (r : ℕ) (h : Index)
    (J : PolynomialJet (r + 1)) (i : {i : Fin r // i.val + 1 = r})
    (v : Fin r → Index) (q : Fin 5 → Index) :
    coefficientMapPolynomial r (preJet h J) (.inr (.inr (.inl (i, v, q)))) =
      coefficientMapPolynomial (r + 1) J
        (.inr (.inr (.inl (nextBianchi i, Fin.cons h v, q)))) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [evaluate_coefficientMapPolynomial, evaluate_coefficientMapPolynomial]
  change
    evaluatePolynomialJet U Λ J (Fin.cons h (Function.update v i.val (q 0)))
        (q 1) (q 2) (q 3) (q 4) +
      evaluatePolynomialJet U Λ J (Fin.cons h (Function.update v i.val (q 1)))
        (q 2) (q 0) (q 3) (q 4) +
      evaluatePolynomialJet U Λ J (Fin.cons h (Function.update v i.val (q 2)))
        (q 0) (q 1) (q 3) (q 4) =
    evaluatePolynomialJet U Λ J (Function.update (Fin.cons h v) i.val.succ (q 0))
        (q 1) (q 2) (q 3) (q 4) +
      evaluatePolynomialJet U Λ J (Function.update (Fin.cons h v) i.val.succ (q 1))
        (q 2) (q 0) (q 3) (q 4) +
      evaluatePolynomialJet U Λ J (Function.update (Fin.cons h v) i.val.succ (q 2))
        (q 0) (q 1) (q 3) (q 4)
  rw [Fin.cons_update, Fin.cons_update, Fin.cons_update]

private def nextPartition {r : ℕ}
    (ps : {ps : Fin (r + 1) × Fin (r + 1) // ps.1.val + ps.2.val + 2 = r}) :
    {ps : Fin ((r + 1) + 1) × Fin ((r + 1) + 1) //
      ps.1.val + ps.2.val + 2 = r + 1} :=
  ⟨(ps.val.1.succ, ps.val.2.castSucc), by
    have hp := ps.property
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega⟩

private theorem wordCoordinate_prepend {r : ℕ} (J : Jet (r + 1)) (h : Index)
    (w : List Index) (hw : w.length = r) (q : Fin 4 → Index) :
    wordCoordinate w q (fun v => J (Fin.cons h v)) =
      wordCoordinate (h :: w) q J := by
  have hw' : (h :: w).length = r + 1 := by simp only [List.length_cons, hw]
  rw [wordCoordinate_apply, wordCoordinate_apply]
  simp only [liftTop, dite_eq_left hw, dite_eq_left hw']
  apply congrArg (fun v : Fin (r + 1) → Index => J v (q 0) (q 1) (q 2) (q 3))
  apply List.ofFn_injective
  rw [List.ofFn_cons, ofFn_tupleOfWord, ofFn_tupleOfWord]

private theorem prepend_commutator (r : ℕ) (h : Index)
    (J : PolynomialJet (r + 1))
    (ps : {ps : Fin (r + 1) × Fin (r + 1) // ps.1.val + ps.2.val + 2 = r})
    (pre : Fin ps.val.1.val → Index) (suf : Fin ps.val.2.val → Index)
    (a b : Index) (q : Fin 4 → Index) :
    coefficientMapPolynomial r (preJet h J)
        (.inr (.inr (.inr (.inl ⟨ps, pre, suf, a, b, q⟩)))) =
      coefficientMapPolynomial (r + 1) J
        (.inr (.inr (.inr (.inl
          ⟨nextPartition ps, Fin.cons h pre, suf, a, b, q⟩)))) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [evaluate_coefficientMapPolynomial, evaluate_coefficientMapPolynomial]
  have hLen₁ : (List.ofFn pre ++ a :: b :: List.ofFn suf).length = r := by
    simp only [List.length_append, List.length_cons, List.length_ofFn]
    have hp := ps.property
    omega
  have hLen₂ : (List.ofFn pre ++ b :: a :: List.ofFn suf).length = r := by
    simp only [List.length_append, List.length_cons, List.length_ofFn]
    have hp := ps.property
    omega
  change
    wordCoordinate (List.ofFn pre ++ a :: b :: List.ofFn suf) q
        (fun v => evaluatePolynomialJet U Λ J (Fin.cons h v)) -
      wordCoordinate (List.ofFn pre ++ b :: a :: List.ofFn suf) q
        (fun v => evaluatePolynomialJet U Λ J (Fin.cons h v)) =
    wordCoordinate (List.ofFn (Fin.cons h pre) ++ a :: b :: List.ofFn suf) q
        (evaluatePolynomialJet U Λ J) -
      wordCoordinate (List.ofFn (Fin.cons h pre) ++ b :: a :: List.ofFn suf) q
        (evaluatePolynomialJet U Λ J)
  rw [wordCoordinate_prepend _ h _ hLen₁, wordCoordinate_prepend _ h _ hLen₂]
  simp only [List.ofFn_cons, List.cons_append]

private theorem intertwining_jet (r : ℕ) : ∀ h : Index,
    (fun v a b c d => HRecord h (polynomialCandidate r v a b c d)) =
      preJet h (polynomialCandidate (r + 1)) := by
  classical
  refine Nat.strong_induction_on r ?_
  intro r ih h
  apply coefficientMapPolynomial_injective r
  rw [← derivation_coefficientMapPolynomial (HRecord h) r (polynomialCandidate r)]
  funext row
  rw [congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows r) row]
  rcases row with ⟨t, v, q⟩ | row
  · have hTop := congrFun
      (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows (r + 1))
      (.inl (t, Fin.cons h v, q))
    have hRight : coefficientMapPolynomial r (preJet h (polynomialCandidate (r + 1)))
        (.inl (t, v, q)) = 0 := by
      rw [prepend_algebraic]
      exact hTop
    simpa only [polynomialRightHandSide, map_zero] using hRight.symm
  rcases row with ⟨v, b, c⟩ | row
  · have hTop := congrFun
      (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows (r + 1))
      (.inr (.inl (Fin.cons h v, b, c)))
    have hRight : coefficientMapPolynomial r (preJet h (polynomialCandidate (r + 1)))
        (.inr (.inl (v, b, c))) = 0 := by
      rw [prepend_ricci]
      have hNZ : r + 1 ≠ 0 := Nat.succ_ne_zero r
      simpa only [polynomialRightHandSide, ite_eq_right hNZ] using hTop
    rw [hRight]
    by_cases hr : r = 0
    · simpa only [polynomialRightHandSide, ite_eq_left hr] using
        H_cosmological_mul_C h (metric b c)
    · simp only [polynomialRightHandSide, ite_eq_right hr, map_zero]
  rcases row with ⟨i, v, q⟩ | row
  · have hTop := congrFun
      (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows (r + 1))
      (.inr (.inr (.inl (nextBianchi i, Fin.cons h v, q))))
    have hRight : coefficientMapPolynomial r (preJet h (polynomialCandidate (r + 1)))
        (.inr (.inr (.inl (i, v, q)))) = 0 := by
      rw [prepend_bianchi]
      exact hTop
    simpa only [polynomialRightHandSide, map_zero] using hRight.symm
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · have hTop := congrFun
      (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows (r + 1))
      (.inr (.inr (.inr (.inl
        ⟨nextPartition ps, Fin.cons h pre, suf, a, b, q⟩))))
    have hRight : coefficientMapPolynomial r (preJet h (polynomialCandidate (r + 1)))
        (.inr (.inr (.inr (.inl ⟨ps, pre, suf, a, b, q⟩)))) =
        substituteRaw (polynomialStage (r + 1))
          (correction (h :: List.ofFn pre) (List.ofFn suf) a b q) := by
      rw [prepend_commutator]
      change _ = substituteRaw (polynomialStage (r + 1))
        (correction (List.ofFn (Fin.cons h pre)) (List.ofFn suf) a b q) at hTop
      rw [List.ofFn_cons] at hTop
      exact hTop
    rw [hRight]
    change HRecord h (substituteRaw (polynomialStage r)
        (correction (List.ofFn pre) (List.ofFn suf) a b q)) = _
    apply correction_chain r h
    · intro j hj v a b c d
      exact congrArg (fun J : PolynomialJet j => J v a b c d) (ih j hj h)
    · simpa only [List.length_ofFn] using ps.property
  · change HRecord h (originalRecordVariable r (t, k) +
        cosmologicalVariable * MvPolynomial.C
          (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr (t, k))))))) = _
    rw [map_add, HRecord_originalRecordVariable, H_cosmological_mul_C, add_zero]
    rfl

/-- The ORIGINAL completed whole tensor intertwines with the computed record
horizontal derivation. No consistency/geometry/ideal-stability premise remains.
The new direction is the OUTERMOST head; no symmetrization is introduced. -/
theorem HRecord_polynomialCandidate (r : ℕ) (h : Index) (v : Fin r → Index)
    (a b c d : Index) :
    HRecord h (polynomialCandidate r v a b c d) =
      polynomialCandidate (r + 1) (Fin.cons h v) a b c d :=
  congrArg (fun J : PolynomialJet r => J v a b c d) (intertwining_jet r h)

end ProjectiveTwistorEinsteinGerms.OriginalRecordHorizontalIntertwining


namespace ProjectiveTwistorEinsteinGerms.ActualOriginalCompletionExistenceUniqueness

open Spinor HighestCurvature TensorCurvature FiniteCurvature

/-- The same candidate family satisfies the original nonlinear equations at
every order and has every prescribed signed source projection. -/
theorem candidate_all_orders (U : FreeLists ℂ) (Λ : ℂ) :
    (∀ r, NativeAtOrder r Λ (candidateFamily U Λ)) ∧
      ∀ r, sourceProjection r Λ (rawOfFamily (candidateFamily U Λ)) = U r := by
  constructor
  · intro r
    exact (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Λ r).1
      r (Nat.le_refl r)
  · intro r
    exact (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Λ r).2
      r (Nat.le_refl r)

/-- Polynomial dependence is given by the original computed polynomial, not
an existential alternative polynomial or a supplied polynomiality witness. -/
theorem candidate_components_polynomial (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    components (candidateFamily U Λ r) =
      evaluatePolynomialJet U Λ (polynomialCandidate r) := by
  change components (tensor (candidateJet U Λ r)) = _
  rw [components_tensor]
  exact (evaluate_polynomialCandidate U Λ r).symm

/-- Existence and uniqueness of the full original ordered completion on
independent complex lists. The solution conditions are inside ExistsUnique;
no completion, consistency, analyticity or geometric witness is an input. -/
theorem existsUnique_original_native_completion (U : FreeLists ℂ) (Λ : ℂ) :
    ∃! Φ : Family, (∀ r, NativeAtOrder r Λ Φ) ∧
      ∀ r, sourceProjection r Λ (rawOfFamily Φ) = U r := by
  refine ⟨candidateFamily U Λ, candidate_all_orders U Λ, ?_⟩
  intro Φ hΦ
  funext r
  have hFinite : NativeFiniteCompletion r Λ Φ := fun k _hk => hΦ.1 k
  have hProjection (k : ℕ) (_hk : k ≤ r) :
      (plusInput (components (Φ k) - scalarJet k Λ),
        minusInput (components (Φ k) - scalarJet k Λ)) = U k := by
    have he : atOrderJet k (rawOfFamily Φ) = components (Φ k) := by
      funext v
      exact rawOfFamily_ofFn Φ v
    simpa only [sourceProjection, he] using hΦ.2 k
  exact native_prefix_eq_candidate U Λ r Φ hFinite hProjection r (Nat.le_refl r)

end ProjectiveTwistorEinsteinGerms.ActualOriginalCompletionExistenceUniqueness


namespace ProjectiveTwistorEinsteinGerms.FrameContractionProductRule

open FixedTangent PlaneWaves CoordinateCovariantJets
open scoped BigOperators

/-- One summand for EACH slot position, including all four curvature slots.
Repeated values of v do not identify or merge slot positions. -/
def frameDerivative {r : ℕ} (A B : Index → Point)
    (T : (Slots r → Index) → ℂ) (v : Slots r → Index) : ℂ :=
  ∑ s : Slots r, ∑ q : Slots r → Index,
    ((∏ t ∈ Finset.univ.erase s, A (v t) (q t)) * B (v s) (q s)) * T q

/-- The full nonzero-background product rule, in the original transform. -/
theorem hasDerivAt_transform {r : ℕ} (A : ℂ → Index → Point)
    (T : ℂ → (Slots r → Index) → ℂ) (dA : Index → Point)
    (dT : (Slots r → Index) → ℂ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (dA i j) 0)
    (hT : ∀ q, HasDerivAt (fun z => T z q) (dT q) 0)
    (v : Slots r → Index) :
    HasDerivAt (fun z => FrameContraction.transform (A z) (T z) v)
      (FrameContraction.transform (A 0) dT v + frameDerivative (A 0) dA (T 0) v) 0 := by
  classical
  have hp (q : Slots r → Index) :
      HasDerivAt (fun z : ℂ => ∏ s : Slots r, A z (v s) (q s))
        (∑ s : Slots r, (∏ t ∈ Finset.univ.erase s, A 0 (v t) (q t)) *
          dA (v s) (q s)) 0 := by
    simpa only [smul_eq_mul] using!
      (HasDerivAt.fun_finsetProd (u := Finset.univ)
        (fun s _ => hA (v s) (q s)))
  have hd : HasDerivAt (fun z : ℂ => FrameContraction.transform (A z) (T z) v)
      (∑ q : Slots r → Index,
        ((∑ s : Slots r, (∏ t ∈ Finset.univ.erase s, A 0 (v t) (q t)) *
          dA (v s) (q s)) * T 0 q +
        (∏ s : Slots r, A 0 (v s) (q s)) * dT q)) 0 := by
    exact HasDerivAt.fun_sum (fun q _ => (hp q).fun_mul (hT q))
  apply hd.congr_deriv
  calc
    _ = (∑ q : Slots r → Index, (∏ s : Slots r, A 0 (v s) (q s)) * dT q) +
        ∑ q : Slots r → Index, ∑ s : Slots r,
          ((∏ t ∈ Finset.univ.erase s, A 0 (v t) (q t)) * dA (v s) (q s)) *
            T 0 q := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul]
      ring
    _ = _ := by
      unfold FrameContraction.transform frameDerivative
      rw [Finset.sum_comm]

/-- The computed coordinate derivative of a parallel frame at one point.
The first index of Gamma is the old lower vector input; the second is output. -/
def parallelFrameDerivative (Gamma : Index → Index → ℂ) (A : Index → Point) :
    Index → Point := fun i j => -∑ m : Index, Gamma m j * A i m

private theorem restore_update {r : ℕ} (q : Slots r → Index) (s : Slots r) (m : Index) :
    Function.update (Function.update q s m) s (q s) = q := by
  classical
  funext t
  by_cases ht : t = s
  · subst t
    simp only [Function.update_self]
  · simp only [Function.update_of_ne ht]

private def slotSwap {r : ℕ} (s : Slots r) :
    ((Slots r → Index) × Index) ≃ ((Slots r → Index) × Index) where
  toFun z := (Function.update z.1 s z.2, z.1 s)
  invFun z := (Function.update z.1 s z.2, z.1 s)
  left_inv z := by
    apply Prod.ext
    · exact restore_update z.1 s z.2
    · exact Function.update_self s z.2 z.1
  right_inv z := by
    apply Prod.ext
    · exact restore_update z.1 s z.2
    · exact Function.update_self s z.2 z.1

private theorem erase_product_update {r : ℕ} (A : Index → Point)
    (v q : Slots r → Index) (s : Slots r) (m : Index) :
    (∏ t ∈ Finset.univ.erase s, A (v t) (Function.update q s m t)) =
      ∏ t ∈ Finset.univ.erase s, A (v t) (q t) := by
  classical
  apply Finset.prod_congr rfl
  intro t ht
  rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

private theorem product_update {r : ℕ} (A : Index → Point)
    (v q : Slots r → Index) (s : Slots r) (m : Index) :
    (∏ t : Slots r, A (v t) (Function.update q s m t)) =
      A (v s) m * ∏ t ∈ Finset.univ.erase s, A (v t) (q t) := by
  classical
  calc
    _ = A (v s) m *
        ∏ t ∈ Finset.univ.erase s, A (v t) (Function.update q s m t) := by
      simpa only [Function.update_self] using
        (Finset.mul_prod_erase Finset.univ
          (fun t : Slots r => A (v t) (Function.update q s m t))
          (Finset.mem_univ s)).symm
    _ = _ := by rw [erase_product_update]

private theorem connection_reindex {r : ℕ} (Gamma : Index → Index → ℂ)
    (A : Index → Point) (T : (Slots r → Index) → ℂ)
    (v : Slots r → Index) (s : Slots r) :
    (∑ q : Slots r → Index, ∑ m : Index,
      ((∏ t ∈ Finset.univ.erase s, A (v t) (q t)) *
        (Gamma m (q s) * A (v s) m)) * T q) =
    ∑ q : Slots r → Index, ∑ m : Index,
      (∏ t : Slots r, A (v t) (q t)) *
        (Gamma (q s) m * T (Function.update q s m)) := by
  classical
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (slotSwap s)
  intro z
  rcases z with ⟨q, m⟩
  change _ = (∏ t : Slots r, A (v t) (Function.update q s m t)) *
    (Gamma (Function.update q s m s) (q s) *
      T (Function.update (Function.update q s m) s (q s)))
  rw [Function.update_self, restore_update, product_update]
  ring

private theorem parallel_one_slot {r : ℕ} (Gamma : Index → Index → ℂ)
    (A : Index → Point) (T : (Slots r → Index) → ℂ)
    (v : Slots r → Index) (s : Slots r) :
    (∑ q : Slots r → Index,
      ((∏ t ∈ Finset.univ.erase s, A (v t) (q t)) *
        parallelFrameDerivative Gamma A (v s) (q s)) * T q) =
    -(∑ q : Slots r → Index, (∏ t : Slots r, A (v t) (q t)) *
      (∑ m : Index, Gamma (q s) m * T (Function.update q s m))) := by
  classical
  calc
    _ = -(∑ q : Slots r → Index, ∑ m : Index,
        ((∏ t ∈ Finset.univ.erase s, A (v t) (q t)) *
          (Gamma m (q s) * A (v s) m)) * T q) := by
      simp only [parallelFrameDerivative, mul_neg, neg_mul, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_neg_distrib]
    _ = -(∑ q : Slots r → Index, ∑ m : Index,
        (∏ t : Slots r, A (v t) (q t)) *
          (Gamma (q s) m * T (Function.update q s m))) :=
      congrArg Neg.neg (connection_reindex Gamma A T v s)
    _ = _ := by simp only [Finset.mul_sum]

/-- Frame variation is the NEGATIVE action on every existing covariant slot.
This is a finite contraction identity, not a parallel-frame existence theorem. -/
theorem frameDerivative_parallel {r : ℕ} (Gamma : Index → Index → ℂ)
    (A : Index → Point) (T : (Slots r → Index) → ℂ) (v : Slots r → Index) :
    frameDerivative A (parallelFrameDerivative Gamma A) T v =
      -FrameContraction.transform A
        (ActualCovariantSlotCommutator.connectionAction Gamma T) v := by
  classical
  calc
    _ = ∑ s : Slots r,
        -(∑ q : Slots r → Index, (∏ t : Slots r, A (v t) (q t)) *
          (∑ m : Index, Gamma (q s) m * T (Function.update q s m))) := by
      unfold frameDerivative
      apply Finset.sum_congr rfl
      intro s _
      exact parallel_one_slot Gamma A T v s
    _ = _ := by
      simp only [Finset.sum_neg_distrib, FrameContraction.transform,
        ActualCovariantSlotCommutator.connectionAction, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm

/-- Ordinary differentiation in a computed parallel frame contracts the
ordinary component derivative minus the SAME all-slot connectionAction. -/
theorem hasDerivAt_transform_parallel {r : ℕ} (Gamma : Index → Index → ℂ)
    (A : ℂ → Index → Point) (T : ℂ → (Slots r → Index) → ℂ)
    (dT : (Slots r → Index) → ℂ)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j)
      (parallelFrameDerivative Gamma (A 0) i j) 0)
    (hT : ∀ q, HasDerivAt (fun z => T z q) (dT q) 0)
    (v : Slots r → Index) :
    HasDerivAt (fun z => FrameContraction.transform (A z) (T z) v)
      (FrameContraction.transform (A 0)
        (fun q => dT q - ActualCovariantSlotCommutator.connectionAction Gamma (T 0) q) v) 0 := by
  apply (hasDerivAt_transform A T (parallelFrameDerivative Gamma (A 0)) dT hA hT v).congr_deriv
  rw [frameDerivative_parallel]
  rw [← sub_eq_add_neg]
  simp only [FrameContraction.transform, mul_sub, Finset.sum_sub_distrib]

end ProjectiveTwistorEinsteinGerms.FrameContractionProductRule


/- Original recursive candidate weighted homogeneity; raw correction degree. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalCandidateWeightedHomogeneity

open FixedTangent Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalRecordHorizontal
open MvPolynomial
open scoped BigOperators

def rawWeight (z : OrderedCurvature.Variable) : ℕ := z.derivatives.length + 2

def recordWeight : RecordVariable → ℕ
  | .inl _ => 2
  | .inr ⟨r, _⟩ => r + 2

private theorem mkDerivation_weight {σ : Type*} (w : σ → ℕ) (shift : ℕ)
    (f : σ → MvPolynomial σ ℂ)
    (hf : ∀ i, IsWeightedHomogeneous w (f i) (w i + shift))
    {P : MvPolynomial σ ℂ} {n : ℕ} (hP : IsWeightedHomogeneous w P n) :
    IsWeightedHomogeneous w (MvPolynomial.mkDerivation ℂ f P) (n + shift) := by
  classical
  refine MvPolynomial.IsWeightedHomogeneous.induction_on
    (motive := fun p _ =>
      IsWeightedHomogeneous w (MvPolynomial.mkDerivation ℂ f p) (n + shift))
    ?_ ?_ ?_ hP
  · simpa only [map_zero] using isWeightedHomogeneous_zero ℂ w (n + shift)
  · intro p q _hp _hq ihp ihq
    rw [map_add]
    exact ihp.add ihq
  · intro d c hd
    rw [MvPolynomial.mkDerivation_monomial]
    apply (weightedHomogeneousSubmodule ℂ w (n + shift)).smul_mem c
    change IsWeightedHomogeneous w
      (∑ i ∈ d.support,
        MvPolynomial.monomial (d - Finsupp.single i 1) (d i : ℂ) • f i) (n + shift)
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro i hi
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hw := Finsupp.weight_sub_single_add (w := w) hdi
    have hm : IsWeightedHomogeneous w
        (MvPolynomial.monomial (d - Finsupp.single i 1) (d i : ℂ))
        (Finsupp.weight w (d - Finsupp.single i 1)) :=
      isWeightedHomogeneous_monomial _ _ _ rfl
    have he : Finsupp.weight w (d - Finsupp.single i 1) + (w i + shift) =
        n + shift := by omega
    simpa only [smul_eq_mul, he] using hm.mul (hf i)

private theorem aeval_weight {σ τ : Type*} (w : σ → ℕ) (w' : τ → ℕ)
    (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, IsWeightedHomogeneous w' (f i) (w i))
    {P : MvPolynomial σ ℂ} {n : ℕ} (hP : IsWeightedHomogeneous w P n) :
    IsWeightedHomogeneous w' (MvPolynomial.aeval f P) n := by
  classical
  refine MvPolynomial.IsWeightedHomogeneous.induction_on
    (motive := fun p _ => IsWeightedHomogeneous w' (MvPolynomial.aeval f p) n)
    ?_ ?_ ?_ hP
  · simpa only [map_zero] using isWeightedHomogeneous_zero ℂ w' n
  · intro p q _hp _hq ihp ihq
    rw [map_add]
    exact ihp.add ihq
  · intro d c hd
    have hProd : IsWeightedHomogeneous w'
        (∏ i ∈ d.support, f i ^ d i) (∑ i ∈ d.support, d i • w i) := by
      apply MvPolynomial.IsWeightedHomogeneous.prod
      intro i _hi
      exact (hf i).pow (d i)
    have hw : (∑ i ∈ d.support, d i • w i) = n := by
      simpa only [Finsupp.weight_apply, Finsupp.sum] using hd
    have he : MvPolynomial.aeval f (MvPolynomial.monomial d c) =
        MvPolynomial.C c * ∏ i ∈ d.support, f i ^ d i := by
      simp only [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod,
        map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
    rw [he]
    simpa only [hw] using hProd.C_mul c

theorem raw_symbol_weight (w : List Index) (q : Fin 4 → Index) :
    IsWeightedHomogeneous rawWeight (symbol w q) (w.length + 2) :=
  isWeightedHomogeneous_X ℂ rawWeight ⟨w, q⟩

theorem raw_derivative_weight (h : Index) {P : Poly} {n : ℕ}
    (hP : IsWeightedHomogeneous rawWeight P n) :
    IsWeightedHomogeneous rawWeight (derivative h P) (n + 1) := by
  change IsWeightedHomogeneous rawWeight
    (MvPolynomial.mkDerivation ℂ
      (fun z : OrderedCurvature.Variable => symbol (h :: z.derivatives) z.slots) P) (n + 1)
  apply mkDerivation_weight rawWeight 1 _ _ hP
  intro z
  have he : (h :: z.derivatives).length + 2 = rawWeight z + 1 := by
    simp only [List.length_cons, rawWeight]
  simpa only [he] using raw_symbol_weight (h :: z.derivatives) z.slots

theorem raw_orderedDerivative_weight (pre : List Index) {P : Poly} {n : ℕ}
    (hP : IsWeightedHomogeneous rawWeight P n) :
    IsWeightedHomogeneous rawWeight (orderedDerivative pre P) (n + pre.length) := by
  induction pre with
  | nil => simpa only [orderedDerivative, List.length_nil, Nat.add_zero] using hP
  | cons h pre ih =>
    simpa only [orderedDerivative, List.length_cons, Nat.add_assoc] using
      raw_derivative_weight h ih

private theorem raised_weight (a b c e : Index) :
    IsWeightedHomogeneous rawWeight (raised a b c e) 2 := by
  unfold raised
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro d _hd
  exact (raw_symbol_weight [] ![a, b, c, d]).C_mul (metricInverse e d)

private theorem slotAction_weight (v : List Index) (a b : Index) (q : Fin 4 → Index) :
    IsWeightedHomogeneous rawWeight (slotAction v a b q) (v.length + 4) := by
  have hOne : IsWeightedHomogeneous rawWeight
      (∑ i : Fin v.length, ∑ e : Index,
        raised a b (v.get i) e * symbol (v.set i e) q) (v.length + 4) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro i _hi
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro e _he
    have hl : (v.set i e).length = v.length := by simp
    have hs : IsWeightedHomogeneous rawWeight (symbol (v.set i e) q) (v.length + 2) := by
      simpa only [hl] using raw_symbol_weight (v.set i e) q
    have hd : 2 + (v.length + 2) = v.length + 4 := by omega
    simpa only [hd] using (raised_weight a b (v.get i) e).mul hs
  have hFour : IsWeightedHomogeneous rawWeight
      (∑ k : Fin 4, ∑ e : Index,
        raised a b (q k) e * symbol v (Function.update q k e)) (v.length + 4) := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro k _hk
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro e _he
    have hd : 2 + (v.length + 2) = v.length + 4 := by omega
    simpa only [hd] using (raised_weight a b (q k) e).mul
      (raw_symbol_weight v (Function.update q k e))
  exact hOne.neg.sub hFour

theorem correction_weight (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    IsWeightedHomogeneous rawWeight (correction pre suf a b q)
      (pre.length + suf.length + 4) := by
  have hh := raw_orderedDerivative_weight pre (slotAction_weight suf a b q)
  have he : (suf.length + 4) + pre.length = pre.length + suf.length + 4 := by omega
  simpa only [correction, he] using hh

private theorem count_derivative {P : Poly} {n : ℕ} (h : Index)
    (hP : IsWeightedHomogeneous (fun _ : OrderedCurvature.Variable => (1 : ℕ)) P n) :
    IsWeightedHomogeneous (fun _ : OrderedCurvature.Variable => (1 : ℕ))
      (derivative h P) n := by
  change IsWeightedHomogeneous (fun _ : OrderedCurvature.Variable => (1 : ℕ))
    (MvPolynomial.mkDerivation ℂ
      (fun z : OrderedCurvature.Variable => symbol (h :: z.derivatives) z.slots) P) n
  apply mkDerivation_weight (fun _ => 1) 0 _ _ hP
  intro z
  exact isWeightedHomogeneous_X ℂ (fun _ : OrderedCurvature.Variable => (1 : ℕ))
    ⟨h :: z.derivatives, z.slots⟩

/-- Every correction remains QUADRATIC in raw curvature variables, separately
from its jet weight. Constants/inverse-metric entries have degree zero. -/
theorem correction_quadratic (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    IsWeightedHomogeneous (fun _ : OrderedCurvature.Variable => (1 : ℕ))
      (correction pre suf a b q) 2 := by
  have hs (w : List Index) (t : Fin 4 → Index) :
      IsWeightedHomogeneous (fun _ : OrderedCurvature.Variable => (1 : ℕ)) (symbol w t) 1 :=
    isWeightedHomogeneous_X ℂ (fun _ : OrderedCurvature.Variable => (1 : ℕ))
      (⟨w, t⟩ : OrderedCurvature.Variable)
  have hr (c e : Index) :
      IsWeightedHomogeneous (fun _ : OrderedCurvature.Variable => (1 : ℕ)) (raised a b c e) 1 := by
    unfold raised
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro d _hd
    exact (hs [] ![a, b, c, d]).C_mul (metricInverse e d)
  have hSlot : IsWeightedHomogeneous (fun _ : OrderedCurvature.Variable => (1 : ℕ))
      (slotAction suf a b q) 2 := by
    apply MvPolynomial.IsWeightedHomogeneous.sub
    · apply MvPolynomial.IsWeightedHomogeneous.neg
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro i _hi
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro e _he
      exact (hr (suf.get i) e).mul (hs (suf.set i e) q)
    · apply MvPolynomial.IsWeightedHomogeneous.sum
      intro k _hk
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro e _he
      exact (hr (q k) e).mul (hs suf (Function.update q k e))
  change IsWeightedHomogeneous _ (orderedDerivative pre (slotAction suf a b q)) 2
  induction pre with
  | nil => exact hSlot
  | cons h pre ih => exact count_derivative h ih

private theorem record_variable_weight (r : ℕ) (q : ProjectionRow r) :
    IsWeightedHomogeneous recordWeight (originalRecordVariable r q) (r + 2) :=
  isWeightedHomogeneous_X ℂ recordWeight (.inr ⟨r, q⟩)

private theorem cosmological_weight :
    IsWeightedHomogeneous recordWeight cosmologicalVariable 2 :=
  isWeightedHomogeneous_X ℂ recordWeight (.inl ())

private theorem rhs_weight (r : ℕ)
    (hF : ∀ w a b c d, IsWeightedHomogeneous recordWeight
      (polynomialStage r w a b c d) (w.length + 2)) (row : Row r) :
    IsWeightedHomogeneous recordWeight
      (polynomialRightHandSide r (polynomialStage r) row) (r + 2) := by
  rcases row with ar | row
  · exact isWeightedHomogeneous_zero ℂ recordWeight (r + 2)
  rcases row with ⟨v, b, c⟩ | row
  · by_cases hr : r = 0
    · subst r
      exact cosmological_weight.mul (isWeightedHomogeneous_C recordWeight (metric b c))
    · simpa only [polynomialRightHandSide, ite_eq_right hr] using
        isWeightedHomogeneous_zero ℂ recordWeight (r + 2)
  rcases row with br | row
  · exact isWeightedHomogeneous_zero ℂ recordWeight (r + 2)
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · have hs := aeval_weight rawWeight recordWeight
      (fun z : OrderedCurvature.Variable =>
        polynomialStage r z.derivatives (z.slots 0) (z.slots 1) (z.slots 2) (z.slots 3))
      (fun z => hF _ _ _ _ _) (correction_weight (List.ofFn pre) (List.ofFn suf) a b q)
    have he : (List.ofFn pre).length + (List.ofFn suf).length + 4 = r + 2 := by
      simp only [List.length_ofFn]
      have hp := ps.property
      omega
    simpa only [polynomialRightHandSide, substituteRaw, he] using hs
  · cases r with
    | zero =>
      exact (record_variable_weight 0 (t, k)).add
        (cosmological_weight.mul (isWeightedHomogeneous_C recordWeight _))
    | succ r =>
      simp only [polynomialRightHandSide, scalarJet, map_zero, Pi.zero_apply,
        mul_zero, add_zero]
      exact record_variable_weight (r + 1) (t, k)

private theorem synthesis_weight (r n : ℕ) (b : Row r → RecordPolynomial)
    (hb : ∀ row, IsWeightedHomogeneous recordWeight (b row) n)
    (v : Fin r → Index) (a c d e : Index) :
    IsWeightedHomogeneous recordWeight (polynomialSynthesis r b v a c d e) n := by
  classical
  let : Fintype (Row r) := Fintype.ofFinite (Row r)
  unfold polynomialSynthesis
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro row _hr
  exact (hb row).mul (isWeightedHomogeneous_C recordWeight _)

private theorem stage_weight (r : ℕ) : ∀ w a b c d,
    IsWeightedHomogeneous recordWeight (polynomialStage r w a b c d) (w.length + 2) := by
  induction r with
  | zero =>
    intro w a b c d
    exact isWeightedHomogeneous_zero ℂ recordWeight (w.length + 2)
  | succ r ih =>
    intro w a b c d
    change IsWeightedHomogeneous recordWeight
      (polynomialReplaceTop r (polynomialStage r)
        (polynomialSynthesis r (polynomialRightHandSide r (polynomialStage r))) w a b c d)
      (w.length + 2)
    by_cases hw : w.length = r
    · simp only [polynomialReplaceTop, dite_eq_left hw]
      have hc := synthesis_weight r (r + 2) _ (rhs_weight r ih)
        (tupleOfWord w hw) a b c d
      simpa only [hw] using hc
    · simp only [polynomialReplaceTop, dite_eq_right hw]
      exact ih w a b c d

theorem polynomialCandidate_weight (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    IsWeightedHomogeneous recordWeight (polynomialCandidate r v a b c d) (r + 2) :=
  synthesis_weight r (r + 2) _ (rhs_weight r (stage_weight r)) v a b c d

private theorem coefficientMap_weight (r n : ℕ) (J : PolynomialJet r)
    (hJ : ∀ v a b c d, IsWeightedHomogeneous recordWeight (J v a b c d) n)
    (row : Row r) :
    IsWeightedHomogeneous recordWeight (coefficientMapPolynomial r J row) n := by
  classical
  unfold coefficientMapPolynomial
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro v _hv
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro a _ha
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro b _hb
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro c _hc
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro d _hd
  exact (hJ v a b c d).mul (isWeightedHomogeneous_C recordWeight _)

/-- The rank-r record generator has weighted image r+3. This retains the
rank-r projection of pre_h C_(r+1), not a rank-(r+1) projection. -/
theorem HRecord_originalRecordVariable_weight (h : Index) (r : ℕ) (q : ProjectionRow r) :
    IsWeightedHomogeneous recordWeight (HRecord h (originalRecordVariable r q)) (r + 3) := by
  rw [HRecord_originalRecordVariable]
  apply coefficientMap_weight r (r + 3)
  intro v a b c d
  have he : (r + 1) + 2 = r + 3 := by omega
  simpa only [he] using polynomialCandidate_weight (r + 1) (Fin.cons h v) a b c d

end ProjectiveTwistorEinsteinGerms.OriginalCandidateWeightedHomogeneity


/- Computed original vertical finite kernels and algebraic/innermost row actions. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalRecordVertical

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities
open OriginalRecordCoefficientMapDerivation RawPositiveVerticalMixedBracket
open scoped BigOperators

/-- Positive insertion in all derivative AND all four curvature positions. -/
def positiveJetAction (B : Point →ₗ[ℂ] Point) (r : ℕ) (J : PolynomialJet r) :
    PolynomialJet r := fun v a b c d =>
  (∑ i : Fin r, ∑ e : Index,
    MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
      J (Function.update v i e) a b c d) +
  ∑ k : Fin 4, ∑ e : Index,
    MvPolynomial.C (B (Pi.single (![a, b, c, d] k) (1 : ℂ)) e) *
      J v ((Function.update ![a, b, c, d] k e) 0)
        ((Function.update ![a, b, c, d] k e) 1)
        ((Function.update ![a, b, c, d] k e) 2)
        ((Function.update ![a, b, c, d] k e) 3)

/-- No private computed helper occurs in the public generator body. Lambda is
an independent original X variable, and is assigned zero separately. -/
def VRecord (B : Point →ₗ[ℂ] Point) :
    Derivation ℂ RecordPolynomial RecordPolynomial :=
  MvPolynomial.mkDerivation ℂ (fun x => match x with
    | .inl _ => 0
    | .inr ⟨r, q⟩ => coefficientMapPolynomial r
        (positiveJetAction B r (polynomialCandidate r))
        (.inr (.inr (.inr (.inr q)))))

theorem VRecord_cosmologicalVariable (B : Point →ₗ[ℂ] Point) :
    VRecord B cosmologicalVariable = 0 := by
  simp only [VRecord, cosmologicalVariable, MvPolynomial.mkDerivation_X]

theorem VRecord_originalRecordVariable (B : Point →ₗ[ℂ] Point)
    (r : ℕ) (q : ProjectionRow r) :
    VRecord B (originalRecordVariable r q) =
      coefficientMapPolynomial r (positiveJetAction B r (polynomialCandidate r))
        (.inr (.inr (.inr (.inr q)))) := by
  simp only [VRecord, originalRecordVariable, MvPolynomial.mkDerivation_X]

private theorem derivation_C
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (c : ℂ) :
    D (MvPolynomial.C c) = 0 := by
  change D (algebraMap ℂ RecordPolynomial c) = 0
  exact D.map_algebraMap c

/-- The exact derivative of the SAME five original rows, without a completion
or ideal-stability hypothesis. It does not assert covariance of their action. -/
theorem VRecord_coefficient_rows (B : Point →ₗ[ℂ] Point) (r : ℕ) :
    coefficientMapPolynomial r
        (fun v a b c d => VRecord B (polynomialCandidate r v a b c d)) =
      fun row => VRecord B (polynomialRightHandSide r (polynomialStage r) row) := by
  rw [← derivation_coefficientMapPolynomial]
  rw [ActualOriginalCandidateConsistency.polynomialCandidate_all_rows]

/-- The projection row of the desired action comparison is CLOSED directly
from the original generator, retaining the scalar-jet term and both averages. -/
theorem VRecord_projection (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (q : ProjectionRow r) :
    coefficientMapPolynomial r
        (fun v a b c d => VRecord B (polynomialCandidate r v a b c d))
        (.inr (.inr (.inr (.inr q)))) =
      coefficientMapPolynomial r (positiveJetAction B r (polynomialCandidate r))
        (.inr (.inr (.inr (.inr q)))) := by
  rcases q with ⟨t, k⟩
  rw [VRecord_coefficient_rows]
  change VRecord B (originalRecordVariable r (t, k) + cosmologicalVariable *
    MvPolynomial.C (coefficientMap r (scalarJet r 1)
      (.inr (.inr (.inr (.inr (t, k))))))) = _
  simp only [map_add, Derivation.leibniz, smul_eq_mul,
    VRecord_originalRecordVariable, VRecord_cosmologicalVariable, derivation_C,
    mul_zero, add_zero]

/-- Word-coordinate version of the SAME positive raw insertion. -/
def positiveRawAction (B : Point →ₗ[ℂ] Point) (F : PolynomialRawFamily)
    (w : List Index) (q : Fin 4 → Index) : RecordPolynomial :=
  (∑ i : Fin w.length, ∑ e : Index,
    MvPolynomial.C (B (Pi.single (w.get i) (1 : ℂ)) e) *
      F (w.set i e) (q 0) (q 1) (q 2) (q 3)) +
  ∑ k : Fin 4, ∑ e : Index,
    MvPolynomial.C (B (Pi.single (q k) (1 : ℂ)) e) *
      F w ((Function.update q k e) 0) ((Function.update q k e) 1)
        ((Function.update q k e) 2) ((Function.update q k e) 3)

theorem substituteRaw_vertical_symbol (B : Point →ₗ[ℂ] Point)
    (F : PolynomialRawFamily) (w : List Index) (q : Fin 4 → Index) :
    substituteRaw F (verticalRaw B (symbol w q)) = positiveRawAction B F w q := by
  classical
  simp only [verticalRaw, symbol, MvPolynomial.mkDerivation_X, positiveRawAction,
    map_add, map_sum, map_mul, substituteRaw, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]

/-- Bounded generator data are needed ONLY through n. In the application to
an order-r correction, n=pre.length+suf.length=r-2, so they are strict IH data.
No full intertwining, consistency, or independent-Lambda action is a premise. -/
theorem bounded_vertical_substituteRaw_chainrule
    (B : Point →ₗ[ℂ] Point) (F : PolynomialRawFamily)
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (n : ℕ)
    (hGenerator : ∀ (w : List Index), w.length ≤ n → ∀ q : Fin 4 → Index,
      D (F w (q 0) (q 1) (q 2) (q 3)) = positiveRawAction B F w q)
    (P : Poly) (hP : P ∈ bounded n) :
    D (substituteRaw F P) = substituteRaw F (verticalRaw B P) := by
  induction hP using Algebra.adjoin_induction with
  | mem p hp =>
      rcases hp with ⟨x, hx, rfl⟩
      change D (substituteRaw F (symbol x.derivatives x.slots)) =
        substituteRaw F (verticalRaw B (symbol x.derivatives x.slots))
      rw [OriginalRecordBoundedChainRule.substituteRaw_symbol,
        substituteRaw_vertical_symbol]
      exact hGenerator x.derivatives hx x.slots
  | algebraMap c =>
      rw [(substituteRaw F).commutes, D.map_algebraMap,
        (verticalRaw B).map_algebraMap, map_zero]
  | add p q _hp _hq ihp ihq =>
      simp only [map_add, ihp, ihq]
  | mul p q _hp _hq ihp ihq =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ihp, ihq]

/-- The REQUIRED so(eta) condition gives the inverse-metric cancellation.
The ordinary transpose is used; eta is never replaced by an identity matrix. -/
theorem inverseMetric_skew (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (i j : Index) :
    (∑ e : Index, B (Pi.single e (1 : ℂ)) i * metricInverse e j) +
      (∑ e : Index, metricInverse i e * B (Pi.single e (1 : ℂ)) j) = 0 := by
  classical
  let C : Matrix Index Index ℂ := fun a b => B (Pi.single b (1 : ℂ)) a
  have hM : C.transpose * metric + metric * C = 0 := by
    ext a b
    change (∑ e : Index, C e a * metric e b) +
      (∑ e : Index, metric a e * C e b) = 0
    dsimp only [C]
    simpa only [mul_comm] using hSkew a b
  have hLeft : metricInverse * metric = 1 := by
    rw [metricInverse_eq_metric, metric_mul_self]
  have hRight : metric * metricInverse = 1 := by
    rw [metricInverse_eq_metric, metric_mul_self]
  have hInv : C * metricInverse + metricInverse * C.transpose = 0 := by
    calc
      _ = (metricInverse * C.transpose) * (metric * metricInverse) +
          (metricInverse * metric) * (C * metricInverse) := by
        rw [hLeft, hRight]
        simp only [Matrix.mul_one, Matrix.one_mul]
        exact add_comm _ _
      _ = metricInverse * (C.transpose * metric + metric * C) * metricInverse := by
        noncomm_ring
      _ = 0 := by rw [hM]; simp only [Matrix.mul_zero, Matrix.zero_mul]
  have h := congrArg (fun M : Matrix Index Index ℂ => M i j) hInv
  change (∑ e : Index, C i e * metricInverse e j) +
    (∑ e : Index, metricInverse i e * C j e) = 0 at h
  simpa only [C] using h

private theorem sum_swap_outer
    (F : Index → Index → Index → RecordPolynomial) :
    (∑ i : Index, ∑ j : Index, ∑ k : Index, F i j k) =
      ∑ k : Index, ∑ j : Index, ∑ i : Index, F i j k := by
  calc
    _ = ∑ j : Index, ∑ i : Index, ∑ k : Index, F i j k := Finset.sum_comm
    _ = ∑ j : Index, ∑ k : Index, ∑ i : Index, F i j k := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem contracted_action_rewrite
    (b I : Matrix Index Index ℂ) (F : Index → Index → RecordPolynomial) :
    (∑ i : Index, ∑ j : Index, MvPolynomial.C (I i j) *
      ((∑ k : Index, MvPolynomial.C (b i k) * F k j) +
        ∑ k : Index, MvPolynomial.C (b j k) * F i k)) =
    ∑ i : Index, ∑ j : Index,
      MvPolynomial.C ((∑ k : Index, b k i * I k j) +
        ∑ k : Index, I i k * b k j) * F i j := by
  classical
  have hFirst :
      (∑ i : Index, ∑ j : Index, ∑ k : Index,
        MvPolynomial.C (I i j * b i k) * F k j) =
      ∑ k : Index, ∑ j : Index, ∑ i : Index,
        MvPolynomial.C (b i k * I i j) * F k j := by
    rw [sum_swap_outer]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (I i j) (b i k)]
  have hSecond :
      (∑ i : Index, ∑ j : Index, ∑ k : Index,
        MvPolynomial.C (I i j * b j k) * F i k) =
      ∑ i : Index, ∑ k : Index, ∑ j : Index,
        MvPolynomial.C (I i j * b j k) * F i k := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  calc
    _ = (∑ i : Index, ∑ j : Index, ∑ k : Index,
        MvPolynomial.C (I i j * b i k) * F k j) +
        ∑ i : Index, ∑ j : Index, ∑ k : Index,
          MvPolynomial.C (I i j * b j k) * F i k := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, map_mul, mul_assoc]
    _ = _ := by
      rw [hFirst, hSecond]
      simp only [map_add, map_sum, add_mul, Finset.sum_mul, Finset.sum_add_distrib]

/-- Positive insertions in the TWO contracted slots cancel exactly. Other
free slots are untouched; their values can be held fixed inside F. -/
theorem inverseMetric_contracted_pair (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (F : Index → Index → RecordPolynomial) :
    (∑ i : Index, ∑ j : Index, MvPolynomial.C (metricInverse i j) *
      ((∑ k : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) k) * F k j) +
        ∑ k : Index, MvPolynomial.C (B (Pi.single j (1 : ℂ)) k) * F i k)) = 0 := by
  classical
  have h := contracted_action_rewrite
    (Matrix.of (fun i j : Index => B (Pi.single i (1 : ℂ)) j))
    metricInverse F
  refine h.trans ?_
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  change MvPolynomial.C
    ((∑ e : Index, B (Pi.single e (1 : ℂ)) i * metricInverse e j) +
      ∑ e : Index, metricInverse i e * B (Pi.single e (1 : ℂ)) j) * F i j = 0
  rw [inverseMetric_skew B hSkew i j, map_zero, zero_mul]



/-- Computed positive insertions in the OUTER derivative word only. The
remaining polynomial already contains its own tensor slots. -/
def prefixInsertion (B : Point →ₗ[ℂ] Point) : List Index → Poly → Poly
  | [], _ => 0
  | a :: pre, P =>
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) *
        orderedDerivative (e :: pre) P) + derivative a (prefixInsertion B pre P)

private theorem raw_derivation_const_mul (D : Derivation ℂ Poly Poly)
    (c : ℂ) (P : Poly) : D (MvPolynomial.C c * P) = MvPolynomial.C c * D P := by
  have hc : D (MvPolynomial.C c) = 0 := by
    change D (algebraMap ℂ Poly c) = 0
    exact D.map_algebraMap c
  rw [D.leibniz]
  simp only [hc, smul_eq_mul, mul_zero, add_zero]

/-- The computed recurrence counts EVERY outer position, including repeats. -/
theorem prefixInsertion_eq_sum (B : Point →ₗ[ℂ] Point) (pre : List Index) (P : Poly) :
    prefixInsertion B pre P =
      ∑ i : Fin pre.length, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (pre.get i) (1 : ℂ)) e) *
          orderedDerivative (pre.set i e) P := by
  classical
  induction pre with
  | nil => simp [prefixInsertion]
  | cons a pre ih =>
      have hD : derivative a
          (∑ i : Fin pre.length, ∑ e : Index,
            MvPolynomial.C (B (Pi.single (pre.get i) (1 : ℂ)) e) *
              orderedDerivative (pre.set i e) P) =
          ∑ i : Fin pre.length, ∑ e : Index,
            MvPolynomial.C (B (Pi.single (pre.get i) (1 : ℂ)) e) *
              orderedDerivative (a :: pre.set i e) P := by
        simp only [map_sum, raw_derivation_const_mul, orderedDerivative]
      have hSplit :
          (∑ i : Fin (a :: pre).length, ∑ e : Index,
            MvPolynomial.C (B (Pi.single ((a :: pre).get i) (1 : ℂ)) e) *
              orderedDerivative ((a :: pre).set i e) P) =
          (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) *
            orderedDerivative (e :: pre) P) +
          ∑ i : Fin pre.length, ∑ e : Index,
            MvPolynomial.C (B (Pi.single (pre.get i) (1 : ℂ)) e) *
              orderedDerivative (a :: pre.set i e) P := by
        change (∑ i : Fin (pre.length + 1), _) = _
        calc
          _ = (∑ e : Index, MvPolynomial.C
              (B (Pi.single ((a :: pre).get (0 : Fin (pre.length + 1))) (1 : ℂ)) e) *
                orderedDerivative ((a :: pre).set (0 : Fin (pre.length + 1)) e) P) +
              ∑ i : Fin pre.length, ∑ e : Index, MvPolynomial.C
                (B (Pi.single ((a :: pre).get i.succ) (1 : ℂ)) e) *
                  orderedDerivative ((a :: pre).set i.succ e) P := Fin.sum_univ_succ _
          _ = _ := rfl
      rw [prefixInsertion, ih, hD, hSplit]

/-- Exact vertical transport through EVERY ordered outer derivative, obtained
from the already computed raw mixed bracket, not a group-action sign guess. -/
theorem verticalRaw_orderedDerivative (B : Point →ₗ[ℂ] Point)
    (pre : List Index) (P : Poly) :
    verticalRaw B (orderedDerivative pre P) =
      orderedDerivative pre (verticalRaw B P) + prefixInsertion B pre P := by
  induction pre with
  | nil => simp only [orderedDerivative, prefixInsertion, add_zero]
  | cons a pre ih =>
      have h := verticalRaw_horizontal B a (orderedDerivative pre P)
      rw [ih, map_add] at h
      simp only [orderedDerivative, prefixInsertion]
      linear_combination h

/-- The already constructed completed polynomial family in word coordinates. -/
def candidatePolynomialRaw : PolynomialRawFamily :=
  fun w => polynomialCandidate w.length w.get

private theorem positiveRawAction_congr_word
    (B : Point →ₗ[ℂ] Point) (F G : PolynomialRawFamily) (w : List Index)
    (q : Fin 4 → Index)
    (h : ∀ u : List Index, u.length = w.length → F u = G u) :
    positiveRawAction B F w q = positiveRawAction B G w q := by
  classical
  unfold positiveRawAction
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro e _
    rw [h (w.set i e) (by simp)]
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro e _
    rw [h w rfl]

/-- All update words have the SAME lower length, so stage agreement suffices
for the whole positive action, not merely its unmodified value. -/
theorem positiveRawAction_stage_lower (B : Point →ₗ[ℂ] Point)
    (r : ℕ) (w : List Index) (hw : w.length < r) (q : Fin 4 → Index) :
    positiveRawAction B (polynomialStage r) w q =
      positiveRawAction B candidatePolynomialRaw w q := by
  apply positiveRawAction_congr_word
  intro u hu
  exact OriginalRecordHorizontal.polynomialStage_lower r u (by omega)

/-- This is the STRICT lower-word IH transfer needed inside correction.
It is not a premise of a claimed final all-r V law. -/
theorem stage_vertical_of_lower (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (hBelow : ∀ (w : List Index), w.length < r → ∀ q : Fin 4 → Index,
      VRecord B (candidatePolynomialRaw w (q 0) (q 1) (q 2) (q 3)) =
        positiveRawAction B candidatePolynomialRaw w q)
    (w : List Index) (hw : w.length < r) (q : Fin 4 → Index) :
    VRecord B (polynomialStage r w (q 0) (q 1) (q 2) (q 3)) =
      positiveRawAction B (polynomialStage r) w q := by
  rw [OriginalRecordHorizontal.polynomialStage_lower r w hw]
  change VRecord B (candidatePolynomialRaw w (q 0) (q 1) (q 2) (q 3)) = _
  rw [hBelow w hw q, positiveRawAction_stage_lower B r w hw q]

/-- The exact original correction at order r uses only orders at most r-2.
Thus its substitution derivative follows from STRICT lower-word data. No
formal row is pulled backwards through restrictPolynomial. -/
theorem correction_derivative_of_lower (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (hBelow : ∀ (w : List Index), w.length < r → ∀ q : Fin 4 → Index,
      VRecord B (candidatePolynomialRaw w (q 0) (q 1) (q 2) (q 3)) =
        positiveRawAction B candidatePolynomialRaw w q)
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index)
    (hr : pre.length + suf.length + 2 = r) :
    VRecord B (substituteRaw (polynomialStage r) (correction pre suf a b q)) =
      substituteRaw (polynomialStage r) (verticalRaw B (correction pre suf a b q)) := by
  apply bounded_vertical_substituteRaw_chainrule B (polynomialStage r)
    (VRecord B) (suf.length + pre.length)
  · intro w hw q'
    exact stage_vertical_of_lower B r hBelow w (by omega) q'
  · exact correction_mem_bounded pre suf a b q

end ProjectiveTwistorEinsteinGerms.OriginalRecordVertical


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalRowActions

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalRecordVertical
open scoped BigOperators

private def field (r : ℕ) (J : PolynomialJet r)
    (u : TensorCurvature.Slots r → Index) : RecordPolynomial :=
  J (fun i => u (.inl i)) (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

private def action {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (T : (σ → Index) → RecordPolynomial)
    (u : σ → Index) : RecordPolynomial :=
  ∑ s : σ, ∑ e : Index, MvPolynomial.C (B (Pi.single (u s) (1 : ℂ)) e) *
    T (Function.update u s e)

private theorem update_join_left {r : ℕ} (v : Fin r → Index)
    (q : Fin 4 → Index) (i : Fin r) (e : Index) :
    Function.update (Sum.elim v q) (.inl i) e = Sum.elim (Function.update v i e) q := by
  classical
  funext s
  cases s with
  | inl j => simp [Function.update]
  | inr k => simp [Function.update]

private theorem update_join_right {r : ℕ} (v : Fin r → Index)
    (q : Fin 4 → Index) (k : Fin 4) (e : Index) :
    Function.update (Sum.elim v q) (.inr k) e = Sum.elim v (Function.update q k e) := by
  classical
  funext s
  cases s with
  | inl i => simp [Function.update]
  | inr j => simp [Function.update]

private theorem action_field_joint (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (J : PolynomialJet r) (v : Fin r → Index) (a b c d : Index) :
    action B (field r J) (Sum.elim v ![a, b, c, d]) =
      positiveJetAction B r J v a b c d := by
  classical
  unfold action
  rw [Fintype.sum_sum_type]
  simp [field, positiveJetAction]

private theorem joint_restrictions (r : ℕ) (u : TensorCurvature.Slots r → Index) :
    Sum.elim (fun i => u (.inl i)) ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)] = u := by
  funext s
  cases s with
  | inl i => rfl
  | inr k => fin_cases k <;> rfl

private theorem action_field (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (J : PolynomialJet r) (u : TensorCurvature.Slots r → Index) :
    action B (field r J) u = positiveJetAction B r J
      (fun i => u (.inl i)) (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)) := by
  calc
    _ = action B (field r J)
        (Sum.elim (fun i => u (.inl i))
          ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)]) :=
      congrArg (action B (field r J)) (joint_restrictions r u).symm
    _ = _ := action_field_joint B r J _ _ _ _ _

private theorem action_add {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (T U : (σ → Index) → RecordPolynomial) (u : σ → Index) :
    action B (fun v => T v + U v) u = action B T u + action B U u := by
  simp only [action, mul_add, Finset.sum_add_distrib]

private theorem action_const_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (c : ℂ) (T : (σ → Index) → RecordPolynomial)
    (u : σ → Index) :
    action B (fun v => MvPolynomial.C c * T v) u = MvPolynomial.C c * action B T u := by
  classical
  simp only [action, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem action_finset_sum {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (S : Finset ι)
    (T : ι → (σ → Index) → RecordPolynomial) (u : σ → Index) :
    action B (fun v => ∑ i ∈ S, T i v) u = ∑ i ∈ S, action B (T i) u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, action, mul_zero, Finset.sum_const_zero]
  | @insert i S hi ih =>
      simp only [Finset.sum_insert hi, action_add, ih]

private theorem action_weighted_sum {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (B : Point →ₗ[ℂ] Point) (c : ι → ℂ)
    (T : ι → (σ → Index) → RecordPolynomial) (u : σ → Index) :
    action B (fun v => ∑ i : ι, MvPolynomial.C (c i) * T i v) u =
      ∑ i : ι, MvPolynomial.C (c i) * action B (T i) u := by
  rw [action_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact action_const_mul B (c i) (T i) u

private theorem update_comp_equiv {σ : Type*} [DecidableEq σ]
    (p : Equiv.Perm σ) (u : σ → Index) (s : σ) (e : Index) :
    (Function.update u (p s) e) ∘ p = Function.update (u ∘ p) s e := by
  funext t
  by_cases ht : t = s
  · subst t
    simp only [Function.comp_def, Function.update_self]
  · have hp : p t ≠ p s := fun h => ht (p.injective h)
    simp only [Function.comp_def, Function.update_of_ne ht, Function.update_of_ne hp]

private theorem action_reindex {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (p : Equiv.Perm σ)
    (T : (σ → Index) → RecordPolynomial) (u : σ → Index) :
    action B (fun v => T (v ∘ p)) u = action B T (u ∘ p) := by
  classical
  calc
    _ = ∑ s : σ, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (u (p s)) (1 : ℂ)) e) *
          T ((Function.update u (p s) e) ∘ p) :=
      (Equiv.sum_comp p (fun s : σ => ∑ e : Index,
        MvPolynomial.C (B (Pi.single (u s) (1 : ℂ)) e) *
          T ((Function.update u s e) ∘ p))).symm
    _ = _ := by
      unfold action
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro e _
      rw [update_comp_equiv]
      rfl

/-- The same finite positive action preserves ANY original slot-permutation
linear identity. The hypothesis is the tensor relation to preserve, not a
witness for the desired covariance law. No metric or frame assumption is used. -/
theorem positiveJetAction_permutation_relation {ι : Type*} [Fintype ι]
    (B : Point →ₗ[ℂ] Point) (r : ℕ) (J : PolynomialJet r)
    (c : ι → ℂ) (p : ι → Equiv.Perm (TensorCurvature.Slots r))
    (h : ∀ u : TensorCurvature.Slots r → Index,
      (∑ i : ι, MvPolynomial.C (c i) * J (fun j => u (p i (.inl j)))
        (u (p i (.inr 0))) (u (p i (.inr 1)))
        (u (p i (.inr 2))) (u (p i (.inr 3)))) = 0)
    (u : TensorCurvature.Slots r → Index) :
    (∑ i : ι, MvPolynomial.C (c i) * positiveJetAction B r J
      (fun j => u (p i (.inl j))) (u (p i (.inr 0))) (u (p i (.inr 1)))
      (u (p i (.inr 2))) (u (p i (.inr 3)))) = 0 := by
  classical
  have hField : (fun v => ∑ i : ι, MvPolynomial.C (c i) * field r J (v ∘ p i)) =
      (fun _ : TensorCurvature.Slots r → Index => (0 : RecordPolynomial)) := funext h
  have hd := congrArg (fun T => action B T u) hField
  rw [action_weighted_sum] at hd
  simp only [action_reindex, action_field] at hd
  simpa only [action, mul_zero, Finset.sum_const_zero, Function.comp_def] using hd


/-- Unrestricted coefficient extension of the EXACT four algebraic rows. -/
theorem coefficientMapPolynomial_algebraic (r : ℕ) (J : PolynomialJet r)
    (t : Fin 4) (v : Fin r → Index) (q : Fin 4 → Index) :
    coefficientMapPolynomial r J (.inl (t, v, q)) =
      ![J v (q 1) (q 0) (q 2) (q 3) + J v (q 0) (q 1) (q 2) (q 3),
        J v (q 0) (q 1) (q 3) (q 2) + J v (q 0) (q 1) (q 2) (q 3),
        J v (q 2) (q 3) (q 0) (q 1) - J v (q 0) (q 1) (q 2) (q 3),
        J v (q 0) (q 1) (q 2) (q 3) + J v (q 1) (q 2) (q 0) (q 3) +
          J v (q 2) (q 0) (q 1) (q 3)] t := by
  apply recordEvaluation_ext
  intro U Lambda
  rw [evaluate_coefficientMapPolynomial]
  fin_cases t <;>
    simp [coefficientMap, coordinate, evaluatePolynomialJet]

/-- Original innermost row, with its actual overwritten derivative position. -/
theorem coefficientMapPolynomial_bianchi (r : ℕ) (J : PolynomialJet r)
    (i : {i : Fin r // i.val + 1 = r}) (v : Fin r → Index) (q : Fin 5 → Index) :
    coefficientMapPolynomial r J (.inr (.inr (.inl (i, v, q)))) =
      J (Function.update v i.val (q 0)) (q 1) (q 2) (q 3) (q 4) +
      J (Function.update v i.val (q 1)) (q 2) (q 0) (q 3) (q 4) +
      J (Function.update v i.val (q 2)) (q 0) (q 1) (q 3) (q 4) := by
  apply recordEvaluation_ext
  intro U Lambda
  rw [evaluate_coefficientMapPolynomial]
  simp [coefficientMap, coordinate, evaluatePolynomialJet]

/-- All four original curvature relations are preserved; NO derivative-slot
symmetry or homogeneous completion is added. -/
theorem positiveJetAction_algebraic_rows (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (J : PolynomialJet r)
    (hRows : ∀ z : AlgebraicRow r, coefficientMapPolynomial r J (.inl z) = 0)
    (z : AlgebraicRow r) :
    coefficientMapPolynomial r (positiveJetAction B r J) (.inl z) = 0 := by
  classical
  rcases z with ⟨t, v, q⟩
  have hOriginal (t : Fin 4) (w : Fin r → Index) (p : Fin 4 → Index) :=
    hRows (t, w, p)
  simp only [coefficientMapPolynomial_algebraic] at hOriginal ⊢
  fin_cases t
  · let p : Fin 2 → Equiv.Perm (TensorCurvature.Slots r) :=
      ![TensorCurvature.curvaturePerm r (Equiv.swap 0 1), Equiv.refl _]
    have h := positiveJetAction_permutation_relation B r J (fun _ : Fin 2 => 1) p
      (by
        intro u
        simpa [p, Fin.sum_univ_two, TensorCurvature.curvaturePerm,
          Equiv.swap_apply_def] using
          hOriginal 0 (fun i => u (.inl i))
            ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)])
      (Sum.elim v q)
    simpa [p, Fin.sum_univ_two, TensorCurvature.curvaturePerm,
      Equiv.swap_apply_def] using h
  · let p : Fin 2 → Equiv.Perm (TensorCurvature.Slots r) :=
      ![TensorCurvature.curvaturePerm r (Equiv.swap 2 3), Equiv.refl _]
    have h := positiveJetAction_permutation_relation B r J (fun _ : Fin 2 => 1) p
      (by
        intro u
        simpa [p, Fin.sum_univ_two, TensorCurvature.curvaturePerm,
          Equiv.swap_apply_def] using
          hOriginal 1 (fun i => u (.inl i))
            ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)])
      (Sum.elim v q)
    simpa [p, Fin.sum_univ_two, TensorCurvature.curvaturePerm,
      Equiv.swap_apply_def] using h
  · let p : Fin 2 → Equiv.Perm (TensorCurvature.Slots r) :=
      ![TensorCurvature.curvaturePerm r (Equiv.swap 0 2 * Equiv.swap 1 3), Equiv.refl _]
    have h := positiveJetAction_permutation_relation B r J (![1, -1] : Fin 2 → ℂ) p
      (by
        intro u
        simpa [p, Fin.sum_univ_two, TensorCurvature.curvaturePerm,
          Equiv.Perm.mul_apply, Equiv.swap_apply_def, sub_eq_add_neg] using
          hOriginal 2 (fun i => u (.inl i))
            ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)])
      (Sum.elim v q)
    simpa [p, Fin.sum_univ_two, TensorCurvature.curvaturePerm,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def, sub_eq_add_neg] using h
  · let p : Fin 3 → Equiv.Perm (TensorCurvature.Slots r) :=
      ![Equiv.refl _, TensorCurvature.cycle (.inr 0) (.inr 1) (.inr 2),
        TensorCurvature.cycle (.inr 0) (.inr 2) (.inr 1)]
    have h := positiveJetAction_permutation_relation B r J (fun _ : Fin 3 => 1) p
      (by
        intro u
        simpa [p, Fin.sum_univ_succ, add_assoc, TensorCurvature.cycle,
          Equiv.Perm.mul_apply, Equiv.swap_apply_def] using
          hOriginal 3 (fun i => u (.inl i))
            ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)])
      (Sum.elim v q)
    simpa [p, Fin.sum_univ_succ, add_assoc, TensorCurvature.cycle,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h

/-- The innermost derivative position and first two curvature positions form
a three-cycle in the SAME r+4 slots. There is no extra unused v_i action. -/
theorem positiveJetAction_bianchi_rows (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (J : PolynomialJet r)
    (hRows : ∀ z : BianchiRow r,
      coefficientMapPolynomial r J (.inr (.inr (.inl z))) = 0)
    (z : BianchiRow r) :
    coefficientMapPolynomial r (positiveJetAction B r J)
      (.inr (.inr (.inl z))) = 0 := by
  classical
  rcases z with ⟨i, v, q⟩
  let p : Fin 3 → Equiv.Perm (TensorCurvature.Slots r) :=
    ![Equiv.refl _, TensorCurvature.cycle (.inl i.val) (.inr 0) (.inr 1),
      TensorCurvature.cycle (.inl i.val) (.inr 1) (.inr 0)]
  have hCycle (T : PolynomialJet r) (u : TensorCurvature.Slots r → Index) :
      (∑ k : Fin 3, MvPolynomial.C (1 : ℂ) *
        T (fun j => u (p k (.inl j))) (u (p k (.inr 0))) (u (p k (.inr 1)))
          (u (p k (.inr 2))) (u (p k (.inr 3)))) =
      T (fun j => u (.inl j)) (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)) +
      T (Function.update (fun j => u (.inl j)) i.val (u (.inr 0)))
        (u (.inr 1)) (u (.inl i.val)) (u (.inr 2)) (u (.inr 3)) +
      T (Function.update (fun j => u (.inl j)) i.val (u (.inr 1)))
        (u (.inl i.val)) (u (.inr 0)) (u (.inr 2)) (u (.inr 3)) := by
    rw [Fin.sum_univ_three]
    simp only [map_one, one_mul]
    change T (fun j => u (.inl j)) (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)) +
      T (fun j => u (TensorCurvature.cycle (.inl i.val) (.inr 0) (.inr 1) (.inl j)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 0) (.inr 1) (.inr 0)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 0) (.inr 1) (.inr 1)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 0) (.inr 1) (.inr 2)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 0) (.inr 1) (.inr 3))) +
      T (fun j => u (TensorCurvature.cycle (.inl i.val) (.inr 1) (.inr 0) (.inl j)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 1) (.inr 0) (.inr 0)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 1) (.inr 0) (.inr 1)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 1) (.inr 0) (.inr 2)))
        (u (TensorCurvature.cycle (.inl i.val) (.inr 1) (.inr 0) (.inr 3))) = _
    rw [TensorCurvature.cycle_derivative_tuple, TensorCurvature.cycle_derivative_tuple]
    simp [TensorCurvature.cycle, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have h := positiveJetAction_permutation_relation B r J (fun _ : Fin 3 => 1) p
    (by
      intro u
      rw [hCycle]
      have hz := hRows (i, (fun j => u (.inl j)),
        ![u (.inl i.val), u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)])
      rw [coefficientMapPolynomial_bianchi] at hz
      simpa using hz)
    (Sum.elim (Function.update v i.val (q 0)) ![q 1, q 2, q 3, q 4])
  rw [hCycle] at h
  rw [coefficientMapPolynomial_bianchi]
  simpa using h

/-- Actual application to the SAME unconditional completed candidate. -/
theorem candidate_positive_algebraic_rows (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (z : AlgebraicRow r) :
    coefficientMapPolynomial r (positiveJetAction B r (polynomialCandidate r)) (.inl z) = 0 := by
  apply positiveJetAction_algebraic_rows B r (polynomialCandidate r)
  intro z'
  simpa only [polynomialRightHandSide] using
    congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows r) (.inl z')

/-- Actual application to the original innermost row; r=0 is its empty type. -/
theorem candidate_positive_bianchi_rows (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (z : BianchiRow r) :
    coefficientMapPolynomial r (positiveJetAction B r (polynomialCandidate r))
      (.inr (.inr (.inl z))) = 0 := by
  apply positiveJetAction_bianchi_rows B r (polynomialCandidate r)
  intro z'
  simpa only [polynomialRightHandSide] using
    congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows r)
      (.inr (.inr (.inl z')))

end ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalRowActions


/- Original bare/Ricci/commutator naturality and full VRecord intertwining. -/
namespace ProjectiveTwistorEinsteinGerms.RawSlotActionVerticalNaturality

open FixedTangent PlaneWaves OrderedCurvature RawPositiveVerticalMixedBracket
open scoped BigOperators

private def cB (B : Point →ₗ[ℂ] Point) (i j : Index) : Poly :=
  MvPolynomial.C (B (Pi.single i (1 : ℂ)) j)

private def act {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (T : (σ → Index) → Poly) (v : σ → Index) : Poly :=
  ∑ s : σ, ∑ e : Index, cB B (v s) e * T (Function.update v s e)

private theorem pair_zero (i j : Index) : (![i, j] : Fin 2 → Index) 0 = i := rfl

private theorem pair_one (i j : Index) : (![i, j] : Fin 2 → Index) 1 = j := rfl

private theorem act_negative {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (T : (σ → Index) → Poly) (v : σ → Index) :
    act B (fun w => -T w) v = -act B T v := by
  simp only [act, mul_neg, Finset.sum_neg_distrib]

private theorem sum_fin_zero (F : Fin 0 → Poly) : (∑ i : Fin 0, F i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _hi
  exact Fin.elim0 i

private theorem update_left {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (v : σ → Index) (w : τ → Index) (s : σ) (e : Index) :
    Function.update (Sum.elim v w) (.inl s) e = Sum.elim (Function.update v s e) w := by
  funext t
  cases t with
  | inl t => by_cases ht : t = s <;> simp [ht]
  | inr t => simp

private theorem update_right {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (v : σ → Index) (w : τ → Index) (s : τ) (e : Index) :
    Function.update (Sum.elim v w) (.inr s) e = Sum.elim v (Function.update w s e) := by
  funext t
  cases t with
  | inl t => simp
  | inr t => by_cases ht : t = s <;> simp [ht]

private theorem rotate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (F : α → β → γ → Poly) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, F a b c := by
      apply Finset.sum_congr rfl
      intro a _ha
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem act_sum {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
    (B : Point →ₗ[ℂ] Point) (T : κ → (σ → Index) → Poly) (v : σ → Index) :
    act B (fun w => ∑ k, T k w) v = ∑ k, act B (T k) v := by
  simp only [act, Finset.mul_sum]
  exact rotate _

private theorem act_product {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (B : Point →ₗ[ℂ] Point) (R : (σ → Index) → Poly) (S : (τ → Index) → Poly)
    (v : σ → Index) (w : τ → Index) :
    act B (fun z => R (fun i => z (.inl i)) * S (fun j => z (.inr j))) (Sum.elim v w) =
      act B R v * S w + R v * act B S w := by
  unfold act
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, update_left, update_right,
    Finset.sum_mul, Finset.mul_sum]
  apply congrArg₂ (fun x y : Poly => x + y)
  · apply Finset.sum_congr rfl
    intro s _hs
    apply Finset.sum_congr rfl
    intro e _he
    ring
  · apply Finset.sum_congr rfl
    intro s _hs
    apply Finset.sum_congr rfl
    intro e _he
    ring

private theorem act_reindex {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (B : Point →ₗ[ℂ] Point) (e : σ ≃ τ) (T : (σ → Index) → Poly) (v : τ → Index) :
    act B (fun w => T (fun i => w (e i))) v = act B T (fun i => v (e i)) := by
  unfold act
  symm
  apply Fintype.sum_equiv e
  intro s
  apply Finset.sum_congr rfl
  intro m _hm
  have hu : (fun i => Function.update v (e s) m (e i)) =
      Function.update (fun i => v (e i)) s m := by
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using
      Function.update_comp_equiv v e (e s) m
  exact congrArg (fun w : σ → Index => cB B (v (e s)) m * T w) hu.symm

private theorem D_const_mul (D : Derivation ℂ Poly Poly) (c : ℂ) (P : Poly) :
    D (MvPolynomial.C c * P) = MvPolynomial.C c * D P := by
  have hc : D (MvPolynomial.C c) = 0 := by
    change D (algebraMap ℂ Poly c) = 0
    exact D.map_algebraMap c
  rw [D.leibniz]
  simp only [hc, smul_eq_mul, mul_zero, add_zero]

private def ins {σ : Type*} (v : σ → Index) (i j : Index) : (σ ⊕ Fin 2) → Index :=
  Sum.elim v ![i, j]

private def contract {σ : Type*} (T : ((σ ⊕ Fin 2) → Index) → Poly)
    (v : σ → Index) : Poly :=
  ∑ i : Index, ∑ j : Index, MvPolynomial.C (metricInverse i j) * T (ins v i j)

private theorem ins_update {σ : Type*} [DecidableEq σ]
    (v : σ → Index) (s : σ) (i j m : Index) :
    Function.update (ins v i j) (.inl s) m = ins (Function.update v s m) i j :=
  update_left v ![i, j] s m

private theorem ins_update_zero {σ : Type*} [DecidableEq σ]
    (v : σ → Index) (i j m : Index) :
    Function.update (ins v i j) (.inr 0) m = ins v m j := by
  funext t
  cases t with
  | inl t => simp [ins]
  | inr k => fin_cases k <;> simp [ins]

private theorem ins_update_one {σ : Type*} [DecidableEq σ]
    (v : σ → Index) (i j m : Index) :
    Function.update (ins v i j) (.inr 1) m = ins v i m := by
  funext t
  cases t with
  | inl t => simp [ins]
  | inr k => fin_cases k <;> simp [ins]

private theorem inverse_pair (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (F : Index → Index → Poly) :
    (∑ i, ∑ j, MvPolynomial.C (metricInverse i j) *
      ((∑ k, cB B i k * F k j) + ∑ k, cB B j k * F i k)) = 0 := by
  have hFirst :
      (∑ i, ∑ j, ∑ k, MvPolynomial.C (metricInverse i j) * (cB B i k * F k j)) =
      ∑ i, ∑ j, (∑ k, cB B k i * MvPolynomial.C (metricInverse k j)) * F i j := by
    simp only [Finset.sum_mul]
    rw [rotate]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _hj
    apply Finset.sum_congr rfl
    intro k _hk
    ring
  have hLast :
      (∑ i, ∑ j, ∑ k, MvPolynomial.C (metricInverse i j) * (cB B j k * F i k)) =
      ∑ i, ∑ j, (∑ k, MvPolynomial.C (metricInverse i k) * cB B k j) * F i j := by
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _hj
    apply Finset.sum_congr rfl
    intro k _hk
    ring
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hFirst, hLast, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _hj
  rw [← add_mul]
  have hi := congrArg (MvPolynomial.C : ℂ →+* Poly)
    (OriginalRecordVertical.inverseMetric_skew B hSkew i j)
  have hz : (∑ k, cB B k i * MvPolynomial.C (metricInverse k j)) +
      (∑ k, MvPolynomial.C (metricInverse i k) * cB B k j) = 0 := by
    simpa only [map_add, map_sum, map_mul, map_zero, cB] using hi
  rw [hz, zero_mul]

private theorem act_contract {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (T : ((σ ⊕ Fin 2) → Index) → Poly) (v : σ → Index) :
    contract (act B T) v = act B (contract T) v := by
  have hIns (i j : Index) : act B T (ins v i j) =
      (∑ s : σ, ∑ m : Index, cB B (v s) m * T (ins (Function.update v s m) i j)) +
        ∑ m : Index, (cB B i m * T (ins v m j) + cB B j m * T (ins v i m)) := by
    unfold act
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [ins_update, ins_update_zero, ins_update_one]
    simp only [ins, Sum.elim_inl, Sum.elim_inr, pair_zero, pair_one,
      Finset.sum_add_distrib]
  have hOuter :
      (∑ i, ∑ j, MvPolynomial.C (metricInverse i j) *
        ∑ s : σ, ∑ m : Index, cB B (v s) m * T (ins (Function.update v s m) i j)) =
      act B (contract T) v := by
    simp only [act, contract, Finset.mul_sum]
    calc
      _ = ∑ s : σ, ∑ i : Index, ∑ j : Index, ∑ m : Index,
          MvPolynomial.C (metricInverse i j) * (cB B (v s) m * T (ins (Function.update v s m) i j)) :=
        rotate _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _hs
        rw [rotate]
        apply Finset.sum_congr rfl
        intro m _hm
        apply Finset.sum_congr rfl
        intro i _hi
        apply Finset.sum_congr rfl
        intro j _hj
        ring
  have hInner :
      (∑ i : Index, ∑ j : Index, MvPolynomial.C (metricInverse i j) *
        ∑ m : Index,
          (cB B i m * T (ins v m j) + cB B j m * T (ins v i m))) = 0 := by
    simpa only [Finset.sum_add_distrib] using
      inverse_pair B hSkew (fun i j => T (ins v i j))
  calc
    contract (act B T) v =
        (∑ i : Index, ∑ j : Index, MvPolynomial.C (metricInverse i j) *
          ∑ s : σ, ∑ m : Index,
            cB B (v s) m * T (ins (Function.update v s m) i j)) +
        (∑ i : Index, ∑ j : Index, MvPolynomial.C (metricInverse i j) *
          ∑ m : Index,
            (cB B i m * T (ins v m j) + cB B j m * T (ins v i m))) := by
      simp only [contract, hIns, mul_add, Finset.sum_add_distrib]
    _ = act B (contract T) v := by
      rw [hOuter, hInner, add_zero]

private def routing {σ : Type*} [DecidableEq σ] (s : σ) :
    (Fin 4 ⊕ σ) ≃ ((Fin 2 ⊕ σ) ⊕ Fin 2) where
  toFun
    | .inl k => (![.inl (.inl 0), .inl (.inl 1), .inl (.inr s), .inr 1] :
        Fin 4 → (Fin 2 ⊕ σ) ⊕ Fin 2) k
    | .inr t => if t = s then .inr 0 else .inl (.inr t)
  invFun
    | .inl (.inl k) => (![.inl 0, .inl 1] : Fin 2 → Fin 4 ⊕ σ) k
    | .inl (.inr t) => if t = s then .inl 2 else .inr t
    | .inr k => (![.inr s, .inl 3] : Fin 2 → Fin 4 ⊕ σ) k
  left_inv z := by
    cases z with
    | inl k => fin_cases k <;> simp
    | inr t => by_cases ht : t = s <;> simp [ht]
  right_inv z := by
    cases z with
    | inl z =>
      cases z with
      | inl k => fin_cases k <;> rfl
      | inr t => by_cases ht : t = s <;> simp [ht]
    | inr k => fin_cases k <;> simp

private def routed {σ : Type*} [DecidableEq σ] (s : σ)
    (R : (Fin 4 → Index) → Poly) (S : (σ → Index) → Poly)
    (w : ((Fin 2 ⊕ σ) ⊕ Fin 2) → Index) : Poly :=
  R (fun k => w (routing s (.inl k))) * S (fun t => w (routing s (.inr t)))

private theorem routed_value {σ : Type*} [DecidableEq σ] (s : σ)
    (R : (Fin 4 → Index) → Poly) (S : (σ → Index) → Poly)
    (z : (Fin 2 ⊕ σ) → Index) (e d : Index) :
    routed s R S (ins z e d) =
      R ![z (.inl 0), z (.inl 1), z (.inr s), d] *
        S (Function.update (fun t => z (.inr t)) s e) := by
  have hR : (fun k => (ins z e d) (routing s (.inl k))) =
      ![z (.inl 0), z (.inl 1), z (.inr s), d] := by
    funext k
    fin_cases k <;> rfl
  have hS : (fun t => (ins z e d) (routing s (.inr t))) =
      Function.update (fun t => z (.inr t)) s e := by
    funext t
    by_cases ht : t = s <;> simp [routing, ins, ht]
  change R _ * S _ = _
  rw [hR, hS]

private theorem natural_routed {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point) (D : Derivation ℂ Poly Poly)
    (R : (Fin 4 → Index) → Poly) (S : (σ → Index) → Poly)
    (hR : ∀ v, D (R v) = act B R v) (hS : ∀ v, D (S v) = act B S v)
    (s : σ) (w : ((Fin 2 ⊕ σ) ⊕ Fin 2) → Index) :
    D (routed s R S w) = act B (routed s R S) w := by
  let T : ((Fin 4 ⊕ σ) → Index) → Poly :=
    fun v => R (fun k => v (.inl k)) * S (fun t => v (.inr t))
  have hD (v : (Fin 4 ⊕ σ) → Index) : D (T v) = act B T v := by
    let vR : Fin 4 → Index := fun k => v (.inl k)
    let vS : σ → Index := fun t => v (.inr t)
    have hv : v = Sum.elim vR vS := by
      funext k
      cases k <;> rfl
    have hp : act B T v = act B R vR * S vS + R vR * act B S vS := by
      calc
        _ = act B T (Sum.elim vR vS) := congrArg (act B T) hv
        _ = _ := act_product B R S vR vS
    change D (R vR * S vS) = act B T v
    rw [D.leibniz, hR, hS, hp]
    simp only [smul_eq_mul]
    ring
  change D (T (fun k => w (routing s k))) =
    act B (fun v => T (fun k => v (routing s k))) w
  calc
    _ = act B T (fun k => w (routing s k)) := hD (fun k => w (routing s k))
    _ = _ := (act_reindex B (routing s) T w).symm

private def bare {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : (Fin 4 → Index) → Poly) (S : (σ → Index) → Poly)
    (z : (Fin 2 ⊕ σ) → Index) : Poly :=
  -(∑ s : σ, contract (routed s R S) z)

private theorem natural_bare {σ : Type*} [Fintype σ] [DecidableEq σ]
    (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (D : Derivation ℂ Poly Poly)
    (R : (Fin 4 → Index) → Poly) (S : (σ → Index) → Poly)
    (hR : ∀ v, D (R v) = act B R v) (hS : ∀ v, D (S v) = act B S v)
    (z : (Fin 2 ⊕ σ) → Index) :
    D (bare R S z) = act B (bare R S) z := by
  have hD (s : σ) : D (contract (routed s R S) z) = act B (contract (routed s R S)) z := by
    calc
      _ = contract (fun w => D (routed s R S w)) z := by
        simp only [contract, map_sum, D_const_mul]
      _ = contract (act B (routed s R S)) z := by
        simp only [natural_routed B D R S hR hS]
      _ = _ := act_contract B hSkew _ z
  change D (-(∑ s : σ, contract (routed s R S) z)) =
    act B (fun w => -(∑ s : σ, contract (routed s R S) w)) z
  simp only [map_neg, map_sum, hD, act_negative, act_sum]

private theorem ofFn_update {n : ℕ} (v : Fin n → Index) (i : Fin n) (e : Index) :
    List.ofFn (Function.update v i e) = (List.ofFn v).set i e := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let t : Fin n → Index := fun j => v j.succ
    have hv : v = Fin.cons (v 0) t := by
      funext k
      exact Fin.cases rfl (fun j => rfl) k
    rw [hv]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.update_cons_zero, List.ofFn_cons, List.ofFn_cons]; rfl
    · rw [← Fin.cons_update, List.ofFn_cons, List.ofFn_cons, ih]; rfl

private theorem word_sum_ofFn {n : ℕ} (v : Fin n → Index) (F : Index → ℕ → Poly) :
    (∑ i : Fin (List.ofFn v).length, F ((List.ofFn v).get i) i.val) =
      ∑ i : Fin n, F (v i) i.val := by
  have hLen : (List.ofFn v).length = n := List.length_ofFn
  let e : Fin (List.ofFn v).length ≃ Fin n :=
    { toFun := Fin.cast hLen
      invFun := Fin.cast hLen.symm
      left_inv := by intro i; exact Fin.ext rfl
      right_inv := by intro i; exact Fin.ext rfl }
  apply Fintype.sum_equiv e
  intro i
  rw [List.get_ofFn]
  apply congrArg (fun j : Fin n => F (v j) i.val)
  exact Fin.ext rfl

private def rawTensor (n : ℕ) (v : (Fin n ⊕ Fin 4) → Index) : Poly :=
  symbol (List.ofFn (fun i => v (.inl i))) (fun k => v (.inr k))

private theorem rawTensor_vertical (B : Point →ₗ[ℂ] Point) (n : ℕ)
    (v : (Fin n ⊕ Fin 4) → Index) :
    verticalRaw B (rawTensor n v) = act B (rawTensor n) v := by
  let w : Fin n → Index := fun i => v (.inl i)
  let q : Fin 4 → Index := fun k => v (.inr k)
  have hv : v = Sum.elim w q := by funext s; cases s <;> rfl
  rw [hv]
  have hLeft (i : Fin n) (e : Index) :
      rawTensor n (Function.update (Sum.elim w q) (.inl i) e) =
        symbol ((List.ofFn w).set i e) q := by
    rw [update_left]
    change symbol (List.ofFn (Function.update w i e)) q = _
    rw [ofFn_update]
  have hRight (k : Fin 4) (e : Index) :
      rawTensor n (Function.update (Sum.elim w q) (.inr k) e) =
        symbol (List.ofFn w) (Function.update q k e) := by
    rw [update_right]
    rfl
  simp only [act, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hLeft, hRight]
  change verticalRaw B (symbol (List.ofFn w) q) = _
  simp only [verticalRaw, symbol, MvPolynomial.mkDerivation_X]
  apply congrArg₂ (fun L R : Poly => L + R)
  · change
      (∑ i : Fin (List.ofFn w).length, ∑ e : Index,
        cB B ((List.ofFn w).get i) e * symbol ((List.ofFn w).set i e) q) =
      ∑ i : Fin n, ∑ e : Index,
        cB B (w i) e * symbol ((List.ofFn w).set i e) q
    exact word_sum_ofFn w
      (fun c i => ∑ e : Index, cB B c e * symbol ((List.ofFn w).set i e) q)
  · rfl

private theorem curvature_vertical (B : Point →ₗ[ℂ] Point) (q : Fin 4 → Index) :
    verticalRaw B (symbol [] q) = act B (fun t => symbol [] t) q := by
  simp only [verticalRaw, symbol, MvPolynomial.mkDerivation_X, act, cB]
  apply add_eq_right.mpr
  apply Finset.sum_eq_zero
  intro i _hi
  exact Fin.elim0 i

private theorem rawTensor_left {n : ℕ} (w : Fin n → Index) (q : Fin 4 → Index)
    (i : Fin n) (e : Index) :
    rawTensor n (Function.update (Sum.elim w q) (.inl i) e) =
      symbol ((List.ofFn w).set i e) q := by
  rw [update_left]
  change symbol (List.ofFn (Function.update w i e)) q = _
  rw [ofFn_update]

private theorem rawTensor_right {n : ℕ} (w : Fin n → Index) (q : Fin 4 → Index)
    (k : Fin 4) (e : Index) :
    rawTensor n (Function.update (Sum.elim w q) (.inr k) e) =
      symbol (List.ofFn w) (Function.update q k e) := by
  rw [update_right]
  rfl

private theorem bare_word {n : ℕ} (w : Fin n → Index) (a b : Index)
    (q : Fin 4 → Index) :
    bare (fun t => symbol [] t) (rawTensor n) (Sum.elim ![a, b] (Sum.elim w q)) =
      slotAction (List.ofFn w) a b q := by
  rw [slotAction, word_sum_ofFn w (fun c i =>
    ∑ e : Index, raised a b c e * symbol ((List.ofFn w).set i e) q)]
  simp only [bare, contract, routed_value, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, pair_zero, pair_one, rawTensor_left, rawTensor_right,
    raised, Finset.sum_mul, mul_assoc]
  ring

private theorem update_pair_zero (a b e : Index) :
    Function.update (![a, b] : Fin 2 → Index) 0 e = ![e, b] := by
  funext k
  fin_cases k <;> simp

private theorem update_pair_one (a b e : Index) :
    Function.update (![a, b] : Fin 2 → Index) 1 e = ![a, e] := by
  funext k
  fin_cases k <;> simp

/-- Bare slotAction is a covariant tensor in ALL suffix/a/b/four-curvature
positions under the POSITIVE vertical insertion. The eta-skew condition is
the only structural input; both contracted insertions cancel internally. -/
theorem verticalRaw_slotAction (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    verticalRaw B (slotAction suf a b q) =
      (∑ i : Fin suf.length, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (suf.get i) (1 : ℂ)) e) *
          slotAction (suf.set i e) a b q) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * slotAction suf e b q) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) * slotAction suf a e q) +
      ∑ k : Fin 4, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (q k) (1 : ℂ)) e) *
          slotAction suf a b (Function.update q k e) := by
  have hNat := natural_bare B hSkew (verticalRaw B)
    (fun t => symbol [] t) (rawTensor suf.length)
    (curvature_vertical B) (rawTensor_vertical B suf.length)
    (Sum.elim ![a, b] (Sum.elim suf.get q))
  have hValue :
      bare (fun t => symbol [] t) (rawTensor suf.length)
        (Sum.elim ![a, b] (Sum.elim suf.get q)) = slotAction suf a b q := by
    simpa only [List.ofFn_get] using bare_word suf.get a b q
  rw [hValue] at hNat
  calc
    _ = act B (bare (fun t => symbol [] t) (rawTensor suf.length))
        (Sum.elim ![a, b] (Sum.elim suf.get q)) := hNat
    _ = _ := by
      simp only [act, Fintype.sum_sum_type, Fin.sum_univ_two,
        Sum.elim_inl, Sum.elim_inr, pair_zero, pair_one, update_left, update_right,
        update_pair_zero, update_pair_one, bare_word, ofFn_update, List.ofFn_get, cB]
      ring

end ProjectiveTwistorEinsteinGerms.RawSlotActionVerticalNaturality


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalRicciRows

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalRecordVertical
open scoped BigOperators

/-- The SAME first/last contraction as coefficientMap's original Ricci row. -/
def ricciPolynomial (r : ℕ) (J : PolynomialJet r) (v : Fin r → Index)
    (b c : Index) : RecordPolynomial :=
  ∑ a : Index, ∑ d : Index, MvPolynomial.C (metricInverse a d) * J v a b c d

theorem coefficientMapPolynomial_ricci (r : ℕ) (J : PolynomialJet r)
    (v : Fin r → Index) (b c : Index) :
    coefficientMapPolynomial r J (.inr (.inl (v, b, c))) = ricciPolynomial r J v b c := by
  apply recordEvaluation_ext
  intro U Lambda
  rw [evaluate_coefficientMapPolynomial]
  simp [coefficientMap, coordinate, evaluatePolynomialJet, ricciPolynomial,
    recordEvaluation, smul_eq_mul]

private def contraction (F : Index → Index → RecordPolynomial) : RecordPolynomial :=
  ∑ a : Index, ∑ d : Index, MvPolynomial.C (metricInverse a d) * F a d

private theorem contraction_add (F G : Index → Index → RecordPolynomial) :
    contraction (fun a d => F a d + G a d) = contraction F + contraction G := by
  simp only [contraction, mul_add, Finset.sum_add_distrib]

private theorem contraction_sum {ι : Type*} [Fintype ι]
    (F : ι → Index → Index → RecordPolynomial) :
    contraction (fun a d => ∑ i : ι, F i a d) = ∑ i : ι, contraction (F i) := by
  classical
  simp only [contraction, Finset.mul_sum]
  calc
    _ = ∑ a : Index, ∑ i : ι, ∑ d : Index,
        MvPolynomial.C (metricInverse a d) * F i a d := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem contraction_const_mul (c : ℂ) (F : Index → Index → RecordPolynomial) :
    contraction (fun a d => MvPolynomial.C c * F a d) =
      MvPolynomial.C c * contraction F := by
  classical
  simp only [contraction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- Exact free-slot decomposition. The other two curvature slots cancel by
the COMPUTED inverseMetric_contracted_pair, not by a supplied covariance law. -/
theorem positiveJetAction_ricci (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (r : ℕ) (J : PolynomialJet r) (v : Fin r → Index) (b c : Index) :
    ricciPolynomial r (positiveJetAction B r J) v b c =
      (∑ i : Fin r, ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
        ricciPolynomial r J (Function.update v i e) b c) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) *
        ricciPolynomial r J v e c) +
      ∑ e : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) *
        ricciPolynomial r J v b e := by
  classical
  have hExpand : (fun a d => positiveJetAction B r J v a b c d) =
      (fun a d =>
        (∑ i : Fin r, ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
          J (Function.update v i e) a b c d) +
        (∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) * J v a e c d) +
        (∑ e : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) * J v a b e d) +
        ((∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * J v e b c d) +
          ∑ e : Index, MvPolynomial.C (B (Pi.single d (1 : ℂ)) e) * J v a b c e)) := by
    funext a d
    simp only [positiveJetAction, Fin.sum_univ_four]
    change
      (∑ i : Fin r, ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
        J (Function.update v i e) a b c d) +
        ((∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * J v e b c d) +
          (∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) * J v a e c d) +
          (∑ e : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) * J v a b e d) +
          ∑ e : Index, MvPolynomial.C (B (Pi.single d (1 : ℂ)) e) * J v a b c e) = _
    ring
  have hPair : contraction (fun a d =>
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * J v e b c d) +
        ∑ e : Index, MvPolynomial.C (B (Pi.single d (1 : ℂ)) e) * J v a b c e) = 0 :=
    inverseMetric_contracted_pair B hSkew (fun a d => J v a b c d)
  have hDerivative : contraction (fun a d =>
      ∑ i : Fin r, ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
        J (Function.update v i e) a b c d) =
      ∑ i : Fin r, ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
        ricciPolynomial r J (Function.update v i e) b c := by
    calc
      _ = ∑ i : Fin r, contraction (fun a d =>
          ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
            J (Function.update v i e) a b c d) :=
        contraction_sum (fun i a d =>
          ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
            J (Function.update v i e) a b c d)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ e : Index, contraction (fun a d =>
              MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
                J (Function.update v i e) a b c d) :=
            contraction_sum (fun e a d =>
              MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
                J (Function.update v i e) a b c d)
          _ = _ := by
            apply Finset.sum_congr rfl
            intro e _
            exact contraction_const_mul (B (Pi.single (v i) (1 : ℂ)) e)
              (fun a d => J (Function.update v i e) a b c d)
  have hB : contraction (fun a d =>
      ∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) * J v a e c d) =
      ∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) *
        ricciPolynomial r J v e c := by
    rw [contraction_sum]
    apply Finset.sum_congr rfl
    intro e _
    exact contraction_const_mul _ _
  have hC : contraction (fun a d =>
      ∑ e : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) * J v a b e d) =
      ∑ e : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) *
        ricciPolynomial r J v b e := by
    rw [contraction_sum]
    apply Finset.sum_congr rfl
    intro e _
    exact contraction_const_mul _ _
  change contraction (fun a d => positiveJetAction B r J v a b c d) = _
  rw [hExpand, contraction_add, contraction_add, contraction_add, hPair, add_zero,
    hDerivative, hB, hC]

/-- Same completed candidate, all r. At r=0 the retained Lambda*eta vanishes
under the FREE two-slot action by hSkew; it is never discarded beforehand. -/
theorem candidate_positive_ricci_rows (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (r : ℕ) (z : RicciRow r) :
    coefficientMapPolynomial r (positiveJetAction B r (polynomialCandidate r))
      (.inr (.inl z)) = 0 := by
  classical
  rcases z with ⟨v, b, c⟩
  have hRicci (w : Fin r → Index) (i j : Index) :
      ricciPolynomial r (polynomialCandidate r) w i j =
        if r = 0 then cosmologicalVariable * MvPolynomial.C (metric i j) else 0 := by
    rw [← coefficientMapPolynomial_ricci]
    simpa only [polynomialRightHandSide] using
      congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows r)
        (.inr (.inl (w, i, j)))
  rw [coefficientMapPolynomial_ricci, positiveJetAction_ricci B hSkew]
  simp_rw [hRicci]
  by_cases hr : r = 0
  · subst r
    change
      (∑ i : Fin 0, ∑ e : Index, MvPolynomial.C (B (Pi.single (v i) (1 : ℂ)) e) *
        (cosmologicalVariable * MvPolynomial.C (metric b c))) +
        (∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) *
          (cosmologicalVariable * MvPolynomial.C (metric e c))) +
        (∑ e : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) *
          (cosmologicalVariable * MvPolynomial.C (metric b e))) = 0
    rw [Fintype.sum_empty, zero_add]
    have h := congrArg (fun z : ℂ => cosmologicalVariable * MvPolynomial.C z) (hSkew b c)
    calc
      _ = cosmologicalVariable *
          ((∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) *
            MvPolynomial.C (metric e c)) +
            ∑ e : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) *
              MvPolynomial.C (metric b e)) := by
        simp only [mul_add, Finset.mul_sum]
        apply congrArg₂ (fun X Y : RecordPolynomial => X + Y)
        · apply Finset.sum_congr rfl
          intro e _
          ring
        · apply Finset.sum_congr rfl
          intro e _
          ring
      _ = 0 := by
        simpa only [map_add, map_sum, map_mul, map_zero, mul_zero] using h
  · simp [hr]

end ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalRicciRows


namespace ProjectiveTwistorEinsteinGerms.OriginalVerticalCommutatorResidual

open FixedTangent PlaneWaves OrderedCurvature
open RawPositiveVerticalMixedBracket OriginalRecordVertical
open scoped BigOperators

private def bracket (a b : Index) (P : Poly) : Poly :=
  derivative a (derivative b P) - derivative b (derivative a P)

/-- The actual zero-prefix residual of the original commutator equation. -/
def bareResidual (suf : List Index) (a b : Index) (q : Fin 4 → Index) : Poly :=
  derivative a (derivative b (symbol suf q)) -
    derivative b (derivative a (symbol suf q)) - slotAction suf a b q

private theorem bareResidual_bracket (suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    bareResidual suf a b q = bracket a b (symbol suf q) - slotAction suf a b q := rfl

/-- The actual literal original residual, preserving both adjacent word orders. -/
def commutatorResidual (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) : Poly :=
  symbol (pre ++ a :: b :: suf) q - symbol (pre ++ b :: a :: suf) q -
    correction pre suf a b q

private theorem const_mul_derivation (D : Derivation ℂ Poly Poly) (c : ℂ) (P : Poly) :
    D (MvPolynomial.C c * P) = MvPolynomial.C c * D P := by
  have hc : D (MvPolynomial.C c) = 0 := by
    change D (algebraMap ℂ Poly c) = 0
    exact D.map_algebraMap c
  rw [D.leibniz]
  simp only [hc, smul_eq_mul, mul_zero, add_zero]

private theorem bracket_add (a b : Index) (P Q : Poly) :
    bracket a b (P + Q) = bracket a b P + bracket a b Q := by
  simp only [bracket, map_add]
  ring

private theorem bracket_sum {ι : Type*} [Fintype ι]
    (a b : Index) (P : ι → Poly) : bracket a b (∑ i : ι, P i) = ∑ i : ι, bracket a b (P i) := by
  simp only [bracket, map_sum, Finset.sum_sub_distrib]

private theorem bracket_const_mul (a b : Index) (c : ℂ) (P : Poly) :
    bracket a b (MvPolynomial.C c * P) = MvPolynomial.C c * bracket a b P := by
  simp only [bracket, const_mul_derivation, mul_sub]

private theorem vertical_bracket (B : Point →ₗ[ℂ] Point) (a b : Index) (P : Poly) :
    verticalRaw B (bracket a b P) = bracket a b (verticalRaw B P) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * bracket e b P) +
      ∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) * bracket a e P := by
  have ha := verticalRaw_horizontal B a (derivative b P)
  have hb := verticalRaw_horizontal B b (derivative a P)
  have hab := congrArg (derivative a) (verticalRaw_horizontal B b P)
  have hba := congrArg (derivative b) (verticalRaw_horizontal B a P)
  simp only [map_sub, map_sum, const_mul_derivation] at hab hba
  simp only [bracket, map_sub, mul_sub, Finset.sum_sub_distrib]
  linear_combination ha - hb + hab - hba

/-- All suffix, both distinguished directions, and all four curvature slots.
Both negative sums of slotAction remain inside the SAME residuals. -/
theorem verticalRaw_bareResidual (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    verticalRaw B (bareResidual suf a b q) =
      (∑ i : Fin suf.length, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (suf.get i) (1 : ℂ)) e) *
          bareResidual (suf.set i e) a b q) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) * bareResidual suf e b q) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) * bareResidual suf a e q) +
      ∑ k : Fin 4, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (q k) (1 : ℂ)) e) *
          bareResidual suf a b (Function.update q k e) := by
  classical
  have hSymbol : verticalRaw B (symbol suf q) =
      (∑ i : Fin suf.length, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (suf.get i) (1 : ℂ)) e) * symbol (suf.set i e) q) +
      ∑ k : Fin 4, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (q k) (1 : ℂ)) e) *
          symbol suf (Function.update q k e) := by
    simp only [verticalRaw, symbol, MvPolynomial.mkDerivation_X]
  change verticalRaw B (bracket a b (symbol suf q) - slotAction suf a b q) = _
  rw [map_sub, vertical_bracket, hSymbol,
    RawSlotActionVerticalNaturality.verticalRaw_slotAction B hSkew]
  simp only [bareResidual_bracket, bracket_add, bracket_sum, bracket_const_mul,
    mul_sub, Finset.sum_sub_distrib]
  ring

private theorem ordered_sub (pre : List Index) (P Q : Poly) :
    orderedDerivative pre (P - Q) = orderedDerivative pre P - orderedDerivative pre Q := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp only [orderedDerivative, ih, map_sub]

private theorem ordered_add (pre : List Index) (P Q : Poly) :
    orderedDerivative pre (P + Q) = orderedDerivative pre P + orderedDerivative pre Q := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp only [orderedDerivative, ih, map_add]

private theorem ordered_sum {ι : Type*} [Fintype ι] (pre : List Index) (P : ι → Poly) :
    orderedDerivative pre (∑ i : ι, P i) = ∑ i : ι, orderedDerivative pre (P i) := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp only [orderedDerivative, ih, map_sum]

private theorem ordered_const_mul (pre : List Index) (c : ℂ) (P : Poly) :
    orderedDerivative pre (MvPolynomial.C c * P) =
      MvPolynomial.C c * orderedDerivative pre P := by
  induction pre with
  | nil => rfl
  | cons a pre ih => simp only [orderedDerivative, ih, const_mul_derivation]

/-- This is the original residual, including the SAME ordered prefix. -/
theorem commutatorResidual_ordered (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    commutatorResidual pre suf a b q = orderedDerivative pre (bareResidual suf a b q) := by
  simp only [commutatorResidual, bareResidual, ordered_sub, derivative_symbol,
    orderedDerivative_symbol, correction]

/-- A literal finite linear combination of the SAME original residuals.
No ideal-stability or desired VRecord law is assumed. -/
theorem verticalRaw_commutatorResidual (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    verticalRaw B (commutatorResidual pre suf a b q) =
      (∑ i : Fin pre.length, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (pre.get i) (1 : ℂ)) e) *
          commutatorResidual (pre.set i e) suf a b q) +
      (∑ i : Fin suf.length, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (suf.get i) (1 : ℂ)) e) *
          commutatorResidual pre (suf.set i e) a b q) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) *
        commutatorResidual pre suf e b q) +
      (∑ e : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) e) *
        commutatorResidual pre suf a e q) +
      ∑ k : Fin 4, ∑ e : Index,
        MvPolynomial.C (B (Pi.single (q k) (1 : ℂ)) e) *
          commutatorResidual pre suf a b (Function.update q k e) := by
  classical
  simp_rw [commutatorResidual_ordered]
  rw [verticalRaw_orderedDerivative, verticalRaw_bareResidual B hSkew,
    prefixInsertion_eq_sum]
  simp only [ordered_add, ordered_sum, ordered_const_mul]
  ring

end ProjectiveTwistorEinsteinGerms.OriginalVerticalCommutatorResidual


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalIntertwining

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalRecordCoefficientMapDerivation
open RawPositiveVerticalMixedBracket OriginalRecordVertical
open OriginalRecordVerticalRowActions OriginalRecordVerticalRicciRows
open OriginalVerticalCommutatorResidual
open scoped BigOperators

private theorem evaluate_candidatePolynomialRaw (U : FreeLists ℂ) (Lambda : ℂ) :
    evaluatePolynomialRaw U Lambda candidatePolynomialRaw = candidateRaw U Lambda := by
  funext w a b c d
  have hP := congrArg (fun J : Jet w.length => J w.get a b c d)
    (evaluate_polynomialCandidate U Lambda w.length)
  have hR := congrArg (fun J : Jet w.length => J w.get a b c d)
    (atOrderJet_candidateRaw U Lambda w.length)
  change recordEvaluation U Lambda
    (polynomialCandidate w.length w.get a b c d) = candidateRaw U Lambda w a b c d
  exact hP.trans (by simpa only [atOrderJet, List.ofFn_get] using hR.symm)

private theorem candidatePolynomialRaw_ofFn (r : ℕ) (v : Fin r → Index) :
    candidatePolynomialRaw (List.ofFn v) = polynomialCandidate r v := by
  funext a b c d
  apply recordEvaluation_ext
  intro U Lambda
  have hE := congrArg (fun F : RawFamily => F (List.ofFn v) a b c d)
    (evaluate_candidatePolynomialRaw U Lambda)
  have hR := congrArg (fun J : Jet r => J v a b c d)
    (atOrderJet_candidateRaw U Lambda r)
  have hP := congrArg (fun J : Jet r => J v a b c d)
    (evaluate_polynomialCandidate U Lambda r)
  exact hE.trans (hR.trans hP.symm)

private theorem ofFn_update (n : ℕ) :
    ∀ (v : Fin n → Index) (i : Fin n) (e : Index),
      List.ofFn (Function.update v i e) = (List.ofFn v).set i e := by
  induction n with
  | zero => intro v i e; exact Fin.elim0 i
  | succ n ih =>
      intro v i e
      let t : Fin n → Index := fun j => v j.succ
      have hv : v = Fin.cons (v 0) t := by
        funext k
        exact Fin.cases rfl (fun j => rfl) k
      rw [hv]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.update_cons_zero, List.ofFn_cons, List.ofFn_cons]; rfl
      · rw [← Fin.cons_update, List.ofFn_cons, List.ofFn_cons, ih]; rfl

private theorem positiveRawAction_ofFn (B : Point →ₗ[ℂ] Point)
    (r : ℕ) (v : Fin r → Index) (q : Fin 4 → Index) :
    positiveRawAction B candidatePolynomialRaw (List.ofFn v) q =
      positiveJetAction B r (polynomialCandidate r) v (q 0) (q 1) (q 2) (q 3) := by
  classical
  have hLen : (List.ofFn v).length = r := List.length_ofFn
  let wordEquiv : Fin (List.ofFn v).length ≃ Fin r :=
    { toFun := Fin.cast hLen
      invFun := Fin.cast hLen.symm
      left_inv := by intro i; exact Fin.ext rfl
      right_inv := by intro i; exact Fin.ext rfl }
  have hq : (![q 0, q 1, q 2, q 3] : Fin 4 → Index) = q := by
    funext k
    fin_cases k <;> rfl
  unfold positiveRawAction positiveJetAction
  rw [hq]
  apply congrArg₂ (fun P Q : RecordPolynomial => P + Q)
  · apply Fintype.sum_equiv wordEquiv
    intro i
    apply Finset.sum_congr rfl
    intro e _
    have hSet : (List.ofFn v).set i e =
        List.ofFn (Function.update v (wordEquiv i) e) := by
      change (List.ofFn v).set (wordEquiv i).val e = _
      exact (ofFn_update r v (wordEquiv i) e).symm
    rw [hSet, candidatePolynomialRaw_ofFn]
    apply congrArg (fun z : Index => MvPolynomial.C (B (Pi.single z (1 : ℂ)) e) *
      polynomialCandidate r (Function.update v (wordEquiv i) e) (q 0) (q 1) (q 2) (q 3))
    rw [List.get_ofFn]
    apply congrArg v
    exact Fin.ext rfl
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro e _
    rw [candidatePolynomialRaw_ofFn]

private theorem positive_word (B : Point →ₗ[ℂ] Point)
    (w : List Index) (r : ℕ) (hw : w.length = r) (q : Fin 4 → Index) :
    positiveJetAction B r (polynomialCandidate r) (tupleOfWord w hw)
        (q 0) (q 1) (q 2) (q 3) = positiveRawAction B candidatePolynomialRaw w q := by
  cases hw
  change positiveJetAction B w.length (polynomialCandidate w.length) w.get
    (q 0) (q 1) (q 2) (q 3) = _
  simpa only [List.ofFn_get] using (positiveRawAction_ofFn B w.length w.get q).symm

private theorem substituteRaw_congr_bounded
    (F G : PolynomialRawFamily) (n : ℕ)
    (hFG : ∀ w : List Index, w.length ≤ n → F w = G w)
    (P : Poly) (hP : P ∈ bounded n) : substituteRaw F P = substituteRaw G P := by
  induction hP using Algebra.adjoin_induction with
  | mem p hp =>
      rcases hp with ⟨x, hx, rfl⟩
      change substituteRaw F (symbol x.derivatives x.slots) =
        substituteRaw G (symbol x.derivatives x.slots)
      rw [OriginalRecordBoundedChainRule.substituteRaw_symbol,
        OriginalRecordBoundedChainRule.substituteRaw_symbol, hFG x.derivatives hx]
  | algebraMap c => rw [(substituteRaw F).commutes, (substituteRaw G).commutes]
  | add p q _hp _hq ihp ihq => simp only [map_add, ihp, ihq]
  | mul p q _hp _hq ihp ihq => simp only [map_mul, ihp, ihq]

private theorem stage_substitute_eq (r n : ℕ) (hn : n < r)
    (P : Poly) (hP : P ∈ bounded n) :
    substituteRaw (polynomialStage r) P = substituteRaw candidatePolynomialRaw P := by
  apply substituteRaw_congr_bounded _ _ n _ P hP
  intro w hw
  exact OriginalRecordHorizontal.polynomialStage_lower r w (by omega)

private theorem substitute_candidate_residual_zero
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    substituteRaw candidatePolynomialRaw (commutatorResidual pre suf a b q) = 0 := by
  apply recordEvaluation_ext
  intro U Lambda
  let N := pre.length + suf.length + 2
  have hN := (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Lambda N).1
  have hF : FiniteCompletion N Lambda (candidateRaw U Lambda) :=
    (TensorCurvature.nativeFinite_iff_raw (candidateFamily U Lambda) N Lambda).mp hN
  have hC := (hF N (Nat.le_refl N)).commutator pre suf a b q (by rfl)
  rw [evaluate_substituteRaw, evaluate_candidatePolynomialRaw]
  simp only [commutatorResidual, map_sub, evaluate_symbol, map_zero]
  exact sub_eq_zero.mpr hC

private theorem substitute_candidate_vertical_residual_zero
    (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    substituteRaw candidatePolynomialRaw (verticalRaw B (commutatorResidual pre suf a b q)) = 0 := by
  rw [verticalRaw_commutatorResidual B hSkew]
  simp only [map_add, map_sum, map_mul]
  simp_rw [substitute_candidate_residual_zero]
  simp only [mul_zero, Finset.sum_const_zero, zero_add]

private theorem positiveRaw_commutator (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    positiveRawAction B candidatePolynomialRaw (pre ++ a :: b :: suf) q -
      positiveRawAction B candidatePolynomialRaw (pre ++ b :: a :: suf) q =
        substituteRaw candidatePolynomialRaw (verticalRaw B (correction pre suf a b q)) := by
  have h := substitute_candidate_vertical_residual_zero B hSkew pre suf a b q
  simp only [commutatorResidual, map_sub, substituteRaw_vertical_symbol] at h
  exact sub_eq_zero.mp h

private theorem coefficientMapPolynomial_comm (r : ℕ) (J : PolynomialJet r)
    (ps : {ps : Fin (r + 1) × Fin (r + 1) // ps.1.val + ps.2.val + 2 = r})
    (pre : Fin ps.val.1.val → Index) (suf : Fin ps.val.2.val → Index)
    (a b : Index) (q : Fin 4 → Index)
    (h1 : (List.ofFn pre ++ a :: b :: List.ofFn suf).length = r)
    (h2 : (List.ofFn pre ++ b :: a :: List.ofFn suf).length = r) :
    coefficientMapPolynomial r J (.inr (.inr (.inr (.inl ⟨ps, pre, suf, a, b, q⟩)))) =
      J (tupleOfWord (List.ofFn pre ++ a :: b :: List.ofFn suf) h1) (q 0) (q 1) (q 2) (q 3) -
      J (tupleOfWord (List.ofFn pre ++ b :: a :: List.ofFn suf) h2) (q 0) (q 1) (q 2) (q 3) := by
  apply recordEvaluation_ext
  intro U Lambda
  rw [evaluate_coefficientMapPolynomial]
  change wordCoordinate (List.ofFn pre ++ a :: b :: List.ofFn suf) q
      (evaluatePolynomialJet U Lambda J) -
    wordCoordinate (List.ofFn pre ++ b :: a :: List.ofFn suf) q
      (evaluatePolynomialJet U Lambda J) = _
  rw [wordCoordinate_apply, wordCoordinate_apply]
  simp only [liftTop, dite_eq_left h1, dite_eq_left h2, evaluatePolynomialJet, map_sub]

private theorem derivation_C (D : Derivation ℂ RecordPolynomial RecordPolynomial) (c : ℂ) :
    D (MvPolynomial.C c) = 0 := by
  change D (algebraMap ℂ RecordPolynomial c) = 0
  exact D.map_algebraMap c

/-- The original VRecord is intertwined with POSITIVE insertion in ALL r+4
slots for the SAME completed polynomial candidate, for every eta-skew B.
All five rows and their strict lower commutator terms are proved internally. -/
theorem VRecord_polynomialCandidate (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (r : ℕ) :
    (fun v a b c d => VRecord B (polynomialCandidate r v a b c d)) =
      positiveJetAction B r (polynomialCandidate r) := by
  classical
  induction r using Nat.strong_induction_on with
  | h r ih =>
      have hBelow (w : List Index) (hw : w.length < r) (q : Fin 4 → Index) :
          VRecord B (candidatePolynomialRaw w (q 0) (q 1) (q 2) (q 3)) =
            positiveRawAction B candidatePolynomialRaw w q := by
        have h := congrArg (fun J : PolynomialJet w.length => J w.get (q 0) (q 1) (q 2) (q 3))
          (ih w.length hw)
        have hRaw := (positiveRawAction_ofFn B w.length w.get q).symm
        change VRecord B (polynomialCandidate w.length w.get (q 0) (q 1) (q 2) (q 3)) = _
        simpa only [List.ofFn_get] using h.trans hRaw
      apply coefficientMapPolynomial_injective r
      funext row
      rcases row with z | row
      · calc
          _ = VRecord B (polynomialRightHandSide r (polynomialStage r) (.inl z)) :=
            congrFun (VRecord_coefficient_rows B r) (.inl z)
          _ = 0 := by change VRecord B 0 = 0; exact map_zero _
          _ = _ := (candidate_positive_algebraic_rows B r z).symm
      rcases row with z | row
      · rcases z with ⟨v, b, c⟩
        calc
          _ = VRecord B (polynomialRightHandSide r (polynomialStage r) (.inr (.inl (v, b, c)))) :=
            congrFun (VRecord_coefficient_rows B r) (.inr (.inl (v, b, c)))
          _ = 0 := by
            change VRecord B (if r = 0 then cosmologicalVariable * MvPolynomial.C (metric b c)
              else 0) = 0
            by_cases hr : r = 0
            · rw [ite_eq_left hr, Derivation.leibniz, VRecord_cosmologicalVariable, derivation_C]
              simp only [smul_eq_mul, mul_zero, add_zero]
            · rw [ite_eq_right hr, map_zero]
          _ = _ := (candidate_positive_ricci_rows B hSkew r (v, b, c)).symm
      rcases row with z | row
      · calc
          _ = VRecord B (polynomialRightHandSide r (polynomialStage r)
              (.inr (.inr (.inl z)))) :=
            congrFun (VRecord_coefficient_rows B r) (.inr (.inr (.inl z)))
          _ = 0 := by change VRecord B 0 = 0; exact map_zero _
          _ = _ := (candidate_positive_bianchi_rows B r z).symm
      rcases row with z | q
      · rcases z with ⟨ps, pre, suf, a, b, q⟩
        let preL := List.ofFn pre
        let sufL := List.ofFn suf
        let P := correction preL sufL a b q
        have hr : preL.length + sufL.length + 2 = r := by
          simpa only [preL, sufL, List.length_ofFn] using ps.property
        have h1 : (preL ++ a :: b :: sufL).length = r := by
          simp only [List.length_append, List.length_cons]
          omega
        have h2 : (preL ++ b :: a :: sufL).length = r := by
          simp only [List.length_append, List.length_cons]
          omega
        have hP : P ∈ bounded (sufL.length + preL.length) :=
          correction_mem_bounded preL sufL a b q
        have hStage := stage_substitute_eq r (sufL.length + preL.length) (by omega) P hP
        have hD := bounded_vertical_substituteRaw_chainrule B candidatePolynomialRaw
          (VRecord B) (sufL.length + preL.length)
          (fun w hw q' => hBelow w (by omega) q') P hP
        have hPos : coefficientMapPolynomial r (positiveJetAction B r (polynomialCandidate r))
            (.inr (.inr (.inr (.inl ⟨ps, pre, suf, a, b, q⟩)))) =
            positiveRawAction B candidatePolynomialRaw (preL ++ a :: b :: sufL) q -
              positiveRawAction B candidatePolynomialRaw (preL ++ b :: a :: sufL) q := by
          rw [coefficientMapPolynomial_comm r _ ps pre suf a b q h1 h2,
            positive_word B _ r h1 q, positive_word B _ r h2 q]
        calc
          _ = VRecord B (substituteRaw (polynomialStage r) P) := by
            simpa only [polynomialRightHandSide, preL, sufL, P] using
              congrFun (VRecord_coefficient_rows B r)
                (.inr (.inr (.inr (.inl ⟨ps, pre, suf, a, b, q⟩))))
          _ = VRecord B (substituteRaw candidatePolynomialRaw P) := congrArg (VRecord B) hStage
          _ = substituteRaw candidatePolynomialRaw (verticalRaw B P) := hD
          _ = positiveRawAction B candidatePolynomialRaw (preL ++ a :: b :: sufL) q -
              positiveRawAction B candidatePolynomialRaw (preL ++ b :: a :: sufL) q :=
            (positiveRaw_commutator B hSkew preL sufL a b q).symm
          _ = _ := hPos.symm
      · exact VRecord_projection B r q

end ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalIntertwining


/- Original spinor highest insertion and strict lower nonlinear Q. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalHighestInsertion

open FixedTangent Spinor HighestCurvature OrderZeroCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal
open scoped BigOperators

/-- Adding ONE fixed basis spinor to a symmetric component adds its 0/1 count. -/
def insertCount {n : ℕ} (s : SpinIndex) (k : Fin (n + 1)) : Fin ((n + 1) + 1) :=
  ⟨k.val + s.val, by have hs := s.isLt; have hk := k.isLt; omega⟩

/-- Literal insertion in the unprimed and primed factors, respectively. The
inverse record map restores the ORIGINAL symmetric tensor product. -/
def insertPlus (h : Index) (r : ℕ) : FreePlus ℂ (r + 1) →ₗ[ℂ] FreePlus ℂ r :=
  (mixedRecordLinearEquiv ℂ (r + 4) r).symm.toLinearMap.comp
    (LinearMap.pi fun k : Fin ((r + 4) + 1) × Fin (r + 1) =>
      mixedComponent ℂ ((r + 1) + 4) (r + 1)
        (insertCount h.1 k.1) (insertCount h.2 k.2))

/-- The negative factor order is small UNPRIMED first, big PRIMED second. -/
def insertMinus (h : Index) (r : ℕ) : FreeMinus ℂ (r + 1) →ₗ[ℂ] FreeMinus ℂ r :=
  (mixedRecordLinearEquiv ℂ r (r + 4)).symm.toLinearMap.comp
    (LinearMap.pi fun k : Fin (r + 1) × Fin ((r + 4) + 1) =>
      mixedComponent ℂ (r + 1) ((r + 1) + 4)
        (insertCount h.1 k.1) (insertCount h.2 k.2))

private def slotsCons {r : ℕ} (s : SpinIndex)
    (u : HighestSpinor.Slots r → SpinIndex) : HighestSpinor.Slots (r + 1) → SpinIndex :=
  Sum.elim (Fin.cons s (fun i => u (.inl i))) (fun k => u (.inr k))

private theorem onesCount_cons {n : ℕ} (s : SpinIndex) (p : Fin n → SpinIndex) :
    onesCount (Fin.cons s p) = insertCount s (onesCount p) := by
  apply Fin.ext
  change (∑ i : Fin (n + 1), ((Fin.cons s p : Fin (n + 1) → SpinIndex) i).val) =
    (∑ i : Fin n, (p i).val) + s.val
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

private theorem count_value {r : ℕ} (u : HighestSpinor.Slots r → SpinIndex) :
    (HighestSpinor.count u).val = ∑ s : HighestSpinor.Slots r, (u s).val := by
  change (∑ i : Fin (r + 4), (u ((HighestSpinor.numbering r).symm i)).val) = _
  exact Equiv.sum_comp (HighestSpinor.numbering r).symm (fun s => (u s).val)

private theorem count_slotsCons {r : ℕ} (s : SpinIndex)
    (u : HighestSpinor.Slots r → SpinIndex) :
    HighestSpinor.count (slotsCons s u) = insertCount s (HighestSpinor.count u) := by
  apply Fin.ext
  change (HighestSpinor.count (slotsCons s u)).val = (HighestSpinor.count u).val + s.val
  rw [count_value, count_value]
  unfold slotsCons
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

private theorem ofInput_insertPlus (h : Index) (r : ℕ) (U : FreePlus ℂ (r + 1))
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    HighestSpinor.ofInput (insertPlus h r U) u p =
      HighestSpinor.ofInput U (slotsCons h.1 u) (Fin.cons h.2 p) := by
  change mixedComponent ℂ (r + 4) r (HighestSpinor.count u) (onesCount p)
      ((mixedRecordLinearEquiv ℂ (r + 4) r).symm
        (fun k => mixedComponent ℂ ((r + 1) + 4) (r + 1)
          (insertCount h.1 k.1) (insertCount h.2 k.2) U)) =
    mixedComponent ℂ ((r + 1) + 4) (r + 1)
      (HighestSpinor.count (slotsCons h.1 u)) (onesCount (Fin.cons h.2 p)) U
  rw [mixedComponent_inverse, count_slotsCons, onesCount_cons]

private theorem ofNegative_insertMinus (h : Index) (r : ℕ) (U : FreeMinus ℂ (r + 1))
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    HighestSpinor.ofNegative (insertMinus h r U) u p =
      HighestSpinor.ofNegative U (slotsCons h.2 u) (Fin.cons h.1 p) := by
  rw [HighestSpinor.ofNegative_component, HighestSpinor.ofNegative_component]
  change mixedComponent ℂ r (r + 4) (onesCount p) (HighestSpinor.count u)
      ((mixedRecordLinearEquiv ℂ r (r + 4)).symm
        (fun k => mixedComponent ℂ (r + 1) ((r + 1) + 4)
          (insertCount h.1 k.1) (insertCount h.2 k.2) U)) = _
  rw [mixedComponent_inverse, onesCount_cons, count_slotsCons]

private theorem plusArray_pre (h : Index) (r : ℕ)
    (U : FreePlus ℂ (r + 1)) (V : FreeMinus ℂ (r + 1)) :
    plusArray (fun v => ofInputs U V (Fin.cons h v)) =
      HighestSpinor.ofInput (insertPlus h r U) := by
  funext u p
  rw [ofInput_insertPlus]
  change readPlus (ofInputs U V (Fin.cons h (fun i => (u (.inl i), p i))))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)) = _
  rw [ofInputs, readPlus_jetOfArrays]
  have hd : (fun i : Fin (r + 1) =>
      ((Fin.cons h (fun j : Fin r => (u (.inl j), p j)) : Fin (r + 1) → Index) i).1) =
      Fin.cons h.1 (fun j => u (.inl j)) := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  have hp : (fun i : Fin (r + 1) =>
      ((Fin.cons h (fun j : Fin r => (u (.inl j), p j)) : Fin (r + 1) → Index) i).2) =
      Fin.cons h.2 p := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  unfold value
  rw [hd, hp]
  have hu : Sum.elim (Fin.cons h.1 (fun j => u (.inl j)))
      ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)] = slotsCons h.1 u := by
    funext s
    cases s with
    | inl i => rfl
    | inr k => fin_cases k <;> rfl
  rw [hu]

private theorem minusArray_pre (h : Index) (r : ℕ)
    (U : FreePlus ℂ (r + 1)) (V : FreeMinus ℂ (r + 1)) :
    minusArray (fun v => ofInputs U V (Fin.cons h v)) =
      HighestSpinor.ofNegative (insertMinus h r V) := by
  funext u p
  rw [ofNegative_insertMinus]
  change readMinus (ofInputs U V (Fin.cons h (fun i => (p i, u (.inl i)))))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)) = _
  rw [ofInputs, readMinus_jetOfArrays]
  have hd : (fun i : Fin (r + 1) =>
      ((Fin.cons h (fun j : Fin r => (p j, u (.inl j))) : Fin (r + 1) → Index) i).2) =
      Fin.cons h.2 (fun j => u (.inl j)) := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  have hp : (fun i : Fin (r + 1) =>
      ((Fin.cons h (fun j : Fin r => (p j, u (.inl j))) : Fin (r + 1) → Index) i).1) =
      Fin.cons h.1 p := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  unfold value
  rw [hd, hp]
  have hu : Sum.elim (Fin.cons h.2 (fun j => u (.inl j)))
      ![u (.inr 0), u (.inr 1), u (.inr 2), u (.inr 3)] = slotsCons h.2 u := by
    funext s
    cases s with
    | inl i => rfl
    | inr k => fin_cases k <;> rfl
  rw [hu]

/-- BOTH factorial averages cancel on the actual separately symmetric input.
The signed readPlus normalization remains the original proved inverse. -/
theorem plusInput_pre_ofInputs (h : Index) (r : ℕ)
    (U : FreePlus ℂ (r + 1)) (V : FreeMinus ℂ (r + 1)) :
    plusInput (fun v => ofInputs U V (Fin.cons h v)) = insertPlus h r U := by
  unfold plusInput
  rw [plusArray_pre, HighestSpinor.plusProjection_ofInput]

theorem minusInput_pre_ofInputs (h : Index) (r : ℕ)
    (U : FreePlus ℂ (r + 1)) (V : FreeMinus ℂ (r + 1)) :
    minusInput (fun v => ofInputs U V (Fin.cons h v)) = insertMinus h r V := by
  unfold minusInput
  rw [minusArray_pre, HighestSpinor.minusProjection_ofNegative]

/-- Literal original projection coordinates: coefficient ONE, with the minus
record's big/small index flip retained. No highest-projection premise. -/
theorem projection_pre_ofInputs (h : Index) (r : ℕ)
    (U : FreePlus ℂ (r + 1)) (V : FreeMinus ℂ (r + 1))
    (t : Fin 2) (k : Fin ((r + 4) + 1) × Fin (r + 1)) :
    coefficientMap r (fun v => ofInputs U V (Fin.cons h v))
        (.inr (.inr (.inr (.inr (t, k))))) =
      if t != 0 then
        mixedComponent ℂ (r + 1) ((r + 1) + 4)
          (insertCount h.1 k.2) (insertCount h.2 k.1) V
      else mixedComponent ℂ ((r + 1) + 4) (r + 1)
          (insertCount h.1 k.1) (insertCount h.2 k.2) U := by
  fin_cases t
  · change coefficientMap r (fun v => ofInputs U V (Fin.cons h v))
        (.inr (.inr (.inr (.inr ((0 : Fin 2), k))))) =
      mixedComponent ℂ ((r + 1) + 4) (r + 1)
        (insertCount h.1 k.1) (insertCount h.2 k.2) U
    rw [coefficientMap_projection_plus, plusInput_pre_ofInputs]
    change mixedComponent ℂ (r + 4) r k.1 k.2
      ((mixedRecordLinearEquiv ℂ (r + 4) r).symm _) = _
    exact mixedComponent_inverse ℂ (r + 4) r _ k.1 k.2
  · change coefficientMap r (fun v => ofInputs U V (Fin.cons h v))
        (.inr (.inr (.inr (.inr ((1 : Fin 2), k))))) =
      mixedComponent ℂ (r + 1) ((r + 1) + 4)
        (insertCount h.1 k.2) (insertCount h.2 k.1) V
    rw [coefficientMap_projection_minus, minusInput_pre_ofInputs]
    change mixedComponent ℂ r (r + 4) k.2 k.1
      ((mixedRecordLinearEquiv ℂ r (r + 4)).symm _) = _
    exact mixedComponent_inverse ℂ r (r + 4) _ k.2 k.1

/-- The leading polynomial is an actual ORIGINAL rank-(r+1) X variable.
Its coefficient is exactly one, rather than a chosen proportionality. -/
def leadingRecord (h : Index) (r : ℕ) (q : ProjectionRow r) : RecordPolynomial :=
  if q.1 != 0 then originalRecordVariable (r + 1)
    (q.1, (insertCount h.2 q.2.1, insertCount h.1 q.2.2))
  else originalRecordVariable (r + 1)
    (q.1, (insertCount h.1 q.2.1, insertCount h.2 q.2.2))

def QRecord (h : Index) (r : ℕ) (q : ProjectionRow r) : RecordPolynomial :=
  HRecord h (originalRecordVariable r q) - leadingRecord h r q

/-- The ORIGINAL generator, with its explicit coefficient-one leading term. -/
theorem HRecord_eq_leading_add_Q (h : Index) (r : ℕ) (q : ProjectionRow r) :
    HRecord h (originalRecordVariable r q) = leadingRecord h r q + QRecord h r q := by
  rw [QRecord]
  ring

private theorem evaluate_leading (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ)
    (q : ProjectionRow r) :
    recordEvaluation U Λ (leadingRecord h r q) =
      coefficientMap r (fun v => ofInputs (U (r + 1)).1 (U (r + 1)).2 (Fin.cons h v))
        (.inr (.inr (.inr (.inr q)))) := by
  rcases q with ⟨t, k⟩
  rw [projection_pre_ofInputs]
  fin_cases t <;>
    simp [leadingRecord, originalRecordVariable, recordEvaluation, recordAssignment]

private theorem evaluate_pre (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ) :
    evaluatePolynomialJet U Λ
        (fun v a b c d => polynomialCandidate (r + 1) (Fin.cons h v) a b c d) =
      (fun v => candidateJet U Λ (r + 1) (Fin.cons h v)) := by
  funext v a b c d
  exact congrArg (fun J : Jet (r + 1) => J (Fin.cons h v) a b c d)
    (evaluate_polynomialCandidate U Λ (r + 1))

private theorem evaluate_HRecord (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ)
    (q : ProjectionRow r) :
    recordEvaluation U Λ (HRecord h (originalRecordVariable r q)) =
      coefficientMap r (fun v => candidateJet U Λ (r + 1) (Fin.cons h v))
        (.inr (.inr (.inr (.inr q)))) := by
  rw [HRecord_originalRecordVariable, evaluate_coefficientMapPolynomial, evaluate_pre]

/-- At rank zero the original rank-one completion has NO lower correction. -/
theorem QRecord_zero (h : Index) (q : ProjectionRow 0) : QRecord h 0 q = 0 := by
  apply recordEvaluation_ext
  intro U Λ
  rw [QRecord, map_sub, evaluate_HRecord, evaluate_leading,
    OriginalCandidateAffineCurrentInput.candidateJet_one]
  simp only [sub_self, map_zero]

/-- A genuine remainder formula, still allowing U_r. Eliminating U_r to obtain
the STRICT <r prefix requires the separate weighted-support argument. -/
theorem evaluate_QRecord_lowerRemainder (U : FreeLists ℂ) (Λ : ℂ)
    (h : Index) (r : ℕ) (q : ProjectionRow r) :
    recordEvaluation U Λ (QRecord h r q) =
      coefficientMap r (fun v => OriginalCandidateAffineCurrentInput.lowerRemainder
          U Λ (r + 1) (Fin.cons h v)) (.inr (.inr (.inr (.inr q)))) := by
  rw [QRecord, map_sub, evaluate_HRecord, evaluate_leading]
  have he : (fun v => candidateJet U Λ (r + 1) (Fin.cons h v)) =
      (fun v => OriginalCandidateAffineCurrentInput.lowerRemainder U Λ (r + 1)
        (Fin.cons h v)) +
      (fun v => ofInputs (U (r + 1)).1 (U (r + 1)).2 (Fin.cons h v)) := by
    rw [OriginalCandidateAffineCurrentInput.candidateJet_eq_lower_add_inputs]
    rfl
  rw [he, map_add, Pi.add_apply]
  ring

theorem QRecord_eval_eq_of_prefix_through (U V : FreeLists ℂ) (Λ : ℂ)
    (h : Index) (r : ℕ) (q : ProjectionRow r)
    (hUV : ∀ j, j ≤ r → U j = V j) :
    recordEvaluation U Λ (QRecord h r q) = recordEvaluation V Λ (QRecord h r q) := by
  rw [evaluate_QRecord_lowerRemainder, evaluate_QRecord_lowerRemainder]
  have he := OriginalCandidateAffineCurrentInput.lowerRemainder_eq_of_prefix U V Λ (r + 1)
    (fun j hj => hUV j (by omega))
  rw [he]

private theorem QRecord_weight (h : Index) (r : ℕ) (q : ProjectionRow r) :
    MvPolynomial.IsWeightedHomogeneous OriginalCandidateWeightedHomogeneity.recordWeight
      (QRecord h r q) (r + 3) := by
  change MvPolynomial.IsWeightedHomogeneous
    OriginalCandidateWeightedHomogeneity.recordWeight
    (HRecord h (originalRecordVariable r q) - leadingRecord h r q) (r + 3)
  apply MvPolynomial.IsWeightedHomogeneous.sub
  · exact OriginalCandidateWeightedHomogeneity.HRecord_originalRecordVariable_weight h r q
  · rcases q with ⟨t, k⟩
    by_cases ht : t != 0
    · let z : RecordVariable :=
        .inr ⟨r + 1, (t, (insertCount h.2 k.1, insertCount h.1 k.2))⟩
      have hX : MvPolynomial.IsWeightedHomogeneous
          OriginalCandidateWeightedHomogeneity.recordWeight
          (MvPolynomial.X z : RecordPolynomial)
          (OriginalCandidateWeightedHomogeneity.recordWeight z) :=
        MvPolynomial.isWeightedHomogeneous_X ℂ
          OriginalCandidateWeightedHomogeneity.recordWeight z
      simpa only [leadingRecord, ite_eq_left ht, originalRecordVariable, z,
        OriginalCandidateWeightedHomogeneity.recordWeight] using hX
    · let z : RecordVariable :=
        .inr ⟨r + 1, (t, (insertCount h.1 k.1, insertCount h.2 k.2))⟩
      have hX : MvPolynomial.IsWeightedHomogeneous
          OriginalCandidateWeightedHomogeneity.recordWeight
          (MvPolynomial.X z : RecordPolynomial)
          (OriginalCandidateWeightedHomogeneity.recordWeight z) :=
        MvPolynomial.isWeightedHomogeneous_X ℂ
          OriginalCandidateWeightedHomogeneity.recordWeight z
      simpa only [leadingRecord, ite_eq_right ht, originalRecordVariable, z,
        OriginalCandidateWeightedHomogeneity.recordWeight] using hX

private theorem no_weight_gap {σ : Type*} (w : σ → ℕ) (hw : ∀ z, 2 ≤ w z)
    (P : MvPolynomial σ ℂ) (n : ℕ)
    (hP : MvPolynomial.IsWeightedHomogeneous w P (n + 1)) (z : σ) (hz : w z = n) :
    z ∉ P.vars := by
  classical
  intro hMem
  obtain ⟨d, hd, hdz⟩ := (MvPolynomial.mem_vars_iff_mem_support z).mp hMem
  have hTotal := hP (MvPolynomial.mem_support_iff.mp hd)
  have hSub := Finsupp.weight_sub_single_add (w := w) (Finsupp.mem_support_iff.mp hdz)
  have hOne : Finsupp.weight w (d - Finsupp.single z 1) = 1 := by omega
  by_cases he : d - Finsupp.single z 1 = 0
  · rw [he, map_zero] at hOne
    omega
  · have hExists : ∃ j : σ, ((d - Finsupp.single z 1 : σ →₀ ℕ) j) ≠ 0 := by
      by_contra hNone
      push Not at hNone
      apply he
      ext j
      exact hNone j
    obtain ⟨j, hj⟩ := hExists
    have hLe := Finsupp.le_weight_of_ne_zero' w hj
    have hTwo := hw j
    omega

private theorem QRecord_current_absent (h : Index) (r : ℕ) (q z : ProjectionRow r) :
    (.inr ⟨r, z⟩ : RecordVariable) ∉ (QRecord h r q).vars := by
  apply no_weight_gap OriginalCandidateWeightedHomogeneity.recordWeight
    (fun z => by rcases z with u | ⟨j, p⟩ <;>
      simp only [OriginalCandidateWeightedHomogeneity.recordWeight] <;> omega)
    (QRecord h r q) (r + 2) (QRecord_weight h r q) _ rfl

private def cut (U : FreeLists ℂ) (r : ℕ) : FreeLists ℂ :=
  fun j => if j ≤ r then U j else 0

/-- STRICT lower-input dependence is proved, rather than assumed as a field:
U_r is excluded by the one-unit weight gap, and higher inputs by the computed
lower-remainder formula. Lambda stays independent and is held fixed. -/
theorem QRecord_eval_eq_of_strict_prefix (U V : FreeLists ℂ) (Λ : ℂ)
    (h : Index) (r : ℕ) (q : ProjectionRow r)
    (hUV : ∀ j, j < r → U j = V j) :
    recordEvaluation U Λ (QRecord h r q) = recordEvaluation V Λ (QRecord h r q) := by
  classical
  have hU := QRecord_eval_eq_of_prefix_through U (cut U r) Λ h r q
    (fun j hj => by simp only [cut, ite_eq_left hj])
  have hV := QRecord_eval_eq_of_prefix_through V (cut V r) Λ h r q
    (fun j hj => by simp only [cut, ite_eq_left hj])
  have hCut : recordEvaluation (cut U r) Λ (QRecord h r q) =
      recordEvaluation (cut V r) Λ (QRecord h r q) := by
    apply MvPolynomial.hom_congr_vars
      (f₁ := (recordEvaluation (cut U r) Λ).toRingHom)
      (f₂ := (recordEvaluation (cut V r) Λ).toRingHom) ?_ ?_ rfl
    · ext c
      simp [recordEvaluation]
    · intro z hz _hz'
      change recordEvaluation (cut U r) Λ (MvPolynomial.X z) =
        recordEvaluation (cut V r) Λ (MvPolynomial.X z)
      simp only [recordEvaluation, MvPolynomial.aeval_X]
      rcases z with u | ⟨j, zq⟩
      · rfl
      · have hjr : j ≠ r := by
          intro he
          subst j
          exact QRecord_current_absent h r q zq hz
        have he : cut U r j = cut V r j := by
          by_cases hj : j ≤ r
          · simp only [cut, ite_eq_left hj, hUV j (by omega)]
          · simp only [cut, ite_eq_right hj]
        simp only [recordAssignment, he]
  exact hU.trans (hCut.trans hV.symm)

/-- Lambda has curvature index zero; both original rank-j records have j. -/
def indexWeight : RecordVariable → ℕ
  | .inl _ => 0
  | .inr ⟨j, _⟩ => j

private theorem weight_index_degree (d : RecordVariable →₀ ℕ) :
    Finsupp.weight OriginalCandidateWeightedHomogeneity.recordWeight d =
      Finsupp.weight indexWeight d + 2 * d.degree := by
  have hw (z : RecordVariable) :
      OriginalCandidateWeightedHomogeneity.recordWeight z = indexWeight z + 2 := by
    rcases z with u | ⟨j, q⟩ <;> rfl
  simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, hw,
    smul_eq_mul, Nat.mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring

/-- The coefficient-support identity is the original index sum at curvature
degree d.degree (INCLUDING independent Lambda factors), with no degree witness. -/
theorem QRecord_index_sum (h : Index) (r : ℕ) (q : ProjectionRow r)
    (d : RecordVariable →₀ ℕ) (hd : (QRecord h r q).coeff d ≠ 0) :
    Finsupp.weight indexWeight d = r + 3 - 2 * d.degree := by
  have hh := QRecord_weight h r q hd
  rw [weight_index_degree] at hh
  omega

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalHighestInsertion


namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalLowerPolynomial

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal
open OriginalHorizontalHighestInsertion OriginalCandidateWeightedHomogeneity
open scoped BigOperators

/-- The ACTUAL finite lower records, together with independent Lambda. -/
abbrev LowerVariable (r : ℕ) := Unit ⊕ (Σ j : Fin r, ProjectionRow j.val)

def lowerEmbedding (r : ℕ) : LowerVariable r → RecordVariable
  | .inl u => .inl u
  | .inr ⟨j, q⟩ => .inr ⟨j.val, q⟩

/-- Cut higher RECORD variables to zero, leaving the independent Lambda X. -/
def lowerRestrict (r : ℕ) :
    RecordPolynomial →ₐ[ℂ] MvPolynomial (LowerVariable r) ℂ :=
  MvPolynomial.aeval (fun z : RecordVariable => match z with
    | .inl u => MvPolynomial.X (.inl u : LowerVariable r)
    | .inr ⟨j, q⟩ => if hj : j < r then
        MvPolynomial.X (.inr ⟨⟨j, hj⟩, q⟩ : LowerVariable r) else 0)

/-- A particular lower polynomial, with no choice of a preimage. -/
def lowerQ (h : Index) (r : ℕ) (q : ProjectionRow r) :
    MvPolynomial (LowerVariable r) ℂ := lowerRestrict r (QRecord h r q)

private def strictCut (U : FreeLists ℂ) (r : ℕ) : FreeLists ℂ :=
  fun j => if j < r then U j else 0

private theorem evaluate_renamed_restriction (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (P : RecordPolynomial) :
    recordEvaluation U Λ (MvPolynomial.rename (lowerEmbedding r) (lowerRestrict r P)) =
      recordEvaluation (strictCut U r) Λ P := by
  have he : (recordEvaluation U Λ).comp
      ((MvPolynomial.rename (lowerEmbedding r)).comp (lowerRestrict r)) =
        recordEvaluation (strictCut U r) Λ := by
    apply MvPolynomial.algHom_ext
    intro z
    rcases z with u | ⟨j, q⟩
    · simp only [AlgHom.comp_apply, lowerRestrict, MvPolynomial.aeval_X,
        MvPolynomial.rename_X, lowerEmbedding, recordEvaluation, recordAssignment]
    · by_cases hj : j < r
      · simp only [AlgHom.comp_apply, lowerRestrict, MvPolynomial.aeval_X,
          dite_eq_left hj, MvPolynomial.rename_X, lowerEmbedding, recordEvaluation,
          recordAssignment, strictCut, ite_eq_left hj]
      · simp only [AlgHom.comp_apply, lowerRestrict, MvPolynomial.aeval_X,
          dite_eq_right hj, map_zero, recordEvaluation, recordAssignment, strictCut,
          ite_eq_right hj, Prod.fst_zero, Prod.snd_zero, ite_self]
  exact congrArg (fun f : RecordPolynomial →ₐ[ℂ] ℂ => f P) he

/-- Formal descent to the finite lower polynomial ring, not just equality of
numerical evaluations. Both chiral factors are the ORIGINAL record factors. -/
theorem QRecord_eq_rename_lowerQ (h : Index) (r : ℕ) (q : ProjectionRow r) :
    QRecord h r q = MvPolynomial.rename (lowerEmbedding r) (lowerQ h r q) := by
  apply recordEvaluation_ext
  intro U Λ
  calc
    recordEvaluation U Λ (QRecord h r q) =
        recordEvaluation (strictCut U r) Λ (QRecord h r q) :=
      QRecord_eval_eq_of_strict_prefix U (strictCut U r) Λ h r q
        (fun j hj => by simp only [strictCut, ite_eq_left hj])
    _ = recordEvaluation U Λ
        (MvPolynomial.rename (lowerEmbedding r) (lowerQ h r q)) := by
      simpa only [lowerQ] using
        (evaluate_renamed_restriction U Λ r (QRecord h r q)).symm

/-- Every actual variable in Q is either Lambda or an ORIGINAL rank < r. -/
theorem QRecord_vars_lower (h : Index) (r : ℕ) (q : ProjectionRow r)
    (z : RecordVariable) (hz : z ∈ (QRecord h r q).vars) :
    z ∈ Set.range (lowerEmbedding r) := by
  rw [QRecord_eq_rename_lowerQ] at hz
  obtain ⟨v, _hv, he⟩ := MvPolynomial.mem_vars_rename (lowerEmbedding r) (lowerQ h r q) hz
  exact ⟨v, he⟩

private theorem Q_weight (h : Index) (r : ℕ) (q : ProjectionRow r) :
    MvPolynomial.IsWeightedHomogeneous recordWeight (QRecord h r q) (r + 3) := by
  change MvPolynomial.IsWeightedHomogeneous recordWeight
    (HRecord h (originalRecordVariable r q) - leadingRecord h r q) (r + 3)
  refine (HRecord_originalRecordVariable_weight h r q).sub ?_
  rcases q with ⟨t, k⟩
  by_cases ht : t != 0
  · simpa only [leadingRecord, ite_eq_left ht, originalRecordVariable, recordWeight] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ recordWeight
        (.inr ⟨r + 1, (t, (insertCount h.2 k.1, insertCount h.1 k.2))⟩ : RecordVariable))
  · simpa only [leadingRecord, ite_eq_right ht, originalRecordVariable, recordWeight] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ recordWeight
        (.inr ⟨r + 1, (t, (insertCount h.1 k.1, insertCount h.2 k.2))⟩ : RecordVariable))

private theorem Q_vars_weight_le (h : Index) (r : ℕ) (q : ProjectionRow r)
    (hr : 1 ≤ r) (z : RecordVariable) (hz : z ∈ (QRecord h r q).vars) :
    recordWeight z ≤ r + 1 := by
  obtain ⟨v, rfl⟩ := QRecord_vars_lower h r q z hz
  rcases v with u | ⟨j, p⟩
  · simp only [lowerEmbedding, recordWeight]
    omega
  · simp only [lowerEmbedding, recordWeight]
    have hj := j.isLt
    omega

private theorem weight_le_degree (w : RecordVariable → ℕ) (M : ℕ)
    (d : RecordVariable →₀ ℕ) (h : ∀ z ∈ d.support, w z ≤ M) :
    Finsupp.weight w d ≤ M * d.degree := by
  classical
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finsupp.degree_apply]
  calc
    (∑ z ∈ d.support, d z * w z) ≤ ∑ z ∈ d.support, d z * M := by
      apply Finset.sum_le_sum
      intro z hz
      exact Nat.mul_le_mul_left (d z) (h z hz)
    _ = M * (∑ z ∈ d.support, d z) := by
      rw [← Finset.sum_mul, mul_comm]

/-- EVERY nonzero Q monomial is nonlinear in the original curvature-degree
grading, counting independent Lambda factors too. No degree premise is added. -/
theorem QRecord_degree_ge_two (h : Index) (r : ℕ) (q : ProjectionRow r)
    (d : RecordVariable →₀ ℕ) (hd : (QRecord h r q).coeff d ≠ 0) :
    2 ≤ d.degree := by
  classical
  by_cases hr : r = 0
  · subst r
    rw [QRecord_zero] at hd
    exact False.elim (hd (by rfl))
  have hr1 : 1 ≤ r := by omega
  have hTotal : Finsupp.weight recordWeight d = r + 3 := Q_weight h r q hd
  have hBound : Finsupp.weight recordWeight d ≤ (r + 1) * d.degree := by
    apply weight_le_degree recordWeight (r + 1) d
    intro z hz
    have hzQ : z ∈ (QRecord h r q).vars :=
      (MvPolynomial.mem_vars_iff_mem_support z).mpr
        ⟨d, MvPolynomial.mem_support_iff.mpr hd, hz⟩
    exact Q_vars_weight_le h r q hr1 z hzQ
  by_contra hLow
  have hdeg : d.degree ≤ 1 := by omega
  have hMul : (r + 1) * d.degree ≤ r + 1 := by
    calc
      (r + 1) * d.degree ≤ (r + 1) * 1 := Nat.mul_le_mul_left (r + 1) hdeg
      _ = r + 1 := mul_one _
  omega

/-- Combined ORIGINAL lower-variable and nonlinear coefficient conclusion. -/
theorem QRecord_formal_lower_nonlinear (h : Index) (r : ℕ) (q : ProjectionRow r) :
    QRecord h r q = MvPolynomial.rename (lowerEmbedding r) (lowerQ h r q) ∧
    (∀ z ∈ (QRecord h r q).vars, z ∈ Set.range (lowerEmbedding r)) ∧
    ∀ d, (QRecord h r q).coeff d ≠ 0 → 2 ≤ d.degree :=
  ⟨QRecord_eq_rename_lowerQ h r q, QRecord_vars_lower h r q,
    QRecord_degree_ge_two h r q⟩

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalLowerPolynomial


/- Original HH with polynomial curvature coefficients and paper rank-zero curvature. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalRecordHorizontalBracket

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalRecordCoefficientMapDerivation
open OriginalRecordHorizontal OriginalRecordHorizontalIntertwining OriginalRecordVertical
open scoped BigOperators

/-- Positive insertion with ACTUAL RecordPolynomial coefficients in ALL slots. -/
def positiveCoefficientAction (A : Index → Index → RecordPolynomial)
    (r : ℕ) (J : PolynomialJet r) : PolynomialJet r := fun v a b c d =>
  (∑ i : Fin r, ∑ e : Index, A (v i) e * J (Function.update v i e) a b c d) +
  ∑ k : Fin 4, ∑ e : Index, A (![a, b, c, d] k) e *
    J v ((Function.update ![a, b, c, d] k e) 0)
      ((Function.update ![a, b, c, d] k e) 1)
      ((Function.update ![a, b, c, d] k e) 2)
      ((Function.update ![a, b, c, d] k e) 3)

/-- A computed polynomial-coefficient derivation on the ORIGINAL record ring.
No closure/ideal/curvature/Leibniz witness is an input. Lambda is separately 0. -/
def VRecordCoefficient (A : Index → Index → RecordPolynomial) :
    Derivation ℂ RecordPolynomial RecordPolynomial :=
  MvPolynomial.mkDerivation ℂ (fun x => match x with
    | .inl _ => 0
    | .inr ⟨r, q⟩ => coefficientMapPolynomial r
        (positiveCoefficientAction A r (polynomialCandidate r))
        (.inr (.inr (.inr (.inr q)))))

/-- The SAME completed zero-order full curvature, with its actual eta inverse.
The lower input is c and the raised output is e. -/
def raisedPolynomialCurvature (a b c e : Index) : RecordPolynomial :=
  ∑ d : Index, MvPolynomial.C (metricInverse e d) *
    polynomialCandidate 0 (fun i : Fin 0 => Fin.elim0 i) a b c d

/-- Agreement with the original computed constant V; no all-tensor End
naturality is asserted by this definitional comparison. -/
theorem VRecordCoefficient_constant (B : Point →ₗ[ℂ] Point) :
    VRecordCoefficient (fun c e => MvPolynomial.C (B (Pi.single c (1 : ℂ)) e)) =
      VRecord B := by
  apply MvPolynomial.derivation_ext
  intro x
  rcases x with u | ⟨r, q⟩
  · cases u
    simp only [VRecordCoefficient, VRecord, MvPolynomial.mkDerivation_X]
  · simp only [VRecordCoefficient, VRecord, MvPolynomial.mkDerivation_X]
    rfl

private theorem V_coefficient_Lambda (A : Index → Index → RecordPolynomial) :
    VRecordCoefficient A cosmologicalVariable = 0 := by
  simp only [VRecordCoefficient, cosmologicalVariable, MvPolynomial.mkDerivation_X]

private theorem V_coefficient_record (A : Index → Index → RecordPolynomial)
    (r : ℕ) (q : ProjectionRow r) :
    VRecordCoefficient A (originalRecordVariable r q) = coefficientMapPolynomial r
      (positiveCoefficientAction A r (polynomialCandidate r))
      (.inr (.inr (.inr (.inr q)))) := by
  simp only [VRecordCoefficient, originalRecordVariable, MvPolynomial.mkDerivation_X]

private theorem coefficient_sub (r : ℕ) (J K : PolynomialJet r) :
    coefficientMapPolynomial r (fun v a b c d => J v a b c d - K v a b c d) =
      fun row => coefficientMapPolynomial r J row - coefficientMapPolynomial r K row := by
  funext row
  simp only [coefficientMapPolynomial, sub_mul, Finset.sum_sub_distrib]

private theorem coefficient_neg (r : ℕ) (J : PolynomialJet r) :
    coefficientMapPolynomial r (fun v a b c d => -J v a b c d) =
      fun row => -coefficientMapPolynomial r J row := by
  funext row
  simp only [coefficientMapPolynomial, neg_mul, Finset.sum_neg_distrib]

private theorem H_twice_generator (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    HRecord a (HRecord b (originalRecordVariable r q)) = coefficientMapPolynomial r
      (fun v c d e f => polynomialCandidate (r + 2) (Fin.cons a (Fin.cons b v)) c d e f)
      (.inr (.inr (.inr (.inr q)))) := by
  rw [HRecord_originalRecordVariable]
  calc
    _ = coefficientMapPolynomial r
        (fun v c d e f => HRecord a (polynomialCandidate (r + 1) (Fin.cons b v) c d e f))
        (.inr (.inr (.inr (.inr q)))) :=
      congrFun (derivation_coefficientMapPolynomial (HRecord a) r
        (fun v c d e f => polynomialCandidate (r + 1) (Fin.cons b v) c d e f))
        (.inr (.inr (.inr (.inr q))))
    _ = _ := by
      apply congrArg (fun J : PolynomialJet r =>
        coefficientMapPolynomial r J (.inr (.inr (.inr (.inr q)))))
      funext v c d e f
      exact HRecord_polynomialCandidate (r + 1) a (Fin.cons b v) c d e f

private theorem eval_C (U : FreeLists ℂ) (Lambda c : ℂ) :
    recordEvaluation U Lambda (MvPolynomial.C c) = c := by
  simp only [recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

private theorem eval_candidate_component (U : FreeLists ℂ) (Lambda : ℂ)
    (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    recordEvaluation U Lambda (polynomialCandidate r v a b c d) =
      candidateRaw U Lambda (List.ofFn v) a b c d := by
  have hP := congrArg (fun J : Jet r => J v a b c d)
    (evaluate_polynomialCandidate U Lambda r)
  have hR := congrArg (fun J : Jet r => J v a b c d)
    (atOrderJet_candidateRaw U Lambda r)
  exact hP.trans hR.symm

private theorem ofFn_update (n : ℕ) :
    ∀ (v : Fin n → Index) (i : Fin n) (e : Index),
      List.ofFn (Function.update v i e) = (List.ofFn v).set i e := by
  induction n with
  | zero => intro v i e; exact Fin.elim0 i
  | succ n ih =>
      intro v i e
      let t : Fin n → Index := fun j => v j.succ
      have hv : v = Fin.cons (v 0) t := by
        funext k
        exact Fin.cases rfl (fun j => rfl) k
      rw [hv]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.update_cons_zero, List.ofFn_cons, List.ofFn_cons]; rfl
      · rw [← Fin.cons_update, List.ofFn_cons, List.ofFn_cons, ih]; rfl

private theorem eval_slotAction_ofFn (F : RawFamily) (r : ℕ) (v : Fin r → Index)
    (a b : Index) (q : Fin 4 → Index) :
    evaluate F (slotAction (List.ofFn v) a b q) =
      -(∑ i : Fin r, ∑ e : Index,
        (∑ d : Index, metricInverse e d * F [] a b (v i) d) *
          F (List.ofFn (Function.update v i e)) (q 0) (q 1) (q 2) (q 3)) -
      ∑ k : Fin 4, ∑ e : Index,
        (∑ d : Index, metricInverse e d * F [] a b (q k) d) *
          F (List.ofFn v) ((Function.update q k e) 0) ((Function.update q k e) 1)
            ((Function.update q k e) 2) ((Function.update q k e) 3) := by
  classical
  have hLen : (List.ofFn v).length = r := List.length_ofFn
  let ew : Fin (List.ofFn v).length ≃ Fin r :=
    { toFun := Fin.cast hLen
      invFun := Fin.cast hLen.symm
      left_inv := by intro i; exact Fin.ext rfl
      right_inv := by intro i; exact Fin.ext rfl }
  rw [evaluate_slotAction]
  apply congrArg₂ (fun X Y : ℂ => -X - Y)
  · apply Fintype.sum_equiv ew
    intro i
    apply Finset.sum_congr rfl
    intro e _
    have hSet : (List.ofFn v).set i e = List.ofFn (Function.update v (ew i) e) := by
      change (List.ofFn v).set (ew i).val e = _
      exact (ofFn_update r v (ew i) e).symm
    have hGet : (List.ofFn v).get i = v (ew i) := by
      rw [List.get_ofFn]
      apply congrArg v
      exact Fin.ext rfl
    rw [hSet, hGet]
  · rfl

/-- The pre=[] ORIGINAL adjacent commutator row, without a V-full hypothesis. -/
private theorem completed_adjacent (r : ℕ) (a b : Index) (v : Fin r → Index)
    (q : Fin 4 → Index) :
    polynomialCandidate (r + 2) (Fin.cons a (Fin.cons b v)) (q 0) (q 1) (q 2) (q 3) -
      polynomialCandidate (r + 2) (Fin.cons b (Fin.cons a v)) (q 0) (q 1) (q 2) (q 3) =
      -positiveCoefficientAction (raisedPolynomialCurvature a b) r (polynomialCandidate r)
        v (q 0) (q 1) (q 2) (q 3) := by
  classical
  apply recordEvaluation_ext
  intro U Lambda
  have hN := (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Lambda (r + 2)).1
  have hF : FiniteCompletion (r + 2) Lambda (candidateRaw U Lambda) :=
    (TensorCurvature.nativeFinite_iff_raw (candidateFamily U Lambda) (r + 2) Lambda).mp hN
  have hC := (hF (r + 2) (Nat.le_refl (r + 2))).commutator [] (List.ofFn v) a b q (by simp)
  simp only [List.nil_append, correction, orderedDerivative] at hC
  rw [eval_slotAction_ofFn] at hC
  have hq : (![q 0, q 1, q 2, q 3] : Fin 4 → Index) = q := by
    funext k
    fin_cases k <;> rfl
  simpa only [positiveCoefficientAction, raisedPolynomialCurvature, map_sub, map_neg,
    map_add, map_sum, map_mul, eval_C, eval_candidate_component, List.ofFn_cons,
    List.ofFn_zero, hq, neg_add, sub_eq_add_neg] using hC

private theorem inverse_lower (d f : Index) :
    (∑ e : Index, metricInverse e d * metric e f) = if d = f then 1 else 0 := by
  calc
    _ = ∑ e : Index, metric d e * metric e f := by
      apply Finset.sum_congr rfl
      intro e _
      rw [metricInverse_eq_metric, metric_symmetric e d]
    _ = _ := by
      simpa only [Matrix.mul_apply, Matrix.one_apply] using
        congrArg (fun M : Matrix Index Index ℂ => M d f) metric_mul_self

private theorem raised_lower (a b c f : Index) :
    (∑ e : Index, raisedPolynomialCurvature a b c e * MvPolynomial.C (metric e f)) =
      polynomialCandidate 0 (fun i : Fin 0 => Fin.elim0 i) a b c f := by
  classical
  simp only [raisedPolynomialCurvature, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ d : Index, polynomialCandidate 0 (fun i : Fin 0 => Fin.elim0 i) a b c d *
        MvPolynomial.C (∑ e : Index, metricInverse e d * metric e f) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by simp [inverse_lower]

private theorem completed_zero_last_swap (a b c d : Index) :
    polynomialCandidate 0 (fun i : Fin 0 => Fin.elim0 i) a b c d +
      polynomialCandidate 0 (fun i : Fin 0 => Fin.elim0 i) a b d c = 0 := by
  apply recordEvaluation_ext
  intro U Lambda
  let v0 : Fin 0 → Index := fun i => Fin.elim0 i
  let row : Row 0 := .inl (1, v0, ![a, b, c, d])
  have h := congrArg (recordEvaluation U Lambda)
    (congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows 0) row)
  rw [evaluate_coefficientMapPolynomial] at h
  have hSwap : recordEvaluation U Lambda (polynomialCandidate 0 v0 a b d c) +
      recordEvaluation U Lambda (polynomialCandidate 0 v0 a b c d) = 0 := by
    simpa [row, polynomialRightHandSide, coefficientMap, coordinate, evaluatePolynomialJet] using h
  simpa only [map_add, map_zero, add_comm] using hSwap

/-- Polynomial-coefficient so(eta) property of the SAME raised C0. -/
theorem raisedPolynomialCurvature_metric_skew (a b i j : Index) :
    (∑ e : Index, raisedPolynomialCurvature a b i e * MvPolynomial.C (metric e j)) +
      (∑ e : Index, raisedPolynomialCurvature a b j e * MvPolynomial.C (metric i e)) = 0 := by
  have hSecond : (∑ e : Index, raisedPolynomialCurvature a b j e * MvPolynomial.C (metric i e)) =
      polynomialCandidate 0 (fun k : Fin 0 => Fin.elim0 k) a b j i := by
    calc
      _ = ∑ e : Index, raisedPolynomialCurvature a b j e * MvPolynomial.C (metric e i) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [metric_symmetric i e]
      _ = _ := raised_lower a b j i
  rw [raised_lower, hSecond]
  exact completed_zero_last_swap a b i j

private def recordCommutator (D E : Derivation ℂ RecordPolynomial RecordPolynomial) :
    Derivation ℂ RecordPolynomial RecordPolynomial where
  toLinearMap := D.toLinearMap.comp E.toLinearMap - E.toLinearMap.comp D.toLinearMap
  map_one_eq_zero' := by
    change D (E 1) - E (D 1) = 0
    simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
  leibniz' P Q := by
    change D (E (P * Q)) - E (D (P * Q)) =
      P * (D (E Q) - E (D Q)) + Q * (D (E P) - E (D P))
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring

/-- HH on the ORIGINAL record ring with the ACTUAL polynomial raised C0.
No constant-coefficient VV rule is used or substituted for this statement. -/
theorem HRecord_HRecord (a b : Index) (P : RecordPolynomial) :
    HRecord a (HRecord b P) - HRecord b (HRecord a P) =
      -VRecordCoefficient (raisedPolynomialCurvature a b) P := by
  have hD : recordCommutator (HRecord a) (HRecord b) =
      -VRecordCoefficient (raisedPolynomialCurvature a b) := by
    apply MvPolynomial.derivation_ext
    intro x
    rcases x with u | ⟨r, q⟩
    · cases u
      change HRecord a (HRecord b cosmologicalVariable) -
        HRecord b (HRecord a cosmologicalVariable) =
          -VRecordCoefficient (raisedPolynomialCurvature a b) cosmologicalVariable
      simp only [HRecord_cosmologicalVariable, map_zero, sub_self, V_coefficient_Lambda, neg_zero]
    · change HRecord a (HRecord b (originalRecordVariable r q)) -
        HRecord b (HRecord a (originalRecordVariable r q)) =
          -VRecordCoefficient (raisedPolynomialCurvature a b) (originalRecordVariable r q)
      rw [H_twice_generator, H_twice_generator, V_coefficient_record]
      have hJ :
          (fun v c d e f => polynomialCandidate (r + 2) (Fin.cons a (Fin.cons b v)) c d e f -
            polynomialCandidate (r + 2) (Fin.cons b (Fin.cons a v)) c d e f) =
          (fun v c d e f =>
            -positiveCoefficientAction (raisedPolynomialCurvature a b) r (polynomialCandidate r)
              v c d e f) := by
        funext v c d e f
        exact completed_adjacent r a b v ![c, d, e, f]
      have h := congrArg (fun J : PolynomialJet r =>
        coefficientMapPolynomial r J (.inr (.inr (.inr (.inr q))))) hJ
      simpa only [coefficient_sub, coefficient_neg] using h
  have h := congrArg (fun D : Derivation ℂ RecordPolynomial RecordPolynomial => D P) hD
  change HRecord a (HRecord b P) - HRecord b (HRecord a P) =
    -VRecordCoefficient (raisedPolynomialCurvature a b) P at h
  exact h

end ProjectiveTwistorEinsteinGerms.OriginalRecordHorizontalBracket


namespace ProjectiveTwistorEinsteinGerms.OriginalRecordRankZeroCurvature

open FixedTangent PlaneWaves Spinor OrderZeroCurvature HighestCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalCandidateAffineCurrentInput
open OriginalRecordHorizontalBracket
open scoped BigOperators

/-- Only the ORIGINAL rank-zero projection records are nonzero. -/
def zeroWeylRows : Row 0 → RecordPolynomial
  | .inr (.inr (.inr (.inr q))) => originalRecordVariable 0 q
  | _ => 0

/-- The same finite constant-left-inverse synthesis, fed the homogeneous rows. -/
def zeroWeylJet : PolynomialJet 0 := polynomialSynthesis 0 zeroWeylRows

/-- The raised Weyl part reconstructed from those SAME two original spin inputs. -/
def raisedWeylPolynomial (a b c e : Index) : RecordPolynomial :=
  ∑ d : Index, MvPolynomial.C (metricInverse e d) *
    zeroWeylJet (fun i : Fin 0 => Fin.elim0 i) a b c d

private theorem scalar_zero : scalarJet 0 (0 : ℂ) = 0 := by
  funext v a b c d
  simp only [scalarJet, scalarPart, zero_div, zero_mul, Pi.zero_apply]

private theorem scalar_rows_zero (Lambda : ℂ) (F : RawFamily) :
    coefficientMap 0 (scalarJet 0 Lambda) = rightHandSide 0 Lambda F 0 0 := by
  classical
  funext row
  rcases row with ⟨t, v, q⟩ | row
  · fin_cases t
    · change scalarPart Lambda (q 1) (q 0) (q 2) (q 3) +
        scalarPart Lambda (q 0) (q 1) (q 2) (q 3) = 0
      rw [scalarPart_antisymmetric_first, neg_add_cancel]
    · change scalarPart Lambda (q 0) (q 1) (q 3) (q 2) +
        scalarPart Lambda (q 0) (q 1) (q 2) (q 3) = 0
      rw [scalarPart_antisymmetric_last, neg_add_cancel]
    · change scalarPart Lambda (q 2) (q 3) (q 0) (q 1) -
        scalarPart Lambda (q 0) (q 1) (q 2) (q 3) = 0
      rw [scalarPart_pair_symmetric, sub_self]
    · change scalarPart Lambda (q 0) (q 1) (q 2) (q 3) +
        scalarPart Lambda (q 1) (q 2) (q 0) (q 3) +
        scalarPart Lambda (q 2) (q 0) (q 1) (q 3) = 0
      exact scalarPart_bianchi Lambda _ _ _ _
  rcases row with ⟨v, b, c⟩ | row
  · rw [coefficientMap_ricci]
    exact ricci_scalarPart Lambda b c
  rcases row with ⟨i, v, q⟩ | row
  · exact Fin.elim0 i.val
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · have h := ps.property
    omega
  · change coefficientMap 0 (scalarJet 0 Lambda)
        (.inr (.inr (.inr (.inr (t, k))))) =
      (if t != 0 then mixedComponent ℂ 0 4 k.2 k.1 0
        else mixedComponent ℂ 4 0 k.1 k.2 0) +
        coefficientMap 0 (scalarJet 0 Lambda) (.inr (.inr (.inr (.inr (t, k)))))
    simp only [map_zero, ite_self, zero_add]

private theorem affine_zero_scalar (Lambda : ℂ) (F : RawFamily) :
    affineCandidate 0 Lambda F 0 0 = scalarJet 0 Lambda := by
  change constantLeftInverse 0 (rightHandSide 0 Lambda F 0 0) = _
  rw [← scalar_rows_zero, constantLeftInverse_apply]

private theorem affine_zero (Lambda : ℂ) (F : RawFamily)
    (U : FreePlus ℂ 0) (V : FreeMinus ℂ 0) :
    affineCandidate 0 Lambda F U V = ofInputs U V + scalarJet 0 Lambda := by
  have h := affineCandidate_add_inputs 0 Lambda F (0 : FreePlus ℂ 0) U
    (0 : FreeMinus ℂ 0) V
  rw [affine_zero_scalar] at h
  have h' : affineCandidate 0 Lambda F U V = scalarJet 0 Lambda + ofInputs U V := by
    simpa only [zero_add] using h
  exact h'.trans (add_comm _ _)

/-- No rank-zero nonlinear remainder: the actual scalar part is retained. -/
theorem candidateJet_zero (U : FreeLists ℂ) (Lambda : ℂ) :
    candidateJet U Lambda 0 = ofInputs (U 0).1 (U 0).2 + scalarJet 0 Lambda :=
  affine_zero Lambda (candidateStage U Lambda 0) (U 0).1 (U 0).2

private theorem eval_zeroWeylRows (U : FreeLists ℂ) (Lambda : ℂ) :
    (fun row => recordEvaluation U Lambda (zeroWeylRows row)) =
      rightHandSide 0 0 (0 : RawFamily) (U 0).1 (U 0).2 := by
  funext row
  rcases row with ar | row
  · exact map_zero _
  rcases row with ⟨v, b, c⟩ | row
  · change recordEvaluation U Lambda 0 = (0 : ℂ) * metric b c
    rw [map_zero, zero_mul]
  rcases row with ⟨i, v, q⟩ | row
  · exact Fin.elim0 i.val
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · have h := ps.property
    omega
  · change recordEvaluation U Lambda (originalRecordVariable 0 (t, k)) =
      (if t != 0 then mixedComponent ℂ 0 4 k.2 k.1 (U 0).2
        else mixedComponent ℂ 4 0 k.1 k.2 (U 0).1) +
        coefficientMap 0 (scalarJet 0 0) (.inr (.inr (.inr (.inr (t, k)))))
    rw [scalar_zero, map_zero]
    simp only [originalRecordVariable, recordEvaluation, MvPolynomial.aeval_X,
      recordAssignment, Pi.zero_apply, add_zero]

/-- Actual evaluation equals the ORIGINAL HighestReconstruction inverse.
The minus input is ofNegative, with its original factor flip. -/
theorem evaluate_zeroWeylJet (U : FreeLists ℂ) (Lambda : ℂ) :
    evaluatePolynomialJet U Lambda zeroWeylJet = ofInputs (U 0).1 (U 0).2 := by
  rw [zeroWeylJet, evaluate_polynomialSynthesis, eval_zeroWeylRows]
  change affineCandidate 0 0 (0 : RawFamily) (U 0).1 (U 0).2 = _
  rw [affine_zero, scalar_zero, add_zero]

private theorem zero_count (d : Fin 0 → SpinIndex) (a b c e : SpinIndex) :
    HighestSpinor.count (Sum.elim d ![a, b, c, e]) = countIndex a b c e := by
  apply Fin.ext
  change (∑ j : Fin 4,
    (Sum.elim d ![a, b, c, e] ((HighestSpinor.numbering 0).symm j)).val) =
      a.val + b.val + c.val + e.val
  rw [(HighestSpinor.numbering 0).symm.sum_comp
    (fun s => (Sum.elim d ![a, b, c, e] s).val)]
  simp only [Fintype.sum_sum_type, Fintype.sum_empty, zero_add, Sum.elim_inr,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

private theorem plus_slice_zero (U : FreePlus ℂ 0)
    (d p : Fin 0 → SpinIndex) :
    chiralSlice (HighestSpinor.ofInput U) (HighestSpinor.ofInput_compatible U) d p =
      plusZeroLinearEquiv ℂ U := by
  apply component_ext
  intro a b c e
  rw [component_chiralSlice, component_eq_record, plusZero_record]
  change mixedComponent ℂ 4 0
    (HighestSpinor.count (Sum.elim d ![a, b, c, e])) (onesCount p) U =
      mixedComponent ℂ 4 0 (countIndex a b c e) 0 U
  have hp0 : onesCount p = 0 := by
    apply Fin.ext
    change (∑ i : Fin 0, (p i).val) = 0
    exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  rw [zero_count, hp0]

private theorem minus_slice_zero (U : FreeMinus ℂ 0)
    (d p : Fin 0 → SpinIndex) :
    chiralSlice (HighestSpinor.ofNegative U) (HighestSpinor.ofNegative_compatible U) d p =
      minusZeroLinearEquiv ℂ U := by
  apply component_ext
  intro a b c e
  rw [component_chiralSlice, component_eq_record, minusZero_record]
  change HighestSpinor.ofNegative U (Sum.elim d ![a, b, c, e]) p = _
  have hp0 : onesCount p = 0 := by
    apply Fin.ext
    change (∑ i : Fin 0, (p i).val) = 0
    exact Finset.sum_eq_zero (fun i _ => Fin.elim0 i)
  rw [HighestSpinor.ofNegative_component, zero_count, hp0]

private theorem ofInputs_zero_spinors (U : FreePlus ℂ 0) (V : FreeMinus ℂ 0)
    (v : Fin 0 → Index) :
    ofInputs U V v = weyl (plusZeroLinearEquiv ℂ U) (minusZeroLinearEquiv ℂ V) := by
  change weyl
    (chiralSlice (HighestSpinor.ofInput U) (HighestSpinor.ofInput_compatible U)
      (fun i => (v i).1) (fun i => (v i).2))
    (chiralSlice (HighestSpinor.ofNegative V) (HighestSpinor.ofNegative_compatible V)
      (fun i => (v i).2) (fun i => (v i).1)) = _
  rw [plus_slice_zero, minus_slice_zero]

/-- The exact original zero-degree spinor conversion and curvature formula. -/
theorem evaluate_zeroWeylJet_spinor (U : FreeLists ℂ) (Lambda : ℂ)
    (v : Fin 0 → Index) (a b c d : Index) :
    recordEvaluation U Lambda (zeroWeylJet v a b c d) =
      weyl (plusZeroLinearEquiv ℂ (U 0).1) (minusZeroLinearEquiv ℂ (U 0).2) a b c d := by
  calc
    _ = ofInputs (U 0).1 (U 0).2 v a b c d :=
      congrArg (fun J : Jet 0 => J v a b c d) (evaluate_zeroWeylJet U Lambda)
    _ = _ := congrArg (fun T : Tensor => T a b c d)
      (ofInputs_zero_spinors (U 0).1 (U 0).2 v)

private theorem eval_C (U : FreeLists ℂ) (Lambda z : ℂ) :
    recordEvaluation U Lambda (MvPolynomial.C z) = z := by
  simp only [recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

private theorem eval_Lambda (U : FreeLists ℂ) (Lambda : ℂ) :
    recordEvaluation U Lambda cosmologicalVariable = Lambda := by
  simp only [cosmologicalVariable, recordEvaluation, MvPolynomial.aeval_X, recordAssignment]

private theorem eval_zeroWeyl_component (U : FreeLists ℂ) (Lambda : ℂ)
    (v : Fin 0 → Index) (a b c d : Index) :
    recordEvaluation U Lambda (zeroWeylJet v a b c d) = ofInputs (U 0).1 (U 0).2 v a b c d :=
  congrArg (fun J : Jet 0 => J v a b c d) (evaluate_zeroWeylJet U Lambda)

/-- Formal, unrestricted original-record equality. Lambda is independent of U. -/
theorem polynomialCandidate_zero :
    polynomialCandidate 0 = fun v a b c d =>
      zeroWeylJet v a b c d + cosmologicalVariable * MvPolynomial.C (scalarPart 1 a b c d) := by
  funext v a b c d
  apply recordEvaluation_ext
  intro U Lambda
  have hP := congrArg (fun J : Jet 0 => J v a b c d) (evaluate_polynomialCandidate U Lambda 0)
  have hJ := congrArg (fun J : Jet 0 => J v a b c d) (candidateJet_zero U Lambda)
  have hS := congrArg (fun J : Jet 0 => J v a b c d) (scalarJet_smul 0 Lambda)
  change recordEvaluation U Lambda (polynomialCandidate 0 v a b c d) =
    candidateJet U Lambda 0 v a b c d at hP
  change candidateJet U Lambda 0 v a b c d =
    ofInputs (U 0).1 (U 0).2 v a b c d + scalarPart Lambda a b c d at hJ
  change scalarPart Lambda a b c d = Lambda * scalarPart 1 a b c d at hS
  rw [map_add, map_mul, eval_Lambda, eval_C, eval_zeroWeyl_component]
  exact hP.trans (hJ.trans (congrArg
    (fun z : ℂ => ofInputs (U 0).1 (U 0).2 v a b c d + z) hS))

private theorem inverse_metric_row (e a : Index) :
    (∑ d : Index, metricInverse e d * metric a d) = if e = a then 1 else 0 := by
  calc
    _ = (metric * metric) e a := by
      change (∑ d : Index, metricInverse e d * metric a d) =
        ∑ d : Index, metric e d * metric d a
      apply Finset.sum_congr rfl
      intro d _
      rw [metricInverse_eq_metric, metric_symmetric a d]
    _ = _ := by rw [metric_mul_self]; rfl

private theorem raised_scalarPart (Lambda : ℂ) (a b c e : Index) :
    (∑ d : Index, metricInverse e d * scalarPart Lambda a b c d) =
      (Lambda / 3) * ((if e = a then 1 else 0) * metric b c -
        (if e = b then 1 else 0) * metric a c) := by
  have hTerm (d : Index) :
      metricInverse e d * scalarPart Lambda a b c d =
        ((Lambda / 3) * metric b c) * (metricInverse e d * metric a d) -
        ((Lambda / 3) * metric a c) * (metricInverse e d * metric b d) := by
    unfold scalarPart
    ring
  simp_rw [hTerm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    inverse_metric_row, inverse_metric_row]
  ring

/-- The paper's R_U=W_U+Lambda/3(a eta(b,c)-b eta(a,c)), in EVERY basis slot.
The same completed C0, ordinary eta inverse and specified input reconstruction
are used. No desired rank-zero identity, geometry or frame witness is an input. -/
theorem raisedPolynomialCurvature_eq_paper (a b c e : Index) :
    raisedPolynomialCurvature a b c e = raisedWeylPolynomial a b c e +
      cosmologicalVariable * MvPolynomial.C ((1 / 3 : ℂ) *
        ((if e = a then 1 else 0) * metric b c -
          (if e = b then 1 else 0) * metric a c)) := by
  change (∑ d : Index, MvPolynomial.C (metricInverse e d) *
    polynomialCandidate 0 (fun i : Fin 0 => Fin.elim0 i) a b c d) = _
  rw [polynomialCandidate_zero]
  simp only [mul_add, Finset.sum_add_distrib]
  change raisedWeylPolynomial a b c e +
    (∑ d : Index, MvPolynomial.C (metricInverse e d) *
      (cosmologicalVariable * MvPolynomial.C (scalarPart 1 a b c d))) = _
  apply congrArg (fun z : RecordPolynomial => raisedWeylPolynomial a b c e + z)
  calc
    _ = cosmologicalVariable * MvPolynomial.C
        (∑ d : Index, metricInverse e d * scalarPart 1 a b c d) := by
      simp only [map_sum, map_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [raised_scalarPart]

/-- Explicit independent-complex-input evaluation of the SAME Rpoly. -/
theorem evaluate_raisedPolynomialCurvature_eq_paper (U : FreeLists ℂ) (Lambda : ℂ)
    (a b c e : Index) :
    recordEvaluation U Lambda (raisedPolynomialCurvature a b c e) =
      (∑ d : Index, metricInverse e d *
        weyl (plusZeroLinearEquiv ℂ (U 0).1) (minusZeroLinearEquiv ℂ (U 0).2) a b c d) +
      (Lambda / 3) * ((if e = a then 1 else 0) * metric b c -
        (if e = b then 1 else 0) * metric a c) := by
  have hW : recordEvaluation U Lambda (raisedWeylPolynomial a b c e) =
      ∑ d : Index, metricInverse e d *
        weyl (plusZeroLinearEquiv ℂ (U 0).1) (minusZeroLinearEquiv ℂ (U 0).2) a b c d := by
    simp only [raisedWeylPolynomial, map_sum, map_mul, eval_C, evaluate_zeroWeylJet_spinor]
  rw [raisedPolynomialCurvature_eq_paper, map_add, map_mul, eval_Lambda, eval_C, hW]
  ring

end ProjectiveTwistorEinsteinGerms.OriginalRecordRankZeroCurvature


/- General Point H/insertion/Q and actual constant-left-inverse choice independence. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalRecordPointHorizontal

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature
open OriginalRecordHorizontal OriginalRecordHorizontalIntertwining
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open OriginalHorizontalLowerPolynomial OriginalCandidateWeightedHomogeneity
open scoped BigOperators

/-- Actual complex linear extension of the ORIGINAL basis derivations. -/
def HPoint (a : Point) : Derivation ℂ RecordPolynomial RecordPolynomial :=
  ∑ i : Index, a i • HRecord i

/-- Fresh OUTERMOST Point insertion in coordinate arrays, over any module.
For polynomial coefficients its scalar action is literally C(a_i)*P. -/
def prePoint {A : Type*} [AddCommMonoid A] [Module ℂ A] (a : Point) (r : ℕ)
    (J : (Fin (r + 1) → Index) → Index → Index → Index → Index → A) :
    (Fin r → Index) → Index → Index → Index → Index → A := fun v b c d e =>
  ∑ i : Index, a i • J (Fin.cons i v) b c d e

/-- No new normalization: sum the actual two-spinor insertion linear maps. -/
def insertPlusPoint (a : Point) (r : ℕ) : FreePlus ℂ (r + 1) →ₗ[ℂ] FreePlus ℂ r :=
  ∑ i : Index, a i • insertPlus i r

/-- The original small-unprimed / big-primed factor order is unchanged. -/
def insertMinusPoint (a : Point) (r : ℕ) : FreeMinus ℂ (r + 1) →ₗ[ℂ] FreeMinus ℂ r :=
  ∑ i : Index, a i • insertMinus i r

def leadingPoint (a : Point) (r : ℕ) (q : ProjectionRow r) : RecordPolynomial :=
  ∑ i : Index, a i • leadingRecord i r q

/-- SAME basis remainders, not a chosen lower polynomial. -/
def QPoint (a : Point) (r : ℕ) (q : ProjectionRow r) : RecordPolynomial :=
  ∑ i : Index, a i • QRecord i r q

/-- A computed polynomial in independent Lambda and the actual ranks <r. -/
def lowerQPoint (a : Point) (r : ℕ) (q : ProjectionRow r) :
    MvPolynomial (LowerVariable r) ℂ := ∑ i : Index, a i • lowerQ i r q

private theorem HPoint_apply (a : Point) (P : RecordPolynomial) :
    HPoint a P = ∑ i : Index, a i • HRecord i P := by
  simp only [HPoint, _root_.sum_apply, Derivation.smul_apply]

private theorem prePoint_as_sum {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (a : Point) (r : ℕ)
    (J : (Fin (r + 1) → Index) → Index → Index → Index → Index → A) :
    prePoint a r J = ∑ i : Index, a i • (fun v => J (Fin.cons i v)) := by
  funext v b c d e
  simp only [prePoint, Finset.sum_apply, Pi.smul_apply]

private theorem coefficient_prePoint (a : Point) (r : ℕ) (J : Jet (r + 1)) (row : Row r) :
    coefficientMap r (prePoint a r J) row =
      ∑ i : Index, a i * coefficientMap r (fun v => J (Fin.cons i v)) row := by
  rw [prePoint_as_sum, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Same C_r, independent Lambda fixed, coefficient C(a_i), no replacement
of the ordered tensor by its symmetrization. -/
theorem HPoint_laws (a : Point) :
    HPoint a cosmologicalVariable = 0 ∧
    (∀ i : Index, HPoint (Pi.single i 1) = HRecord i) ∧
    (∀ b : Point, HPoint (a + b) = HPoint a + HPoint b) ∧
    (∀ c : ℂ, HPoint (c • a) = c • HPoint a) ∧
    ∀ (r : ℕ) (v : Fin r → Index) (b c d e : Index),
      HPoint a (polynomialCandidate r v b c d e) =
        prePoint a r (polynomialCandidate (r + 1)) v b c d e ∧
      prePoint a r (polynomialCandidate (r + 1)) v b c d e =
        ∑ i : Index, MvPolynomial.C (a i) *
          polynomialCandidate (r + 1) (Fin.cons i v) b c d e := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [HPoint_apply, HRecord_cosmologicalVariable, smul_zero, Finset.sum_const_zero]
  · intro i
    simp [HPoint, Pi.single_apply]
  · intro b
    simp only [HPoint, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · intro c
    simp only [HPoint, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  · intro r v b c d e
    constructor
    · simp only [HPoint_apply, HRecord_polynomialCandidate, prePoint]
    · simp only [prePoint, MvPolynomial.smul_eq_C_mul]

/-- The coefficient-one highest map in the ORIGINAL projection coordinates.
Both signed averages, -1/4 readout, and the negative record flip are inherited
from the proved basis identity, not postulated as a Point-level witness. -/
theorem signed_projection_prePoint (a : Point) (r : ℕ)
    (U : FreePlus ℂ (r + 1)) (V : FreeMinus ℂ (r + 1))
    (t : Fin 2) (k : Fin ((r + 4) + 1) × Fin (r + 1)) :
    coefficientMap r (prePoint a r (ofInputs U V)) (.inr (.inr (.inr (.inr (t, k))))) =
      if t != 0 then mixedComponent ℂ r (r + 4) k.2 k.1 (insertMinusPoint a r V)
      else mixedComponent ℂ (r + 4) r k.1 k.2 (insertPlusPoint a r U) := by
  rcases k with ⟨big, small⟩
  rw [coefficient_prePoint]
  fin_cases t
  · change (∑ i : Index, a i * coefficientMap r
        (fun v => ofInputs U V (Fin.cons i v))
        (.inr (.inr (.inr (.inr ((0 : Fin 2), (big, small))))))) =
      mixedComponent ℂ (r + 4) r big small (insertPlusPoint a r U)
    simp only [coefficientMap_projection_plus, plusInput_pre_ofInputs]
    have hInsert : insertPlusPoint a r U = ∑ i : Index, a i • insertPlus i r U := by
      change (LinearMap.evalAddMonoidHom U) (∑ i : Index, a i • insertPlus i r) = _
      rw [map_sum]
      change (∑ i : Index, (a i • insertPlus i r) U) = _
      simp only [LinearMap.smul_apply]
    rw [hInsert]
    simp only [map_sum, map_smul, smul_eq_mul]
  · change (∑ i : Index, a i * coefficientMap r
        (fun v => ofInputs U V (Fin.cons i v))
        (.inr (.inr (.inr (.inr ((1 : Fin 2), (big, small))))))) =
      mixedComponent ℂ r (r + 4) small big (insertMinusPoint a r V)
    simp only [coefficientMap_projection_minus, minusInput_pre_ofInputs]
    have hInsert : insertMinusPoint a r V = ∑ i : Index, a i • insertMinus i r V := by
      change (LinearMap.evalAddMonoidHom V) (∑ i : Index, a i • insertMinus i r) = _
      rw [map_sum]
      change (∑ i : Index, (a i • insertMinus i r) V) = _
      simp only [LinearMap.smul_apply]
    rw [hInsert]
    simp only [map_sum, map_smul, smul_eq_mul]

private theorem evaluate_leadingPoint (a : Point) (r : ℕ) (q : ProjectionRow r)
    (U : FreeLists ℂ) (Λ : ℂ) :
    recordEvaluation U Λ (leadingPoint a r q) =
      coefficientMap r (prePoint a r (ofInputs (U (r + 1)).1 (U (r + 1)).2))
        (.inr (.inr (.inr (.inr q)))) := by
  have hBasis (i : Index) : recordEvaluation U Λ (leadingRecord i r q) =
      coefficientMap r (fun v => ofInputs (U (r + 1)).1 (U (r + 1)).2 (Fin.cons i v))
        (.inr (.inr (.inr (.inr q)))) := by
    rcases q with ⟨t, k⟩
    rw [projection_pre_ofInputs]
    fin_cases t <;>
      simp [leadingRecord, originalRecordVariable, recordEvaluation, recordAssignment]
  rw [leadingPoint, map_sum, coefficient_prePoint]
  simp only [map_smul, hBasis, smul_eq_mul]

/-- The literal generator law, together with the SAME highest-input readout.
The nonlinear term has not been moved into a new input or a solver field. -/
theorem HPoint_generator (a : Point) (r : ℕ) (q : ProjectionRow r) :
    HPoint a (originalRecordVariable r q) = leadingPoint a r q + QPoint a r q ∧
    ∀ (U : FreeLists ℂ) (Λ : ℂ), recordEvaluation U Λ (leadingPoint a r q) =
      coefficientMap r (prePoint a r (ofInputs (U (r + 1)).1 (U (r + 1)).2))
        (.inr (.inr (.inr (.inr q)))) := by
  constructor
  · rw [HPoint_apply]
    simp only [HRecord_eq_leading_add_Q, smul_add, Finset.sum_add_distrib,
      leadingPoint, QPoint]
  · exact evaluate_leadingPoint a r q

private theorem basis_Q_weight (i : Index) (r : ℕ) (q : ProjectionRow r) :
    MvPolynomial.IsWeightedHomogeneous recordWeight (QRecord i r q) (r + 3) := by
  change MvPolynomial.IsWeightedHomogeneous recordWeight
    (HRecord i (originalRecordVariable r q) - leadingRecord i r q) (r + 3)
  refine (HRecord_originalRecordVariable_weight i r q).sub ?_
  rcases q with ⟨t, k⟩
  by_cases ht : t != 0
  · simpa only [leadingRecord, ite_eq_left ht, originalRecordVariable, recordWeight] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ recordWeight
        (.inr ⟨r + 1, (t, (insertCount i.2 k.1, insertCount i.1 k.2))⟩ : RecordVariable))
  · simpa only [leadingRecord, ite_eq_right ht, originalRecordVariable, recordWeight] using
      (MvPolynomial.isWeightedHomogeneous_X ℂ recordWeight
        (.inr ⟨r + 1, (t, (insertCount i.1 k.1, insertCount i.2 k.2))⟩ : RecordVariable))

private theorem QPoint_coeff_source (a : Point) (r : ℕ) (q : ProjectionRow r)
    (d : RecordVariable →₀ ℕ) (hd : (QPoint a r q).coeff d ≠ 0) :
    ∃ i : Index, (QRecord i r q).coeff d ≠ 0 := by
  classical
  by_contra hn
  have hZero (i : Index) : (QRecord i r q).coeff d = 0 := by
    by_contra hi
    exact hn ⟨i, hi⟩
  apply hd
  simp only [QPoint, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    hZero, smul_zero, Finset.sum_const_zero]

/-- Actual finite lower-ring descent, weight, strict lower evaluation, Q0,
and degree/index-sum conclusions; none is a hypothesis. Lambda stays free. -/
theorem QPoint_properties (a : Point) (r : ℕ) (q : ProjectionRow r) :
    QPoint a r q = MvPolynomial.rename (lowerEmbedding r) (lowerQPoint a r q) ∧
    MvPolynomial.IsWeightedHomogeneous recordWeight (QPoint a r q) (r + 3) ∧
    (∀ q₀ : ProjectionRow 0, QPoint a 0 q₀ = 0) ∧
    (∀ (U V : FreeLists ℂ) (Λ : ℂ), (∀ j, j < r → U j = V j) →
      recordEvaluation U Λ (QPoint a r q) = recordEvaluation V Λ (QPoint a r q)) ∧
    ∀ d : RecordVariable →₀ ℕ, (QPoint a r q).coeff d ≠ 0 →
      2 ≤ d.degree ∧ Finsupp.weight indexWeight d = r + 3 - 2 * d.degree := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [QPoint, lowerQPoint, map_sum, map_smul, ← QRecord_eq_rename_lowerQ]
  · change QPoint a r q ∈ MvPolynomial.weightedHomogeneousSubmodule ℂ recordWeight (r + 3)
    unfold QPoint
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ (a i) (basis_Q_weight i r q)
  · intro q₀
    simp only [QPoint, QRecord_zero, smul_zero, Finset.sum_const_zero]
  · intro U V Λ hUV
    simp only [QPoint, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [QRecord_eval_eq_of_strict_prefix U V Λ i r q hUV]
  · intro d hd
    obtain ⟨i, hi⟩ := QPoint_coeff_source a r q d hd
    exact ⟨QRecord_degree_ge_two i r q d hi, QRecord_index_sum i r q d hi⟩

private def headTuple (r : ℕ) (a : Point) (v : Fin r → Index) (q : Fin 4 → Index) :
    TensorCurvature.Slots (r + 1) → Point :=
  Sum.elim (Fin.cons a (fun j => Pi.single (v j) 1)) (fun k => Pi.single (q k) 1)

private theorem headTuple_update (r : ℕ) (a : Point) (v : Fin r → Index) (q : Fin 4 → Index) :
    headTuple r a v q = Function.update (headTuple r 0 v q) (.inl 0) a := by
  classical
  funext s
  cases s with
  | inl i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [headTuple]
      · simp [headTuple]
  | inr k => simp [headTuple]

private theorem tensor_insertPoint (a : Point) (r : ℕ) (J : Jet (r + 1))
    (v : Fin r → Index) (b c d e : Index) :
    TensorCurvature.tensor J
        (Sum.elim (Fin.cons a (fun j => Pi.single (v j) 1))
          (fun k => Pi.single (![b, c, d, e] k) 1)) =
      prePoint a r J v b c d e := by
  classical
  let q : Fin 4 → Index := ![b, c, d, e]
  change TensorCurvature.tensor J (headTuple r a v q) = _
  have hb : (∑ i : Index, a i • (Pi.single i 1 : Point)) = a := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ Index).sum_repr a
  calc
    _ = TensorCurvature.tensor J (Function.update (headTuple r 0 v q) (.inl 0)
        (∑ i : Index, a i • (Pi.single i 1 : Point))) := by
      rw [hb, ← headTuple_update]
    _ = ∑ i : Index, a i • TensorCurvature.tensor J
        (Function.update (headTuple r 0 v q) (.inl 0) (Pi.single i 1)) := by
      rw [(TensorCurvature.tensor J).map_update_sum Finset.univ (.inl 0)
        (fun i : Index => a i • (Pi.single i 1 : Point)) (headTuple r 0 v q)]
      simp only [MultilinearMap.map_update_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← headTuple_update]
      have hTuple : headTuple r (Pi.single i 1) v q =
          (fun s : TensorCurvature.Slots (r + 1) =>
            Pi.single (TensorCurvature.joint (Fin.cons i v) b c d e s) 1) := by
        funext s
        cases s with
        | inl j => exact Fin.cases rfl (fun _ => rfl) j
        | inr k => rfl
      rw [hTuple, TensorCurvature.tensor_basis]
      rfl

/-- After ORIGINAL parameter evaluation, prePoint is ACTUAL first-slot
insertion in the existing multilinear tensor coordinate equivalence.
Apply to polynomialCandidate and its proved evaluation to get the SAME C_r. -/
theorem prePoint_actual_tensor (a : Point) (r : ℕ) (J : PolynomialJet (r + 1))
    (U : FreeLists ℂ) (Λ : ℂ) (v : Fin r → Index) (b c d e : Index) :
    TensorCurvature.tensor (evaluatePolynomialJet U Λ J)
        (Sum.elim (Fin.cons a (fun j => Pi.single (v j) 1))
          (fun k => Pi.single (![b, c, d, e] k) 1)) =
      recordEvaluation U Λ (prePoint a r J v b c d e) := by
  rw [tensor_insertPoint]
  simp only [prePoint, evaluatePolynomialJet, map_sum, map_smul]

end ProjectiveTwistorEinsteinGerms.OriginalRecordPointHorizontal


namespace ProjectiveTwistorEinsteinGerms.OriginalLeftInverseChoiceIndependence

open FixedTangent Spinor OrderZeroCurvature HighestCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities
open scoped BigOperators

/-- A literal alternative algorithm on the SAME original numerical RHS. -/
def choiceStage (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (U : FreeLists ℂ) (Lambda : ℂ) : ℕ → RawFamily
  | 0 => 0
  | r + 1 => replaceTop r (choiceStage L U Lambda r)
      (L r (rightHandSide r Lambda (choiceStage L U Lambda r) (U r).1 (U r).2))

/-- The actual output of that algorithm at its current rank. -/
def choiceJet (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (U : FreeLists ℂ) (Lambda : ℂ) (r : ℕ) : Jet r :=
  L r (rightHandSide r Lambda (choiceStage L U Lambda r) (U r).1 (U r).2)

/-- The literal finite basis-matrix extension of L to the ORIGINAL record ring.
The computed public body does not reference a private computed helper. -/
def polynomialChoiceSynthesis (r : ℕ) (L : (Row r → ℂ) →ₗ[ℂ] Jet r)
    (b : Row r → RecordPolynomial) : PolynomialJet r := by
  classical
  letI := Fintype.ofFinite (Row r)
  exact fun v a c d e => ∑ row, b row *
    MvPolynomial.C (L (Pi.single row (1 : ℂ)) v a c d e)

/-- The SAME original polynomial RHS and top replacement, with that actual L. -/
def polynomialChoiceStage (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r) :
    ℕ → PolynomialRawFamily
  | 0 => 0
  | r + 1 => polynomialReplaceTop r (polynomialChoiceStage L r)
      (polynomialChoiceSynthesis r (L r)
        (polynomialRightHandSide r (polynomialChoiceStage L r)))

/-- The actual polynomial output of the alternative recursive algorithm. -/
def polynomialChoiceJet (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r) (r : ℕ) :
    PolynomialJet r :=
  polynomialChoiceSynthesis r (L r) (polynomialRightHandSide r (polynomialChoiceStage L r))

/-- Single-step independence for the ACTUAL completed lower stage. All rows
are supplied internally by the typed unconditional candidate theorem. -/
theorem apply_actual_rhs (U : FreeLists ℂ) (Lambda : ℂ) (r : ℕ)
    (L : (Row r → ℂ) →ₗ[ℂ] Jet r)
    (hL : Function.LeftInverse L (coefficientMap r)) :
    L (rightHandSide r Lambda (candidateStage U Lambda r) (U r).1 (U r).2) =
      candidateJet U Lambda r := by
  have hRows := (candidateNativeFinite_iff U Lambda r).mp
    (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Lambda r)
  rw [← hRows r (Nat.le_refl r)]
  exact hL (candidateJet U Lambda r)

/-- EVERY stage, including its stored values at all words, is the original one.
Induction uses the full preceding-stage equality, not an assumed consistency field. -/
theorem choiceStage_eq (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (hL : ∀ r, Function.LeftInverse (L r) (coefficientMap r))
    (U : FreeLists ℂ) (Lambda : ℂ) (r : ℕ) :
    choiceStage L U Lambda r = candidateStage U Lambda r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change replaceTop r (choiceStage L U Lambda r)
        (L r (rightHandSide r Lambda (choiceStage L U Lambda r) (U r).1 (U r).2)) =
          replaceTop r (candidateStage U Lambda r) (candidateJet U Lambda r)
      rw [ih, apply_actual_rhs U Lambda r (L r) (hL r)]

/-- All original ordered components agree, for independent complex U and Lambda. -/
theorem choiceJet_eq (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (hL : ∀ r, Function.LeftInverse (L r) (coefficientMap r))
    (U : FreeLists ℂ) (Lambda : ℂ) (r : ℕ) :
    choiceJet L U Lambda r = candidateJet U Lambda r := by
  unfold choiceJet
  rw [choiceStage_eq L hL U Lambda r]
  exact apply_actual_rhs U Lambda r (L r) (hL r)

private theorem linear_coordinates (r : ℕ) (L : (Row r → ℂ) →ₗ[ℂ] Jet r)
    (b : Row r → ℂ) (v : Fin r → Index) (a c d e : Index) :
    L b v a c d e =
      (letI := Classical.decEq (Row r); letI := Fintype.ofFinite (Row r)
        ∑ row, b row * L (Pi.single row (1 : ℂ)) v a c d e) := by
  classical
  let := Fintype.ofFinite (Row r)
  have hb : (∑ row : Row r, b row • Pi.single row (1 : ℂ)) = b := by
    funext j
    simp [Pi.single_apply]
  change L b v a c d e = ∑ row, b row * L (Pi.single row (1 : ℂ)) v a c d e
  calc
    _ = L (∑ row : Row r, b row • Pi.single row (1 : ℂ)) v a c d e := by rw [hb]
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem evaluate_choiceSynthesis (r : ℕ) (L : (Row r → ℂ) →ₗ[ℂ] Jet r)
    (U : FreeLists ℂ) (Lambda : ℂ) (b : Row r → RecordPolynomial) :
    evaluatePolynomialJet U Lambda (polynomialChoiceSynthesis r L b) =
      L (fun row => recordEvaluation U Lambda (b row)) := by
  classical
  let := Fintype.ofFinite (Row r)
  funext v a c d e
  change recordEvaluation U Lambda (polynomialChoiceSynthesis r L b v a c d e) = _
  rw [linear_coordinates]
  simp only [polynomialChoiceSynthesis, map_sum, map_mul, recordEvaluation,
    MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

/-- The finite polynomial construction evaluates to the SAME numerical one.
No left-inverse hypothesis is needed just to prove this computed lift identity. -/
theorem evaluate_polynomialChoiceStage
    (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (U : FreeLists ℂ) (Lambda : ℂ) (r : ℕ) :
    evaluatePolynomialRaw U Lambda (polynomialChoiceStage L r) = choiceStage L U Lambda r := by
  induction r with
  | zero =>
      funext w a b c d
      exact map_zero (recordEvaluation U Lambda)
  | succ r ih =>
      change evaluatePolynomialRaw U Lambda
        (polynomialReplaceTop r (polynomialChoiceStage L r)
          (polynomialChoiceSynthesis r (L r)
            (polynomialRightHandSide r (polynomialChoiceStage L r)))) =
        replaceTop r (choiceStage L U Lambda r)
          (L r (rightHandSide r Lambda (choiceStage L U Lambda r) (U r).1 (U r).2))
      rw [evaluate_polynomialReplaceTop, evaluate_choiceSynthesis,
        evaluate_polynomialRightHandSide, ih]

/-- Evaluation also commutes with the actual current-rank output. -/
theorem evaluate_polynomialChoiceJet
    (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (U : FreeLists ℂ) (Lambda : ℂ) (r : ℕ) :
    evaluatePolynomialJet U Lambda (polynomialChoiceJet L r) = choiceJet L U Lambda r := by
  unfold polynomialChoiceJet choiceJet
  rw [evaluate_choiceSynthesis, evaluate_polynomialRightHandSide, evaluate_polynomialChoiceStage]

/-- UNRESTRICTED original-record polynomial equality, not an inverse of a
restricted finite-prefix evaluation map. -/
theorem polynomialChoiceStage_eq
    (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (hL : ∀ r, Function.LeftInverse (L r) (coefficientMap r)) (r : ℕ) :
    polynomialChoiceStage L r = polynomialStage r := by
  funext w a b c d
  apply recordEvaluation_ext
  intro U Lambda
  have hEval := congrArg (fun F : RawFamily => F w a b c d)
    (evaluate_polynomialChoiceStage L U Lambda r)
  have hChoice := congrArg (fun F : RawFamily => F w a b c d)
    (choiceStage_eq L hL U Lambda r)
  have hOriginal := congrArg (fun F : RawFamily => F w a b c d)
    (evaluate_polynomialStage U Lambda r)
  exact hEval.trans (hChoice.trans hOriginal.symm)

/-- Any family of genuine left inverses produces the identical ORIGINAL
polynomial candidate at every order, with every signed input and scalar row. -/
theorem polynomialChoiceJet_eq
    (L : (r : ℕ) → (Row r → ℂ) →ₗ[ℂ] Jet r)
    (hL : ∀ r, Function.LeftInverse (L r) (coefficientMap r)) (r : ℕ) :
    polynomialChoiceJet L r = polynomialCandidate r := by
  funext v a b c d
  apply recordEvaluation_ext
  intro U Lambda
  have hEval := congrArg (fun J : Jet r => J v a b c d)
    (evaluate_polynomialChoiceJet L U Lambda r)
  have hChoice := congrArg (fun J : Jet r => J v a b c d)
    (choiceJet_eq L hL U Lambda r)
  have hOriginal := congrArg (fun J : Jet r => J v a b c d)
    (evaluate_polynomialCandidate U Lambda r)
  exact hEval.trans (hChoice.trans hOriginal.symm)

end ProjectiveTwistorEinsteinGerms.OriginalLeftInverseChoiceIndependence


/- Original mixed/VV brackets and actual specified two-factor infinitesimal/group action. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalBrackets

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalRecordCoefficientMapDerivation
open OriginalRecordHorizontal OriginalRecordHorizontalIntertwining
open OriginalRecordVertical OriginalRecordVerticalIntertwining
open RawPositiveVerticalMixedBracket
open scoped BigOperators

private theorem evaluate_candidateRaw (U : FreeLists ℂ) (Lambda : ℂ) :
    evaluatePolynomialRaw U Lambda candidatePolynomialRaw = candidateRaw U Lambda := by
  funext w a b c d
  have hP := congrArg (fun J : Jet w.length => J w.get a b c d)
    (evaluate_polynomialCandidate U Lambda w.length)
  have hR := congrArg (fun J : Jet w.length => J w.get a b c d)
    (atOrderJet_candidateRaw U Lambda w.length)
  exact hP.trans (by simpa only [atOrderJet, List.ofFn_get] using hR.symm)

private theorem candidate_ofFn (r : ℕ) (v : Fin r → Index) :
    candidatePolynomialRaw (List.ofFn v) = polynomialCandidate r v := by
  funext a b c d
  apply recordEvaluation_ext
  intro U Lambda
  have hE := congrArg (fun F : RawFamily => F (List.ofFn v) a b c d)
    (evaluate_candidateRaw U Lambda)
  have hR := congrArg (fun J : Jet r => J v a b c d)
    (atOrderJet_candidateRaw U Lambda r)
  have hP := congrArg (fun J : Jet r => J v a b c d)
    (evaluate_polynomialCandidate U Lambda r)
  exact hE.trans (hR.trans hP.symm)

private theorem ofFn_update (n : ℕ) :
    ∀ (v : Fin n → Index) (i : Fin n) (e : Index),
      List.ofFn (Function.update v i e) = (List.ofFn v).set i e := by
  induction n with
  | zero => intro v i e; exact Fin.elim0 i
  | succ n ih =>
      intro v i e
      let t : Fin n → Index := fun j => v j.succ
      have hv : v = Fin.cons (v 0) t := by
        funext k
        exact Fin.cases rfl (fun j => rfl) k
      rw [hv]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.update_cons_zero, List.ofFn_cons, List.ofFn_cons]; rfl
      · rw [← Fin.cons_update, List.ofFn_cons, List.ofFn_cons, ih]; rfl

private theorem action_ofFn (B : Point →ₗ[ℂ] Point) (r : ℕ)
    (v : Fin r → Index) (q : Fin 4 → Index) :
    positiveRawAction B candidatePolynomialRaw (List.ofFn v) q =
      positiveJetAction B r (polynomialCandidate r) v (q 0) (q 1) (q 2) (q 3) := by
  classical
  have hLen : (List.ofFn v).length = r := List.length_ofFn
  let eWord : Fin (List.ofFn v).length ≃ Fin r :=
    { toFun := Fin.cast hLen
      invFun := Fin.cast hLen.symm
      left_inv := by intro i; exact Fin.ext rfl
      right_inv := by intro i; exact Fin.ext rfl }
  have hq : (![q 0, q 1, q 2, q 3] : Fin 4 → Index) = q := by
    funext k
    fin_cases k <;> rfl
  unfold positiveRawAction positiveJetAction
  rw [hq]
  apply congrArg₂ (fun P Q : RecordPolynomial => P + Q)
  · apply Fintype.sum_equiv eWord
    intro i
    apply Finset.sum_congr rfl
    intro e _
    have hSet : (List.ofFn v).set i e = List.ofFn (Function.update v (eWord i) e) := by
      change (List.ofFn v).set (eWord i).val e = _
      exact (ofFn_update r v (eWord i) e).symm
    rw [hSet, candidate_ofFn]
    apply congrArg (fun z : Index => MvPolynomial.C (B (Pi.single z (1 : ℂ)) e) *
      polynomialCandidate r (Function.update v (eWord i) e) (q 0) (q 1) (q 2) (q 3))
    rw [List.get_ofFn]
    apply congrArg v
    exact Fin.ext rfl
  · apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro e _
    rw [candidate_ofFn]

private theorem H_candidate_word (h : Index) (w : List Index) (q : Fin 4 → Index) :
    HRecord h (candidatePolynomialRaw w (q 0) (q 1) (q 2) (q 3)) =
      candidatePolynomialRaw (h :: w) (q 0) (q 1) (q 2) (q 3) := by
  have hget : (h :: w).get = Fin.cons h w.get := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  change HRecord h (polynomialCandidate w.length w.get (q 0) (q 1) (q 2) (q 3)) =
    polynomialCandidate (w.length + 1) (h :: w).get (q 0) (q 1) (q 2) (q 3)
  rw [hget]
  exact HRecord_polynomialCandidate w.length h w.get (q 0) (q 1) (q 2) (q 3)

private theorem V_candidate_word (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (w : List Index) (q : Fin 4 → Index) :
    VRecord B (candidatePolynomialRaw w (q 0) (q 1) (q 2) (q 3)) =
      positiveRawAction B candidatePolynomialRaw w q := by
  have h := congrArg (fun J : PolynomialJet w.length => J w.get (q 0) (q 1) (q 2) (q 3))
    (VRecord_polynomialCandidate B hSkew w.length)
  have hRaw := (action_ofFn B w.length w.get q).symm
  change VRecord B (polynomialCandidate w.length w.get (q 0) (q 1) (q 2) (q 3)) = _
  simpa only [List.ofFn_get] using h.trans hRaw

private theorem exists_bounded (P : Poly) : ∃ n : ℕ, P ∈ bounded n := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, (bounded 0).algebraMap_mem c⟩
  | add P Q ihP ihQ =>
      obtain ⟨n, hn⟩ := ihP
      obtain ⟨m, hm⟩ := ihQ
      exact ⟨max n m, (bounded (max n m)).add_mem
        (bounded_monotone (Nat.le_max_left n m) hn)
        (bounded_monotone (Nat.le_max_right n m) hm)⟩
  | mul_X P x ih =>
      obtain ⟨n, hn⟩ := ih
      rcases x with ⟨w, q⟩
      change ∃ m : ℕ, P * symbol w q ∈ bounded m
      exact ⟨max n w.length, (bounded (max n w.length)).mul_mem
        (bounded_monotone (Nat.le_max_left n w.length) hn)
        (symbol_mem_bounded w q (Nat.le_max_right n w.length))⟩

/-- Same computed substitution, with the independent Lambda retained in the
TARGET record algebra. The raw algebra does not need to contain X_Lambda. -/
theorem HRecord_substituteRaw (h : Index) (P : Poly) :
    HRecord h (substituteRaw candidatePolynomialRaw P) =
      substituteRaw candidatePolynomialRaw (derivative h P) := by
  obtain ⟨n, hn⟩ := exists_bounded P
  apply OriginalRecordBoundedChainRule.bounded_substituteRaw_chainrule
    candidatePolynomialRaw (HRecord h) h n _ P hn
  intro w _ a b c d
  exact H_candidate_word h w ![a, b, c, d]

/-- The bounded C375 chain rule is supplied with the SAME all-r candidate
V law, not with desired ideal stability or an arbitrary completed family. -/
theorem VRecord_substituteRaw (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (P : Poly) :
    VRecord B (substituteRaw candidatePolynomialRaw P) =
      substituteRaw candidatePolynomialRaw (verticalRaw B P) := by
  obtain ⟨n, hn⟩ := exists_bounded P
  apply bounded_vertical_substituteRaw_chainrule B candidatePolynomialRaw (VRecord B) n _ P hn
  intro w _ q
  exact V_candidate_word B hSkew w q

private def recordCommutator (D E : Derivation ℂ RecordPolynomial RecordPolynomial) :
    Derivation ℂ RecordPolynomial RecordPolynomial where
  toLinearMap := D.toLinearMap.comp E.toLinearMap - E.toLinearMap.comp D.toLinearMap
  map_one_eq_zero' := by
    change D (E 1) - E (D 1) = 0
    simp only [Derivation.map_one_eq_zero, map_zero, sub_self]
  leibniz' P Q := by
    change D (E (P * Q)) - E (D (P * Q)) =
      P * (D (E Q) - E (D Q)) + Q * (D (E P) - E (D P))
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring

private theorem recordCommutator_apply (D E : Derivation ℂ RecordPolynomial RecordPolynomial)
    (P : RecordPolynomial) : recordCommutator D E P = D (E P) - E (D P) := rfl

private theorem weightedH_apply (c : Index → ℂ) (P : RecordPolynomial) :
    (∑ e : Index, c e • HRecord e) P =
      ∑ e : Index, MvPolynomial.C (c e) * HRecord e P := by
  simp only [_root_.sum_apply, Derivation.smul_apply, Algebra.smul_def]
  rfl

private theorem derivation_C (D : Derivation ℂ RecordPolynomial RecordPolynomial) (c : ℂ) :
    D (MvPolynomial.C c) = 0 := by
  change D (algebraMap ℂ RecordPolynomial c) = 0
  exact D.map_algebraMap c

/-- Extensionality needs the INDEPENDENT Lambda in addition to raw curvature
components. No surjectivity of the raw substitution is assumed. -/
private theorem record_derivation_ext
    (D E : Derivation ℂ RecordPolynomial RecordPolynomial)
    (hLambda : D cosmologicalVariable = E cosmologicalVariable)
    (hJet : ∀ r (v : Fin r → Index) (a b c d : Index),
      D (polynomialCandidate r v a b c d) = E (polynomialCandidate r v a b c d)) : D = E := by
  apply MvPolynomial.derivation_ext
  intro x
  rcases x with u | ⟨r, t, k⟩
  · cases u
    exact hLambda
  · change D (originalRecordVariable r (t, k)) = E (originalRecordVariable r (t, k))
    have hJets : (fun v a b c d => D (polynomialCandidate r v a b c d)) =
        (fun v a b c d => E (polynomialCandidate r v a b c d)) := by
      funext v a b c d
      exact hJet r v a b c d
    have hRows := congrArg (coefficientMapPolynomial r) hJets
    rw [← derivation_coefficientMapPolynomial D r (polynomialCandidate r),
      ← derivation_coefficientMapPolynomial E r (polynomialCandidate r)] at hRows
    have h := congrFun hRows (.inr (.inr (.inr (.inr (t, k)))))
    simp only [ActualOriginalCandidateConsistency.polynomialCandidate_all_rows] at h
    change D (originalRecordVariable r (t, k) + cosmologicalVariable *
        MvPolynomial.C (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr (t, k))))))) =
      E (originalRecordVariable r (t, k) + cosmologicalVariable *
        MvPolynomial.C (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr (t, k))))))) at h
    simp only [map_add, Derivation.leibniz, smul_eq_mul, derivation_C,
      mul_zero, zero_add] at h
    rw [hLambda] at h
    exact add_right_cancel h

private theorem represent_candidate (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    substituteRaw candidatePolynomialRaw (symbol (List.ofFn v) ![a, b, c, d]) =
      polynomialCandidate r v a b c d := by
  rw [OriginalRecordBoundedChainRule.substituteRaw_symbol, candidate_ofFn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

private theorem linear_components (B : Point →ₗ[ℂ] Point) (v : Point) (i : Index) :
    B v i = ∑ j : Index, B (Pi.single j (1 : ℂ)) i * v j := by
  classical
  have hv : (∑ j : Index, v j • (Pi.single j (1 : ℂ) : Point)) = v := by
    funext j
    simp [Pi.single_apply]
  calc
    _ = B (∑ j : Index, v j • (Pi.single j (1 : ℂ) : Point)) i :=
      congrArg (fun w : Point => B w i) hv.symm
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The commutator of two actual eta-skew maps is eta-skew, internally.
The transpose is ordinary; the bracket is B.comp C - C.comp B. -/
theorem etaSkew_commutator (B C : Point →ₗ[ℂ] Point)
    (hB : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (hC : ∀ i j : Index,
      (∑ e : Index, C (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, C (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (i j : Index) :
    (∑ e : Index, (B.comp C - C.comp B) (Pi.single i (1 : ℂ)) e * metric e j) +
      (∑ e : Index, (B.comp C - C.comp B) (Pi.single j (1 : ℂ)) e * metric i e) = 0 := by
  classical
  let MB : Matrix Index Index ℂ := fun a b => B (Pi.single b (1 : ℂ)) a
  let MC : Matrix Index Index ℂ := fun a b => C (Pi.single b (1 : ℂ)) a
  have hBM : MB.transpose * metric + metric * MB = 0 := by
    ext a b
    change (∑ e : Index, B (Pi.single a (1 : ℂ)) e * metric e b) +
        (∑ e : Index, metric a e * B (Pi.single b (1 : ℂ)) e) = 0
    simpa only [mul_comm] using hB a b
  have hCM : MC.transpose * metric + metric * MC = 0 := by
    ext a b
    change (∑ e : Index, C (Pi.single a (1 : ℂ)) e * metric e b) +
        (∑ e : Index, metric a e * C (Pi.single b (1 : ℂ)) e) = 0
    simpa only [mul_comm] using hC a b
  have hBM' : MB.transpose * metric = -(metric * MB) :=
    (eq_neg_iff_add_eq_zero).mpr hBM
  have hCM' : MC.transpose * metric = -(metric * MC) :=
    (eq_neg_iff_add_eq_zero).mpr hCM
  have hTranspose : (MB * MC - MC * MB).transpose =
      MC.transpose * MB.transpose - MB.transpose * MC.transpose := by
    calc
      _ = (MB * MC).transpose - (MC * MB).transpose := rfl
      _ = _ := by rw [Matrix.transpose_mul, Matrix.transpose_mul]
  have hM : (MB * MC - MC * MB).transpose * metric + metric * (MB * MC - MC * MB) = 0 := by
    calc
      _ = MC.transpose * (MB.transpose * metric) - MB.transpose * (MC.transpose * metric) +
          metric * (MB * MC) - metric * (MC * MB) := by
        rw [hTranspose]
        noncomm_ring
      _ = -(MC.transpose * (metric * MB)) + MB.transpose * (metric * MC) +
          metric * (MB * MC) - metric * (MC * MB) := by
        rw [hBM', hCM']
        simp only [Matrix.mul_neg, sub_neg_eq_add]
      _ = -(MC.transpose * metric) * MB + (MB.transpose * metric) * MC +
          metric * (MB * MC) - metric * (MC * MB) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hCM', hBM']; noncomm_ring
  have hComp : (fun a b => (B.comp C - C.comp B) (Pi.single b (1 : ℂ)) a) = MB * MC - MC * MB := by
    funext a b
    change B (C (Pi.single b (1 : ℂ))) a - C (B (Pi.single b (1 : ℂ))) a =
      (∑ k : Index, B (Pi.single k (1 : ℂ)) a * C (Pi.single b (1 : ℂ)) k) -
      (∑ k : Index, C (Pi.single k (1 : ℂ)) a * B (Pi.single b (1 : ℂ)) k)
    rw [linear_components B (C (Pi.single b (1 : ℂ))) a,
      linear_components C (B (Pi.single b (1 : ℂ))) a]
  have h := congrArg (fun M : Matrix Index Index ℂ => M i j) hM
  rw [← hComp] at h
  change (∑ e : Index, (B.comp C - C.comp B) (Pi.single i (1 : ℂ)) e * metric e j) +
      (∑ e : Index, metric i e * (B.comp C - C.comp B) (Pi.single j (1 : ℂ)) e) = 0 at h
  simpa only [mul_comm] using h

/-- The ORIGINAL record mixed bracket; the positive sign is inherited from
actual raw derivations, with coefficient B(e_h)^e on H_e. -/
theorem VRecord_HRecord (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (h : Index) (P : RecordPolynomial) :
    VRecord B (HRecord h P) - HRecord h (VRecord B P) =
      ∑ e : Index, MvPolynomial.C (B (Pi.single h (1 : ℂ)) e) * HRecord e P := by
  classical
  have hRaw (Q : Poly) :
      recordCommutator (VRecord B) (HRecord h) (substituteRaw candidatePolynomialRaw Q) =
        (∑ e : Index, B (Pi.single h (1 : ℂ)) e • HRecord e)
          (substituteRaw candidatePolynomialRaw Q) := by
    rw [recordCommutator_apply, HRecord_substituteRaw, VRecord_substituteRaw B hSkew,
      VRecord_substituteRaw B hSkew, HRecord_substituteRaw, ← map_sub,
      verticalRaw_horizontal B h Q, weightedH_apply]
    have hConstant (c : ℂ) :
        (substituteRaw candidatePolynomialRaw) (MvPolynomial.C c) =
          (MvPolynomial.C c : RecordPolynomial) := by
      change (substituteRaw candidatePolynomialRaw) (algebraMap ℂ Poly c) =
        algebraMap ℂ RecordPolynomial c
      exact (substituteRaw candidatePolynomialRaw).commutes c
    simp only [map_sum, map_mul, hConstant, HRecord_substituteRaw]
  have hD : recordCommutator (VRecord B) (HRecord h) =
      ∑ e : Index, B (Pi.single h (1 : ℂ)) e • HRecord e := by
    apply record_derivation_ext
    · simp only [recordCommutator_apply, HRecord_cosmologicalVariable,
        VRecord_cosmologicalVariable, map_zero, sub_self, weightedH_apply,
        mul_zero, Finset.sum_const_zero]
    · intro r v a b c d
      simpa only [represent_candidate] using
        hRaw (symbol (List.ofFn v) ![a, b, c, d])
  have h := congrArg (fun D : Derivation ℂ RecordPolynomial RecordPolynomial => D P) hD
  simpa only [recordCommutator_apply, weightedH_apply] using h

/-- The ORIGINAL record VV bracket, for constant complex eta-skew B,C.
No extra skew witness for their commutator is an input. -/
theorem VRecord_VRecord (B C : Point →ₗ[ℂ] Point)
    (hB : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (hC : ∀ i j : Index,
      (∑ e : Index, C (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, C (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (P : RecordPolynomial) :
    VRecord B (VRecord C P) - VRecord C (VRecord B P) =
      VRecord (B.comp C - C.comp B) P := by
  have hL := etaSkew_commutator B C hB hC
  have hRaw (Q : Poly) :
      recordCommutator (VRecord B) (VRecord C) (substituteRaw candidatePolynomialRaw Q) =
        VRecord (B.comp C - C.comp B) (substituteRaw candidatePolynomialRaw Q) := by
    rw [recordCommutator_apply, VRecord_substituteRaw C hC, VRecord_substituteRaw B hB,
      VRecord_substituteRaw B hB, VRecord_substituteRaw C hC, ← map_sub,
      RawPositiveVerticalLieBracket.verticalRaw_verticalRaw B C Q,
      VRecord_substituteRaw (B.comp C - C.comp B) hL]
  have hD : recordCommutator (VRecord B) (VRecord C) = VRecord (B.comp C - C.comp B) := by
    apply record_derivation_ext
    · simp only [recordCommutator_apply, VRecord_cosmologicalVariable, map_zero, sub_self]
    · intro r v a b c d
      simpa only [represent_candidate] using
        hRaw (symbol (List.ofFn v) ![a, b, c, d])
  have h := congrArg (fun D : Derivation ℂ RecordPolynomial RecordPolynomial => D P) hD
  simpa only [recordCommutator_apply] using h

end ProjectiveTwistorEinsteinGerms.OriginalRecordVerticalBrackets


namespace ProjectiveTwistorEinsteinGerms.OriginalSpinInfinitesimalTangentAction

open FixedTangent PlaneWaves SpinConnectionAlgebra
open scoped BigOperators

/-- The ambient two-matrix action with the SAME coefficients as vectorAction. -/
def matrixPairAction (A Aprime : SpinMatrix) : Point →ₗ[ℂ] Point :=
  Matrix.toLin' (fun i j : Index => A i.1 j.1 * Aprime i.2 j.2)

theorem matrixPairAction_apply (A Aprime : SpinMatrix) (v : Point) (i : Index) :
    matrixPairAction A Aprime v i =
      ∑ j : Index, A i.1 j.1 * Aprime i.2 j.2 * v j := rfl

/-- On the actual determinant-one factors, this is the existing finite action. -/
theorem matrixPairAction_eq_vectorAction (g : FullSpinGroup.Spin) :
    matrixPairAction (g.1 : SpinMatrix) (g.2 : SpinMatrix) =
      (FullSpinGroup.vectorAction g).toLinearMap := by
  apply LinearMap.ext
  intro v
  funext i
  change matrixPairAction (g.1 : SpinMatrix) (g.2 : SpinMatrix) v i =
    FullSpinGroup.vectorAction g v i
  rw [matrixPairAction_apply, FullSpinGroup.vectorAction_apply]

/-- The literal A tensor I + I tensor Aprime action on the original Point. -/
def tangentAction (A Aprime : SpinMatrix) : Point →ₗ[ℂ] Point :=
  Matrix.toLin' (tensorSum A Aprime)

theorem tangentAction_apply (A Aprime : SpinMatrix) (v : Point) (i : Index) :
    tangentAction A Aprime v i = ∑ j : Index, tensorSum A Aprime i j * v j := rfl

theorem tangentAction_separated (A Aprime : SpinMatrix) (v : Point) (i : Index) :
    tangentAction A Aprime v i =
      (∑ b : SpinIndex, A i.1 b * v (b, i.2)) +
      (∑ b : SpinIndex, Aprime i.2 b * v (i.1, b)) := by
  rcases i with ⟨a, aprime⟩
  fin_cases a <;> fin_cases aprime <;>
    simp [tangentAction_apply, tensorSum, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring

/-- In particular the column fed to the ORIGINAL record hSkew is unchanged. -/
theorem tangentAction_single (A Aprime : SpinMatrix) (i e : Index) :
    tangentAction A Aprime (Pi.single i (1 : ℂ)) e = tensorSum A Aprime e i := by
  simp only [tangentAction, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The actual ordered spinor product has the two-factor Leibniz action. -/
theorem tangentAction_spinCovector (A Aprime : SpinMatrix)
    (u v : FullSpinGroup.Spinor) :
    tangentAction A Aprime (spinCovector u v) =
      spinCovector (upperAction A u) v + spinCovector u (upperAction Aprime v) := by
  funext i
  rw [tangentAction_separated]
  simp only [spinCovector, upperAction, Pi.add_apply, Fin.sum_univ_two]
  ring

/-- Tracefree spin inputs supply exactly the hSkew used by VRecord; no desired
skew witness, change of metric or arbitrary-End extension is an input. -/
theorem tangentAction_eta_skew (A Aprime : SpinMatrix)
    (hA : TraceFree A) (hAprime : TraceFree Aprime) (i j : Index) :
    (∑ e : Index, tangentAction A Aprime (Pi.single i (1 : ℂ)) e * metric e j) +
      (∑ e : Index, tangentAction A Aprime (Pi.single j (1 : ℂ)) e * metric i e) = 0 := by
  have h := tensorSum_eta_skew A Aprime hA hAprime i j
  simpa only [tangentAction_single, mul_comm] using h

/-- Both original infinitesimal factors are recovered, in their original order.
This is not a recovery of any finite full-spin central label. -/
theorem tangentAction_recovers_factors (A Aprime : SpinMatrix)
    (hA : TraceFree A) (hAprime : TraceFree Aprime) :
    alpha (LinearMap.toMatrix' (tangentAction A Aprime)) = A ∧
      beta (LinearMap.toMatrix' (tangentAction A Aprime)) = Aprime := by
  simp only [tangentAction, LinearMap.toMatrix'_toLin']
  exact ⟨alpha_tensorSum A Aprime hAprime, beta_tensorSum A Aprime hA⟩

/-- The genuine derivative of the ambient finite matrix-pair formula at (I,I).
The paths I+tA need not be determinant one for nonzero t. The theorem therefore
does not manufacture a curve in FullSpinGroup from arbitrary tracefree inputs. -/
theorem matrixPair_identity_derivative (A Aprime : SpinMatrix) (v : Point) (i : Index) :
    HasDerivAt
      (fun t : ℂ => matrixPairAction ((1 : SpinMatrix) + t • A)
        ((1 : SpinMatrix) + t • Aprime) v i)
      (tangentAction A Aprime v i) 0 := by
  have hA (a b : SpinIndex) : HasDerivAt
      (fun t : ℂ => ((1 : SpinMatrix) + t • A) a b) (A a b) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add, one_mul]
      using! (hasDerivAt_const (0 : ℂ) ((1 : SpinMatrix) a b)).add
        ((hasDerivAt_id (0 : ℂ)).mul_const (A a b))
  have hAprime (a b : SpinIndex) : HasDerivAt
      (fun t : ℂ => ((1 : SpinMatrix) + t • Aprime) a b) (Aprime a b) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add, one_mul]
      using! (hasDerivAt_const (0 : ℂ) ((1 : SpinMatrix) a b)).add
        ((hasDerivAt_id (0 : ℂ)).mul_const (Aprime a b))
  have hTerm (j : Index) : HasDerivAt
      (fun t : ℂ => ((1 : SpinMatrix) + t • A) i.1 j.1 *
        ((1 : SpinMatrix) + t • Aprime) i.2 j.2 * v j)
      ((A i.1 j.1 * (1 : SpinMatrix) i.2 j.2 +
        (1 : SpinMatrix) i.1 j.1 * Aprime i.2 j.2) * v j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, add_zero]
      using! ((hA i.1 j.1).fun_mul (hAprime i.2 j.2)).mul_const (v j)
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hTerm j)
  simpa only [matrixPairAction_apply, tangentAction_apply, tensorSum, Matrix.one_apply]
    using! hSum

end ProjectiveTwistorEinsteinGerms.OriginalSpinInfinitesimalTangentAction


namespace ProjectiveTwistorEinsteinGerms.OriginalSpinInfinitesimalGroupCurve

open FixedTangent PlaneWaves SpinConnectionAlgebra
open OriginalSpinInfinitesimalTangentAction
open scoped BigOperators Matrix.Norms.Elementwise

private theorem derivative_pi {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {f : ℂ → ∀ i, E i} {f' : ∀ i, E i} {x : ℂ} :
    HasDerivAt f f' x ↔ ∀ i, HasDerivAt (fun z => f z i) (f' i) x :=
  hasFDerivAtFilter_pi'

/-- The expanded D(t) U(t) L(t), in the original upper-column spin convention.
The lower diagonal derivative equals A(1,1) precisely when A is tracefree. -/
def factorMatrix (A : SpinMatrix) (t : ℂ) : SpinMatrix :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then
        Complex.exp (t * A 0 0) * (1 + (t * A 0 1) * (t * A 1 0))
      else Complex.exp (t * A 0 0) * (t * A 0 1)
    else
      if j = 0 then Complex.exp (-(t * A 0 0)) * (t * A 1 0)
      else Complex.exp (-(t * A 0 0))

/-- The displayed entries are literally the diagonal/upper/lower product. -/
theorem factorMatrix_eq_DUL (A : SpinMatrix) (t : ℂ) :
    factorMatrix A t =
      (Matrix.of (fun i j : SpinIndex => if i = j then
        (if i = 0 then Complex.exp (t * A 0 0) else Complex.exp (-(t * A 0 0)))
        else 0) : SpinMatrix) *
      (Matrix.of (fun i j : SpinIndex => if i = j then 1
        else if i = 0 then t * A 0 1 else 0) : SpinMatrix) *
      (Matrix.of (fun i j : SpinIndex => if i = j then 1
        else if j = 0 then t * A 1 0 else 0) : SpinMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [factorMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Global determinant one, without any inverse, unit, or tracefree premise. -/
theorem factorMatrix_det (A : SpinMatrix) (t : ℂ) : (factorMatrix A t).det = 1 := by
  have hExp : Complex.exp (t * A 0 0) * Complex.exp (-(t * A 0 0)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Matrix.det_fin_two]
  change
    (Complex.exp (t * A 0 0) * (1 + (t * A 0 1) * (t * A 1 0))) *
        Complex.exp (-(t * A 0 0)) -
      (Complex.exp (t * A 0 0) * (t * A 0 1)) *
        (Complex.exp (-(t * A 0 0)) * (t * A 1 0)) = 1
  calc
    _ = Complex.exp (t * A 0 0) * Complex.exp (-(t * A 0 0)) := by ring
    _ = 1 := hExp

/-- A genuine SL2-valued curve, not the generally non-SL2 path I+tA. -/
def factorCurve (A : SpinMatrix) (t : ℂ) : FullSpinGroup.Factor :=
  ⟨factorMatrix A t, factorMatrix_det A t⟩

private theorem factorMatrix_zero (A : SpinMatrix) : factorMatrix A 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [factorMatrix, Complex.exp_zero]

theorem factorCurve_zero (A : SpinMatrix) : factorCurve A 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  change factorMatrix A 0 i j = (1 : SpinMatrix) i j
  rw [factorMatrix_zero]

private theorem factorMatrix_entry_derivative (A : SpinMatrix) (hA : TraceFree A)
    (i j : SpinIndex) : HasDerivAt (fun t : ℂ => factorMatrix A t i j) (A i j) 0 := by
  have hTrace : A 0 0 + A 1 1 = 0 := by
    simpa only [TraceFree, Fin.sum_univ_two] using hA
  have h11 : A 1 1 = -(A 0 0) := by linear_combination hTrace
  have hLin : HasDerivAt (fun t : ℂ => t * A 0 0) (A 0 0) 0 := by
    simpa only [one_mul] using! (hasDerivAt_id (0 : ℂ)).mul_const (A 0 0)
  have hUpper : HasDerivAt (fun t : ℂ => t * A 0 1) (A 0 1) 0 := by
    simpa only [one_mul] using! (hasDerivAt_id (0 : ℂ)).mul_const (A 0 1)
  have hLower : HasDerivAt (fun t : ℂ => t * A 1 0) (A 1 0) 0 := by
    simpa only [one_mul] using! (hasDerivAt_id (0 : ℂ)).mul_const (A 1 0)
  have hD : HasDerivAt (fun t : ℂ => Complex.exp (t * A 0 0)) (A 0 0) 0 := by
    simpa only [zero_mul, Complex.exp_zero, one_mul] using! hLin.cexp
  have hDinv : HasDerivAt (fun t : ℂ => Complex.exp (-(t * A 0 0))) (-(A 0 0)) 0 := by
    simpa only [Pi.neg_apply, zero_mul, neg_zero, Complex.exp_zero, one_mul]
      using! hLin.neg.cexp
  have hCross : HasDerivAt (fun t : ℂ => (t * A 0 1) * (t * A 1 0)) 0 0 := by
    simpa only [zero_mul, mul_zero, zero_add] using! hUpper.fun_mul hLower
  have hOneCross : HasDerivAt (fun t : ℂ => 1 + (t * A 0 1) * (t * A 1 0)) 0 0 := by
    simpa only [zero_add] using! (hasDerivAt_const (0 : ℂ) (1 : ℂ)).add hCross
  fin_cases i <;> fin_cases j
  · change HasDerivAt
      (fun t : ℂ => Complex.exp (t * A 0 0) * (1 + (t * A 0 1) * (t * A 1 0)))
      (A 0 0) 0
    simpa only [zero_mul, mul_zero, zero_add, add_zero, Complex.exp_zero, one_mul, mul_one]
      using! hD.fun_mul hOneCross
  · change HasDerivAt (fun t : ℂ => Complex.exp (t * A 0 0) * (t * A 0 1)) (A 0 1) 0
    simpa only [zero_mul, mul_zero, zero_add, add_zero, Complex.exp_zero, one_mul]
      using! hD.fun_mul hUpper
  · change HasDerivAt (fun t : ℂ => Complex.exp (-(t * A 0 0)) * (t * A 1 0)) (A 1 0) 0
    simpa only [zero_mul, mul_zero, neg_zero, zero_add, add_zero, Complex.exp_zero, one_mul]
      using! hDinv.fun_mul hLower
  · change HasDerivAt (fun t : ℂ => Complex.exp (-(t * A 0 0))) (A 1 1) 0
    rw [h11]
    exact hDinv

/-- Every original upper-matrix entry has precisely the prescribed derivative. -/
theorem factorCurve_entry_hasDerivAt (A : SpinMatrix) (hA : TraceFree A)
    (i j : SpinIndex) :
    HasDerivAt (fun t : ℂ => factorCurve A t i j) (A i j) 0 := by
  change HasDerivAt (fun t : ℂ => factorMatrix A t i j) (A i j) 0
  exact factorMatrix_entry_derivative A hA i j

/-- The same derivative in the original finite Pi matrix norm. -/
theorem factorCurve_hasDerivAt (A : SpinMatrix) (hA : TraceFree A) :
    HasDerivAt (fun t : ℂ => (factorCurve A t : SpinMatrix)) A 0 := by
  apply derivative_pi.mpr
  intro i
  apply derivative_pi.mpr
  intro j
  exact factorCurve_entry_hasDerivAt A hA i j

/-- Both original ordered SL2 factors are retained as actual full-spin data. -/
def spinCurve (A Aprime : SpinMatrix) (t : ℂ) : FullSpinGroup.Spin :=
  (factorCurve A t, factorCurve Aprime t)

theorem spinCurve_zero (A Aprime : SpinMatrix) : spinCurve A Aprime 0 = 1 := by
  apply Prod.ext
  · exact factorCurve_zero A
  · exact factorCurve_zero Aprime

/-- The actual finite vectorAction along this genuine group curve differentiates
to the SAME B120 tensor-sum action; there is no transpose or exchange of factors. -/
theorem vectorAction_hasDerivAt (A Aprime : SpinMatrix)
    (hA : TraceFree A) (hAprime : TraceFree Aprime) (v : Point) :
    HasDerivAt
      (fun t : ℂ => FullSpinGroup.vectorAction (spinCurve A Aprime t) v)
      (tangentAction A Aprime v) 0 := by
  apply derivative_pi.mpr
  intro i
  have hTerm (j : Index) : HasDerivAt
      (fun t : ℂ => factorCurve A t i.1 j.1 * factorCurve Aprime t i.2 j.2 * v j)
      ((A i.1 j.1 * (1 : SpinMatrix) i.2 j.2 +
        (1 : SpinMatrix) i.1 j.1 * Aprime i.2 j.2) * v j) 0 := by
    simpa only [factorCurve_zero] using!
      ((factorCurve_entry_hasDerivAt A hA i.1 j.1).fun_mul
        (factorCurve_entry_hasDerivAt Aprime hAprime i.2 j.2)).mul_const (v j)
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hTerm j)
  simpa only [FullSpinGroup.vectorAction_apply, spinCurve,
    tangentAction_apply, tensorSum, Matrix.one_apply] using! hSum

/-- No independent curve/derivative/skew witness is an input. This supplies
the actual group-curve caller left open by the ambient B120 identity. -/
theorem exists_specified_curve (A Aprime : SpinMatrix)
    (hA : TraceFree A) (hAprime : TraceFree Aprime) :
    ∃ c : ℂ → FullSpinGroup.Spin,
      c = spinCurve A Aprime ∧ c 0 = 1 ∧
      HasDerivAt (fun t : ℂ => ((c t).1 : SpinMatrix)) A 0 ∧
      HasDerivAt (fun t : ℂ => ((c t).2 : SpinMatrix)) Aprime 0 ∧
      (∀ v : Point, HasDerivAt (fun t : ℂ => FullSpinGroup.vectorAction (c t) v)
        (tangentAction A Aprime v) 0) ∧
      (∀ i j : Index,
        (∑ e : Index, tangentAction A Aprime (Pi.single i (1 : ℂ)) e * metric e j) +
          (∑ e : Index, tangentAction A Aprime (Pi.single j (1 : ℂ)) e * metric i e) = 0) := by
  refine ⟨spinCurve A Aprime, rfl, spinCurve_zero A Aprime, ?_, ?_, ?_, ?_⟩
  · exact factorCurve_hasDerivAt A hA
  · exact factorCurve_hasDerivAt Aprime hAprime
  · intro v
    exact vectorAction_hasDerivAt A Aprime hA hAprime v
  · intro i j
    exact tangentAction_eta_skew A Aprime hA hAprime i j

/-- Equal vector images do not identify the retained full-spin central labels. -/
theorem central_translate_distinct (A Aprime : SpinMatrix) (t : ℂ) :
    FullSpinGroup.central * spinCurve A Aprime t ≠ spinCurve A Aprime t ∧
      FullSpinGroup.vectorAction (FullSpinGroup.central * spinCurve A Aprime t) =
        FullSpinGroup.vectorAction (spinCurve A Aprime t) := by
  constructor
  · intro h
    have hc := congrArg (fun g : FullSpinGroup.Spin => g * (spinCurve A Aprime t)⁻¹) h
    have he : FullSpinGroup.central = 1 := by
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hc
    exact FullSpinGroup.central_ne_one he
  · rw [map_mul, FullSpinGroup.vectorAction_central, one_mul]

end ProjectiveTwistorEinsteinGerms.OriginalSpinInfinitesimalGroupCurve


/- Same actual full-spin vertical action and original Lorentz kappa. -/
namespace ProjectiveTwistorEinsteinGerms.ActualSpinVerticalFrameReadout

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature
open CoordinateFields CoordinateCovariantJets FrameContractionProductRule
open OriginalSpinInfinitesimalTangentAction OriginalSpinInfinitesimalGroupCurve
open scoped BigOperators TensorProduct Matrix.Norms.Elementwise

private theorem derivative_pi {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {f : ℂ → ∀ i, E i} {f' : ∀ i, E i} {x : ℂ} :
    HasDerivAt f f' x ↔ ∀ i, HasDerivAt (fun z => f z i) (f' i) x :=
  hasFDerivAtFilter_pi'

/-- The vector frame induced by the GIVEN tensor solder and retained spin label. -/
def markedEquiv (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) : Point ≃ₗ[ℂ] Point :=
  (FullSpinGroup.vectorAction label).trans (FullSpinSolder.tensorEquiv.symm.trans F)

/-- Both actual spin matrices and the actual tensor solder are retained. -/
def markCurve (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (A Aprime : SpinConnectionAlgebra.SpinMatrix) (z : ℂ) :
    FullSpinGroup.Spin × (FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point) :=
  (label * spinCurve A Aprime z,
    FullSpinSolder.tensorEquiv.trans (markedEquiv F (label * spinCurve A Aprime z)))

/-- Frame columns, with the new spin curve acting on the RIGHT of the old mark. -/
def frameCurve (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (A Aprime : SpinConnectionAlgebra.SpinMatrix) (z : ℂ) :
    Index → Point := fun i => markedEquiv F (label * spinCurve A Aprime z) (Pi.single i 1)

/-- Positive insertion in every existing derivative AND curvature slot. -/
def positiveAction {r : ℕ} (B : Point →ₗ[ℂ] Point)
    (T : (Slots r → Index) → ℂ) (v : Slots r → Index) : ℂ :=
  ∑ s : Slots r, ∑ m : Index,
    B (Pi.single (v s) 1) m * T (Function.update v s m)

/-- The original all-slot transform, read as the same ordered Jet. -/
def framedJet (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (r : ℕ) (T : (Slots r → Index) → ℂ) : Jet r :=
  fun v a b c d => FrameContraction.transform
    (fun i => markedEquiv F label (Pi.single i 1)) T (Sum.elim v ![a, b, c, d])

/-- The retained mark is literally the original TWO spinor actions on F. -/
theorem markCurve_data (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (A Aprime : SpinConnectionAlgebra.SpinMatrix) (z : ℂ) :
    (markCurve F label A Aprime z).1 = label * spinCurve A Aprime z ∧
      ∀ w : FullSpinSolder.TensorSpace,
        (markCurve F label A Aprime z).2 w =
          F (TensorProduct.congr
            (FullSpinGroup.spinorAction (label * spinCurve A Aprime z).1)
            (FullSpinGroup.spinorAction (label * spinCurve A Aprime z).2) w) := by
  refine ⟨rfl, ?_⟩
  intro w
  change F (FullSpinSolder.tensorEquiv.symm
    (FullSpinGroup.vectorAction (label * spinCurve A Aprime z)
      (FullSpinSolder.tensorEquiv w))) = _
  rw [← FullSpinSolder.tensorEquiv_intertwines, LinearEquiv.symm_apply_apply]

theorem frameCurve_zero (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (A Aprime : SpinConnectionAlgebra.SpinMatrix) :
    frameCurve F label A Aprime 0 = fun i => markedEquiv F label (Pi.single i 1) := by
  funext i
  simp only [frameCurve, spinCurve_zero, mul_one]

private theorem frameCurve_comp (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (A Aprime : SpinConnectionAlgebra.SpinMatrix)
    (z : ℂ) (i : Index) :
    frameCurve F label A Aprime z i =
      markedEquiv F label (FullSpinGroup.vectorAction (spinCurve A Aprime z) (Pi.single i 1)) := by
  change (FullSpinSolder.tensorEquiv.symm.trans F)
      (FullSpinGroup.vectorAction (label * spinCurve A Aprime z) (Pi.single i 1)) =
    (FullSpinSolder.tensorEquiv.symm.trans F)
      (FullSpinGroup.vectorAction label
        (FullSpinGroup.vectorAction (spinCurve A Aprime z) (Pi.single i 1)))
  rw [map_mul]
  rfl

private theorem linear_basis (L : Point →ₗ[ℂ] Point) (v : Point) (j : Index) :
    L v j = ∑ m : Index, v m * L (Pi.single m 1) j := by
  have hb : (∑ m : Index, v m • (Pi.single m 1 : Point)) = v := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ Index).sum_repr v
  calc
    _ = L (∑ m : Index, v m • (Pi.single m 1 : Point)) j :=
      congrArg (fun u : Point => L u j) hb.symm
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The actual group curve internally supplies the product rule's hA. -/
theorem frameCurve_hasDerivAt (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (A Aprime : SpinConnectionAlgebra.SpinMatrix)
    (hA : SpinConnectionAlgebra.TraceFree A) (hAprime : SpinConnectionAlgebra.TraceFree Aprime)
    (i j : Index) :
    HasDerivAt (fun z : ℂ => frameCurve F label A Aprime z i j)
      (∑ m : Index, tangentAction A Aprime (Pi.single i 1) m *
        markedEquiv F label (Pi.single m 1) j) 0 := by
  let L : Point →L[ℂ] Point := (markedEquiv F label).toLinearMap.toContinuousLinearMap
  have hp : HasDerivAt (fun z : ℂ => frameCurve F label A Aprime z i)
      (markedEquiv F label (tangentAction A Aprime (Pi.single i 1))) 0 := by
    have h := L.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (OriginalSpinInfinitesimalGroupCurve.vectorAction_hasDerivAt A Aprime hA hAprime
        (Pi.single i 1))
    have he : (fun z : ℂ => frameCurve F label A Aprime z i) =
        (fun z : ℂ => L (FullSpinGroup.vectorAction (spinCurve A Aprime z) (Pi.single i 1))) := by
      funext z
      exact frameCurve_comp F label A Aprime z i
    rw [he]
    simpa only [Function.comp_def] using! h
  exact (derivative_pi.mp hp j).congr_deriv
    (linear_basis (markedEquiv F label).toLinearMap (tangentAction A Aprime (Pi.single i 1)) j)

private theorem product_input_update {r : ℕ} (C : Index → Point)
    (v q : Slots r → Index) (s : Slots r) (m : Index) :
    (∏ t : Slots r, C (Function.update v s m t) (q t)) =
      C m (q s) * ∏ t ∈ Finset.univ.erase s, C (v t) (q t) := by
  classical
  have he : (∏ t ∈ Finset.univ.erase s, C (Function.update v s m t) (q t)) =
      ∏ t ∈ Finset.univ.erase s, C (v t) (q t) := by
    apply Finset.prod_congr rfl
    intro t ht
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]
  calc
    _ = C (Function.update v s m s) (q s) *
        ∏ t ∈ Finset.univ.erase s, C (Function.update v s m t) (q t) := by
      exact (Finset.mul_prod_erase Finset.univ
        (fun t : Slots r => C (Function.update v s m t) (q t)) (Finset.mem_univ s)).symm
    _ = _ := by rw [Function.update_self, he]

/-- Right frame variation is the POSITIVE original all-slot action.
This is not the negative connection term for a parallel frame. -/
theorem frameDerivative_positive {r : ℕ} (C : Index → Point) (B : Point →ₗ[ℂ] Point)
    (T : (Slots r → Index) → ℂ) (v : Slots r → Index) :
    frameDerivative C (fun i j => ∑ m : Index, B (Pi.single i 1) m * C m j) T v =
      positiveAction B (FrameContraction.transform C T) v := by
  classical
  unfold frameDerivative
  calc
    _ = ∑ s : Slots r, ∑ m : Index, ∑ q : Slots r → Index,
        B (Pi.single (v s) 1) m *
          ((∏ t : Slots r, C (Function.update v s m t) (q t)) * T q) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro q _
      rw [product_input_update]
      ring
    _ = _ := by simp only [positiveAction, FrameContraction.transform, Finset.mul_sum]

/-- A fixed actual tensor supplies hT=0; the specified actual curve supplies hA.
All r+4 positions, including repeated directions, retain their multiplicity. -/
theorem transform_constant_hasDerivAt (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (A Aprime : SpinConnectionAlgebra.SpinMatrix)
    (hA : SpinConnectionAlgebra.TraceFree A) (hAprime : SpinConnectionAlgebra.TraceFree Aprime)
    {r : ℕ} (T : (Slots r → Index) → ℂ) (v : Slots r → Index) :
    HasDerivAt (fun z : ℂ => FrameContraction.transform (frameCurve F label A Aprime z) T v)
      (positiveAction (tangentAction A Aprime)
        (FrameContraction.transform (fun i => markedEquiv F label (Pi.single i 1)) T) v) 0 := by
  let C : Index → Point := fun i => markedEquiv F label (Pi.single i 1)
  let dC : Index → Point := fun i j =>
    ∑ m : Index, tangentAction A Aprime (Pi.single i 1) m * C m j
  have hFrame : ∀ i j, HasDerivAt (fun z : ℂ => frameCurve F label A Aprime z i j) (dC i j) 0 :=
    fun i j => frameCurve_hasDerivAt F label A Aprime hA hAprime i j
  have hTensor : ∀ q : Slots r → Index, HasDerivAt (fun _ : ℂ => T q) 0 0 :=
    fun q => hasDerivAt_const (0 : ℂ) (T q)
  have hd := FrameContractionProductRule.hasDerivAt_transform (frameCurve F label A Aprime)
    (fun _ : ℂ => T) dC (0 : (Slots r → Index) → ℂ) hFrame hTensor v
  apply hd.congr_deriv
  rw [frameCurve_zero, FrameContraction.transform_zero, zero_add]
  exact frameDerivative_positive C (tangentAction A Aprime) T v

private theorem finite_projection_hasDerivAt {r : ℕ}
    (P : ((Fin r → Index) → Index → Index → Index → Index → ℂ) →ₗ[ℂ] ℂ)
    {f : ℂ → (Fin r → Index) → Index → Index → Index → Index → ℂ}
    {D : (Fin r → Index) → Index → Index → Index → Index → ℂ} {z0 : ℂ}
    (h : ∀ (v : Fin r → Index) (a b c d : Index),
      HasDerivAt (fun z : ℂ => f z v a b c d) (D v a b c d) z0) :
    HasDerivAt (fun z : ℂ => P (f z)) (P D) z0 := by
  classical
  have hReconstruct (J : (Fin r → Index) → Index → Index → Index → Index → ℂ) :
      (∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
        J v a b c d •
          (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ))))))) = J := by
    have hApplyIte {A B : Type} (p : Prop) [Decidable p]
        (f g : A → B) (x : A) :
        (if p then f else g) x = if p then f x else g x := by
      by_cases hp : p
      · simp [hp]
      · simp [hp]
    funext w i j k l
    simp [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, hApplyIte, smul_eq_mul]
  have hCoordinates (J : (Fin r → Index) → Index → Index → Index → Index → ℂ) :
      P J = ∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
        J v a b c d *
          P (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ)))))) := by
    calc
      _ = P (∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
          J v a b c d •
            (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ))))))) := by
        rw [hReconstruct J]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  have hSum : HasDerivAt
      (fun z : ℂ => ∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
        f z v a b c d *
          P (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ)))))))
      (∑ v : Fin r → Index, ∑ a : Index, ∑ b : Index, ∑ c : Index, ∑ d : Index,
        D v a b c d *
          P (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ))))))) z0 := by
    apply HasDerivAt.fun_sum
    intro v _
    apply HasDerivAt.fun_sum
    intro a _
    apply HasDerivAt.fun_sum
    intro b _
    apply HasDerivAt.fun_sum
    intro c _
    apply HasDerivAt.fun_sum
    intro d _
    exact (h v a b c d).mul_const _
  exact (hSum.congr_deriv (hCoordinates D).symm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z : ℂ => hCoordinates (f z))

/-- Original scalar-subtracted projection, with Lambda fixed by this vertical
curve. No scalar raw-readout-zero assertion is made or needed. -/
theorem scalar_subtracted_projection_hasDerivAt
    (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point) (label : FullSpinGroup.Spin)
    (A Aprime : SpinConnectionAlgebra.SpinMatrix)
    (hA : SpinConnectionAlgebra.TraceFree A) (hAprime : SpinConnectionAlgebra.TraceFree Aprime)
    (r : ℕ) (T : (Slots r → Index) → ℂ) (Λ : ℂ) (q : ProjectionRow r) :
    HasDerivAt (fun z : ℂ => coefficientMap r
        (framedJet F (label * spinCurve A Aprime z) r T - scalarJet r Λ)
        (.inr (.inr (.inr (.inr q)))))
      (coefficientMap r (fun v a b c d => positiveAction (tangentAction A Aprime)
        (FrameContraction.transform (fun i => markedEquiv F label (Pi.single i 1)) T)
        (Sum.elim v ![a, b, c, d])) (.inr (.inr (.inr (.inr q))))) 0 := by
  let D : (Fin r → Index) → Index → Index → Index → Index → ℂ :=
    fun v a b c d => positiveAction (tangentAction A Aprime)
      (FrameContraction.transform (fun i => markedEquiv F label (Pi.single i 1)) T)
      (Sum.elim v ![a, b, c, d])
  let P : ((Fin r → Index) → Index → Index → Index → Index → ℂ) →ₗ[ℂ] ℂ :=
    projectionCoordinate (r := r) (q.1 != 0) q.2
  have hApply (J : (Fin r → Index) → Index → Index → Index → Index → ℂ) :
      P J = coefficientMap r J (.inr (.inr (.inr (.inr q)))) := rfl
  have hEntry (v : Fin r → Index) (a b c d : Index) :
      HasDerivAt
        (fun z : ℂ =>
          (framedJet F (label * spinCurve A Aprime z) r T - scalarJet r Λ) v a b c d)
        (D v a b c d) 0 := by
    change HasDerivAt
      (fun z : ℂ => FrameContraction.transform (frameCurve F label A Aprime z) T
        (Sum.elim v ![a, b, c, d]) - scalarJet r Λ v a b c d)
      (D v a b c d) 0
    exact (transform_constant_hasDerivAt F label A Aprime hA hAprime T
      (Sum.elim v ![a, b, c, d])).sub_const (scalarJet r Λ v a b c d)
  have hP := finite_projection_hasDerivAt P hEntry
  simpa only [hApply, D] using! hP

private theorem atOrder_framed (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (J : (r : ℕ) → CoordinateCovariantJets.Field r)
    (x : Point) (r : ℕ) :
    atOrderJet r (ActualPointMarkedScalarProjection.framedFamily (markedEquiv F label) J x) =
      framedJet F label r (J r x) := by
  funext v a b c d
  simp only [atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
    TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor, framedJet]

/-- Literal instantiation to the SAME full Riemann/native recurrence and SAME
ordinary inverse. The fixed-point calculus needs no Einstein or MC witness.
Geometric compatibility/candidate identification is a separate upstream gate. -/
theorem actual_full_native_projection_hasDerivAt (g : MetricField) (x : Point)
    (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point) (label : FullSpinGroup.Spin)
    (A Aprime : SpinConnectionAlgebra.SpinMatrix)
    (hA : SpinConnectionAlgebra.TraceFree A) (hAprime : SpinConnectionAlgebra.TraceFree Aprime)
    (Λ : ℂ) (r : ℕ) (q : ProjectionRow r) :
    HasDerivAt (fun z : ℂ => coefficientMap r
        (atOrderJet r (ActualPointMarkedScalarProjection.framedFamily
            (markedEquiv F (label * spinCurve A Aprime z))
            (ActualFullRiemannJets.riemannJet g) x) - scalarJet r Λ)
        (.inr (.inr (.inr (.inr q)))))
      (coefficientMap r (fun v a b c d => positiveAction (tangentAction A Aprime)
        (FrameContraction.transform (fun i => markedEquiv F label (Pi.single i 1))
          (ActualFullRiemannJets.riemannJet g r x)) (Sum.elim v ![a, b, c, d]))
        (.inr (.inr (.inr (.inr q))))) 0 := by
  simp_rw [atOrder_framed]
  exact scalar_subtracted_projection_hasDerivAt F label A Aprime hA hAprime r
    (ActualFullRiemannJets.riemannJet g r x) Λ q

end ProjectiveTwistorEinsteinGerms.ActualSpinVerticalFrameReadout


namespace ProjectiveTwistorEinsteinGerms.ActualSpinVerticalRecordReadout

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature
open CoordinateFields CoordinateCovariantJets OrderedCurvature TensorCurvature
open ActualFullRiemannJets ActualPointMarkedScalarProjection ActualMetricCovariantSlotCommutator
open ActualPointMarkedNativeCommutator ActualSpinVerticalFrameReadout
open OriginalRecordPolynomialIdentities OriginalRecordVertical
open OriginalSpinInfinitesimalTangentAction
open scoped BigOperators Topology
open Filter

/-- The original free lists are READ from the SAME marked actual full tensors.
The scalar jet is subtracted by sourceProjection before either signed readout. -/
def actualRecords (g : MetricField) (x : Point)
    (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (Λ : ℂ) : FreeLists ℂ := fun r =>
  sourceProjection r Λ (framedFamily (markedEquiv F label) (riemannJet g) x)

/-- Merely unpack the original Jet into ALL existing covariant positions. -/
def slotsOfJet {r : ℕ} (J : Jet r) : (CoordinateCovariantJets.Slots r → Index) → ℂ := fun w =>
  J (fun i => w (.inl i)) (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))

private theorem atOrder_same (g : MetricField) (x : Point)
    (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (r : ℕ) :
    atOrderJet r (framedFamily (markedEquiv F label) (riemannJet g) x) =
      framedJet F label r (riemannJet g r x) := by
  funext v a b c d
  simp only [atOrderJet, framedFamily, rawOfFamily_ofFn, components_tensor, framedJet]

/-- Legitimate SAME metric data supply the actual nonlinear completion; the
original source-system uniqueness then identifies the computed free lists.
There is no independent candidate/all-rows/completion witness premise. -/
theorem actual_framedJet_eq_candidate (g : MetricField) (x : Point)
    (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (hGram : (ActualPointMarkedContraction.frameMatrix (markedEquiv F label)).transpose *
      g x * ActualPointMarkedContraction.frameMatrix (markedEquiv F label) =
        FixedTangent.metric) (r : ℕ) :
    framedJet F label r (riemannJet g r x) =
      candidateJet (actualRecords g x F label Λ) Λ r := by
  have hNative : NativeFiniteCompletion r Λ (actualFamily g x (markedEquiv F label)) :=
    actual_marked_nativeFiniteCompletion g x (markedEquiv F label) Λ hg hSym hEin hGram r
  have hSource : FiniteCompletion r Λ
      (framedFamily (markedEquiv F label) (riemannJet g) x) := by
    change FiniteCompletion r Λ (rawOfFamily (actualFamily g x (markedEquiv F label)))
    exact (nativeFinite_iff_raw (actualFamily g x (markedEquiv F label)) r Λ).mp hNative
  have hCandidate := source_prefix_eq_candidate (actualRecords g x F label Λ) Λ r
    (framedFamily (markedEquiv F label) (riemannJet g) x) hSource
    (fun _ _ => rfl) r (le_refl r)
  exact (atOrder_same g x F label r).symm.trans hCandidate

private theorem slotsOf_framedJet (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (r : ℕ) (T : (CoordinateCovariantJets.Slots r → Index) → ℂ) :
    slotsOfJet (framedJet F label r T) =
      FrameContraction.transform (fun i => markedEquiv F label (Pi.single i 1)) T := by
  funext w
  have hSlots : Sum.elim (fun i : Fin r => w (.inl i))
      ![w (.inr 0), w (.inr 1), w (.inr 2), w (.inr 3)] = w := by
    funext s
    cases s with
    | inl i => rfl
    | inr k => fin_cases k <;> rfl
  change FrameContraction.transform
      (fun i => markedEquiv F label (Pi.single i 1)) T
      (Sum.elim (fun i : Fin r => w (.inl i))
        ![w (.inr 0), w (.inr 1), w (.inr 2), w (.inr 3)]) = _
  rw [hSlots]

private theorem positiveAction_split {r : ℕ} (B : Point →ₗ[ℂ] Point)
    (J : Jet r) (v : Fin r → Index) (q : Fin 4 → Index) :
    positiveAction B (slotsOfJet J) (Sum.elim v q) =
      (∑ i : Fin r, ∑ e : Index, B (Pi.single (v i) 1) e *
        J (Function.update v i e) (q 0) (q 1) (q 2) (q 3)) +
      ∑ k : Fin 4, ∑ e : Index, B (Pi.single (q k) 1) e *
        J v ((Function.update q k e) 0) ((Function.update q k e) 1)
          ((Function.update q k e) 2) ((Function.update q k e) 3) := by
  classical
  simp only [positiveAction, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Sum.update_elim_inl, Sum.update_elim_inr, slotsOfJet]

private theorem recordEvaluation_C (U : FreeLists ℂ) (Λ c : ℂ) :
    recordEvaluation U Λ (MvPolynomial.C c) = c := by
  simp only [recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

/-- The original polynomial positive action evaluates to the literal ALL-slot
action. The finite derivative sum and the four curvature positions are kept. -/
theorem evaluate_positiveJetAction (U : FreeLists ℂ) (Λ : ℂ)
    (B : Point →ₗ[ℂ] Point) (r : ℕ) (J : PolynomialJet r) :
    evaluatePolynomialJet U Λ (positiveJetAction B r J) =
      fun v a b c d => positiveAction B (slotsOfJet (evaluatePolynomialJet U Λ J))
        (Sum.elim v ![a, b, c, d]) := by
  classical
  funext v a b c d
  rw [positiveAction_split]
  simp only [evaluatePolynomialJet, positiveJetAction, map_add, map_sum, map_mul,
    recordEvaluation_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]

/-- At the SAME actual free-list value, the original generator V applied to
the original record variable is exactly the full-slot projection derivative. -/
theorem actual_recordV_value (g : MetricField) (x : Point)
    (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (hGram : (ActualPointMarkedContraction.frameMatrix (markedEquiv F label)).transpose *
      g x * ActualPointMarkedContraction.frameMatrix (markedEquiv F label) =
        FixedTangent.metric)
    (B : Point →ₗ[ℂ] Point) (r : ℕ) (q : ProjectionRow r) :
    recordEvaluation (actualRecords g x F label Λ) Λ
        (VRecord B (originalRecordVariable r q)) =
      coefficientMap r (fun v a b c d => positiveAction B
        (FrameContraction.transform (fun i => markedEquiv F label (Pi.single i 1))
          (riemannJet g r x)) (Sum.elim v ![a, b, c, d]))
        (.inr (.inr (.inr (.inr q)))) := by
  rw [VRecord_originalRecordVariable, evaluate_coefficientMapPolynomial,
    evaluate_positiveJetAction, evaluate_polynomialCandidate,
    ← actual_framedJet_eq_candidate g x F label Λ hg hSym hEin hGram r,
    slotsOf_framedJet]

/-- The ACTUAL derivative along the specified right full-spin curve equals
the ORIGINAL record V at the lists computed from the SAME g/x/F/label/Lambda.
All geometric inputs refer to the same complex metric germ at x. -/
theorem actual_full_native_recordV_hasDerivAt (g : MetricField) (x : Point)
    (F : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point)
    (label : FullSpinGroup.Spin) (Λ : ℂ)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x)
    (hSym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hEin : ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y b c = Λ * g y b c)
    (hGram : (ActualPointMarkedContraction.frameMatrix (markedEquiv F label)).transpose *
      g x * ActualPointMarkedContraction.frameMatrix (markedEquiv F label) =
        FixedTangent.metric)
    (A Aprime : SpinConnectionAlgebra.SpinMatrix)
    (hA : SpinConnectionAlgebra.TraceFree A) (hAprime : SpinConnectionAlgebra.TraceFree Aprime)
    (r : ℕ) (q : ProjectionRow r) :
    HasDerivAt (fun z : ℂ => coefficientMap r
        (atOrderJet r (framedFamily (markedEquiv F
            (label * OriginalSpinInfinitesimalGroupCurve.spinCurve A Aprime z))
          (riemannJet g) x) - scalarJet r Λ)
        (.inr (.inr (.inr (.inr q)))))
      (recordEvaluation (actualRecords g x F label Λ) Λ
        (VRecord (tangentAction A Aprime) (originalRecordVariable r q))) 0 := by
  have hd := ActualSpinVerticalFrameReadout.actual_full_native_projection_hasDerivAt
    g x F label A Aprime hA hAprime Λ r q
  exact hd.congr_deriv
    (actual_recordV_value g x F label Λ hg hSym hEin hGram (tangentAction A Aprime) r q).symm

end ProjectiveTwistorEinsteinGerms.ActualSpinVerticalRecordReadout


namespace ProjectiveTwistorEinsteinGerms.OriginalLorentzInputKappa

open FixedTangent PlaneWaves Spinor FiniteCurvature OrderedCurvature
open CoordinateFields CoordinateCovariantJets ActualMetricCovariantSlotCommutator
open MetricSolderLorentzReality
open Filter
open scoped BigOperators Topology ComplexConjugate Matrix.Norms.Elementwise

/-- Exchange the two original free tensors, conjugating their actual records.
The reversal here is the tensor-factor reversal, not a record-storage swap. -/
def listsKappa (U : FreeLists ℂ) : FreeLists ℂ := fun r =>
  ((mixedRecordLinearEquiv ℂ (r + 4) r).symm
      (fun k => conj (mixedComponent ℂ r (r + 4) k.2 k.1 (U r).2)),
    (mixedRecordLinearEquiv ℂ r (r + 4)).symm
      (fun k => conj (mixedComponent ℂ (r + 4) r k.2 k.1 (U r).1)))

/-- Record storage is (big,small) for BOTH chiralities: only t is exchanged. -/
def recordKappa : RecordVariable → RecordVariable
  | .inl _ => .inl ()
  | .inr ⟨r, t, k⟩ => .inr ⟨r, (if t != 0 then (0 : Fin 2) else 1), k⟩

/-- All ordered derivative and curvature indices undergo the same spin swap. -/
def rawKappa (F : RawFamily) : RawFamily := fun w a b c d =>
  conj (F (w.map Prod.swap) a.swap b.swap c.swap d.swap)

theorem listsKappa_plus (U : FreeLists ℂ) (r : ℕ)
    (a : Fin ((r + 4) + 1)) (j : Fin (r + 1)) :
    mixedComponent ℂ (r + 4) r a j (listsKappa U r).1 =
      conj (mixedComponent ℂ r (r + 4) j a (U r).2) := by
  exact mixedComponent_inverse ℂ (r + 4) r _ a j

theorem listsKappa_minus (U : FreeLists ℂ) (r : ℕ)
    (a : Fin ((r + 4) + 1)) (j : Fin (r + 1)) :
    mixedComponent ℂ r (r + 4) j a (listsKappa U r).2 =
      conj (mixedComponent ℂ (r + 4) r a j (U r).1) := by
  exact mixedComponent_inverse ℂ r (r + 4) _ j a

theorem listsKappa_involutive : Function.Involutive listsKappa := by
  intro U
  funext r
  apply Prod.ext
  · apply mixedComponent_ext ℂ
    intro a j
    rw [listsKappa_plus, listsKappa_minus]
    simp
  · apply mixedComponent_ext ℂ
    intro j a
    rw [listsKappa_minus, listsKappa_plus]
    simp

theorem recordKappa_involutive : Function.Involutive recordKappa := by
  intro z
  rcases z with u | ⟨r, t, k⟩
  · cases u
    rfl
  · fin_cases t <;> rfl

theorem recordAssignment_listsKappa (U : FreeLists ℂ) (Λ : ℂ) (z : RecordVariable) :
    recordAssignment (listsKappa U) (conj Λ) z =
      conj (recordAssignment U Λ (recordKappa z)) := by
  rcases z with u | ⟨r, t, k⟩
  · cases u
    rfl
  · fin_cases t
    · change mixedComponent ℂ (r + 4) r k.1 k.2 (listsKappa U r).1 =
        conj (mixedComponent ℂ r (r + 4) k.2 k.1 (U r).2)
      exact listsKappa_plus U r k.1 k.2
    · change mixedComponent ℂ r (r + 4) k.2 k.1 (listsKappa U r).2 =
        conj (mixedComponent ℂ (r + 4) r k.1 k.2 (U r).1)
      exact listsKappa_minus U r k.1 k.2

/-- The original finite Lorentz-real condition is exactly being fixed through N. -/
theorem lorentzRealPrefix_iff (N : ℕ) (U : FreeLists ℂ) :
    LorentzRealPrefix N U ↔ ∀ r, r ≤ N → listsKappa U r = U r := by
  constructor
  · intro h r hr
    apply Prod.ext
    · apply mixedComponent_ext ℂ
      intro a j
      rw [listsKappa_plus, h r hr a j]
      simp
    · apply mixedComponent_ext ℂ
      intro j a
      exact (listsKappa_minus U r a j).trans (h r hr a j).symm
  · intro h r hr a j
    have hs := congrArg
      (fun z : FreePlus ℂ r × FreeMinus ℂ r => mixedComponent ℂ r (r + 4) j a z.2)
      (h r hr)
    rw [listsKappa_minus] at hs
    exact hs.symm

theorem rawKappa_involutive : Function.Involutive rawKappa := by
  intro F
  funext w a b c d
  simp [rawKappa, List.map_map, Function.comp_def]

theorem metric_swap_conjugate (a b : Index) :
    conj (FixedTangent.metric a.swap b.swap) = FixedTangent.metric a b := by
  exact congrArg (fun M => M a b) LorentzWavePair.sigmaMatrix_metric

theorem metricInverse_swap_conjugate (a b : Index) :
    conj (FixedTangent.metricInverse a.swap b.swap) = FixedTangent.metricInverse a b := by
  rw [FixedTangent.metricInverse_eq_metric]
  exact metric_swap_conjugate a b

/-- Here zero is the SPATIAL Point origin. g may already be any fixed nonlinear
parameter slice. This is a full-Riemann theorem, not only a Weyl/readout theorem.
Its reflection condition must later be supplied for the SAME selected g. -/
theorem actual_full_riemann_conj_at_zero (g : MetricField) (Λ : ℝ)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point))
    (hd : (g 0).det ≠ 0)
    (hSym : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, g x a b = g x b a)
    (hEin : ∀ᶠ x in 𝓝 (0 : Point), ∀ b c,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c = (Λ : ℂ) * g x b c)
    (hG : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, conj (g (kappa x) a b) = g x a b) :
    ∀ r (v : CoordinateCovariantJets.Slots r → Index),
      conj (ActualFullRiemannJets.riemannJet g r 0 v) =
        ActualFullRiemannJets.riemannJet g r 0 v := by
  have hκ0 : kappa (0 : Point) = 0 := by
    funext a
    simp only [kappa, Pi.zero_apply, map_zero]
  have hg0 (a b : Index) : conj (g 0 a b) = g 0 a b := by
    simpa only [hκ0] using hG.self_of_nhds a b
  obtain ⟨_hCurvature, hScalar, hDifference⟩ :=
    ActualEinsteinWeylDecomposition.actual_scalar_and_weyl_jets
      g 0 (Λ : ℂ) hg hd hSym hEin
  intro r v
  have hS : conj (ActualEinsteinWeylDecomposition.einsteinScalarJet g (Λ : ℂ) r 0 v) =
      ActualEinsteinWeylDecomposition.einsteinScalarJet g (Λ : ℂ) r 0 v := by
    rw [(hScalar r).self_of_nhds v]
    by_cases hr : r = 0
    · simp only [hr, ite_true, map_mul, map_sub, map_div₀, map_ofNat,
        Complex.conj_ofReal, hg0]
    · simp only [hr, ite_false, map_zero]
  have hW := ActualNativeConjugateReadouts.actual_native_conj_at_zero g hg hd hG r v
  change conj (nativeJet g (ordinaryMetricInverse g) r 0 v) =
    nativeJet g (ordinaryMetricInverse g) r 0 v at hW
  have hR := (hDifference r).self_of_nhds v
  have hC := congrArg conj hR
  simp only [map_sub, hW, hS] at hC
  linear_combination hC - hR

end ProjectiveTwistorEinsteinGerms.OriginalLorentzInputKappa


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianReflectedFiniteSupport

open Module FixedTangent PlaneWaves LorentzWavePair ComplexConjugate CoordinateFields
open OrderZeroCurvature HighestSpinor
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualSelectedGaussianRealSlice
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge MetricSolderLorentzReality
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open ActualMetricCovariantSlotCommutator
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- The literal old support tail, with both real and COMPLEX geometry and all
full-spin labels/central distinction. This is an OUTPUT package, not an input
existence/reality/geometry witness or a replacement for the original target. -/
def supportPackage (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (rho delta : ℝ) (U : SelectedWaveReadouts.Records N) (Lambda s : ℝ)
    (u : SelectedLorentzPrefix.Parameters N × ℝ) : Prop :=
  let p := realParameter N u
  let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
  u ∈ Metric.ball 0 rho ∧ p ∈ Metric.ball 0 rho ∧
  u ∈ Metric.ball 0 delta ∧ p ∈ Metric.ball 0 delta ∧
  g 0 = -(metricFamily N VG p 0) ∧
  ∃ hD : Admissible (originGram N VG p),
  ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
  sigmaMatrix (originGram N VG p) = originGram N VG p ∧
  (∀ x : Point, kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x)) ∧
  (∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label ∧
    (∀ t : FullSpinSolder.TensorSpace,
      (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
    ∀ t v : FullSpinSolder.TensorSpace,
      pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
        ((markedFrame N VG p hD hSym label).2 v) =
      pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v)) ∧
  (markedFrame N VG p hD hSym FullSpinGroup.central).2 =
    (markedFrame N VG p hD hSym 1).2 ∧
  markedFrame N VG p hD hSym FullSpinGroup.central ≠ markedFrame N VG p hD hSym 1 ∧
  (∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) epsilon,
    (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateMetricRestriction.metric g y a b) x) ∧
    (∀ a b, RealCoordinateMetricRestriction.metric g x a b =
      RealCoordinateMetricRestriction.metric g x b a) ∧
    (RealCoordinateMetricRestriction.metric g x).det ≠ 0 ∧
    (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateCurvatureRestriction.ricci
      (RealCoordinateMetricRestriction.metric g) y a b) x) ∧
    (∀ a b, RealCoordinateCurvatureRestriction.ricci (RealCoordinateMetricRestriction.metric g) x a b =
      Lambda * RealCoordinateMetricRestriction.metric g x a b) ∧
    ∃ B : Basis (Fin 4) ℝ (Index → ℝ),
      (∀ j, RealCoordinateMetricRestriction.embed (B j) =
        S (MetricSolder.solder (physicalGram (g (RealCoordinateMetricRestriction.embed x)))
          (PhysicalFrame.frame j))) ∧
      (∀ j l : Fin 4, RealGaussianLorentzBasis.realPair
        (RealCoordinateMetricRestriction.metric g x) (B j) (B l) =
        if j = l then (if j = 0 then 1 else -1) else 0) ∧
      (∀ a : Index → ℝ, (∀ b, RealGaussianLorentzBasis.realPair
        (RealCoordinateMetricRestriction.metric g x) a b = 0) → a = 0) ∧
      (∀ b : Index → ℝ, (∀ a, RealGaussianLorentzBasis.realPair
        (RealCoordinateMetricRestriction.metric g x) a b = 0) → b = 0) ∧
      (∀ k (v : CoordinateCovariantJets.Slots k → Index),
        (RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k x v : ℂ) =
          CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k
            (RealCoordinateMetricRestriction.embed x) v) ∧
      ∀ k (v : CoordinateCovariantJets.Slots k → Index), AnalyticAt ℝ (fun y =>
        RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k y v) x) ∧
  (∃ epsilonC : ℝ, 0 < epsilonC ∧ ∀ x ∈ Metric.ball (0 : Point) epsilonC,
    (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0 ∧
    (∀ a b, g x a b = g x b a) ∧
    ∀ a b, WaveMetricGeometry.ricci g (ordinaryInverse g) x a b = (Lambda : ℂ) * g x a b) ∧
  ∀ k : Fin (N + 1),
  let AP : HighestSpinor.Array k.val := fun v w =>
    readPlus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (v (.inl i), w i))) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  let AM : HighestSpinor.Array k.val := fun v w =>
    readMinus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (w i, v (.inl i)))) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  record (average AP) = U k ∧ record (average AM) = fun a => conj (U k a)

/-- Literal finite contraction of a coordinate-real tensor with a sigma-real
frame. All derivative AND curvature slots undergo the same index swap. -/
theorem transform_conjugate (r : ℕ) (A : Index → Point)
    (F : (CoordinateCovariantJets.Slots r → Index) → ℂ)
    (hA : ∀ a m, conj (A a m) = A a.swap m)
    (hF : ∀ v, conj (F v) = F v) (v : CoordinateCovariantJets.Slots r → Index) :
    conj (FrameContraction.transform A F v) =
      FrameContraction.transform A F (fun j => (v j).swap) := by
  simp only [FrameContraction.transform, map_sum, map_mul, map_prod, hA, hF]

/-- N-only family selection ONCE, target selection ONCE, all old support
clauses retained, with actual reflection and SAME-frame FULL-Riemann reality.
No analytic/Einstein/full-native/row/reality witness is an added input. -/
theorem exists_same_reflected_full_riemann_support (N : ℕ) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ delta : ℝ, 0 < delta → ∀ (U : SelectedWaveReadouts.Records N) (Lambda : ℝ),
      ∃ s : ℝ, 1 < s ∧ ∃ u : SelectedLorentzPrefix.Parameters N × ℝ,
      supportPackage N VG rho delta U Lambda s u ∧
      let p := realParameter N u
      let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
      let A : Index → Point := fun i => movingSolder N VG p (Pi.single i (1 : ℂ))
      (∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (g (kappa x) a b) = g x a b) ∧
      ∀ k (v : CoordinateCovariantJets.Slots k → Index),
        conj (FrameContraction.transform A (ActualFullRiemannJets.riemannJet g k 0) v) =
          FrameContraction.transform A (ActualFullRiemannJets.riemannJet g k 0)
            (fun j => (v j).swap) := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho, hRhor, hChoose⟩ :=
    ActualGaussianRealFiniteSupport.exists_real_and_complex_finite_support N
  obtain ⟨rhoR, hRhoR, _hRhoRr, hReal⟩ :=
    ActualSelectedGaussianRealSlice.same_selected_real_metric_and_readouts
      N rB VC r VG hr hContract
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho, hRhor, ?_⟩
  intro delta hDelta U Lambda
  obtain ⟨s, hs, u, hOld⟩ := hChoose (min delta rhoR) (lt_min hDelta hRhoR) U Lambda
  have hOldPackage : supportPackage N VG rho (min delta rhoR) U Lambda s u := hOld
  obtain ⟨huRho, hpRho, huMin, hpMin, hOrigin, hD, hSym, hGram, hIntertwine,
    hMarks, hCenterEq, hCenterNe, hRealBall, hComplexBall, hRecords⟩ := hOldPackage
  have huDelta := Metric.ball_subset_ball (min_le_left delta rhoR) huMin
  have hpDelta := Metric.ball_subset_ball (min_le_left delta rhoR) hpMin
  have huR := Metric.ball_subset_ball (min_le_right delta rhoR) huMin
  have hPackage : supportPackage N VG rho delta U Lambda s u :=
    ⟨huRho, hpRho, huDelta, hpDelta, hOrigin, hD, hSym, hGram, hIntertwine,
      hMarks, hCenterEq, hCenterNe, hRealBall, hComplexBall, hRecords⟩
  let p := realParameter N u
  let f : MetricField := -(metricFamily N VG p)
  let g := metricDilation (s : ℂ) f
  let A : Index → Point := fun i => movingSolder N VG p (Pi.single i (1 : ℂ))
  obtain ⟨_hf, _hfd, _hfsym, hReflectionF, _hDReal, _hSymReal, _hRealGram,
    _hInterReal, _hBasisReal, _hLabels, _hSolders, _hPairs, _hCentralEq,
    _hCentralNe, _hGraph⟩ := hReal u huR
  have hT : Tendsto (dilation (s : ℂ)) (𝓝 (0 : Point)) (𝓝 0) := by
    simpa only [map_zero] using (dilation (s : ℂ)).continuous.tendsto 0
  have hReflectionG : ∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (g (kappa x) a b) = g x a b := by
    filter_upwards [hT.eventually hReflectionF] with x hx
    intro a b
    have hκ : kappa ((s : ℂ) • x) = (s : ℂ) • kappa x := by
      funext i
      simp only [kappa, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    change conj (f ((s : ℂ) • kappa x) a b) = f ((s : ℂ) • x) a b
    rw [← hκ]
    exact hx a b
  obtain ⟨epsilonC, hEpsilonC, hGeometry⟩ := hComplexBall
  have hAt0 := hGeometry 0 (Metric.mem_ball_self hEpsilonC)
  have hLocal : ∀ᶠ x : Point in 𝓝 0, x ∈ Metric.ball (0 : Point) epsilonC :=
    Metric.ball_mem_nhds (0 : Point) hEpsilonC
  have hSymGerm : ∀ᶠ x : Point in 𝓝 0, ∀ a b, g x a b = g x b a := by
    filter_upwards [hLocal] with x hx
    exact (hGeometry x hx).2.2.1
  have hInverse : ordinaryMetricInverse g = ordinaryInverse g := by
    funext x
    rfl
  have hEinstein : ∀ᶠ x : Point in 𝓝 0, ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x a b = (Lambda : ℂ) * g x a b := by
    filter_upwards [hLocal] with x hx
    simpa only [hInverse] using (hGeometry x hx).2.2.2
  have hFull := OriginalLorentzInputKappa.actual_full_riemann_conj_at_zero
    g Lambda hAt0.1 hAt0.2.1 hSymGerm hEinstein hReflectionG
  have hA (a m : Index) : conj (A a m) = A a.swap m := by
    have hSigma : sigma (Pi.single a (1 : ℂ)) = Pi.single a.swap (1 : ℂ) := by
      funext b
      simp [sigma, Pi.single_apply, Prod.swap_eq_iff_eq_swap]
    simpa only [A, kappa, hSigma] using congrFun (hIntertwine (Pi.single a (1 : ℂ))) m
  refine ⟨s, hs, u, hPackage, hReflectionG, ?_⟩
  intro k v
  exact transform_conjugate k A (ActualFullRiemannJets.riemannJet g k 0) hA (hFull k) v

end ProjectiveTwistorEinsteinGerms.ActualGaussianReflectedFiniteSupport


namespace ProjectiveTwistorEinsteinGerms.OriginalCandidateLorentzEquivariance

open Module FixedTangent PlaneWaves Spinor FiniteCurvature OrderedCurvature
open LorentzWavePair ComplexConjugate CoordinateFields OrderZeroCurvature HighestSpinor
open ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualSelectedGaussianRealSlice
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge MetricSolderLorentzReality
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open ActualGaussianPrimitivePointFrame ActualPointMarkedScalarProjection
open OriginalLorentzInputKappa ActualGaussianReflectedFiniteSupport
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem inverse_eq (g : MetricField) : ordinaryMetricInverse g = ordinaryInverse g := by
  funext x
  rfl

universe u v

/-- Pure conjunction elimination; the existential basis is not chosen again. -/
private theorem extract_native_cast
    {H1 H2 H3 H4 H5 Cast Last : Prop} {I : Sort u}
    {P Q R S : I → Prop}
    (h : H1 ∧ H2 ∧ H3 ∧ H4 ∧ H5 ∧ ∃ i : I,
      P i ∧ Q i ∧ R i ∧ S i ∧ Cast ∧ Last) : Cast := by
  obtain ⟨_h1, _h2, _h3, _h4, _h5, _i, _hP, _hQ, _hR, _hS, hCast, _hLast⟩ := h
  exact hCast

private theorem atOrder_framed (E : Point ≃ₗ[ℂ] Point)
    (J : (r : ℕ) → CoordinateCovariantJets.Field r) (x : Point) (r : ℕ) :
    FiniteCurvature.atOrderJet r (framedFamily E J x) =
      fun D a b c d => FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
        (J r x) (Sum.elim D ![a, b, c, d]) := by
  funext D a b c d
  simp only [FiniteCurvature.atOrderJet, framedFamily, TensorCurvature.rawOfFamily_ofFn,
    TensorCurvature.components_tensor]

/-- Reconstructed finite definition proof; no A318 private helper is imported. -/
private theorem real_tensor_framed (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (s : ℝ) (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (hCast : ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric
          (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0 v : ℂ) =
        CoordinateCovariantJets.nativeJet
          (metricDilation (s : ℂ) (-(metricFamily N VG p)))
          (ordinaryInverse (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0 v)
    (k : ℕ) (D : Fin k → Index) :
    ActualGaussianRealFiniteSupport.realTensor N VG s p k D = fun a b c d =>
      FrameContraction.transform
        (fun i => modelFrame N VG p hD hSym (Pi.single i (1 : ℂ)))
        (CoordinateCovariantJets.nativeJet
          (metricDilation (s : ℂ) (-(metricFamily N VG p)))
          (ordinaryMetricInverse (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0)
        (Sum.elim D ![a, b, c, d]) := by
  let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
  have hField : (fun v : CoordinateCovariantJets.Slots k → Index =>
      (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric g) k 0 v : ℂ)) =
      CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g) k 0 := by
    funext v
    simpa only [inverse_eq] using hCast k v
  have hFrame : (fun i => movingSolder N VG p (Pi.single i (1 : ℂ))) =
      (fun i => modelFrame N VG p hD hSym (Pi.single i (1 : ℂ))) := by
    funext i
    exact (modelFrame_apply N VG p hD hSym _).symm
  funext a b c d
  unfold ActualGaussianRealFiniteSupport.realTensor
  rw [hField, hFrame]

/-- Reality of the SAME original candidate on the genuine finite Lorentz-real
input form. A new actual family is not selected after a witness is obtained. -/
theorem candidate_real_prefix (N : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix N U) (Lambda : ℝ) :
    ∀ r, r ≤ N → ∀ (v : Fin r → Index) (a b c d : Index),
      conj (candidateJet U (Lambda : ℂ) r v a b c d) =
        candidateJet U (Lambda : ℂ) r (fun i => (v i).swap)
          a.swap b.swap c.swap d.swap := by
  obtain ⟨_rB, _hrB, _VC, _r0, _hr0, _hrrB, VG, _hContract, _rho, _hRho, _hRhor, hChoose⟩ :=
    exists_same_reflected_full_riemann_support N
  let R : SelectedWaveReadouts.Records N := fun k =>
    mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1
  obtain ⟨s, _hs, u, hSupport, _hReflection, hNativeReality⟩ := hChoose 1 zero_lt_one R Lambda
  obtain ⟨_huRho, _hpRho, _huOne, _hpOne, _hOrigin, hD, hSym, _hRealGram,
    _hIntertwine, hMarks, _hCenterEq, _hCenterNe, hRealBall, hComplexBall, hRecords⟩ := hSupport
  let p := realParameter N u
  let g : MetricField := metricDilation (s : ℂ) (-(metricFamily N VG p))
  let E : Point ≃ₗ[ℂ] Point := modelFrame N VG p hD hSym
  let F := framedFamily E (riemannJet g) 0
  obtain ⟨_epsilonR, hEpsilonR, hRealGeometry⟩ := hRealBall
  have hCastAtZero : ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric g) k 0 v : ℂ) =
        CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k 0 v := by
    have hCast := extract_native_cast
      (hRealGeometry 0 (Metric.mem_ball_self hEpsilonR))
    simpa only [map_zero] using hCast
  obtain ⟨epsilonC, hEpsilonC, hGeometry⟩ := hComplexBall
  have hAt0 := hGeometry 0 (Metric.mem_ball_self hEpsilonC)
  have hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (0 : Point) := hAt0.1
  have hd : (g 0).det ≠ 0 := hAt0.2.1
  have hLocal : ∀ᶠ y : Point in 𝓝 0, y ∈ Metric.ball (0 : Point) epsilonC :=
    Metric.ball_mem_nhds (0 : Point) hEpsilonC
  have hSymGerm : ∀ᶠ y : Point in 𝓝 0, ∀ a b, g y a b = g y b a := by
    filter_upwards [hLocal] with y hy
    exact (hGeometry y hy).2.2.1
  have hEinstein : ∀ᶠ y : Point in 𝓝 0, ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y a b = (Lambda : ℂ) * g y a b := by
    filter_upwards [hLocal] with y hy
    simpa only [inverse_eq] using (hGeometry y hy).2.2.2
  have hGram : (ActualPointMarkedContraction.frameMatrix E).transpose * g 0 *
      ActualPointMarkedContraction.frameMatrix E = FixedTangent.metric :=
    (point_frame_of_primitive_marks N VG p hD hSym g hMarks).1
  let AP : (k : Fin (N + 1)) → HighestSpinor.Array k.val := fun k v w =>
    readPlus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (v (.inl i), w i)))
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  let AM : (k : Fin (N + 1)) → HighestSpinor.Array k.val := fun k v w =>
    readMinus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (w i, v (.inl i))))
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  have hSigned : ∀ k : Fin (N + 1), plusProjection (AP k) = (U k.val).1 ∧
      minusProjection (AM k) = (U k.val).2 :=
    OriginalFreeListsFiniteAdapter.signed_prefix_inputs_eq N U hU AP AM
      (fun k => (hRecords k).1) (fun k => (hRecords k).2)
  have hWeylJet (k : ℕ) :
      FiniteCurvature.atOrderJet k
        (framedFamily E (CoordinateCovariantJets.nativeJet g (ordinaryMetricInverse g)) 0) =
        ActualGaussianRealFiniteSupport.realTensor N VG s p k := by
    rw [atOrder_framed]
    funext D a b c d
    exact (congrArg (fun T : OrderZeroCurvature.Tensor => T a b c d)
      (real_tensor_framed N VG s p hD hSym hCastAtZero k D)).symm
  have hSource : ∀ k, k ≤ N → FiniteCurvature.sourceProjection k (Lambda : ℂ) F = U k := by
    intro k hk
    let i : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    rw [sourceProjection_eq_weyl g 0 (Lambda : ℂ) hg hd hSymGerm hEinstein E hGram k]
    rw [hWeylJet]
    exact Prod.ext (hSigned i).1 (hSigned i).2
  have hNative : TensorCurvature.NativeFiniteCompletion N (Lambda : ℂ)
      (ActualPointMarkedNativeCommutator.actualFamily g 0 E) :=
    ActualPointMarkedNativeCommutator.actual_marked_nativeFiniteCompletion
      g 0 E (Lambda : ℂ) hg hSymGerm hEinstein hGram N
  have hFinite : OrderedCurvature.FiniteCompletion N (Lambda : ℂ) F := by
    change OrderedCurvature.FiniteCompletion N (Lambda : ℂ)
      (TensorCurvature.rawOfFamily (ActualPointMarkedNativeCommutator.actualFamily g 0 E))
    exact (TensorCurvature.nativeFinite_iff_raw _ N (Lambda : ℂ)).mp hNative
  have hJet := source_prefix_eq_candidate U (Lambda : ℂ) N F hFinite hSource
  have hFrame : (fun i => E (Pi.single i (1 : ℂ))) =
      (fun i => movingSolder N VG p (Pi.single i (1 : ℂ))) := by
    funext i
    exact modelFrame_apply N VG p hD hSym _
  have hFull (k : ℕ) (q : CoordinateCovariantJets.Slots k → Index) :
      conj (FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
        (riemannJet g k 0) q) =
        FrameContraction.transform (fun i => E (Pi.single i (1 : ℂ)))
          (riemannJet g k 0) (fun j => (q j).swap) := by
    simpa only [hFrame] using hNativeReality k q
  intro r hr v a b c d
  have hSlots : (fun j : CoordinateCovariantJets.Slots r =>
      ((Sum.elim v ![a, b, c, d]) j).swap) =
      Sum.elim (fun i => (v i).swap) ![a.swap, b.swap, c.swap, d.swap] := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => fin_cases i <;> rfl
  rw [← hJet r hr]
  simpa only [F, atOrder_framed, hSlots] using hFull r (Sum.elim v ![a, b, c, d])

/-- Finite prefix version of the ORIGINAL record chirality exchange.
Both chirality storage coordinates keep their big/small pair unchanged. -/
def prefixKappa (N : ℕ) : PrefixVariable N → PrefixVariable N
  | .inl _ => .inl ()
  | .inr ⟨r, t, k⟩ => .inr ⟨r, (if t != 0 then (0 : Fin 2) else 1), k⟩

/-- A genuine ring endomorphism of COMPLEX-coefficient polynomials. It is
semilinear over coefficients, not a complex algebra homomorphism. -/
def polynomialKappa (N : ℕ) : PrefixPolynomial N →+* PrefixPolynomial N :=
  (MvPolynomial.rename (prefixKappa N)).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

private theorem polynomialKappa_C (N : ℕ) (c : ℂ) :
    polynomialKappa N (MvPolynomial.C c) = MvPolynomial.C (conj c) := by
  change MvPolynomial.rename (prefixKappa N)
    (MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.C c)) = _
  rw [MvPolynomial.map_C, MvPolynomial.rename_C]

private theorem polynomialKappa_X (N : ℕ) (z : PrefixVariable N) :
    polynomialKappa N (MvPolynomial.X z) = MvPolynomial.X (prefixKappa N z) := by
  change MvPolynomial.rename (prefixKappa N)
    (MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.X z)) = _
  rw [MvPolynomial.map_X, MvPolynomial.rename_X]

/-- Evaluation uses transformed INPUTS, so the coefficient conjugation on the
polynomial side is a genuine algebraic operation, not an anti-holomorphic value. -/
theorem prefixEvaluation_kappa (N : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (p : PrefixPolynomial N) :
    prefixEvaluation (listsKappa U) (conj Λ) N (polynomialKappa N p) =
      conj (prefixEvaluation U Λ N p) := by
  have hX (z : PrefixVariable N) :
      prefixEvaluation (listsKappa U) (conj Λ) N (MvPolynomial.X (prefixKappa N z)) =
        conj (prefixEvaluation U Λ N (MvPolynomial.X z)) := by
    simp only [prefixEvaluation, MvPolynomial.aeval_X]
    change recordAssignment (listsKappa U) (conj Λ)
      (includePrefixVariable N (prefixKappa N z)) =
        conj (recordAssignment U Λ (includePrefixVariable N z))
    have hInc : includePrefixVariable N (prefixKappa N z) =
        recordKappa (includePrefixVariable N z) := by
      rcases z with u | ⟨r, t, k⟩ <;> rfl
    rw [hInc, recordAssignment_listsKappa, recordKappa_involutive]
  apply MvPolynomial.induction_on p
  · intro c
    rw [polynomialKappa_C]
    simp only [prefixEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro p z hp
    simp only [map_mul, hp, polynomialKappa_X, hX]

private theorem prefixEvaluation_fixed (N : ℕ) (U : FreeLists ℂ)
    (hU : LorentzRealPrefix N U) (Λ : ℝ) (p : PrefixPolynomial N) :
    prefixEvaluation (listsKappa U) (conj (Λ : ℂ)) N p = prefixEvaluation U (Λ : ℂ) N p := by
  have hAssignment : prefixAssignment (listsKappa U) (conj (Λ : ℂ)) N =
      prefixAssignment U (Λ : ℂ) N := by
    funext z
    rcases z with u | ⟨r, t, k⟩
    · cases u
      simp only [prefixAssignment, Function.comp_apply, includePrefixVariable,
        recordAssignment, Complex.conj_ofReal]
    · have hFix := (lorentzRealPrefix_iff N U).mp hU r.val (Nat.le_of_lt_succ r.isLt)
      change recordAssignment (listsKappa U) (conj (Λ : ℂ)) (.inr ⟨r.val, t, k⟩) =
        recordAssignment U (Λ : ℂ) (.inr ⟨r.val, t, k⟩)
      simp only [recordAssignment, hFix]
  simp only [prefixEvaluation, hAssignment]

/-- The maximal-real-form residual is itself a finite COMPLEX polynomial.
No reverse implication from a restricted polynomial identity is used. -/
theorem finitePolynomialCandidate_kappa (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    finitePolynomialCandidate r v a b c d =
      polynomialKappa r (finitePolynomialCandidate r (fun i => (v i).swap)
        a.swap b.swap c.swap d.swap) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_original_real_prefix r
  intro U hU Λ
  rw [map_sub, evaluate_finitePolynomialCandidate,
    ← prefixEvaluation_fixed r U hU Λ (polynomialKappa r
      (finitePolynomialCandidate r (fun i => (v i).swap) a.swap b.swap c.swap d.swap)),
    prefixEvaluation_kappa, evaluate_finitePolynomialCandidate]
  have h := candidate_real_prefix r U hU Λ r (Nat.le_refl r) v a b c d
  have hc := congrArg conj h
  exact sub_eq_zero.mpr (by simpa using hc)

/-- Unconditional Lorentz equivariance of the SAME original recursive candidate,
for independent COMPLEX U+/U- and independent COMPLEX Lambda. No row-preservation,
reality, completion, geometry, or recursive-choice witness is an added input. -/
theorem candidateJet_kappa (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (v : Fin r → Index) (a b c d : Index) :
    candidateJet (listsKappa U) (conj Λ) r v a b c d =
      conj (candidateJet U Λ r (fun i => (v i).swap) a.swap b.swap c.swap d.swap) := by
  have hp := finitePolynomialCandidate_kappa r v a b c d
  have he := congrArg (prefixEvaluation (listsKappa U) (conj Λ) r) hp
  rw [evaluate_finitePolynomialCandidate, prefixEvaluation_kappa,
    evaluate_finitePolynomialCandidate] at he
  exact he

end ProjectiveTwistorEinsteinGerms.OriginalCandidateLorentzEquivariance


/- General constant Point mixed/HH brackets with polynomial curvature. -/
namespace ProjectiveTwistorEinsteinGerms.OriginalRecordPointBrackets

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature OrderedCurvature
open FiniteCurvature OriginalRecordPolynomialIdentities OriginalRecordHorizontal
open OriginalRecordPointHorizontal OriginalRecordHorizontalBracket OriginalRecordRankZeroCurvature
open OriginalRecordVertical OriginalRecordVerticalBrackets
open scoped BigOperators

private theorem coefficient_add (r : ℕ) (J K : PolynomialJet r) :
    coefficientMapPolynomial r (J + K) =
      coefficientMapPolynomial r J + coefficientMapPolynomial r K := by
  funext row
  simp only [coefficientMapPolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem coefficient_mul (p : RecordPolynomial) (r : ℕ) (J : PolynomialJet r) :
    coefficientMapPolynomial r (p • J) = p • coefficientMapPolynomial r J := by
  funext row
  simp only [coefficientMapPolynomial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem action_add (A B : Index → Index → RecordPolynomial) (r : ℕ) (J : PolynomialJet r) :
    positiveCoefficientAction (A+B) r J = positiveCoefficientAction A r J + positiveCoefficientAction B r J := by
  funext v a b c d
  simp only [positiveCoefficientAction, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private theorem action_mul (p : RecordPolynomial) (A : Index → Index → RecordPolynomial)
    (r : ℕ) (J : PolynomialJet r) :
    positiveCoefficientAction (p • A) r J = p • positiveCoefficientAction A r J := by
  funext v a b c d
  simp only [positiveCoefficientAction, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, mul_assoc]

private theorem coefficientV_add (A B : Index → Index → RecordPolynomial) :
    VRecordCoefficient (A+B) = VRecordCoefficient A + VRecordCoefficient B := by
  apply MvPolynomial.derivation_ext
  intro x
  rcases x with u | ⟨r,q⟩
  · cases u
    simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.add_apply, add_zero]
  · simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.add_apply,
      action_add, coefficient_add, Pi.add_apply]

private theorem coefficientV_mul (p : RecordPolynomial) (A : Index → Index → RecordPolynomial) :
    VRecordCoefficient (p • A) = p • VRecordCoefficient A := by
  apply MvPolynomial.derivation_ext
  intro x
  rcases x with u | ⟨r,q⟩
  · cases u
    simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.smul_apply,
      smul_zero]
  · simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.smul_apply,
      action_mul, coefficient_mul, Pi.smul_apply]

/-- Genuine linearity in POLYNOMIAL matrix coefficients, proved from the
actual mkDerivation generators and the original finite coefficient map. -/
def coefficientVerticalLinear : (Index → Index → RecordPolynomial) →ₗ[RecordPolynomial]
    Derivation ℂ RecordPolynomial RecordPolynomial where
  toFun := VRecordCoefficient
  map_add' := by
    intro A B
    have hCoefficient (r : ℕ) (J K : PolynomialJet r) :
        coefficientMapPolynomial r (J + K) =
          coefficientMapPolynomial r J + coefficientMapPolynomial r K := by
      funext row
      simp only [coefficientMapPolynomial, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hAction (r : ℕ) (J : PolynomialJet r) :
        positiveCoefficientAction (A+B) r J =
          positiveCoefficientAction A r J + positiveCoefficientAction B r J := by
      funext v a b c d
      simp only [positiveCoefficientAction, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    apply MvPolynomial.derivation_ext
    intro x
    rcases x with u | ⟨r,q⟩
    · cases u
      simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.add_apply, add_zero]
    · simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.add_apply,
        hAction, hCoefficient, Pi.add_apply]
  map_smul' := by
    intro p A
    have hCoefficient (r : ℕ) (J : PolynomialJet r) :
        coefficientMapPolynomial r (p • J) = p • coefficientMapPolynomial r J := by
      funext row
      simp only [coefficientMapPolynomial, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    have hAction (r : ℕ) (J : PolynomialJet r) :
        positiveCoefficientAction (p • A) r J = p • positiveCoefficientAction A r J := by
      funext v a b c d
      simp only [positiveCoefficientAction, Pi.smul_apply, smul_eq_mul,
        mul_add, Finset.mul_sum, mul_assoc]
    apply MvPolynomial.derivation_ext
    intro x
    rcases x with u | ⟨r,q⟩
    · cases u
      simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.smul_apply,
        smul_zero]
    · simp only [VRecordCoefficient, MvPolynomial.mkDerivation_X, Derivation.smul_apply,
        hAction, hCoefficient, Pi.smul_apply, RingHom.id_apply]

/-- Finite polynomial weighting, with no constant-endomorphism substitution. -/
theorem VRecordCoefficient_weighted_sum {ι : Type*} [Fintype ι]
    (p : ι → RecordPolynomial) (A : ι → Index → Index → RecordPolynomial) :
    VRecordCoefficient (∑ i, p i • A i) = ∑ i, p i • VRecordCoefficient (A i) := by
  change coefficientVerticalLinear (∑ i, p i • A i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact coefficientVerticalLinear.map_smul (p i) (A i)

/-- R(a,b), computed from the SAME original full C0 and original eta inverse. -/
def pointRaisedPolynomialCurvature (a b : Point) : Index → Index → RecordPolynomial :=
  ∑ i : Index, ∑ j : Index,
    (MvPolynomial.C (a i) * MvPolynomial.C (b j) : RecordPolynomial) •
      raisedPolynomialCurvature i j

theorem pointRaisedPolynomialCurvature_apply (a b : Point) (c e : Index) :
    pointRaisedPolynomialCurvature a b c e =
      ∑ i, ∑ j, MvPolynomial.C (a i) * MvPolynomial.C (b j) *
        (∑ d, MvPolynomial.C (metricInverse e d) *
          polynomialCandidate 0 (Fin.elim0 : Fin 0 → Index) i j c d) := by
  simp only [pointRaisedPolynomialCurvature, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, raisedPolynomialCurvature]

private theorem HPoint_apply_C (a : Point) (P : RecordPolynomial) :
    HPoint a P = ∑ i : Index, MvPolynomial.C (a i) * HRecord i P := by
  simp only [HPoint, _root_.sum_apply, Derivation.smul_apply, MvPolynomial.smul_eq_C_mul]

private theorem derivation_C (D : Derivation ℂ RecordPolynomial RecordPolynomial) (z : ℂ) :
    D (MvPolynomial.C z) = 0 := by
  change D (algebraMap ℂ RecordPolynomial z) = 0
  exact D.map_algebraMap z

private theorem derivation_C_mul (D : Derivation ℂ RecordPolynomial RecordPolynomial)
    (z : ℂ) (P : RecordPolynomial) : D (MvPolynomial.C z * P) = MvPolynomial.C z * D P := by
  rw [D.leibniz, derivation_C]
  simp only [smul_eq_mul, mul_zero, add_zero]

private theorem linear_components (B : Point →ₗ[ℂ] Point) (a : Point) (e : Index) :
    B a e = ∑ i : Index, a i * B (Pi.single i (1 : ℂ)) e := by
  have ha : (∑ i : Index, a i • (Pi.single i (1 : ℂ) : Point)) = a := by
    funext i
    simp [Pi.single_apply]
  calc
    _ = B (∑ i : Index, a i • (Pi.single i (1 : ℂ) : Point)) e :=
      congrArg (fun v : Point => B v e) ha.symm
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The constant-Point mixed bracket, with the actual eta-skew input on B. -/
theorem VRecord_HPoint (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0)
    (a : Point) (P : RecordPolynomial) :
    VRecord B (HPoint a P) - HPoint a (VRecord B P) = HPoint (B a) P := by
  calc
    _ = ∑ i : Index, MvPolynomial.C (a i) *
        (VRecord B (HRecord i P) - HRecord i (VRecord B P)) := by
      simp only [HPoint_apply_C, map_sum, derivation_C_mul, mul_sub, Finset.sum_sub_distrib]
    _ = ∑ i : Index, ∑ e : Index,
        MvPolynomial.C (a i) * (MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * HRecord e P) := by
      simp only [VRecord_HRecord B hSkew, Finset.mul_sum]
    _ = HPoint (B a) P := by
      rw [HPoint_apply_C]
      simp_rw [linear_components B a, map_sum, map_mul]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem HPoint_commutator_expand (a b : Point) (P : RecordPolynomial) :
    HPoint a (HPoint b P) - HPoint b (HPoint a P) =
      ∑ i : Index, ∑ j : Index, MvPolynomial.C (a i) * MvPolynomial.C (b j) *
        (HRecord i (HRecord j P) - HRecord j (HRecord i P)) := by
  have hExpand (u v : Point) : HPoint u (HPoint v P) =
      ∑ i : Index, ∑ j : Index,
        MvPolynomial.C (u i) * (MvPolynomial.C (v j) * HRecord i (HRecord j P)) := by
    calc
      _ = ∑ i : Index, MvPolynomial.C (u i) * HRecord i (HPoint v P) :=
        HPoint_apply_C u (HPoint v P)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [HPoint_apply_C v P]
        simp only [map_sum, derivation_C_mul, Finset.mul_sum]
  rw [hExpand a b, hExpand b a]
  have hSwap :
      (∑ j : Index, ∑ i : Index,
        MvPolynomial.C (b j) * (MvPolynomial.C (a i) * HRecord j (HRecord i P))) =
      ∑ i : Index, ∑ j : Index,
        MvPolynomial.C (b j) * (MvPolynomial.C (a i) * HRecord j (HRecord i P)) :=
    Finset.sum_comm
  rw [hSwap]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem curvature_vertical_sum (a b : Point) (P : RecordPolynomial) :
    VRecordCoefficient (pointRaisedPolynomialCurvature a b) P =
      ∑ i : Index, ∑ j : Index,
        (MvPolynomial.C (a i) * MvPolynomial.C (b j)) *
          VRecordCoefficient (raisedPolynomialCurvature i j) P := by
  have hD : VRecordCoefficient (pointRaisedPolynomialCurvature a b) =
      ∑ i : Index, ∑ j : Index,
        (MvPolynomial.C (a i) * MvPolynomial.C (b j) : RecordPolynomial) •
          VRecordCoefficient (raisedPolynomialCurvature i j) := by
    change coefficientVerticalLinear (∑ i : Index, ∑ j : Index,
      (MvPolynomial.C (a i) * MvPolynomial.C (b j) : RecordPolynomial) •
        raisedPolynomialCurvature i j) = _
    simp only [map_sum, map_smul]
    rfl
  have h := congrArg (fun D : Derivation ℂ RecordPolynomial RecordPolynomial => D P) hD
  simpa only [_root_.sum_apply, Derivation.smul_apply, smul_eq_mul] using h

/-- Constant general Point HH with the SAME POLYNOMIAL full curvature.
No Lambda=0 condition or homogeneous NativeCompatible replacement is used. -/
theorem HPoint_HPoint (a b : Point) (P : RecordPolynomial) :
    HPoint a (HPoint b P) - HPoint b (HPoint a P) =
      -VRecordCoefficient (pointRaisedPolynomialCurvature a b) P := by
  rw [HPoint_commutator_expand, curvature_vertical_sum]
  simp only [HRecord_HRecord, mul_neg, Finset.sum_neg_distrib]

/-- Same completed Weyl part, extended in precisely the same two arguments. -/
def pointRaisedWeylPolynomial (a b : Point) (c e : Index) : RecordPolynomial :=
  ∑ i : Index, ∑ j : Index, MvPolynomial.C (a i) * MvPolynomial.C (b j) *
    raisedWeylPolynomial i j c e

private theorem scalar_point_sum (a b : Point) (c e : Index) :
    (∑ i : Index, ∑ j : Index, a i * b j * ((1/3 : ℂ) *
      ((if e=i then 1 else 0) * metric j c - (if e=j then 1 else 0) * metric i c))) =
      (1/3 : ℂ) * (a e * (∑ j : Index, b j * metric j c) -
        b e * (∑ i : Index, a i * metric i c)) := by
  have hTerm (i j : Index) : a i * b j * ((1/3 : ℂ) *
      ((if e=i then 1 else 0) * metric j c - (if e=j then 1 else 0) * metric i c)) =
      (1/3 : ℂ) * ((if e=i then a i * b j * metric j c else 0) -
        (if e=j then a i * b j * metric i c else 0)) := by
    split_ifs <;> ring
  have hLeft : (∑ i : Index, ∑ j : Index,
      if e=i then a i * b j * metric j c else 0) =
      a e * (∑ j : Index, b j * metric j c) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hRight : (∑ i : Index, ∑ j : Index,
      if e=j then a i * b j * metric i c else 0) =
      b e * (∑ i : Index, a i * metric i c) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = (1/3 : ℂ) * ((∑ i : Index, ∑ j : Index,
        if e=i then a i * b j * metric j c else 0) -
      (∑ i : Index, ∑ j : Index,
        if e=j then a i * b j * metric i c else 0)) := by
      simp_rw [hTerm]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = _ := by rw [hLeft, hRight]

/-- The paper rank-zero R=W+Lambda/3 term, with general constant a,b.
The remaining c/e are the original basis input and raised output indices. -/
theorem pointRaisedPolynomialCurvature_eq_paper (a b : Point) (c e : Index) :
    pointRaisedPolynomialCurvature a b c e = pointRaisedWeylPolynomial a b c e +
      cosmologicalVariable * MvPolynomial.C ((1/3 : ℂ) *
        (a e * (∑ j : Index, b j * metric j c) - b e * (∑ i : Index, a i * metric i c))) := by
  have hScalar : (∑ i : Index, ∑ j : Index,
      MvPolynomial.C (a i) * MvPolynomial.C (b j) *
        (cosmologicalVariable * MvPolynomial.C ((1/3 : ℂ) *
          ((if e=i then 1 else 0) * metric j c - (if e=j then 1 else 0) * metric i c)))) =
      cosmologicalVariable * MvPolynomial.C
        (∑ i : Index, ∑ j : Index, a i * b j * ((1/3 : ℂ) *
          ((if e=i then 1 else 0) * metric j c - (if e=j then 1 else 0) * metric i c))) := by
    simp only [map_sum, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    _ = ∑ i : Index, ∑ j : Index,
        MvPolynomial.C (a i) * MvPolynomial.C (b j) * raisedPolynomialCurvature i j c e := by
      simp only [pointRaisedPolynomialCurvature, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = pointRaisedWeylPolynomial a b c e +
        ∑ i : Index, ∑ j : Index, MvPolynomial.C (a i) * MvPolynomial.C (b j) *
          (cosmologicalVariable * MvPolynomial.C ((1/3 : ℂ) *
            ((if e=i then 1 else 0) * metric j c - (if e=j then 1 else 0) * metric i c))) := by
      simp_rw [raisedPolynomialCurvature_eq_paper]
      simp only [pointRaisedWeylPolynomial, mul_add, Finset.sum_add_distrib]
    _ = pointRaisedWeylPolynomial a b c e + cosmologicalVariable * MvPolynomial.C
        (∑ i : Index, ∑ j : Index, a i * b j * ((1/3 : ℂ) *
          ((if e=i then 1 else 0) * metric j c - (if e=j then 1 else 0) * metric i c))) :=
      congrArg (fun p : RecordPolynomial => pointRaisedWeylPolynomial a b c e + p) hScalar
    _ = _ := by rw [scalar_point_sum]

end ProjectiveTwistorEinsteinGerms.OriginalRecordPointBrackets
