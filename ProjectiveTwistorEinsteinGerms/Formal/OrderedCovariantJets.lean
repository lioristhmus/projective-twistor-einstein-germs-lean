module

public import ProjectiveTwistorEinsteinGerms.Formal.OrderedTensorSlots
public import ProjectiveTwistorEinsteinGerms.Formal.ParallelTensor
public import ProjectiveTwistorEinsteinGerms.Formal.MetricCurvature

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOrderedCovariantJets

open FixedTangent FormalNormalMetric FormalMetricCurvature
open FormalRadialParallel FormalParallelTensor FormalOrderedTensorSlots
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

abbrev Tensor (R : Type*) (r : ℕ) := (Slots r → Index) → Series R

/-- Original ordered step: new head, all old derivative and curvature slots corrected. -/
def step (g : Metric R) {r : ℕ} (F : Tensor R r) : Tensor R (r + 1) := fun v =>
  covariantDerivative g F (v (Sum.inl 0)) (tail v)

theorem step_apply (g : Metric R) {r : ℕ} (F : Tensor R r)
    (v : Slots (r + 1) → Index) :
    step g F v = MvPowerSeries.pderiv (v (Sum.inl 0)) (F (tail v)) -
      ∑ s : Slots r, ∑ m : Index,
        christoffel g m (v (Sum.inl 0)) (tail v s) *
          F (Function.update (tail v) s m) := rfl

theorem step_reindex (g : Metric R) {r : ℕ} (F : Tensor R r) :
    step g F = fun v => covariantStep g F (fun s => v (slotEquiv r s)) := by
  funext v
  change covariantDerivative g F (v (Sum.inl 0)) (tail v) =
    covariantDerivative g F (v (Sum.inl 0))
      (fun s => v (slotEquiv r (Sum.inr s)))
  rw [slotEquiv_tail]

theorem pullback_reindex {σ τ : Type*}
    [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]
    (g : Metric R) (e : σ ≃ τ) (T : (σ → Index) → Series R) (v : τ → Index) :
    pullback g (fun w : τ → Index => T (fun s => w (e s))) v =
      pullback g T (fun s => v (e s)) :=
  transform_reindex e (componentFrame g) (fun w => FormalRadialization.radial (T w)) v

theorem pullback_ordered_step (g : Metric R) {r : ℕ} (F : Tensor R r)
    (a : Index) (v : Slots r → Index) :
    pullback g (step g F) (cons a v) =
      pullback g (covariantStep g F) (Sum.elim (fun _ : Unit => a) v) := by
  rw [step_reindex,pullback_reindex,cons_comp_slotEquiv]

theorem pullback_derivative_ordered (g : Metric R) (hGeo : GeodesicNormal g)
    {r : ℕ} (F : Tensor R r) (v : Slots r → Index) :
    PowerSeries.derivative (pullback g F v) =
      ∑ a : Index, velocity a * pullback g (step g F) (cons a v) := by
  simpa only [pullback_ordered_step] using
    (FormalParallelTensor.pullback_derivative g hGeo F v)

/-- Independent ordered jets are defined BEFORE any diagonal radial contraction. -/
def jet (g : Metric R) (T : Tensor R 0) : (r : ℕ) → Tensor R r
  | 0 => T
  | r + 1 => step g (jet g T r)

theorem jet_zero (g : Metric R) (T : Tensor R 0) : jet g T 0 = T := rfl

theorem jet_succ (g : Metric R) (T : Tensor R 0) (r : ℕ) :
    jet g T (r + 1) = step g (jet g T r) := rfl

def parallelJet (g : Metric R) (T : Tensor R 0) (r : ℕ)
    (v : Slots r → Index) : PowerSeries (Series R) :=
  pullback g (jet g T r) v

theorem parallelJet_derivative (g : Metric R) (hGeo : GeodesicNormal g)
    (T : Tensor R 0) (r : ℕ) (v : Slots r → Index) :
    PowerSeries.derivative (parallelJet g T r v) =
      ∑ a : Index, velocity a * parallelJet g T (r + 1) (cons a v) :=
  pullback_derivative_ordered g hGeo (jet g T r) v

theorem parallelJet_initial (g : Metric R) (T : Tensor R 0) (r : ℕ)
    (v : Slots r → Index) :
    PowerSeries.constantCoeff (parallelJet g T r v) =
      MvPowerSeries.C (MvPowerSeries.constantCoeff (jet g T r v)) :=
  pullback_initial g (jet g T r) v

/-- FULL actual lowered curvature, not the existing analytic Weyl initial field.
The sign is the accepted positive R(a,b)c in J''+R(J,X)X=0. -/
def fullCurvature (g : Metric R) : Tensor R 0 := fun v =>
  ∑ e : Index, g (v (Sum.inr 3)) e *
    curvature g (v (Sum.inr 0)) (v (Sum.inr 1)) (v (Sum.inr 2)) e

def curvatureJet (g : Metric R) (r : ℕ) : Tensor R r :=
  jet g (fullCurvature g) r

theorem curvatureJet_zero (g : Metric R) : curvatureJet g 0 = fullCurvature g := rfl

theorem curvatureJet_succ (g : Metric R) (r : ℕ) :
    curvatureJet g (r + 1) = step g (curvatureJet g r) := rfl

end ProjectiveTwistorEinsteinGerms.FormalOrderedCovariantJets
