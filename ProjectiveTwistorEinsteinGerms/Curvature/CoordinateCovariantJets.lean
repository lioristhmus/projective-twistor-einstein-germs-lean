module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveWeyl

/-!
# Actual ordered covariant Weyl derivatives from the metric connection

Each step differentiates in the next outer slot and subtracts the actual
Christoffel insertion in every existing derivative and curvature slot. The
parameter-derivative interchange and moving orthonormal spin frame are not
assumed or concluded here. Inverse and regularity claims use their actual
previously constructed local domains separately.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CoordinateCovariantJets

open FixedTangent PlaneWaves CoordinateFields FiniteWaveGeometry
open scoped BigOperators

abbrev Slots (r : ℕ) := Fin r ⊕ Fin 4
abbrev Field (r : ℕ) := Point → (Slots r → Index) → ℂ

def tail {r : ℕ} (v : Slots (r + 1) → Index) : Slots r → Index :=
  Sum.elim (fun i => v (.inl i.succ)) (fun j => v (.inr j))

def step (g inverse : MetricField) {r : ℕ} (F : Field r) : Field (r + 1) := fun x v =>
  coordPartial (v (.inl 0)) (fun y => F y (tail v)) x -
    ∑ s : Slots r, ∑ m : Index,
      connection g inverse x (v (.inl 0)) (tail v s) m * F x (Function.update (tail v) s m)

def weylField (g inverse : MetricField) : Field 0 := fun x v =>
  WaveMetricGeometry.weyl g inverse x (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

def nativeJet (g inverse : MetricField) : (r : ℕ) → Field r
  | 0 => weylField g inverse
  | r + 1 => step g inverse (nativeJet g inverse r)

theorem nativeJet_zero (g inverse : MetricField) : nativeJet g inverse 0 = weylField g inverse := rfl

theorem nativeJet_succ (g inverse : MetricField) (r : ℕ) :
    nativeJet g inverse (r + 1) = step g inverse (nativeJet g inverse r) := rfl

theorem step_zero (g inverse : MetricField) (r : ℕ) : step g inverse (0 : Field r) = 0 := by
  funext x v
  simp [step, coordPartial]

theorem nativeJet_zero_of_weyl_zero (g inverse : MetricField)
    (h : ∀ x a b c d, WaveMetricGeometry.weyl g inverse x a b c d = 0) (r : ℕ) :
    nativeJet g inverse r = 0 := by
  induction r with
  | zero =>
      funext x v
      exact h x _ _ _ _
  | succ r ih =>
      rw [nativeJet_succ, ih]
      exact step_zero g inverse r

def partialStep {r : ℕ} (F : Field r) : Field (r + 1) := fun x v =>
  coordPartial (v (.inl 0)) (fun y => F y (tail v)) x

def coordinateJet (g inverse : MetricField) : (r : ℕ) → Field r
  | 0 => weylField g inverse
  | r + 1 => partialStep (coordinateJet g inverse r)

theorem step_of_zero_connection (g inverse : MetricField)
    (h : ∀ x a b m, connection g inverse x a b m = 0) {r : ℕ} (F : Field r) :
    step g inverse F = partialStep F := by
  funext x v
  simp only [step, partialStep, h, zero_mul, Finset.sum_const_zero, sub_zero]

theorem nativeJet_eq_coordinateJet_of_zero_connection (g inverse : MetricField)
    (h : ∀ x a b m, connection g inverse x a b m = 0) (r : ℕ) :
    nativeJet g inverse r = coordinateJet g inverse r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [nativeJet_succ, ih, step_of_zero_connection g inverse h]
      rfl

section FiniteBackground

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem finite_background_connection_zero (x : Point) (a b m : Index) :
    connection (metricField amplitude τ k p 0) (inverseField amplitude τ k p 0) x a b m = 0 := by
  have hf : metricFirst (metricField amplitude τ k p 0) x = 0 := by
    funext i c d
    rw [metricFirst_eq]
    simp [first]
  simp [connection, hf, CoordinateCurvature.lowerConnection, Matrix.mulVec, dotProduct]

theorem finite_background_weyl_zero (x : Point) (a b c d : Index) :
    WaveMetricGeometry.weyl (metricField amplitude τ k p 0) (inverseField amplitude τ k p 0) x a b c d = 0 := by
  simp [WaveMetricGeometry.weyl, FiniteWaveWeyl.curvature_zero, FiniteWaveWeyl.schouten_zero]

theorem finite_background_nativeJet_zero (r : ℕ) :
    nativeJet (metricField amplitude τ k p 0) (inverseField amplitude τ k p 0) r = 0 :=
  nativeJet_zero_of_weyl_zero _ _ (finite_background_weyl_zero amplitude τ k p) r

end FiniteBackground

end ProjectiveTwistorEinsteinGerms.CoordinateCovariantJets
