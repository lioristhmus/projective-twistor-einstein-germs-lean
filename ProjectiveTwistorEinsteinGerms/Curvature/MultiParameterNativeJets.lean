module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteNativeVariation

/-!
# Joint native-jet analyticity for the entire parameter space

The coordinate derivative is the original complex coordPartial. Parameters
range over any original complex normed space, not just one selected line.
The concrete finite-wave specialization supplies the same metric/inverse.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MultiParameterNativeJets

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets DirectionalDerivatives
open scoped BigOperators

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def coordinateDirection (i : Index) : P × Point := (0, Pi.single i 1)

def coordinatePartial (i : Index) (F : P × Point → ℂ) (u : P × Point) : ℂ :=
  coordPartial i (fun x => F (u.1, x)) u.2

theorem coordinateLine (u : P × Point) (i : Index) (t : ℂ) :
    u + t • coordinateDirection i = (u.1, shift u.2 i t) := by
  apply Prod.ext
  · simp only [coordinateDirection, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
  · funext j
    by_cases h : j = i
    · subst j
      simp [coordinateDirection, shift]
    · simp [coordinateDirection, shift, h]

theorem coordinatePartial_eq_directional {F : P × Point → ℂ} {u : P × Point}
    (h : AnalyticAt ℂ F u) (i : Index) :
    coordinatePartial i F u = directional (coordinateDirection i) F u := by
  have hd := line_deriv_eq_directional h (coordinateDirection i)
  simpa only [coordinateLine, coordinatePartial, coordPartial] using hd

theorem analyticAt_coordinatePartial {F : P × Point → ℂ} {u : P × Point}
    (h : AnalyticAt ℂ F u) (i : Index) : AnalyticAt ℂ (coordinatePartial i F) u :=
  (analyticAt_directional h (coordinateDirection i)).congr
    (h.eventually_analyticAt.mono (fun _ hy => (coordinatePartial_eq_directional hy i).symm))

theorem analyticAt_step (g inverse : P → MetricField) {r : ℕ} (F : P → Field r)
    {u : P × Point} (hF : ∀ v, AnalyticAt ℂ (fun z : P × Point => F z.1 z.2 v) u)
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : P × Point => connection (g z.1) (inverse z.1) z.2 a b m) u)
    (v : Slots (r + 1) → Index) :
    AnalyticAt ℂ (fun z : P × Point => step (g z.1) (inverse z.1) (F z.1) z.2 v) u := by
  change AnalyticAt ℂ (fun z : P × Point =>
    coordinatePartial (v (.inl 0)) (fun y : P × Point => F y.1 y.2 (tail v)) z -
      ∑ s : Slots r, ∑ m : Index,
        connection (g z.1) (inverse z.1) z.2 (v (.inl 0)) (tail v s) m *
          F z.1 z.2 (Function.update (tail v) s m)) u
  apply (analyticAt_coordinatePartial (hF (tail v)) (v (.inl 0))).fun_sub
  apply Finset.analyticAt_fun_sum
  intro s _
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (hΓ _ _ m).fun_mul (hF _)

theorem analyticAt_nativeJet (g inverse : P → MetricField) {u : P × Point}
    (hW : ∀ v, AnalyticAt ℂ
      (fun z : P × Point => weylField (g z.1) (inverse z.1) z.2 v) u)
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : P × Point => connection (g z.1) (inverse z.1) z.2 a b m) u)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun z : P × Point => nativeJet (g z.1) (inverse z.1) r z.2 v) u := by
  induction r with
  | zero => exact hW v
  | succ r ih => exact analyticAt_step g inverse (fun c => nativeJet (g c) (inverse c) r) ih hΓ v

theorem analyticAt_finite_nativeJet {ι : Type*} [Fintype ι]
    (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : FiniteWaveFamily.Joint ι) (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun z : FiniteWaveFamily.Joint ι => nativeJet
      (FiniteWaveGeometry.metricField amplitude τ k p z.1)
      (FiniteWaveGeometry.inverseField amplitude τ k p z.1) r z.2 v) u :=
  analyticAt_nativeJet _ _
    (fun w => FiniteWaveWeyl.analyticAt_weyl_joint amplitude τ k p u hu
      (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3)))
    (FiniteNativeVariation.analyticAt_connection_joint amplitude τ k p u hu) r v

end ProjectiveTwistorEinsteinGerms.MultiParameterNativeJets
