module

public import ProjectiveTwistorEinsteinGerms.Analysis.JointPartials
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateCovariantJets

/-!
# Analyticity and actual first variation of all-slot native Weyl jets

The native operator is the existing metric connection with every derivative
and curvature slot. The product terms vanish by both background factors being
zero. The separate finite-wave specialization supplies actual analyticity and
background identities; it does not assume an Einstein solution or a frame.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.NativeJetVariation

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open JointPartials
open scoped BigOperators

theorem analyticAt_step (g inverse : ℂ → MetricField) {r : ℕ} (F : ℂ → Field r)
    {u : Joint} (hF : ∀ v, AnalyticAt ℂ (fun z : Joint => F z.1 z.2 v) u)
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) u)
    (v : Slots (r + 1) → Index) :
    AnalyticAt ℂ (fun z : Joint => step (g z.1) (inverse z.1) (F z.1) z.2 v) u := by
  change AnalyticAt ℂ (fun z : Joint =>
    coordinatePartial (v (.inl 0)) (fun y : Joint => F y.1 y.2 (tail v)) z -
      ∑ s : Slots r, ∑ m : Index,
        connection (g z.1) (inverse z.1) z.2 (v (.inl 0)) (tail v s) m *
          F z.1 z.2 (Function.update (tail v) s m)) u
  apply (analyticAt_coordinatePartial (hF (tail v)) (v (.inl 0))).fun_sub
  apply Finset.analyticAt_fun_sum
  intro s _
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (hΓ _ _ m).fun_mul (hF _)

theorem analyticAt_nativeJet (g inverse : ℂ → MetricField) {u : Joint}
    (hW : ∀ v, AnalyticAt ℂ
      (fun z : Joint => weylField (g z.1) (inverse z.1) z.2 v) u)
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) u)
    (r : ℕ) (v : Slots r → Index) :
    AnalyticAt ℂ (fun z : Joint => nativeJet (g z.1) (inverse z.1) r z.2 v) u := by
  induction r with
  | zero => exact hW v
  | succ r ih =>
      exact analyticAt_step g inverse (fun t => nativeJet (g t) (inverse t) r) ih hΓ v

theorem deriv_step_zero (g inverse : ℂ → MetricField) {r : ℕ} (F : ℂ → Field r)
    (x : Point) (hF : ∀ v, AnalyticAt ℂ (fun z : Joint => F z.1 z.2 v) (0, x))
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) (0, x))
    (hF0 : ∀ v, F 0 x v = 0)
    (hΓ0 : ∀ a b m, connection (g 0) (inverse 0) x a b m = 0)
    (v : Slots (r + 1) → Index) :
    deriv (fun t : ℂ => step (g t) (inverse t) (F t) x v) 0 =
      coordPartial (v (.inl 0)) (fun y => deriv (fun t : ℂ => F t y (tail v)) 0) x := by
  have hmain := ((analyticAt_coordinatePartial (hF (tail v)) (v (.inl 0))).comp
    (f := fun t : ℂ => (t, x)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  have hsum : HasDerivAt (fun t : ℂ => ∑ s : Slots r, ∑ m : Index,
      connection (g t) (inverse t) x (v (.inl 0)) (tail v s) m *
        F t x (Function.update (tail v) s m)) 0 0 := by
    have hp (s : Slots r) (m : Index) : HasDerivAt (fun t : ℂ =>
        connection (g t) (inverse t) x (v (.inl 0)) (tail v s) m *
          F t x (Function.update (tail v) s m)) 0 0 := by
      have ha := ((hΓ (v (.inl 0)) (tail v s) m).comp
        (f := fun t : ℂ => (t, x)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
      have hb := ((hF (Function.update (tail v) s m)).comp
        (f := fun t : ℂ => (t, x)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
      simpa only [Function.comp_apply, hF0, hΓ0, mul_zero, zero_mul, add_zero] using ha.fun_mul hb
    have hs (s : Slots r) := HasDerivAt.fun_sum (u := Finset.univ) (fun m _ => hp s m)
    simpa only [Finset.sum_const_zero] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => hs s)
  have hd := (hmain.fun_sub hsum).deriv
  simp only [sub_zero] at hd
  change deriv (fun t : ℂ => step (g t) (inverse t) (F t) x v) 0 =
    parameterPartial (coordinatePartial (v (.inl 0))
      (fun z : Joint => F z.1 z.2 (tail v))) (0, x) at hd
  rw [show parameterPartial (coordinatePartial (v (.inl 0))
      (fun z : Joint => F z.1 z.2 (tail v))) (0, x) =
    coordinatePartial (v (.inl 0)) (parameterPartial (fun z : Joint => F z.1 z.2 (tail v))) (0, x)
      from parameterPartial_orderedCoordinate [v (.inl 0)] (hF (tail v))] at hd
  exact hd

def partialJet (F : Field 0) : (r : ℕ) → Field r
  | 0 => F
  | r + 1 => partialStep (partialJet F r)

theorem deriv_nativeJet_zero (g inverse : ℂ → MetricField)
    (hW : ∀ x v, AnalyticAt ℂ
      (fun z : Joint => weylField (g z.1) (inverse z.1) z.2 v) (0, x))
    (hΓ : ∀ x a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) (0, x))
    (hW0 : ∀ x a b c d, WaveMetricGeometry.weyl (g 0) (inverse 0) x a b c d = 0)
    (hΓ0 : ∀ x a b m, connection (g 0) (inverse 0) x a b m = 0)
    (r : ℕ) (x : Point) (v : Slots r → Index) :
    deriv (fun t : ℂ => nativeJet (g t) (inverse t) r x v) 0 =
      partialJet (fun y w => deriv (fun t : ℂ => weylField (g t) (inverse t) y w) 0) r x v := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
      have hz := nativeJet_zero_of_weyl_zero (g 0) (inverse 0) hW0 r
      rw [show (fun t : ℂ => nativeJet (g t) (inverse t) (r + 1) x v) =
        (fun t : ℂ => step (g t) (inverse t) (nativeJet (g t) (inverse t) r) x v) from rfl]
      rw [deriv_step_zero g inverse _ x
        (analyticAt_nativeJet g inverse (hW x) (hΓ x) r) (hΓ x)
        (fun w => by rw [hz]; rfl) (hΓ0 x) v]
      change coordPartial (v (.inl 0))
        (fun y => deriv (fun t : ℂ => nativeJet (g t) (inverse t) r y (tail v)) 0) x = _
      simp only [ih]
      rfl

end ProjectiveTwistorEinsteinGerms.NativeJetVariation
