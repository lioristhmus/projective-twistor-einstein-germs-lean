module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMarkedMetricTaylor
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import ProjectiveTwistorEinsteinGerms.Formal.OrderedCovariantJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualMetricTaylorCurvature

open FixedTangent PlaneWaves ActualSpinTaylor Filter
open CoordinateFields CoordinateCurvature
open ActualMetricCovariantSlotCommutator
open ActualMarkedMetricTaylor (matrixTaylor matrixTaylor_symmetric)
open scoped BigOperators Topology

theorem taylor_div_const (f : Point → ℂ) (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    taylor (fun x => f x / c) hf.div_const = taylor f hf * MvPowerSeries.C c⁻¹ := by
  calc
    _ = taylor (f * (fun _ : Point => c⁻¹)) (hf.mul analyticAt_const) :=
      taylor_germ_eq _ _ hf.div_const (hf.mul analyticAt_const)
        (Filter.Eventually.of_forall (fun x => div_eq_mul_inv (f x) c))
    _ = _ := by
      rw [taylor_mul f (fun _ : Point => c⁻¹) hf analyticAt_const, taylor_constant]

theorem analytic_lower (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (b c n : Index) :
    AnalyticAt ℂ (fun x => lowerConnection (metricFirst g x) b c n) 0 :=
  (((analytic_coordPartial (fun x => g x c n) (hg c n) b).fun_add
    (analytic_coordPartial (fun x => g x b n) (hg b n) c)).fun_sub
    (analytic_coordPartial (fun x => g x b c) (hg b c) n)).div_const

theorem taylor_lower (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (b c n : Index) :
    taylor (fun x => lowerConnection (metricFirst g x) b c n) (analytic_lower g hg b c n) =
      FormalNormalMetric.christoffelLower (matrixTaylor g hg) n b c := by
  let A := coordPartial b (fun x => g x c n)
  let B := coordPartial c (fun x => g x b n)
  let D := coordPartial n (fun x => g x b c)
  have hA := analytic_coordPartial (fun x => g x c n) (hg c n) b
  have hB := analytic_coordPartial (fun x => g x b n) (hg b n) c
  have hD := analytic_coordPartial (fun x => g x b c) (hg b c) n
  have h := taylor_div_const (A + B - D) ((hA.add hB).sub hD) 2
  rw [taylor_sub (A + B) D (hA.add hB) hD, taylor_add A B hA hB,
    taylor_coordPartial (fun x => g x c n) (hg c n) b,
    taylor_coordPartial (fun x => g x b n) (hg b n) c,
    taylor_coordPartial (fun x => g x b c) (hg b c) n] at h
  have hsym := matrixTaylor_symmetric g hg hs
  have hseries : (MvPowerSeries.pderiv b (matrixTaylor g hg c n) +
      MvPowerSeries.pderiv c (matrixTaylor g hg b n) -
      MvPowerSeries.pderiv n (matrixTaylor g hg b c)) * MvPowerSeries.C (2 : ℂ)⁻¹ =
      FormalNormalMetric.christoffelLower (matrixTaylor g hg) n b c := by
    rw [hsym c n, hsym b n]
    unfold FormalNormalMetric.christoffelLower FormalNormalMetric.half
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
    ring
  exact h.trans hseries

theorem taylor_inverse_entry (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0) (i j : Index) :
    taylor (fun x => ordinaryMetricInverse g x i j)
        (AnalyticMatrixInverse.analyticAt_inverse_component g hg hd i j) =
      FormalNormalMetric.inverse (matrixTaylor g hg) i j := by
  exact congrArg (fun M : Matrix Index Index Series => M i j)
    (ActualMarkedMetricTaylor.matrixTaylor_inverse g hg hd)

theorem taylor_connection (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (b c m : Index) :
    taylor (fun x => connection g (ordinaryMetricInverse g) x b c m)
        (analyticAt_connection g 0 hg hd b c m) =
      FormalNormalMetric.christoffel (matrixTaylor g hg) m b c := by
  let I := fun n x => ordinaryMetricInverse g x m n
  let L := fun n x => lowerConnection (metricFirst g x) b c n
  have hI := fun n => AnalyticMatrixInverse.analyticAt_inverse_component g hg hd m n
  have hL := fun n => analytic_lower g hg b c n
  have h := taylor_finset_sum Finset.univ (fun n => I n * L n) (fun n => (hI n).mul (hL n))
  have hsum : (∑ n : Index, taylor (I n * L n) ((hI n).mul (hL n))) =
      ∑ n : Index, FormalNormalMetric.inverse (matrixTaylor g hg) m n *
        FormalNormalMetric.christoffelLower (matrixTaylor g hg) n b c := by
    apply Finset.sum_congr rfl
    intro n _
    rw [taylor_mul (I n) (L n) (hI n) (hL n),
      taylor_inverse_entry g hg hd m n, taylor_lower g hg hs b c n]
  exact h.trans hsum

theorem analytic_raised (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    (a b c m : Index) :
    AnalyticAt ℂ (fun x => raisedCurvature g (ordinaryMetricInverse g) x a b c m) 0 := by
  unfold raisedCurvature
  apply ((analytic_coordPartial _ (analyticAt_connection g 0 hg hd b c m) a).fun_sub
    (analytic_coordPartial _ (analyticAt_connection g 0 hg hd a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact ((analyticAt_connection g 0 hg hd a n m).fun_mul
    (analyticAt_connection g 0 hg hd b c n)).fun_sub
      ((analyticAt_connection g 0 hg hd b n m).fun_mul
        (analyticAt_connection g 0 hg hd a c n))

theorem taylor_raised (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (a b c m : Index) :
    taylor (fun x => raisedCurvature g (ordinaryMetricInverse g) x a b c m)
        (analytic_raised g hg hd a b c m) =
      FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m := by
  let Γ := fun a b c x => connection g (ordinaryMetricInverse g) x a b c
  have hΓ := fun a b c => analyticAt_connection g 0 hg hd a b c
  let Q := fun n => Γ a n m * Γ b c n - Γ b n m * Γ a c n
  have hQ := fun n => ((hΓ a n m).mul (hΓ b c n)).sub ((hΓ b n m).mul (hΓ a c n))
  have hsum : AnalyticAt ℂ (fun x => ∑ n : Index, Q n x) 0 :=
    Finset.univ.analyticAt_fun_sum (fun n _ => hQ n)
  have hsumT : taylor (fun x => ∑ n : Index, Q n x) hsum =
      ∑ n : Index, (FormalNormalMetric.christoffel (matrixTaylor g hg) m a n *
        FormalNormalMetric.christoffel (matrixTaylor g hg) n b c -
        FormalNormalMetric.christoffel (matrixTaylor g hg) m b n *
        FormalNormalMetric.christoffel (matrixTaylor g hg) n a c) := by
    rw [taylor_finset_sum Finset.univ Q hQ]
    apply Finset.sum_congr rfl
    intro n _
    rw [taylor_sub (Γ a n m * Γ b c n) (Γ b n m * Γ a c n)
        ((hΓ a n m).mul (hΓ b c n)) ((hΓ b n m).mul (hΓ a c n)),
      taylor_mul (Γ a n m) (Γ b c n) (hΓ a n m) (hΓ b c n),
      taylor_mul (Γ b n m) (Γ a c n) (hΓ b n m) (hΓ a c n),
      taylor_connection g hg hd hs a n m, taylor_connection g hg hd hs b c n,
      taylor_connection g hg hd hs b n m, taylor_connection g hg hd hs a c n]
  have hA := analytic_coordPartial (Γ b c m) (hΓ b c m) a
  have hB := analytic_coordPartial (Γ a c m) (hΓ a c m) b
  change taylor (coordPartial a (Γ b c m) - coordPartial b (Γ a c m) +
    (fun x => ∑ n : Index, Q n x)) _ = _
  rw [taylor_add _ _ (hA.sub hB) hsum,
    taylor_sub _ _ hA hB, taylor_coordPartial (Γ b c m) (hΓ b c m) a,
    taylor_coordPartial (Γ a c m) (hΓ a c m) b, hsumT,
    taylor_connection g hg hd hs b c m, taylor_connection g hg hd hs a c m]
  rfl

theorem taylor_curvature (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) (a b c d : Index) :
    taylor (fun x => curvature g (ordinaryMetricInverse g) x a b c d)
        (ActualFullRiemannJets.analyticAt_curvature g 0 hg hd a b c d) =
      ∑ m : Index, matrixTaylor g hg d m *
        FormalMetricCurvature.curvature (matrixTaylor g hg) a b c m := by
  have h := taylor_finset_sum Finset.univ
    (fun m => (fun x => g x d m) * (fun x => raisedCurvature g (ordinaryMetricInverse g) x a b c m))
    (fun m => (hg d m).mul (analytic_raised g hg hd a b c m))
  apply h.trans
  apply Finset.sum_congr rfl
  intro m _
  rw [taylor_mul _ _ (hg d m) (analytic_raised g hg hd a b c m), taylor_raised g hg hd hs a b c m]
  rfl

def fieldTaylor {r : ℕ} (F : CoordinateCovariantJets.Field r)
    (hF : ∀ v, AnalyticAt ℂ (fun x => F x v) 0) : FormalOrderedCovariantJets.Tensor ℂ r :=
  fun v => taylor (fun x => F x v) (hF v)

theorem analytic_step (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    {r : ℕ} (F : CoordinateCovariantJets.Field r)
    (hF : ∀ v, AnalyticAt ℂ (fun x => F x v) 0)
    (v : CoordinateCovariantJets.Slots (r + 1) → Index) :
    AnalyticAt ℂ (fun x => CoordinateCovariantJets.step g (ordinaryMetricInverse g) F x v) 0 := by
  unfold CoordinateCovariantJets.step
  apply (analytic_coordPartial _ (hF (CoordinateCovariantJets.tail v)) (v (.inl 0))).fun_sub
  apply Finset.analyticAt_fun_sum
  intro s _
  apply Finset.analyticAt_fun_sum
  intro m _
  exact (analyticAt_connection g 0 hg hd _ _ m).fun_mul (hF _)

theorem taylor_step (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    {r : ℕ} (F : CoordinateCovariantJets.Field r)
    (hF : ∀ v, AnalyticAt ℂ (fun x => F x v) 0)
    (v : CoordinateCovariantJets.Slots (r + 1) → Index) :
    taylor (fun x => CoordinateCovariantJets.step g (ordinaryMetricInverse g) F x v)
        (analytic_step g hg hd F hF v) =
      FormalOrderedCovariantJets.step (matrixTaylor g hg) (fieldTaylor F hF) v := by
  let u := CoordinateCovariantJets.tail v
  let a := v (.inl 0)
  let P := fun s m x => connection g (ordinaryMetricInverse g) x a (u s) m *
    F x (Function.update u s m)
  have hP := fun s m => (analyticAt_connection g 0 hg hd a (u s) m).mul (hF (Function.update u s m))
  have hsum : AnalyticAt ℂ (fun x => ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index, P s m x) 0 :=
    Finset.univ.analyticAt_fun_sum (fun s _ => Finset.univ.analyticAt_fun_sum (fun m _ => hP s m))
  have hsumT : taylor (fun x => ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index, P s m x) hsum =
      ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        FormalNormalMetric.christoffel (matrixTaylor g hg) m a (u s) *
          fieldTaylor F hF (Function.update u s m) := by
    rw [taylor_finset_sum Finset.univ (fun s x => ∑ m : Index, P s m x)
      (fun s => Finset.univ.analyticAt_fun_sum (fun m _ => hP s m))]
    apply Finset.sum_congr rfl
    intro s _
    rw [taylor_finset_sum Finset.univ (P s) (hP s)]
    apply Finset.sum_congr rfl
    intro m _
    have hmul := taylor_mul (fun x => connection g (ordinaryMetricInverse g) x a (u s) m)
      (fun x => F x (Function.update u s m))
      (analyticAt_connection g 0 hg hd a (u s) m) (hF (Function.update u s m))
    rw [taylor_connection g hg hd hs a (u s) m] at hmul
    exact hmul
  change taylor (coordPartial a (fun x => F x u) -
    (fun x => ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index, P s m x)) _ = _
  rw [taylor_sub _ _ (analytic_coordPartial _ (hF u) a) hsum,
    taylor_coordPartial _ (hF u) a, hsumT]
  rfl

/-- FULL Riemann and every ordered derivative slot of the SAME actual metric. -/
theorem taylor_riemannJet (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) (hd : (g 0).det ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (r : ℕ) (v : CoordinateCovariantJets.Slots r → Index) :
    taylor (fun x => ActualFullRiemannJets.riemannJet g r x v)
        (ActualFullRiemannJets.analyticAt_riemannJet g 0 hg hd r v) =
      FormalOrderedCovariantJets.curvatureJet (matrixTaylor g hg) r v := by
  induction r with
  | zero =>
      exact taylor_curvature g hg hd hs (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | succ r ih =>
      have hF : fieldTaylor (ActualFullRiemannJets.riemannJet g r)
          (fun w => ActualFullRiemannJets.analyticAt_riemannJet g 0 hg hd r w) =
          FormalOrderedCovariantJets.curvatureJet (matrixTaylor g hg) r := by
        funext w
        exact ih w
      exact (taylor_step g hg hd hs (ActualFullRiemannJets.riemannJet g r)
        (fun w => ActualFullRiemannJets.analyticAt_riemannJet g 0 hg hd r w) v).trans
          (congrArg (fun T => FormalOrderedCovariantJets.step (matrixTaylor g hg) T v) hF)

end ProjectiveTwistorEinsteinGerms.ActualMetricTaylorCurvature
