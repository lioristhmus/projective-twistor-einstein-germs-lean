module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_projective_infinity_tractor_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Proof of Proposition I.3 (Part B) (`S_i_3_projective_infinity_tractor_equivalence_v1_v1`)

Reuses already-closed cards `T_5_4_normal_tractor_prolongation_v1`,
`T_5_7_d78_projective_jet_and_root_v1`, `T_5_7_calibrated_affine_equivalence_v1`, and
`T_4_2_b_ray_object_exists` to prove:
1. Forward equivalence (`I2IsAdmittedProjectiveInfinity` / `IsCalibratedAffineObject` → calibrated
   nonvanishing parallel normal tractor of norm `-Λ/3` and D.8 optical square root);
2. Converse equivalence (`I3IsCalibratedParallelNormalTractor` → prolongation identity, almost-Einstein
   equation, Einstein `g_E = σ⁻² g_aux`, admitted calibrated affine object preserving `(e0, beta0)`,
   bidirectional round-trip comparisons, and `e0 = ±1` sign distinction);
3. Null-direction constancy implies full parallelism (`normalTractorD`);
4. Flat normalization test `σ_C(x) = 1 + C η(x, x)` and `JetAlgebra 1` first-order test;
5. Finite-jet Vandermonde projective fiber gluing over commutative rings and `JetAlgebra k`;
6. Naturality under `IsRootedOpPhysicalComparisonV1` and trivial action of `OpNormalizedCompIsoV2`
   on `𝒰₁` and classical infinity germ data while retaining the full spin lift.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse analyticAt_connection connection_torsion_free)
open ActualCoordinateCalculus
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped Topology BigOperators Matrix

/-! ### Section 0: Small Matrix, Tractor, and Calculus Helpers -/

private theorem i3b_trVec_zero (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 0 = σ := rfl

private theorem i3b_trVec_five (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 5 = ρ := by
  simp [trVec]

private theorem i3b_trMu_trVec (σ : ℂ) (μ : Point) (ρ : ℂ) : trMu (trVec σ μ ρ) = μ := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

private theorem i3b_trVec_eta (u : Fin 6 → ℂ) : trVec (u 0) (trMu u) (u 5) = u := by
  funext l
  fin_cases l <;> rfl

private theorem i3b_card_index : (∑ _ : Index, (1 : ℂ)) = 4 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  norm_num

private theorem i3b_det_fixedMetric : FixedTangent.metric.det = 1 := by
  let e : Index ≃ Fin 4 :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun k => (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
      left_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  rw [← Matrix.det_reindex_self e FixedTangent.metric]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove, Matrix.reindex_apply, e, FixedTangent.metric, FixedTangent.epsilonLower]
  norm_num

private theorem i3b_det_fixedMetric_ne_zero : FixedTangent.metric.det ≠ 0 := by
  rw [i3b_det_fixedMetric]
  exact one_ne_zero

private theorem i3b_det_flatMetric_ne_zero (x : Point) : (i3FlatMetric x).det ≠ 0 :=
  i3b_det_fixedMetric_ne_zero

private theorem i3b_metricPair_single_left (M : Matrix Index Index ℂ) (a : Index) (v : Point) :
    metricPair M (Pi.single a 1) v = (M.mulVec v) a := by
  unfold metricPair dotProduct
  rw [Finset.sum_eq_single a]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem i3b_mulVec_single (M : Matrix Index Index ℂ) (a b : Index) :
    (M.mulVec (Pi.single b 1)) a = M a b := by
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single b]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro h; exact absurd (Finset.mem_univ b) h

private theorem i3b_mul_inv_entry {g : Matrix Index Index ℂ} (hdet : g.det ≠ 0) (a b : Index) :
    (∑ m : Index, g a m * g⁻¹ m b) = (1 : Matrix Index Index ℂ) a b := by
  have h := congrArg (fun M : Matrix Index Index ℂ => M a b)
    (Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.2 hdet))
  simpa only [Matrix.mul_apply] using h

private theorem i3b_inv_mul_entry {g : Matrix Index Index ℂ} (hdet : g.det ≠ 0) (a b : Index) :
    (∑ m : Index, g⁻¹ a m * g m b) = (1 : Matrix Index Index ℂ) a b := by
  have h := congrArg (fun M : Matrix Index Index ℂ => M a b)
    (Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.2 hdet))
  simpa only [Matrix.mul_apply] using h

private theorem i3b_metricFirst_congr {g1 g2 : MetricField} {x : Point}
    (he : g1 =ᶠ[𝓝 x] g2) (a b c : Index) :
    metricFirst g1 x a b c = metricFirst g2 x a b c :=
  coordPartial_congr (he.mono fun _ hy => congrArg (fun M : Matrix Index Index ℂ => M b c) hy) a

private theorem i3b_connection_congr {g1 g2 : MetricField} {x : Point}
    (he : g1 =ᶠ[𝓝 x] g2) (b c m : Index) :
    connection g1 (ordinaryMetricInverse g1) x b c m =
      connection g2 (ordinaryMetricInverse g2) x b c m := by
  have h0 : g1 x = g2 x := he.self_of_nhds
  unfold connection ordinaryMetricInverse Matrix.mulVec dotProduct
  rw [h0]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  unfold lowerConnection
  dsimp only
  rw [i3b_metricFirst_congr he b c n, i3b_metricFirst_congr he c b n, i3b_metricFirst_congr he n b c]

private theorem i3b_generationRicci_congr {g1 g2 : MetricField} {x : Point}
    (he : g1 =ᶠ[𝓝 x] g2) (b c : Index) :
    generationRicci g1 x b c = generationRicci g2 x b c := by
  have h0 : g1 x = g2 x := he.self_of_nhds
  have hinv0 : ordinaryMetricInverse g1 x = ordinaryMetricInverse g2 x := by
    simp [ordinaryMetricInverse, h0]
  have hev : ∀ᶠ y in 𝓝 x, g1 =ᶠ[𝓝 y] g2 := eventually_eventually_nhds.2 he
  unfold generationRicci WaveMetricGeometry.ricci curvature raisedCurvature
  rw [hinv0, h0]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have hpa : coordPartial a (fun y => connection g1 (ordinaryMetricInverse g1) y b c m) x =
      coordPartial a (fun y => connection g2 (ordinaryMetricInverse g2) y b c m) x :=
    coordPartial_congr (hev.mono fun _ hy => i3b_connection_congr hy b c m) a
  have hpb : coordPartial b (fun y => connection g1 (ordinaryMetricInverse g1) y a c m) x =
      coordPartial b (fun y => connection g2 (ordinaryMetricInverse g2) y a c m) x :=
    coordPartial_congr (hev.mono fun _ hy => i3b_connection_congr hy a c m) b
  rw [hpa, hpb]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [i3b_connection_congr he a n m, i3b_connection_congr he b c n,
    i3b_connection_congr he b n m, i3b_connection_congr he a c n]

private theorem i3b_generationTraceFreeSchouten_congr {g1 g2 : MetricField} {x : Point}
    (he : g1 =ᶠ[𝓝 x] g2) (a b : Index) :
    generationTraceFreeSchouten g1 x a b = generationTraceFreeSchouten g2 x a b := by
  have hsum : (∑ p : Index, ∑ q : Index, (g1 x)⁻¹ p q * generationRicci g1 x p q) =
      ∑ p : Index, ∑ q : Index, (g2 x)⁻¹ p q * generationRicci g2 x p q := by
    rw [he.self_of_nhds]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [i3b_generationRicci_congr he p q]
  unfold generationTraceFreeSchouten generationEinsteinTrace ordinaryMetricInverse
  rw [hsum, he.self_of_nhds, i3b_generationRicci_congr he a b]

private theorem i3b_traceFreeSchouten_zero_of_einstein (g : MetricField) (Λ : ℂ) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i)
    (hric : ∀ a b, generationRicci g x a b = Λ * g x a b) (a b : Index) :
    generationTraceFreeSchouten g x a b = 0 := by
  have htr : generationEinsteinTrace g x = Λ := by
    unfold generationEinsteinTrace ordinaryMetricInverse
    have hsum : (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * generationRicci g x p q) = 4 * Λ := by
      calc (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * generationRicci g x p q)
          = ∑ p : Index, ∑ q : Index, Λ * ((g x)⁻¹ p q * g x q p) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [hric p q, hsym p q]; ring
        _ = Λ * ∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * g x q p := by
            simp_rw [← Finset.mul_sum]
        _ = Λ * ∑ p : Index, (1 : Matrix Index Index ℂ) p p := by
            congr 1
            refine Finset.sum_congr rfl fun p _ => i3b_inv_mul_entry hdet p p
        _ = 4 * Λ := by
            simp only [Matrix.one_apply_eq]
            rw [i3b_card_index]; ring
    rw [hsum]; ring
  unfold generationTraceFreeSchouten
  rw [hric a b, htr, sub_self, zero_div]

private theorem i3b_normalGradient_eq (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hσ : DifferentiableAt ℂ σ x) (m : Index) :
    normalGradient g σ x m = ∑ b : Index, (g x)⁻¹ m b * coordPartial b σ x := by
  simp only [normalGradient, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => by rw [coordPartial_eq_fderiv σ x hσ b]

private theorem i3b_analyticAt_normalGradient (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) (m : Index) :
    AnalyticAt ℂ (fun y => normalGradient g σ y m) x := by
  have hev : (fun y => normalGradient g σ y m) =ᶠ[𝓝 x]
      fun y => ∑ b : Index, (g y)⁻¹ m b * coordPartial b σ y :=
    hσ.eventually_analyticAt.mono fun y hy => i3b_normalGradient_eq g σ y hy.differentiableAt m
  exact (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m b).fun_mul
      (analytic_coordPartial_at σ x hσ b)).congr hev.symm

private theorem i3b_analyticAt_normalSchouten (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y => normalSchouten g y b c) x := by
  have hinv := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hconn := fun p q m => analyticAt_connection g x hg hdet p q m
  have hrc : ∀ a p q m,
      AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y a p q m) x := fun a p q m =>
    ((analytic_coordPartial_at _ x (hconn p q m) a).fun_sub
      (analytic_coordPartial_at _ x (hconn a q m) p)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hconn a n m).fun_mul (hconn p q n)).fun_sub ((hconn p n m).fun_mul (hconn a q n)))
  have hcurv : ∀ a p q d,
      AnalyticAt ℂ (fun y => curvature g (ordinaryMetricInverse g) y a p q d) x := fun a p q d =>
    Finset.analyticAt_fun_sum Finset.univ fun m _ => (hg d m).fun_mul (hrc a p q m)
  have hric : ∀ p q,
      AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y p q) x := fun p q =>
    Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ => (hinv a d).fun_mul (hcurv a p q d)
  have hscal : AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y) x :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ => (hinv p q).fun_mul (hric p q)
  exact ((hric b c).fun_sub ((hscal.div_const).fun_mul (hg b c))).div_const

private theorem i3b_analyticAt_normalSchoutenTrace (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) :
    AnalyticAt ℂ (normalSchoutenTrace g) x := by
  unfold normalSchoutenTrace normalSchoutenSharp
  refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
  change AnalyticAt ℂ (fun y => ∑ k : Index, (g y)⁻¹ i k * normalSchouten g y k i) x
  exact Finset.analyticAt_fun_sum Finset.univ fun k _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i k).fun_mul
      (i3b_analyticAt_normalSchouten g x hg hdet k i)

private theorem i3b_analyticAt_normalLaplacian (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) :
    AnalyticAt ℂ (normalLaplacian g σ) x := by
  have hμ := fun m => i3b_analyticAt_normalGradient g σ x hg hdet hσ m
  have hμ_vec : AnalyticAt ℂ (normalGradient g σ) x := AnalyticAt.pi hμ
  have hev : normalLaplacian g σ =ᶠ[𝓝 x]
      fun y => ∑ i : Index, (coordPartial i (fun z => normalGradient g σ z i) y +
        ∑ b : Index, connection g (ordinaryMetricInverse g) y i b i * normalGradient g σ y b) := by
    filter_upwards [hμ_vec.eventually_analyticAt] with y hy
    unfold normalLaplacian normalCovariantDerivative christoffelAction
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderiv ℂ (normalGradient g σ) y (Pi.single i 1) i + _ = _
    rw [← coordPartial_component (normalGradient g σ) y hy.differentiableAt i i]
    congr 1
    refine Eq.trans (Finset.sum_eq_single i ?_ ?_) ?_
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Pi.single_eq_of_ne hai]
    · intro hm; exact absurd (Finset.mem_univ i) hm
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp
  exact (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    (analytic_coordPartial_at _ x (hμ i) i).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (analyticAt_connection g x hg hdet i b i).fun_mul (hμ b))).congr hev.symm

private theorem i3b_analyticAt_normalProlongationI (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) :
    AnalyticAt ℂ (normalProlongationI g σ) x := by
  have hμ := fun m => i3b_analyticAt_normalGradient g σ x hg hdet hσ m
  have hρ : AnalyticAt ℂ (normalProlongationRho g σ) x :=
    (((i3b_analyticAt_normalLaplacian g σ x hg hdet hσ).fun_add
      ((i3b_analyticAt_normalSchoutenTrace g x hg hdet).fun_mul hσ)).fun_neg).div_const
  apply AnalyticAt.pi
  intro l
  fin_cases l
  · simpa [normalProlongationI, trVec] using hσ
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (0, 0)
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (0, 1)
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (1, 0)
  · simpa [normalProlongationI, trVec, trUnIdx] using hμ (1, 1)
  · simpa [normalProlongationI, trVec] using hρ

private theorem i3b_metric_compat (g : MetricField) (x : Point) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c : Index) :
    metricFirst g x a b c =
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * g x m c) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x b m) := by
  have hsx : ∀ i j, g x i j = g x j i := hsym.self_of_nhds
  have hgi : g x * ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet)
  have h1 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * g x m c) =
      lowerConnection (metricFirst g x) a b c := by
    rw [← CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hgi a b c]
    refine Finset.sum_congr rfl fun m _ => by rw [hsx c m]; ring
  have h2 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x b m) =
      lowerConnection (metricFirst g x) a c b := by
    rw [← CoordinateFields.lower_connection g (ordinaryMetricInverse g) x hgi a c b]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hmf : ∀ i p q, metricFirst g x i p q = metricFirst g x i q p := fun i p q =>
    coordPartial_congr (hsym.mono fun _ hy => hy p q) i
  rw [h1, h2]
  unfold lowerConnection
  rw [hmf a c b]
  ring

private theorem i3b_lower_grad_covDeriv (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    (∑ m : Index, g x b m * normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m) =
      normalHessian g σ x a b := by
  have hμA := fun m => i3b_analyticAt_normalGradient g σ x hg hdet hσ m
  have hμ_diff : DifferentiableAt ℂ (normalGradient g σ) x := (AnalyticAt.pi hμA).differentiableAt
  have hpair_ev : ∀ c : Index, (fun y => ∑ m : Index, g y c m * normalGradient g σ y m) =ᶠ[𝓝 x]
      coordPartial c σ := by
    intro c
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hdet_ev, hσ.eventually_analyticAt] with y hyd hyσ
    simp_rw [i3b_normalGradient_eq g σ y hyσ.differentiableAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ d : Index, ∑ m : Index, g y c m * ((g y)⁻¹ m d * coordPartial d σ y)
        = ∑ d : Index, (∑ m : Index, g y c m * (g y)⁻¹ m d) * coordPartial d σ y :=
          Finset.sum_congr rfl fun d _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = coordPartial c σ y := by
          simp_rw [i3b_mul_inv_entry hyd, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          simp
  have hpd_pair : coordPartial a (coordPartial b σ) x =
      (∑ m : Index, metricFirst g x a b m * normalGradient g σ x m) +
      (∑ m : Index, g x b m * coordPartial a (fun y => normalGradient g σ y m) x) := by
    rw [← coordPartial_congr (hpair_ev b) a,
      coordPartial_finset_sum Finset.univ _ x
        (fun m _ => (hg b m).differentiableAt.fun_mul (hμA m).differentiableAt) a,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ =>
      coordPartial_mul (fun y => g y b m) (fun y => normalGradient g σ y m) x
        (hg b m).differentiableAt (hμA m).differentiableAt a
  have hcov : ∀ m : Index,
      normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m =
      coordPartial a (fun y => normalGradient g σ y m) x +
      ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n := by
    intro m
    change fderiv ℂ (normalGradient g σ) x (Pi.single a 1) m +
      christoffelAction g x (Pi.single a 1) (normalGradient g σ x) m = _
    rw [← coordPartial_component (normalGradient g σ) x hμ_diff a m]
    congr 1
    unfold christoffelAction
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hra; simp [Pi.single_eq_of_ne hra]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  simp_rw [hcov, mul_add, Finset.sum_add_distrib]
  have hmc : ∀ m, metricFirst g x a b m =
      (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * g x p m) +
      (∑ p : Index, connection g (ordinaryMetricInverse g) x a m p * g x b p) :=
    fun m => i3b_metric_compat g x hdet hsym a b m
  have hsum_mc : (∑ m : Index, metricFirst g x a b m * normalGradient g σ x m) =
      (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * coordPartial p σ x) +
      (∑ m : Index, g x b m *
        ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n) := by
    have h1 : ∀ m, metricFirst g x a b m * normalGradient g σ x m =
        (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p *
          (g x p m * normalGradient g σ x m)) +
        (∑ p : Index, g x b p *
          (connection g (ordinaryMetricInverse g) x a m p * normalGradient g σ x m)) := by
      intro m
      rw [hmc m, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact (hpair_ev p).self_of_nhds
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
  unfold normalHessian
  linear_combination -hpd_pair - hsum_mc

private theorem i3b_normalHessian_symm (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    normalHessian g σ x a b = normalHessian g σ x b a := by
  unfold normalHessian
  rw [coordPartial_commute σ x hσ a b]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [connection_torsion_free g x hsym a b m]

/-! ### Section 3 Helper: Null Vectors Span `ℂ⁴` -/

private theorem i3b_metricPair_add_left (M : Matrix Index Index ℂ) (u v w : Point) :
    metricPair M (u + v) w = metricPair M u w + metricPair M v w := by
  simp [metricPair, dotProduct, add_mul, Finset.sum_add_distrib]

private theorem i3b_metricPair_add_right (M : Matrix Index Index ℂ) (u v w : Point) :
    metricPair M u (v + w) = metricPair M u v + metricPair M u w := by
  simp [metricPair, Matrix.mulVec_add, dotProduct, mul_add, Finset.sum_add_distrib]

private theorem i3b_metricPair_smul_left (M : Matrix Index Index ℂ) (c : ℂ) (u v : Point) :
    metricPair M (c • u) v = c * metricPair M u v := by
  simp [metricPair, dotProduct, mul_assoc, Finset.mul_sum]

private theorem i3b_metricPair_smul_right (M : Matrix Index Index ℂ) (c : ℂ) (u v : Point) :
    metricPair M u (c • v) = c * metricPair M u v := by
  simp [metricPair, Matrix.mulVec_smul, dotProduct, mul_left_comm, Finset.mul_sum]

private theorem i3b_metricPair_symm (M : Matrix Index Index ℂ)
    (hM : ∀ a b, M a b = M b a) (u v : Point) :
    metricPair M u v = metricPair M v u := by
  simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hM a b]; ring

private theorem i3b_null_span_zero (M : Matrix Index Index ℂ) (L : Point →ₗ[ℂ] (Fin 6 → ℂ))
    (hM : ∀ a b : Index, M a b = M b a) (hdet : M.det ≠ 0)
    (hnull : ∀ v : Point, metricPair M v v = 0 → L v = 0) (u : Point) :
    L u = 0 := by
  by_cases hu : metricPair M u u = 0
  · exact hnull u hu
  · have hexw : ∃ w : Point, metricPair M u w = 0 ∧ metricPair M w w ≠ 0 := by
      by_contra hno
      push Not at hno
      have horth_zero : ∀ w₁ w₂ : Point, metricPair M u w₁ = 0 → metricPair M u w₂ = 0 →
          metricPair M w₁ w₂ = 0 := by
        intro w₁ w₂ hw₁ hw₂
        have hsum_orth : metricPair M u (w₁ + w₂) = 0 := by
          rw [i3b_metricPair_add_right, hw₁, hw₂, add_zero]
        have h1 := hno w₁ hw₁
        have h2 := hno w₂ hw₂
        have h12 := hno (w₁ + w₂) hsum_orth
        rw [i3b_metricPair_add_left, i3b_metricPair_add_right, i3b_metricPair_add_right,
          h1, h2, i3b_metricPair_symm M hM w₂ w₁] at h12
        linear_combination (1 / 2 : ℂ) * h12
      -- Construct a nonzero vector w orthogonal to u from the first two standard basis vectors.
      let e0 : Point := Pi.single ((0, 0) : Index) 1
      let e1 : Point := Pi.single ((0, 1) : Index) 1
      have hne01 : ((0, 0) : Index) ≠ (0, 1) := by decide
      have hex_nz : ∃ w : Point, w ≠ 0 ∧ metricPair M u w = 0 := by
        by_cases h0 : metricPair M u e0 = 0
        · refine ⟨e0, ?_, h0⟩
          intro hz; have := congrFun hz (0, 0); simp [e0] at this
        · let w : Point := metricPair M u e1 • e0 - metricPair M u e0 • e1
          refine ⟨w, ?_, ?_⟩
          · intro hz
            have h1 := congrFun hz (0, 1)
            simp [w, e0, e1] at h1
            exact h0 h1
          · rw [show w = metricPair M u e1 • e0 + (-metricPair M u e0) • e1 by
              ext i; simp [w]; ring,
              i3b_metricPair_add_right, i3b_metricPair_smul_right, i3b_metricPair_smul_right]
            ring
      obtain ⟨w, hw_ne, hw_orth⟩ := hex_nz
      have hMw : M.mulVec w = 0 := by
        funext a
        let x : Point := Pi.single a 1
        let c : ℂ := metricPair M u x / metricPair M u u
        let xperp : Point := x + (-c) • u
        have hxperp : metricPair M u xperp = 0 := by
          rw [i3b_metricPair_add_right, i3b_metricPair_smul_right]
          simp [c, div_mul_cancel₀ _ hu]
        have hwx : metricPair M w x = 0 := by
          have hx : x = c • u + xperp := by ext i; simp [xperp]
          rw [hx, i3b_metricPair_add_right, i3b_metricPair_smul_right,
            i3b_metricPair_symm M hM w u, hw_orth, horth_zero w xperp hw_orth hxperp]
          ring
        rw [i3b_metricPair_symm M hM] at hwx
        simpa [x, i3b_metricPair_single_left] using hwx
      have hw0 : w = 0 := by
        calc w = (M⁻¹ * M).mulVec w := by
              rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
          _ = M⁻¹.mulVec (M.mulVec w) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hMw, Matrix.mulVec_zero]
      exact hw_ne hw0
    obtain ⟨w, huw, hww⟩ := hexw
    -- Find c ∈ ℂ with c² = -metricPair M u u / metricPair M w w
    let r : ℂ := -(metricPair M u u) / metricPair M w w
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ 2 = r := by
      by_cases hr : r = 0
      · exact ⟨0, by simp [hr]⟩
      · exact ⟨Complex.exp (Complex.log r / 2), by
          rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hr]⟩
    have hplus : metricPair M (u + c • w) (u + c • w) = 0 := by
      rw [i3b_metricPair_add_left, i3b_metricPair_add_right, i3b_metricPair_add_right,
        i3b_metricPair_smul_left, i3b_metricPair_smul_right, i3b_metricPair_smul_right,
        i3b_metricPair_smul_left, i3b_metricPair_symm M hM w u, huw]
      calc metricPair M u u + c * 0 + (c * 0 + c * (c * metricPair M w w))
          = metricPair M u u + c ^ 2 * metricPair M w w := by ring
        _ = metricPair M u u + r * metricPair M w w := by rw [hc]
        _ = 0 := by simp [r, div_mul_cancel₀ _ hww]
    have hminus : metricPair M (u + (-c) • w) (u + (-c) • w) = 0 := by
      rw [i3b_metricPair_add_left, i3b_metricPair_add_right, i3b_metricPair_add_right,
        i3b_metricPair_smul_left, i3b_metricPair_smul_right, i3b_metricPair_smul_right,
        i3b_metricPair_smul_left, i3b_metricPair_symm M hM w u, huw]
      calc metricPair M u u + -c * 0 + (-c * 0 + -c * (-c * metricPair M w w))
          = metricPair M u u + c ^ 2 * metricPair M w w := by ring
        _ = metricPair M u u + r * metricPair M w w := by rw [hc]
        _ = 0 := by simp [r, div_mul_cancel₀ _ hww]
    have hp := hnull (u + c • w) hplus
    have hm := hnull (u + (-c) • w) hminus
    rw [map_add, map_smul] at hp hm
    have h2 : (2 : ℂ) • L u = 0 := by
      have hadd := congrArg₂ (· + ·) hp hm
      simp only [add_zero] at hadd
      funext k
      have hk := congrFun hadd k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
      linear_combination hk
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private def i3b_normalTractorDLin (g : MetricField) (I : Point → Fin 6 → ℂ) (x : Point) :
    Point →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun v := normalTractorD g I x v
  map_add' u v := by
    have hch : christoffelAction g x (u + v) (trMu (I x)) =
        christoffelAction g x u (trMu (I x)) + christoffelAction g x v (trMu (I x)) := by
      funext m; simp [christoffelAction, add_mul, mul_add, Finset.sum_add_distrib]
    have htr : ∀ (σ1 σ2 : ℂ) (μ1 μ2 : Point) (ρ1 ρ2 : ℂ),
        trVec (σ1 + σ2) (μ1 + μ2) (ρ1 + ρ2) = trVec σ1 μ1 ρ1 + trVec σ2 μ2 ρ2 := by
      intro σ1 σ2 μ1 μ2 ρ1 ρ2; funext l; fin_cases l <;> rfl
    unfold normalTractorD normalCovariantDerivative
    rw [map_add, map_add, map_add, i3b_metricPair_add_left, i3b_metricPair_add_left,
      hch, Matrix.mulVec_add, smul_add, smul_add]
    rw [← htr]
    congr 1
    · ring
    · funext m; simp; ring
    · ring
  map_smul' c v := by
    have hch : christoffelAction g x (c • v) (trMu (I x)) =
        c • christoffelAction g x v (trMu (I x)) := by
      funext m
      simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have htr : ∀ (σ : ℂ) (μ : Point) (ρ : ℂ),
        trVec (c * σ) (c • μ) (c * ρ) = c • trVec σ μ ρ := by
      intro σ μ ρ; funext l; fin_cases l <;> rfl
    unfold normalTractorD normalCovariantDerivative
    simp only [RingHom.id_apply]
    rw [map_smul, map_smul, map_smul, i3b_metricPair_smul_left, i3b_metricPair_smul_left,
      hch, Matrix.mulVec_smul, smul_comm (I x 0) c, smul_comm (I x 5) c]
    rw [← htr]
    congr 1
    · simp [smul_eq_mul]; ring
    · funext m; simp [smul_eq_mul]; ring
    · simp [smul_eq_mul]; ring

/-! ### Section 4 Helper: Flat Normalization Test `σ_C(x) = 1 + C η(x, x)` -/

private theorem i3b_flat_connection_zero (x : Point) (a b m : Index) :
    connection i3FlatMetric (ordinaryMetricInverse i3FlatMetric) x a b m = 0 := by
  have hmf : ∀ i p q, metricFirst i3FlatMetric x i p q = 0 := fun i p q => by
    unfold metricFirst coordPartial i3FlatMetric
    exact deriv_const 0 _
  unfold connection lowerConnection Matrix.mulVec dotProduct
  simp [hmf]

private theorem i3b_flat_schouten_zero (x : Point) (a b : Index) :
    normalSchouten i3FlatMetric x a b = 0 := by
  have hrc : ∀ p q r m,
      raisedCurvature i3FlatMetric (ordinaryMetricInverse i3FlatMetric) x p q r m = 0 := by
    intro p q r m
    unfold raisedCurvature
    simp [coordPartial, i3b_flat_connection_zero]
  have hric : ∀ p q,
      WaveMetricGeometry.ricci i3FlatMetric (ordinaryMetricInverse i3FlatMetric) x p q = 0 := by
    intro p q
    simp [WaveMetricGeometry.ricci, curvature, hrc]
  simp [normalSchouten, WaveMetricGeometry.schouten, WaveMetricGeometry.scalarCurvature, hric]

private theorem i3b_flat_schoutenSharp_zero (x : Point) :
    normalSchoutenSharp i3FlatMetric x = 0 := by
  ext a b
  simp [normalSchoutenSharp, Matrix.mul_apply, i3b_flat_schouten_zero]

private theorem i3b_flat_schoutenTrace_zero (x : Point) :
    normalSchoutenTrace i3FlatMetric x = 0 := by
  simp [normalSchoutenTrace, i3b_flat_schoutenSharp_zero]

private theorem i3b_hasFDerivAt_flatQuad (x : Point) :
    HasFDerivAt (fun y : Point => metricPair FixedTangent.metric y y)
      (∑ a : Index, ∑ b : Index,
        (2 * FixedTangent.metric a b * x a) •
          (ContinuousLinearMap.proj b : Point →L[ℂ] ℂ)) x := by
  have heq : (fun y : Point => metricPair FixedTangent.metric y y) =
      fun y => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (y a * y b) := by
    funext y
    simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  have h1 : HasFDerivAt (fun y : Point => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (y a * y b))
      (∑ a : Index, ∑ b : Index, FixedTangent.metric a b •
        (x a • (ContinuousLinearMap.proj b : Point →L[ℂ] ℂ) +
         x b • (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ))) x := by
    apply HasFDerivAt.fun_sum
    intro a _
    apply HasFDerivAt.fun_sum
    intro b _
    have hmul := ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).hasFDerivAt (x := x)).mul
      ((ContinuousLinearMap.proj b : Point →L[ℂ] ℂ).hasFDerivAt (x := x))
    exact hmul.const_mul (FixedTangent.metric a b)
  convert h1 using 1
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hswap : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (x b * v a)) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (x a * v b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [FixedTangent.metric_symmetric b a]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

private theorem i3b_fderiv_flatTestDensity (C : ℂ) (x v : Point) :
    fderiv ℂ (i3FlatTestDensity C) x v = 2 * C * metricPair FixedTangent.metric x v := by
  have hd : HasFDerivAt (i3FlatTestDensity C)
      (C • (∑ a : Index, ∑ b : Index,
        (2 * FixedTangent.metric a b * x a) •
          (ContinuousLinearMap.proj b : Point →L[ℂ] ℂ))) x := by
    unfold i3FlatTestDensity
    simpa only [zero_add] using
      (hasFDerivAt_const (1 : ℂ) x).fun_add ((i3b_hasFDerivAt_flatQuad x).const_mul C)
  rw [hd.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, metricPair, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem i3b_analyticAt_flatTestDensity (C : ℂ) (x : Point) :
    AnalyticAt ℂ (i3FlatTestDensity C) x := by
  have heq : i3FlatTestDensity C =
      fun y => 1 + C * ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * (y a * y b) := by
    funext y
    unfold i3FlatTestDensity metricPair
    congr 2
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  exact analyticAt_const.add (analyticAt_const.mul
    (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        analyticAt_const.mul
          (((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt x).mul
            ((ContinuousLinearMap.proj b : Point →L[ℂ] ℂ).analyticAt x))))

private theorem i3b_flat_test_all (h54 : T_5_4_normal_tractor_prolongation_v1) (C : ℂ) :
    i3FlatTestDensity C 0 = 1 ∧
    (∀ v : Point, fderiv ℂ (i3FlatTestDensity C) 0 v = 0) ∧
    (∀ x : Point, normalGradient i3FlatMetric (i3FlatTestDensity C) x = (2 * C) • x) ∧
    (∀ x : Point, ∀ a b : Index,
      normalHessian i3FlatMetric (i3FlatTestDensity C) x a b = 2 * C * FixedTangent.metric a b) ∧
    (∀ x : Point, normalLaplacian i3FlatMetric (i3FlatTestDensity C) x = 8 * C) ∧
    (∀ x : Point, normalProlongationRho i3FlatMetric (i3FlatTestDensity C) x = -2 * C) ∧
    (∀ x : Point, ∀ a b : Index,
      normalTraceFreeHessianSchouten i3FlatMetric (i3FlatTestDensity C) x a b = 0) ∧
    (∀ x : Point,
      normalProlongationI i3FlatMetric (i3FlatTestDensity C) x =
        trVec (i3FlatTestDensity C x) ((2 * C) • x) (-2 * C)) ∧
    (∀ x v : Point,
      normalTractorD i3FlatMetric (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) x v = 0) ∧
    (∀ x : Point,
      metricPair FixedTangent.metric
        (normalGradient i3FlatMetric (i3FlatTestDensity C) x)
        (normalGradient i3FlatMetric (i3FlatTestDensity C) x) +
      2 * i3FlatTestDensity C x * normalProlongationRho i3FlatMetric (i3FlatTestDensity C) x =
        -4 * C) ∧
    (∀ x : Point,
      trFormAt FixedTangent.metric
        (normalProlongationI i3FlatMetric (i3FlatTestDensity C) x)
        (normalProlongationI i3FlatMetric (i3FlatTestDensity C) x) = -4 * C) ∧
    (∀ x : Point, normalProlongationLambda i3FlatMetric (i3FlatTestDensity C) x = 12 * C) ∧
    I3IsCalibratedParallelNormalTractor (12 * C) i3FlatMetric
      (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) 1 1 ∧
    IsMarkedEinsteinGerm (12 * C)
      (normalRescaledMetric i3FlatMetric (fun y => (i3FlatTestDensity C y)⁻¹)) := by
  have hval0 : i3FlatTestDensity C 0 = 1 := by
    simp [i3FlatTestDensity, metricPair]
  have hfd0 : ∀ v : Point, fderiv ℂ (i3FlatTestDensity C) 0 v = 0 := by
    intro v; rw [i3b_fderiv_flatTestDensity]; simp [metricPair]
  have hgrad : ∀ x : Point, normalGradient i3FlatMetric (i3FlatTestDensity C) x = (2 * C) • x := by
    intro x
    unfold normalGradient i3FlatMetric
    have hvec : (fun i : Index => fderiv ℂ (i3FlatTestDensity C) x (Pi.single i 1)) =
        (2 * C) • FixedTangent.metric.mulVec x := by
      funext i
      rw [i3b_fderiv_flatTestDensity,
        i3b_metricPair_symm FixedTangent.metric FixedTangent.metric_symmetric,
        i3b_metricPair_single_left]
      rfl
    rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul FixedTangent.metric (isUnit_iff_ne_zero.2 i3b_det_fixedMetric_ne_zero),
      Matrix.one_mulVec]
  have hhess : ∀ x : Point, ∀ a b : Index,
      normalHessian i3FlatMetric (i3FlatTestDensity C) x a b = 2 * C * FixedTangent.metric a b := by
    intro x a b
    have hpd : coordPartial b (i3FlatTestDensity C) =
        fun y => 2 * C * ∑ c : Index, FixedTangent.metric b c * y c := by
      funext y
      rw [coordPartial_eq_fderiv _ y (i3b_analyticAt_flatTestDensity C y).differentiableAt b,
        i3b_fderiv_flatTestDensity,
        i3b_metricPair_symm FixedTangent.metric FixedTangent.metric_symmetric,
        i3b_metricPair_single_left]
      simp [Matrix.mulVec, dotProduct]
    unfold normalHessian
    simp_rw [i3b_flat_connection_zero, zero_mul, Finset.sum_const_zero, sub_zero, hpd]
    have hlin : HasFDerivAt (fun y : Point => 2 * C * ∑ c : Index, FixedTangent.metric b c * y c)
        ((2 * C) • (∑ c : Index, FixedTangent.metric b c •
          (ContinuousLinearMap.proj c : Point →L[ℂ] ℂ))) x := by
      have hs : HasFDerivAt (fun y : Point => ∑ c : Index, FixedTangent.metric b c * y c)
          (∑ c : Index, FixedTangent.metric b c •
            (ContinuousLinearMap.proj c : Point →L[ℂ] ℂ)) x := by
        apply HasFDerivAt.fun_sum
        intro c _
        exact ((ContinuousLinearMap.proj c : Point →L[ℂ] ℂ).hasFDerivAt (x := x)).const_mul _
      exact hs.const_mul (2 * C)
    rw [coordPartial_eq_fderiv _ x hlin.differentiableAt a, hlin.fderiv]
    simp only [FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · simp [FixedTangent.metric_symmetric b a]
    · intro c _ hca; simp [Pi.single_eq_of_ne hca]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hlap : ∀ x : Point, normalLaplacian i3FlatMetric (i3FlatTestDensity C) x = 8 * C := by
    intro x
    have hgfun : normalGradient i3FlatMetric (i3FlatTestDensity C) = fun y => (2 * C) • y :=
      funext hgrad
    have hdf : ∀ y, HasFDerivAt (fun z : Point => (2 * C) • z)
        ((2 * C) • ContinuousLinearMap.id ℂ Point) y := fun y =>
      (hasFDerivAt_id y).const_smul (2 * C)
    unfold normalLaplacian normalCovariantDerivative christoffelAction
    simp only [i3b_flat_connection_zero, zero_mul, Finset.sum_const_zero, Pi.add_apply, add_zero,
      hgfun, (hdf x).fderiv, FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card Index : ℂ) = 4 := by norm_num
    rw [hcard]; ring
  have hrho : ∀ x : Point, normalProlongationRho i3FlatMetric (i3FlatTestDensity C) x = -2 * C := by
    intro x
    unfold normalProlongationRho
    rw [hlap x, i3b_flat_schoutenTrace_zero x]
    ring
  have htf : ∀ x : Point, ∀ a b : Index,
      normalTraceFreeHessianSchouten i3FlatMetric (i3FlatTestDensity C) x a b = 0 := by
    intro x a b
    unfold normalTraceFreeHessianSchouten
    rw [hhess x a b, i3b_flat_schouten_zero x a b, hlap x, i3b_flat_schoutenTrace_zero x]
    simp only [i3FlatMetric]
    ring
  have hI : ∀ x : Point, normalProlongationI i3FlatMetric (i3FlatTestDensity C) x =
      trVec (i3FlatTestDensity C x) ((2 * C) • x) (-2 * C) := by
    intro x
    unfold normalProlongationI
    rw [hgrad x, hrho x]
  have hpar : ∀ x v : Point,
      normalTractorD i3FlatMetric (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) x v = 0 := by
    intro x v
    exact (h54.1 i3FlatMetric (i3FlatTestDensity C) x
      (fun _ _ => analyticAt_const) (i3b_det_flatMetric_ne_zero x)
      (Filter.Eventually.of_forall fun _ a b => FixedTangent.metric_symmetric a b)
      (i3b_analyticAt_flatTestDensity C x)
      (Filter.Eventually.of_forall fun y a b => htf y a b)).1 v
  have hquad : ∀ x : Point,
      metricPair FixedTangent.metric
        (normalGradient i3FlatMetric (i3FlatTestDensity C) x)
        (normalGradient i3FlatMetric (i3FlatTestDensity C) x) +
      2 * i3FlatTestDensity C x * normalProlongationRho i3FlatMetric (i3FlatTestDensity C) x =
        -4 * C := by
    intro x
    rw [hgrad x, hrho x, i3b_metricPair_smul_left, i3b_metricPair_smul_right]
    unfold i3FlatTestDensity
    ring
  have hnorm : ∀ x : Point,
      trFormAt FixedTangent.metric
        (normalProlongationI i3FlatMetric (i3FlatTestDensity C) x)
        (normalProlongationI i3FlatMetric (i3FlatTestDensity C) x) = -4 * C := by
    intro x
    unfold trFormAt normalProlongationI
    simp only [i3b_trVec_zero, i3b_trVec_five, i3b_trMu_trVec]
    linear_combination hquad x
  have hlam : ∀ x : Point, normalProlongationLambda i3FlatMetric (i3FlatTestDensity C) x = 12 * C := by
    intro x
    change -3 * (2 * i3FlatTestDensity C x * normalProlongationRho i3FlatMetric (i3FlatTestDensity C) x +
      metricPair FixedTangent.metric
        (normalGradient i3FlatMetric (i3FlatTestDensity C) x)
        (normalGradient i3FlatMetric (i3FlatTestDensity C) x)) = 12 * C
    linear_combination -3 * hquad x
  have htr : I3IsCalibratedParallelNormalTractor (12 * C) i3FlatMetric
      (normalProlongationI i3FlatMetric (i3FlatTestDensity C)) 1 1 := by
    refine ⟨fun _ _ => analyticAt_const,
      Filter.Eventually.of_forall fun _ a b => FixedTangent.metric_symmetric a b,
      i3b_det_flatMetric_ne_zero 0, one_ne_zero, one_ne_zero, by ring, by simp [i3FlatMetric],
      i3b_analyticAt_normalProlongationI i3FlatMetric (i3FlatTestDensity C) 0
        (fun _ _ => analyticAt_const) (i3b_det_flatMetric_ne_zero 0)
        (i3b_analyticAt_flatTestDensity C 0),
      by simp [normalProlongationI, i3b_trVec_zero, hval0],
      Filter.Eventually.of_forall fun x v => hpar x v,
      Filter.Eventually.of_forall fun x => by rw [i3FlatMetric, hnorm x]; ring⟩
  have hEin : IsMarkedEinsteinGerm (12 * C)
      (normalRescaledMetric i3FlatMetric (fun y => (i3FlatTestDensity C y)⁻¹)) := by
    have hσ0 : i3FlatTestDensity C 0 ≠ 0 := by rw [hval0]; exact one_ne_zero
    have hσ_ev : ∀ᶠ x in 𝓝 (0 : Point), i3FlatTestDensity C x ≠ 0 :=
      (i3b_analyticAt_flatTestDensity C 0).continuousAt.eventually_ne hσ0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      exact (((i3b_analyticAt_flatTestDensity C 0).inv hσ0).pow 2).mul analyticAt_const
    · exact Filter.Eventually.of_forall fun x i j => by
        simp [normalRescaledMetric, i3FlatMetric, FixedTangent.metric_symmetric i j]
    · simp [normalRescaledMetric, i3FlatMetric, hval0]
    · filter_upwards [hσ_ev] with x hx b c
      have h5 := (h54.2.2.2.2.1 i3FlatMetric (i3FlatTestDensity C) x
        (fun _ _ => analyticAt_const) (i3b_det_flatMetric_ne_zero x)
        (Filter.Eventually.of_forall fun _ p q => FixedTangent.metric_symmetric p q)
        (i3b_analyticAt_flatTestDensity C x) hx (htf x) b c).2
      rw [hlam x] at h5
      exact h5
  exact ⟨hval0, hfd0, hgrad, hhess, hlap, hrho, htf, hI, hpar, hquad, hnorm, hlam, htr, hEin⟩

/-! ### Section 5 Helper: Finite-Jet Vandermonde Projective Fiber Gluing -/

private theorem i3b_vandermonde_ring {R : Type} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) (w₁ w₂ w₃ : R)
    (hM : IsUnit M.det) (hN : IsUnit N.det)
    (h12 : IsUnit (w₂ - w₁)) (h13 : IsUnit (w₃ - w₁)) (h23 : IsUnit (w₃ - w₂))
    (hc1 : i3ProjCollinear (M.mulVec ![w₁, 1]) (N.mulVec ![w₁, 1]))
    (hc2 : i3ProjCollinear (M.mulVec ![w₂, 1]) (N.mulVec ![w₂, 1]))
    (hc3 : i3ProjCollinear (M.mulVec ![w₃, 1]) (N.mulVec ![w₃, 1])) :
    ∃ a : R, IsUnit a ∧ M = a • N ∧ ∀ u : Fin 2 → R, i3ProjCollinear (M.mulVec u) (N.mulVec u) := by
  obtain ⟨uN, huN⟩ := hN
  have hd : N 0 0 * N 1 1 - N 0 1 * N 1 0 = (uN : R) := by
    simpa [Matrix.det_fin_two] using huN.symm
  let Ninv : Matrix (Fin 2) (Fin 2) R := (↑uN⁻¹ : R) • i3Adjugate2 N
  have hNNinv : N * Ninv = 1 := by
    ext i j
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Ninv, Matrix.smul_apply, smul_eq_mul, i3Adjugate2,
        Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.one_apply]
    · simp only [↓reduceIte]
      calc N 0 0 * ((↑uN⁻¹ : R) * N 1 1) + N 0 1 * ((↑uN⁻¹ : R) * -N 1 0)
          = (↑uN⁻¹ : R) * (N 0 0 * N 1 1 - N 0 1 * N 1 0) := by ring
        _ = (↑uN⁻¹ : R) * (uN : R) := by rw [hd]
        _ = 1 := uN.inv_mul
    · simp only [Fin.reduceEq, ↓reduceIte]; ring
    · simp only [Fin.reduceEq, ↓reduceIte]; ring
    · simp only [↓reduceIte]
      calc N 1 0 * ((↑uN⁻¹ : R) * -N 0 1) + N 1 1 * ((↑uN⁻¹ : R) * N 0 0)
          = (↑uN⁻¹ : R) * (N 0 0 * N 1 1 - N 0 1 * N 1 0) := by ring
        _ = (↑uN⁻¹ : R) * (uN : R) := by rw [hd]
        _ = 1 := uN.inv_mul
  have hNinvN : Ninv * N = 1 := by
    ext i j
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Ninv, Matrix.smul_apply, smul_eq_mul, i3Adjugate2,
        Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.one_apply]
    · simp only [↓reduceIte]
      calc (↑uN⁻¹ : R) * N 1 1 * N 0 0 + (↑uN⁻¹ : R) * -N 0 1 * N 1 0
          = (↑uN⁻¹ : R) * (N 0 0 * N 1 1 - N 0 1 * N 1 0) := by ring
        _ = (↑uN⁻¹ : R) * (uN : R) := by rw [hd]
        _ = 1 := uN.inv_mul
    · simp only [Fin.reduceEq, ↓reduceIte]; ring
    · simp only [Fin.reduceEq, ↓reduceIte]; ring
    · simp only [↓reduceIte]
      calc (↑uN⁻¹ : R) * -N 1 0 * N 0 1 + (↑uN⁻¹ : R) * N 0 0 * N 1 1
          = (↑uN⁻¹ : R) * (N 0 0 * N 1 1 - N 0 1 * N 1 0) := by ring
        _ = (↑uN⁻¹ : R) * (uN : R) := by rw [hd]
        _ = 1 := uN.inv_mul
  let Q : Matrix (Fin 2) (Fin 2) R := Ninv * M
  have hNQ : N * Q = M := by rw [← Matrix.mul_assoc, hNNinv, Matrix.one_mul]
  have hcol_poly : ∀ w : R, i3ProjCollinear (M.mulVec ![w, 1]) (N.mulVec ![w, 1]) →
      -(Q 1 0) * w ^ 2 + (Q 0 0 - Q 1 1) * w + Q 0 1 = 0 := by
    intro w hw
    have hdet_eq : (M.mulVec ![w, 1]) 0 * (N.mulVec ![w, 1]) 1 -
        (M.mulVec ![w, 1]) 1 * (N.mulVec ![w, 1]) 0 =
        N.det * (-(Q 1 0) * w ^ 2 + (Q 0 0 - Q 1 1) * w + Q 0 1) := by
      rw [← hNQ]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.det_fin_two]
      ring
    have hmul0 : (uN : R) * (-(Q 1 0) * w ^ 2 + (Q 0 0 - Q 1 1) * w + Q 0 1) = 0 := by
      rw [huN, ← hdet_eq]
      exact hw
    have := congrArg ((↑uN⁻¹ : R) * ·) hmul0
    simpa [← mul_assoc] using this
  have hp1 := hcol_poly w₁ hc1
  have hp2 := hcol_poly w₂ hc2
  have hp3 := hcol_poly w₃ hc3
  let x : R := -Q 1 0
  let y : R := Q 0 0 - Q 1 1
  let z : R := Q 0 1
  have hd12 : x * (w₂ + w₁) + y = 0 := by
    obtain ⟨u, hu⟩ := h12
    have hm : (u : R) * (x * (w₂ + w₁) + y) = 0 := by
      rw [hu]
      linear_combination hp2 - hp1
    simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) hm
  have hd13 : x * (w₃ + w₁) + y = 0 := by
    obtain ⟨u, hu⟩ := h13
    have hm : (u : R) * (x * (w₃ + w₁) + y) = 0 := by
      rw [hu]
      linear_combination hp3 - hp1
    simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) hm
  have hx0 : x = 0 := by
    obtain ⟨u, hu⟩ := h23
    have hm : (u : R) * x = 0 := by
      rw [hu]
      linear_combination hd13 - hd12
    simpa [← mul_assoc] using congrArg ((↑u⁻¹ : R) * ·) hm
  have hy0 : y = 0 := by linear_combination hd12 - (w₂ + w₁) * hx0
  have hz0 : z = 0 := by linear_combination hp1 - w₁ ^ 2 * hx0 - w₁ * hy0
  have hQ10 : Q 1 0 = 0 := by linear_combination -hx0
  have hQ01 : Q 0 1 = 0 := hz0
  have hQ11 : Q 1 1 = Q 0 0 := by linear_combination -hy0
  let a : R := Q 0 0
  have hQeq : Q = a • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, hQ10, hQ01, hQ11]
  have hMeq : M = a • N := by
    rw [← hNQ, hQeq, Matrix.mul_smul, Matrix.mul_one]
  have hQdet : Q.det = a ^ 2 := by
    rw [hQeq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hNinv_unit : IsUnit Ninv.det := Matrix.isUnit_det_of_right_inverse hNinvN
  have hQunit : IsUnit (a ^ 2) := by
    rw [← hQdet, Matrix.det_mul]
    exact hNinv_unit.mul hM
  have ha_unit : IsUnit a := by
    rw [sq] at hQunit
    exact isUnit_of_mul_isUnit_left hQunit
  refine ⟨a, ha_unit, hMeq, ?_⟩
  intro u
  rw [hMeq, Matrix.smul_mulVec]
  unfold i3ProjCollinear
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Section 6 Helper: Trivial Action of Normalized Inner Units on `𝒰₁` -/

private theorem i3b_f1ZProd_firstUnit_pieces {U : Set F1PhasePt} (hU : IsOpen U)
    {A B : F1ZSym} (hA0 : ∀ q ∈ U, A 0 q.1 q.2 = 1) (hB0 : ∀ q ∈ U, B 0 q.1 q.2 = 1)
    {q : F1PhasePt} (hq : q ∈ U) :
    f1ZProd 0 0 A B 0 q.1 q.2 = 1 ∧
    f1ZProd 0 0 A B (-1) q.1 q.2 = A (-1) q.1 q.2 + B (-1) q.1 q.2 := by
  have hA_ev : f1Piece (f1ToDrop 0 A) 0 =ᶠ[𝓝 q] fun _ => (1 : ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hq) fun x hx => by
      simpa [f1Piece, f1ToDrop] using hA0 x hx
  have hfdA : fderiv ℂ (f1Piece (f1ToDrop 0 A) 0) q = 0 := by
    rw [hA_ev.fderiv_eq]
    exact fderiv_const_apply (1 : ℂ)
  have hDP0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 A) 0) q = 0 := fun i => by
    simp [f1DP, hfdA]
  constructor
  · simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, hA0 q hq, hB0 q hq]
  · simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, Finset.sum_range_succ, hA0 q hq, hB0 q hq, hDP0]
    ring

private theorem i3b_f1ZAdjoint_firstUnit_zero {U : Set F1PhasePt} (hcon : f1IsConic U)
    {P : F1ZSym} (hP0 : ∀ q ∈ U, P 0 q.1 q.2 = 1) {q : F1PhasePt} (hq : q ∈ U) :
    f1ZAdjoint 0 P 0 q.1 q.2 = 1 := by
  have hneg : (q.1, -q.2) ∈ U := by
    have := hcon q hq (-1 : ℂ) (by norm_num)
    simpa using this
  simpa [f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
    f1NegMom, f1Piece, f1ToDrop] using hP0 (q.1, -q.2) hneg

/-! ### Section 6 Helper: Full-Spin Invariance of `I_cov` and `I_contra` -/

private theorem i3b_fullSpin_invariance (g : FullSpinGroup.Spin) (c : ℂ) :
    (i3FullSpinMatrix g⁻¹).transpose * i3InfinityCov c * i3FullSpinMatrix g⁻¹ = i3InfinityCov c ∧
    i3FullSpinMatrix g * i3InfinityContra c * (i3FullSpinMatrix g).transpose = i3InfinityContra c := by
  have hinv_adj : ∀ A : FullSpinGroup.Factor, (A⁻¹ : FullSpinGroup.Factor).val = i3Adjugate2 A.val := by
    intro A
    have hdet := FullSpinGroup.determinant_one A
    have hmul : A.val * i3Adjugate2 A.val = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [i3Adjugate2, Matrix.mul_apply, Fin.sum_univ_two]
      · exact hdet
      · ring
      · ring
      · linear_combination hdet
    have hL : (A⁻¹ : FullSpinGroup.Factor).val * A.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel A)
    calc (A⁻¹ : FullSpinGroup.Factor).val
        = (A⁻¹ : FullSpinGroup.Factor).val * (A.val * i3Adjugate2 A.val) := by rw [hmul, mul_one]
      _ = ((A⁻¹ : FullSpinGroup.Factor).val * A.val) * i3Adjugate2 A.val := by rw [Matrix.mul_assoc]
      _ = i3Adjugate2 A.val := by rw [hL, one_mul]
  have hdA := FullSpinGroup.determinant_one g.1
  have hdB := FullSpinGroup.determinant_one g.2
  have hmul4 : ∀ A1 B1 C1 D1 A2 B2 C2 D2 : Matrix (Fin 2) (Fin 2) ℂ,
      i3Block4 A1 B1 C1 D1 * i3Block4 A2 B2 C2 D2 =
        i3Block4 (A1 * A2 + B1 * C2) (A1 * B2 + B1 * D2)
                 (C1 * A2 + D1 * C2) (C1 * B2 + D1 * D2) := by
    intro A1 B1 C1 D1 A2 B2 C2 D2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [i3Block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring
  have htr4 : ∀ A B C D : Matrix (Fin 2) (Fin 2) ℂ,
      (i3Block4 A B C D).transpose = i3Block4 A.transpose C.transpose B.transpose D.transpose := by
    intro A B C D; ext i j; fin_cases i <;> fin_cases j <;> simp [i3Block4]
  constructor
  · simp only [i3FullSpinMatrix, Prod.fst_inv, Prod.snd_inv, inv_inv, hinv_adj g.1, htr4,
      Matrix.transpose_zero, Matrix.transpose_transpose, i3InfinityCov, i3InfinityCovOver]
    rw [hmul4, hmul4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [i3Block4, i3Adjugate2, i3SympJOver, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination -c * hdA
    · linear_combination c * hdA
    · ring
    · ring
    · linear_combination hdB
    · linear_combination -hdB
    · ring
  · simp only [i3FullSpinMatrix, hinv_adj g.2, htr4, Matrix.transpose_zero,
      Matrix.transpose_transpose, i3InfinityContra, i3InfinityContraOver]
    rw [hmul4, hmul4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [i3Block4, i3Adjugate2, i3SympJOver, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination hdA
    · linear_combination -hdA
    · ring
    · ring
    · linear_combination -c * hdB
    · linear_combination c * hdB
    · ring

/-! ### Main Theorem -/

theorem S_i_3_projective_infinity_tractor_equivalence_v1_v1
    (h54 : T_5_4_normal_tractor_prolongation_v1)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h42 : T_4_2_b_ray_object_exists) :
    T_i_3_projective_infinity_tractor_equivalence_v1 := by
  -- Reusable forward construction from `IsCalibratedAffineObject Λ C`
  have hforward : ∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
        ∃ gE : MetricField,
          CalibratedAffineRecovers C gE ∧
          (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : Point)] gE) ∧
          IsMarkedEinsteinGerm Λ gE ∧
          ∀ ω : Point → ℂ, AnalyticAt ℂ ω 0 → ω 0 = C.e0 →
            let gAux := normalRescaledMetric gE ω
            let I := normalProlongationI gAux ω
            I3IsCalibratedParallelNormalTractor Λ gAux I C.e0 C.beta0 ∧
            (∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index, normalTraceFreeHessianSchouten gAux ω x a b = 0) ∧
            (∀ᶠ x in 𝓝 (0 : Point), normalProlongationLambda gAux ω x = Λ) ∧
            normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE ∧
            (∀ᶠ x in 𝓝 (0 : Point),
              normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ) := by
    intro Λ ι C hC
    obtain ⟨gE, _, _, _, _, _, _, _, _, hrec, huniq, hEin, _, _⟩ := h57.1.2.1 Λ ι C hC
    refine ⟨gE, hrec, huniq, hEin, ?_⟩
    intro ω hω hω0
    have he0_ne : C.e0 ≠ 0 := hC.2.2.2.2.2.1
    have hbeta0_ne : C.beta0 ≠ 0 := hC.2.2.2.2.2.2.1
    have hroot_eq : C.beta0 * C.e0 ^ 2 = 1 := hC.2.2.2.2.2.2.2.1
    have hω0_ne : ω 0 ≠ 0 := hω0.symm ▸ he0_ne
    have hω_ev : ∀ᶠ y in 𝓝 (0 : Point), ω y ≠ 0 := hω.continuousAt.eventually_ne hω0_ne
    let gAux : MetricField := normalRescaledMetric gE ω
    let I : Point → Fin 6 → ℂ := normalProlongationI gAux ω
    have hI0 : ∀ y, I y 0 = ω y := fun y => i3b_trVec_zero _ _ _
    have hgAux_an : ∀ i j, AnalyticAt ℂ (fun y => gAux y i j) 0 := fun i j =>
      (hω.pow 2).mul (hEin.1 i j)
    have hgAux_sym : ∀ᶠ y in 𝓝 (0 : Point), ∀ i j, gAux y i j = gAux y j i :=
      hEin.2.1.mono fun y hy i j => by simp [gAux, normalRescaledMetric, hy i j]
    have hgAux0 : gAux 0 = (C.e0 ^ 2) • FixedTangent.metric := by
      simp [gAux, normalRescaledMetric, hω0, hEin.2.2.1]
    have hgAux_det0 : (gAux 0).det ≠ 0 := by
      have hcard : Fintype.card Index = 4 := by decide
      rw [hgAux0, Matrix.det_smul, hcard, i3b_det_fixedMetric, mul_one]
      exact pow_ne_zero 4 (pow_ne_zero 2 he0_ne)
    have hgE_det0 : (gE 0).det ≠ 0 := by rw [hEin.2.2.1]; exact i3b_det_fixedMetric_ne_zero
    have hgBack_ev : normalRescaledMetric gAux (fun y => (ω y)⁻¹) =ᶠ[𝓝 (0 : Point)] gE := by
      filter_upwards [hω_ev] with y hy
      ext a b
      simp only [gAux, normalRescaledMetric, Matrix.smul_apply, smul_eq_mul]
      field_simp [hy]
    have hgAux_an_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, AnalyticAt ℂ (fun y => gAux y i j) x := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (hgAux_an i j).eventually_analyticAt
    have hgAux_det_ev : ∀ᶠ x in 𝓝 (0 : Point), (gAux x).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det gAux hgAux_an).continuousAt.eventually_ne hgAux_det0
    have hgE_det_ev : ∀ᶠ x in 𝓝 (0 : Point), (gE x).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det gE hEin.1).continuousAt.eventually_ne hgE_det0
    have htf_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b : Index,
        normalTraceFreeHessianSchouten gAux ω x a b = 0 := by
      filter_upwards [hgAux_an_ev, hgAux_det_ev, eventually_eventually_nhds.2 hgAux_sym,
        hω.eventually_analyticAt, hω_ev, eventually_eventually_nhds.2 hgBack_ev,
        hgE_det_ev, hEin.2.1, hEin.2.2.2] with
        x hxA hxd hxs hxω hxωne hxBack hxEd hxEs hxRic
      intro a b
      have h4 := h54.2.2.2.1 gAux ω x hxA hxd hxs hxω hxωne a b
      have htfBack : generationTraceFreeSchouten (normalRescaledMetric gAux (fun y => (ω y)⁻¹)) x a b = 0 := by
        rw [i3b_generationTraceFreeSchouten_congr hxBack a b]
        exact i3b_traceFreeSchouten_zero_of_einstein gE Λ x hxEd hxEs hxRic a b
      rw [htfBack] at h4
      exact (mul_eq_zero.mp h4.symm).resolve_left (inv_ne_zero hxωne)
    have hpar_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD gAux I x v = 0 := by
      filter_upwards [hgAux_an_ev, hgAux_det_ev, eventually_eventually_nhds.2 hgAux_sym,
        hω.eventually_analyticAt, eventually_eventually_nhds.2 htf_ev] with
        x hxA hxd hxs hxω hxtf
      exact (h54.1 gAux ω x hxA hxd hxs hxω hxtf).1
    have hlam_ev : ∀ᶠ x in 𝓝 (0 : Point), normalProlongationLambda gAux ω x = Λ := by
      filter_upwards [hgAux_an_ev, hgAux_det_ev, eventually_eventually_nhds.2 hgAux_sym,
        hω.eventually_analyticAt, hω_ev, htf_ev, eventually_eventually_nhds.2 hgBack_ev,
        hgE_det_ev, hEin.2.1, hEin.2.2.2] with
        x hxA hxd hxs hxω hxωne hxtf hxBack hxEd hxEs hxRic
      have hric_eq : ∀ a b : Index,
          normalProlongationLambda gAux ω x * gE x a b = Λ * gE x a b := by
        intro a b
        have h5 := (h54.2.2.2.2.1 gAux ω x hxA hxd hxs hxω hxωne hxtf a b).2
        rw [i3b_generationRicci_congr hxBack a b, hxBack.self_of_nhds] at h5
        unfold generationRicci at h5
        rw [hxRic a b] at h5
        exact h5.symm
      have h4eq : 4 * normalProlongationLambda gAux ω x = 4 * Λ := by
        have htr : ∀ c : ℂ,
            (∑ a : Index, ∑ b : Index, (gE x)⁻¹ a b * (c * gE x a b)) = 4 * c := by
          intro c
          calc (∑ a : Index, ∑ b : Index, (gE x)⁻¹ a b * (c * gE x a b))
              = c * ∑ a : Index, ∑ b : Index, (gE x)⁻¹ a b * gE x b a := by
                simp_rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [hxEs a b]; ring
            _ = c * ∑ a : Index, (1 : Matrix Index Index ℂ) a a := by
                congr 1; refine Finset.sum_congr rfl fun a _ => i3b_inv_mul_entry hxEd a a
            _ = 4 * c := by simp only [Matrix.one_apply_eq]; rw [i3b_card_index]; ring
        rw [← htr (normalProlongationLambda gAux ω x), ← htr Λ]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hric_eq a b]
      linear_combination (1 / 4 : ℂ) * h4eq
    have hnorm_ev : ∀ᶠ x in 𝓝 (0 : Point), trFormAt (gAux x) (I x) (I x) = -Λ / 3 := by
      filter_upwards [hlam_ev] with x hxl
      rw [h54.2.1 gAux ω x, hxl]
    have hscale_ev : ∀ᶠ x in 𝓝 (0 : Point),
        normalTractorScaleChange gAux (fun y => (I y 0)⁻¹) x (I x) = trI Λ := by
      filter_upwards [hω.eventually_analyticAt, hω_ev, hlam_ev] with x hxω hxωne hxl
      have heq_f : (fun y => (I y 0)⁻¹) = fun y => (ω y)⁻¹ := funext fun y => by rw [hI0 y]
      rw [heq_f, h54.2.2.1 gAux ω x hxω.differentiableAt hxωne, hxl]
    have hI_tr : I3IsCalibratedParallelNormalTractor Λ gAux I C.e0 C.beta0 :=
      ⟨hgAux_an, hgAux_sym, hgAux_det0, he0_ne, hbeta0_ne, hroot_eq, hgAux0,
        i3b_analyticAt_normalProlongationI gAux ω 0 hgAux_an hgAux_det0 hω,
        by rw [hI0 0, hω0], hpar_ev, hnorm_ev⟩
    have hgBack_I : normalRescaledMetric gAux (fun y => (I y 0)⁻¹) =ᶠ[𝓝 (0 : Point)] gE := by
      simpa only [hI0] using hgBack_ev
    exact ⟨hI_tr, htf_ev, hlam_ev, hgBack_I, hscale_ev⟩
  -- Assemble all 6 top-level clauses
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause (1): Forward direction
    refine ⟨?_, ?_, hforward, ?_, ?_⟩
    · -- (1a) Operator admission → Definition I.2 admission + compact point object
      intro Λ ι O hO
      rcases hO with ⟨hQuant, hSheaf, _, _, hUOp_dom, hOOp_dom, hO3Op_dom, _,
        ⟨W, hW_nhds, hW_open, hSkyCov⟩, hu1_1, hu1_2, hu1_3, hCal, hMod, _⟩
      refine ⟨⟨⟨fun i => ⟨(hQuant.1 i).1, (hQuant.1 i).2, (hUOp_dom i).1, (hUOp_dom i).2⟩,
        fun i j => ⟨(hQuant.2.1 i j).1, (hQuant.2.1 i j).2.1, (hQuant.2.1 i j).2.2,
          (hOOp_dom i j).1, (hOOp_dom i j).2⟩,
        fun i j k => ⟨(hQuant.2.2.1 i j k).1, (hQuant.2.2.1 i j k).2.1,
          (hQuant.2.2.1 i j k).2.2.1, (hQuant.2.2.1 i j k).2.2.2, hO3Op_dom i j k⟩,
        hSheaf,
        ⟨W, hW_nhds, hW_open, fun x hx ab1 ab2 z t ht =>
          ⟨(hSkyCov x hx ab1 ab2 z t ht).1, (hSkyCov x hx ab1 ab2 z t ht).2.1,
            (hSkyCov x hx ab1 ab2 z t ht).2.2.1⟩⟩,
        hu1_1, hu1_2, hu1_3⟩, hCal⟩, hMod⟩
    · -- (1a') Unique derived numerical scalar Λ
      intro Λ₁ Λ₂ ι C hC1 hC2
      obtain ⟨gE, hrec, _, _, _⟩ := hforward Λ₁ ι C hC1
      exact (hC1.2.2.2.2.2.2.2.2.2.2 gE hrec).symm.trans (hC2.2.2.2.2.2.2.2.2.2.2 gE hrec)
    · -- (1b') I2ProjectiveInfinityData specialization with constant ω ≡ D.e0
      intro Λ ι D hD
      obtain ⟨gE, hrec, _, hEin, hfwd⟩ := hforward Λ ι (i2ToCalibratedAffine D) hD.2
      have hconst := hfwd (fun _ => D.e0) analyticAt_const rfl
      exact ⟨gE, normalRescaledMetric gE (fun _ => D.e0),
        normalProlongationI (normalRescaledMetric gE (fun _ => D.e0)) (fun _ => D.e0),
        hrec, hEin, hconst.1, hconst.2.2.2.1⟩
    · -- (1c) Ray-level D.8 optical square root and companion along every tangent-sky graph
      intro Λ ι C hC
      obtain ⟨W, hW, hExt⟩ := hC.2.2.2.2.2.2.2.2.2.1
      refine ⟨interior W, interior_mem_nhds.mpr hW, ?_⟩
      intro i zc ab1 ab2 gamma z e f Dom Sgr hTSG
      dsimp only
      intro u0 hu0 hgu0 hkap_an sigma0 hs0_ne hs0_sq
      have hpt := hExt i zc ab1 ab2 gamma z e f Dom Sgr hTSG u0 hu0 (interior_subset hgu0)
      have hsch_ev : ∀ᶠ u in 𝓝 u0,
          scalarSchwarzian (fun s => C.tau (gamma s) ab1 ab2 (z s) i) u =
            2 * opticalPotential Sgr u := by
        have hDom_open : IsOpen Dom := hTSG.2.2.1
        have hW_mem : gamma ⁻¹' interior W ∈ 𝓝 u0 :=
          (hTSG.2.2.2.1.differentiableAt (hDom_open.mem_nhds hu0)).continuousAt.preimage_mem_nhds
            (isOpen_interior.mem_nhds hgu0)
        filter_upwards [hDom_open.mem_nhds hu0, hW_mem] with u hu hgu
        exact (hExt i zc ab1 ab2 gamma z e f Dom Sgr hTSG u hu (interior_subset hgu)).2.2.1
      obtain ⟨sigma, hsig_an, hsig0, hsig_ev, hsig_uniq⟩ :=
        h57d.2.1.1 (fun s => C.tau (gamma s) ab1 ab2 (z s) i) (opticalPotential Sgr) u0 sigma0
          hpt.1 hkap_an hpt.2.1 hs0_ne hs0_sq hsch_ev
      refine ⟨sigma, hsig_an, hsig0, ?_, hsig_uniq⟩
      filter_upwards [hsig_ev] with u hu
      exact ⟨hu.1, hu.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2⟩
  · -- Clause (2): Converse direction, round-trip inverse comparisons, and root-sign distinction
    refine ⟨?_, ?_, ?_⟩
    · -- (2a) Converse from I3IsCalibratedParallelNormalTractor
      intro Λ e0 beta0 gAux I hI
      rcases hI with ⟨hg_an, hg_sym, hg_det0, he0_ne, hbeta0_ne, hroot, hg0, hI_an, hI00, hpar_ev, hnorm_ev⟩
      let σ : Point → ℂ := fun y => I y 0
      let gE : MetricField := normalRescaledMetric gAux (fun y => (σ y)⁻¹)
      have hσ_an : AnalyticAt ℂ σ 0 :=
        ((ContinuousLinearMap.proj (0 : Fin 6) : (Fin 6 → ℂ) →L[ℂ] ℂ).analyticAt (I 0)).comp hI_an
      have hμ_an : AnalyticAt ℂ (fun y => trMu (I y)) 0 := by
        apply AnalyticAt.pi
        intro p
        exact ((ContinuousLinearMap.proj (trIdx p) : (Fin 6 → ℂ) →L[ℂ] ℂ).analyticAt (I 0)).comp hI_an
      have hσ0_ne : σ 0 ≠ 0 := by simpa [σ, hI00] using he0_ne
      have hσ_ev : ∀ᶠ y in 𝓝 (0 : Point), σ y ≠ 0 := hσ_an.continuousAt.eventually_ne hσ0_ne
      have hg_an_ev : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, AnalyticAt ℂ (fun y => gAux y i j) x := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
        exact (hg_an i j).eventually_analyticAt
      have hg_det_ev : ∀ᶠ x in 𝓝 (0 : Point), (gAux x).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det gAux hg_an).continuousAt.eventually_ne hg_det0
      -- Step 1: slot 0 of normalTractorD = 0 gives trMu (I x) = normalGradient gAux σ x near 0
      have hmu_ev : ∀ᶠ x in 𝓝 (0 : Point), trMu (I x) = normalGradient gAux σ x := by
        filter_upwards [hpar_ev, hg_det_ev] with x hxpar hxd
        have hpair : (gAux x).mulVec (trMu (I x)) =
            fun a => fderiv ℂ σ x (Pi.single a 1) := by
          funext a
          have h0 := congrFun (hxpar (Pi.single a 1)) 0
          unfold normalTractorD at h0
          rw [i3b_trVec_zero] at h0
          have heq : fderiv ℂ σ x (Pi.single a 1) =
              metricPair (gAux x) (Pi.single a 1) (trMu (I x)) := sub_eq_zero.mp h0
          rw [i3b_metricPair_single_left] at heq
          exact heq.symm
        unfold normalGradient
        rw [← hpair, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul (gAux x) (isUnit_iff_ne_zero.2 hxd), Matrix.one_mulVec]
      -- Step 2: middle slot of normalTractorD = 0 gives ρ = normalProlongationRho, I = normalProlongationI,
      -- and normalTraceFreeHessianSchouten = 0 near 0
      have hmid_ev : ∀ᶠ x in 𝓝 (0 : Point),
          trMu (I x) = normalGradient gAux σ x ∧
          I x 5 = normalProlongationRho gAux σ x ∧
          I x = normalProlongationI gAux σ x ∧
          (∀ a b : Index, normalTraceFreeHessianSchouten gAux σ x a b = 0) ∧
          normalProlongationLambda gAux σ x = Λ := by
        filter_upwards [hpar_ev, hmu_ev, eventually_eventually_nhds.2 hmu_ev,
          hg_an_ev, hg_det_ev, eventually_eventually_nhds.2 hg_sym,
          hσ_an.eventually_analyticAt, hnorm_ev] with
          x hxpar hxmu hxmu_ev hxA hxd hxs hxσ hxnorm
        have hcov_eq : ∀ v : Point,
            normalCovariantDerivative gAux (fun y => trMu (I y)) x v =
              normalCovariantDerivative gAux (normalGradient gAux σ) x v := by
          intro v
          unfold normalCovariantDerivative
          have hfeq : (fun y => trMu (I y)) =ᶠ[𝓝 x] normalGradient gAux σ := hxmu_ev
          rw [hfeq.fderiv_eq]
          dsimp only
          rw [hxmu]
        have hmid_eq : ∀ a : Index,
            normalCovariantDerivative gAux (normalGradient gAux σ) x (Pi.single a 1) +
              σ x • (normalSchoutenSharp gAux x).mulVec (Pi.single a 1) +
              I x 5 • Pi.single a (1 : ℂ) = 0 := by
          intro a
          have hma := congrArg trMu (hxpar (Pi.single a 1))
          unfold normalTractorD at hma
          rw [i3b_trMu_trVec, hcov_eq] at hma
          have hz : trMu (0 : Fin 6 → ℂ) = 0 := by funext p; rfl
          rw [hz] at hma
          exact hma
        -- Take trace over a : Index to identify I x 5 = normalProlongationRho gAux σ x
        have hrho : I x 5 = normalProlongationRho gAux σ x := by
          have hsum0 : (∑ a : Index,
              (normalCovariantDerivative gAux (normalGradient gAux σ) x (Pi.single a 1) a +
                σ x * ((normalSchoutenSharp gAux x).mulVec (Pi.single a 1)) a +
                I x 5 * (Pi.single a (1 : ℂ) : Point) a)) = 0 := by
            refine Finset.sum_eq_zero fun a _ => ?_
            simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
              congrFun (hmid_eq a) a
          have hP_tr : (∑ a : Index, ((normalSchoutenSharp gAux x).mulVec (Pi.single a 1)) a) =
              normalSchoutenTrace gAux x := by
            unfold normalSchoutenTrace
            refine Finset.sum_congr rfl fun a _ => i3b_mulVec_single _ a a
          have h1_tr : (∑ a : Index, (Pi.single a (1 : ℂ) : Point) a) = 4 := by
            simp only [Pi.single_eq_same]
            exact i3b_card_index
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum0
          change normalLaplacian gAux σ x + σ x * _ + I x 5 * _ = 0 at hsum0
          rw [hP_tr, h1_tr] at hsum0
          unfold normalProlongationRho
          linear_combination (1 / 4 : ℂ) * hsum0
        have hI_eq : I x = normalProlongationI gAux σ x := by
          rw [← i3b_trVec_eta (I x), hxmu, hrho]
          rfl
        -- Lower middle slot in direction b with gAux x a m to get normalTraceFreeHessianSchouten = 0
        have htf : ∀ a b : Index, normalTraceFreeHessianSchouten gAux σ x a b = 0 := by
          intro a b
          have hlow0 : (∑ m : Index, gAux x a m *
              (normalCovariantDerivative gAux (normalGradient gAux σ) x (Pi.single b 1) m +
                σ x * ((normalSchoutenSharp gAux x).mulVec (Pi.single b 1)) m +
                I x 5 * (Pi.single b (1 : ℂ) : Point) m)) = 0 := by
            refine Finset.sum_eq_zero fun m _ => ?_
            have hm := congrFun (hmid_eq b) m
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
            rw [hm, mul_zero]
          simp only [mul_add, Finset.sum_add_distrib] at hlow0
          have ht1 : (∑ m : Index, gAux x a m *
              normalCovariantDerivative gAux (normalGradient gAux σ) x (Pi.single b 1) m) =
              normalHessian gAux σ x a b := by
            rw [i3b_lower_grad_covDeriv gAux σ x hxA hxd hxs hxσ b a,
              i3b_normalHessian_symm gAux σ x hxs hxσ b a]
          have ht2 : (∑ m : Index, gAux x a m *
              (σ x * ((normalSchoutenSharp gAux x).mulVec (Pi.single b 1)) m)) =
              normalSchouten gAux x a b * σ x := by
            have hmulvec : ∀ m, ((normalSchoutenSharp gAux x).mulVec (Pi.single b 1)) m =
                ∑ c : Index, (gAux x)⁻¹ m c * normalSchouten gAux x c b := by
              intro m
              simp only [Matrix.mulVec, dotProduct, normalSchoutenSharp, Matrix.mul_apply]
              rw [Finset.sum_eq_single b]
              · simp
              · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
              · intro hm; exact absurd (Finset.mem_univ b) hm
            simp_rw [hmulvec, Finset.mul_sum]
            rw [Finset.sum_comm]
            calc ∑ c : Index, ∑ m : Index,
                  gAux x a m * (σ x * ((gAux x)⁻¹ m c * normalSchouten gAux x c b))
                = ∑ c : Index, (∑ m : Index, gAux x a m * (gAux x)⁻¹ m c) *
                    (normalSchouten gAux x c b * σ x) := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun m _ => by ring
              _ = normalSchouten gAux x a b * σ x := by
                  simp_rw [i3b_mul_inv_entry hxd, Matrix.one_apply, ite_mul, one_mul, zero_mul]
                  simp
          have ht3 : (∑ m : Index, gAux x a m * (I x 5 * (Pi.single b (1 : ℂ) : Point) m)) =
              normalProlongationRho gAux σ x * gAux x a b := by
            rw [hrho, Finset.sum_eq_single b]
            · simp [mul_comm]
            · intro m _ hmb; simp [Pi.single_eq_of_ne hmb]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          rw [ht1, ht2, ht3] at hlow0
          unfold normalTraceFreeHessianSchouten
          unfold normalProlongationRho at hlow0
          linear_combination hlow0
        have hlam : normalProlongationLambda gAux σ x = Λ := by
          have hn := h54.2.1 gAux σ x
          rw [← hI_eq, hxnorm] at hn
          linear_combination -3 * hn.symm
        exact ⟨hxmu, hrho, hI_eq, htf, hlam⟩
      have hEin : IsMarkedEinsteinGerm Λ gE := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j
          exact ((hσ_an.inv hσ0_ne).pow 2).mul (hg_an i j)
        · exact hg_sym.mono fun y hy i j => by simp [gE, normalRescaledMetric, hy i j]
        · simp only [gE, normalRescaledMetric, σ, hI00, hg0, smul_smul]
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 he0_ne), one_smul]
        · filter_upwards [hg_an_ev, hg_det_ev, eventually_eventually_nhds.2 hg_sym,
            hσ_an.eventually_analyticAt, hσ_ev, hmid_ev] with
            x hxA hxd hxs hxσ hxσne hxmid b c
          have h5 := (h54.2.2.2.2.1 gAux σ x hxA hxd hxs hxσ hxσne hxmid.2.2.2.1 b c).2
          rw [hxmid.2.2.2.2] at h5
          exact h5
      obtain ⟨ι, hFin, S, hS, hSrec, _⟩ := h42 Λ gE hEin
      obtain ⟨_, _, C0, _, hC0, hC0rec, _, _, _⟩ := h57.1.1 Λ ι hFin S hS gE hSrec
      let C : CalibratedAffineTuple ι := { C0 with e0 := e0, beta0 := beta0 }
      have hC : IsCalibratedAffineObject Λ C := by
        exact ⟨hC0.1, hC0.2.1, hC0.2.2.1, hC0.2.2.2.1, hC0.2.2.2.2.1,
          he0_ne, hbeta0_ne, hroot, hC0.2.2.2.2.2.2.2.2.1, hC0.2.2.2.2.2.2.2.2.2.1,
          hC0.2.2.2.2.2.2.2.2.2.2⟩
      exact ⟨hmid_ev, hEin, ι, hFin, C, hC, hC0rec, rfl, rfl, hC.2.2.2.2.2.2.2.2.2.1⟩
    · -- (2b) Round-trip inverse fixed-mark comparisons and central optical-root transition factor
      intro Λ ι κ C₁ C₂ gE hC1 hC2 hrec1 hrec2
      have hEin : IsMarkedEinsteinGerm Λ gE := (h57d.2.2.1.2.2 Λ ι C₁ hC1).2 gE hrec1
      obtain ⟨ι', hFin', S, hS, hSrec, _⟩ := h42 Λ gE hEin
      have hIdIso : IsFixedMarkIsometryVia id gE gE := by
        refine ⟨analyticAt_id, rfl, hasFDerivAt_id 0, Filter.Eventually.of_forall fun x => ?_⟩
        simp [ActualNonlinearMetricPullback.pullback, ActualNonlinearMetricPullback.jacobian, fderiv_id]
      have h12 := (h57.1.2.2.1 Λ ι κ ι' ι' hFin' hFin' C₁ C₂ S S gE gE
        hC1 hC2 hrec1 hrec2 hS hS hSrec hSrec).2.2
      obtain ⟨_, eMetCal12, _, _, hEq12, _⟩ := h12
      obtain ⟨h12_rep, hh12_eq⟩ := Quot.exists_rep (eMetCal12 (Quot.mk _ ⟨id, hIdIso⟩))
      have hh12_base : id =ᶠ[𝓝 (0 : MPt)] h12_rep.1.base :=
        (hEq12 h12_rep ⟨id, hIdIso⟩).mp hh12_eq.symm
      have h21 := (h57.1.2.2.1 Λ κ ι ι' ι' hFin' hFin' C₂ C₁ S S gE gE
        hC2 hC1 hrec2 hrec1 hS hS hSrec hSrec).2.2
      obtain ⟨_, eMetCal21, _, _, hEq21, _⟩ := h21
      obtain ⟨h21_rep, hh21_eq⟩ := Quot.exists_rep (eMetCal21 (Quot.mk _ ⟨id, hIdIso⟩))
      have hh21_base : id =ᶠ[𝓝 (0 : MPt)] h21_rep.1.base :=
        (hEq21 h21_rep ⟨id, hIdIso⟩).mp hh21_eq.symm
      have he1_ne : C₁.e0 ≠ 0 := hC1.2.2.2.2.2.1
      have he2_ne : C₂.e0 ≠ 0 := hC2.2.2.2.2.2.1
      have hroot1 : C₁.beta0 * C₁.e0 ^ 2 = 1 := hC1.2.2.2.2.2.2.2.1
      have hroot2 : C₂.beta0 * C₂.e0 ^ 2 = 1 := hC2.2.2.2.2.2.2.2.1
      have hroot_trans : C₂.e0 / C₁.e0 ≠ 0 ∧ C₂.beta0 * (C₂.e0 / C₁.e0) ^ 2 = C₁.beta0 := by
        refine ⟨div_ne_zero he2_ne he1_ne, ?_⟩
        field_simp [he1_ne]
        linear_combination hroot2 - hroot1
      exact ⟨⟨h12_rep.1, h12_rep.2, hh12_base.symm⟩, ⟨h21_rep.1, h21_rep.2, hh21_base.symm⟩, hroot_trans⟩
    · -- (2c) Optical density root sign distinction (e0 = +1 vs e0 = -1 on flat Λ = 0)
      let Ipos : Point → Fin 6 → ℂ := fun _ => trVec 1 0 0
      let Ineg : Point → Fin 6 → ℂ := fun _ => trVec (-1) 0 0
      have hD0 : ∀ (s : ℂ) (x v : Point),
          normalTractorD i3FlatMetric (fun _ => trVec s 0 0) x v = 0 := by
        intro s x v
        have hmu : (fun _ : Point => trMu (trVec s 0 0)) = 0 := by
          funext _; exact i3b_trMu_trVec s 0 0
        have hzero_vec : (0 : Fin 6 → ℂ) = trVec 0 0 0 := by funext l; fin_cases l <;> rfl
        unfold normalTractorD normalCovariantDerivative christoffelAction
        dsimp only
        rw [hmu, i3b_trVec_zero, i3b_trVec_five, i3b_flat_schoutenSharp_zero]
        simp [metricPair, i3b_flat_connection_zero, fderiv_const_apply, hzero_vec, i3b_trMu_trVec]
        rfl
      have htr_pos : I3IsCalibratedParallelNormalTractor 0 i3FlatMetric Ipos 1 1 :=
        ⟨fun _ _ => analyticAt_const,
          Filter.Eventually.of_forall fun _ a b => FixedTangent.metric_symmetric a b,
          i3b_det_flatMetric_ne_zero 0, one_ne_zero, one_ne_zero, by ring, by simp [i3FlatMetric],
          analyticAt_const, rfl,
          Filter.Eventually.of_forall fun x v => hD0 1 x v,
          Filter.Eventually.of_forall fun _ => by
            simp [Ipos, trFormAt, i3b_trVec_zero, i3b_trVec_five, i3b_trMu_trVec, metricPair]⟩
      have htr_neg : I3IsCalibratedParallelNormalTractor 0 i3FlatMetric Ineg (-1) 1 :=
        ⟨fun _ _ => analyticAt_const,
          Filter.Eventually.of_forall fun _ a b => FixedTangent.metric_symmetric a b,
          i3b_det_flatMetric_ne_zero 0, by norm_num, one_ne_zero, by ring, by simp [i3FlatMetric],
          analyticAt_const, rfl,
          Filter.Eventually.of_forall fun x v => hD0 (-1) x v,
          Filter.Eventually.of_forall fun _ => by
            simp [Ineg, trFormAt, i3b_trVec_zero, i3b_trVec_five, i3b_trMu_trVec, metricPair]⟩
      have hm_pos : normalRescaledMetric i3FlatMetric (fun y => (Ipos y 0)⁻¹) = i3FlatMetric := by
        funext x; simp [normalRescaledMetric, Ipos, i3b_trVec_zero]
      have hm_neg : normalRescaledMetric i3FlatMetric (fun y => (Ineg y 0)⁻¹) = i3FlatMetric := by
        funext x; simp [normalRescaledMetric, Ineg, i3b_trVec_zero]
      have hne : Ipos 0 ≠ Ineg 0 := by
        intro h
        have h0 := congrFun h 0
        norm_num [Ipos, Ineg, i3b_trVec_zero] at h0
      have h23_pos : (i3ExteriorSquareOfTractor (Ipos 0)) 2 3 = 1 := by
        simp [i3ExteriorSquareOfTractor, i3ExteriorSquareMap, i3ExteriorSquareMapOver,
          i3Block4, i3SympJOver, Ipos, i3b_trVec_zero]
      have h23_neg : (i3ExteriorSquareOfTractor (Ineg 0)) 2 3 = -1 := by
        simp [i3ExteriorSquareOfTractor, i3ExteriorSquareMap, i3ExteriorSquareMapOver,
          i3Block4, i3SympJOver, Ineg, i3b_trVec_zero]
      have hu_const : ∀ c : ℂ, normalScaleUpsilon i3FlatMetric (fun _ : Point => c) 0 = 0 := by
        intro c
        unfold normalScaleUpsilon normalGradient
        have h0 : (fun i : Index => fderiv ℂ (fun _ : Point => c) 0 (Pi.single i 1)) = 0 := by
          funext i; simp [fderiv_const_apply]
        rw [h0, Matrix.mulVec_zero, smul_zero]
      have hsc_pos : normalTractorScaleChange i3FlatMetric (fun y => (Ipos y 0)⁻¹) 0 (Ipos 0) = trI 0 := by
        have hfn : (fun y : Point => (Ipos y 0)⁻¹) = fun _ => (1 : ℂ) := by
          funext _; simp [Ipos, i3b_trVec_zero]
        rw [hfn]
        funext l
        fin_cases l <;>
          simp [normalTractorScaleChange, hu_const, Ipos, trI, i3b_trVec_zero, i3b_trVec_five,
            i3b_trMu_trVec, metricPair, trVec]
      have hsc_neg : normalTractorScaleChange i3FlatMetric (fun y => (Ineg y 0)⁻¹) 0 (Ineg 0) = trI 0 := by
        have hfn : (fun y : Point => (Ineg y 0)⁻¹) = fun _ => (-1 : ℂ) := by
          funext _; simp [Ineg, i3b_trVec_zero]
        rw [hfn]
        funext l
        fin_cases l <;>
          simp [normalTractorScaleChange, hu_const, Ineg, trI, i3b_trVec_zero, i3b_trVec_five,
            i3b_trMu_trVec, metricPair, trVec]
      exact ⟨htr_pos, htr_neg, hm_pos, hm_neg, hne, h23_pos, h23_neg, hsc_pos, hsc_neg⟩
  · -- Clause (3): Null-direction constancy implies full parallelism
    refine ⟨i3b_null_span_zero, ?_⟩
    intro g I x hsym hdet
    constructor
    · intro hnull v
      exact i3b_null_span_zero (g x) (i3b_normalTractorDLin g I x) hsym hdet hnull v
    · intro hall v _
      exact hall v
  · -- Clause (4): Flat normalization test σ_C(x) = 1 + C η(x, x) and JetAlgebra 1 contrast
    refine ⟨i3b_flat_test_all h54, ?_, ?_⟩
    · intro C₁ C₂ hne
      have h1 := i3b_flat_test_all h54 C₁
      have h2 := i3b_flat_test_all h54 C₂
      refine ⟨h1.1.trans h2.1.symm, ?_, ?_, ?_⟩
      · ext v; exact (h1.2.1 v).trans (h2.2.1 v).symm
      · rw [h1.2.2.2.2.2.1 0, h2.2.2.2.2.2.1 0]
        intro h; exact hne (by linear_combination -(1 / 2 : ℂ) * h)
      · rw [h1.2.2.2.2.2.2.2.2.2.2.2.1 0, h2.2.2.2.2.2.2.2.2.2.2.2.1 0]
        intro h; exact hne (by linear_combination (1 / 12 : ℂ) * h)
    · intro x
      have hfn : (fun t : ℂ => normalProlongationLambda i3FlatMetric (i3FlatTestDensity t) x) =
          fun t => 12 * t := funext fun t => (i3b_flat_test_all h54 t).2.2.2.2.2.2.2.2.2.2.2.1 x
      have hjet : jetTrunc 1 (fun t => normalProlongationLambda i3FlatMetric (i3FlatTestDensity t) x) =
          (12 : ℂ) • Amplitude.parameter 1 := by
        rw [hfn]
        unfold jetTrunc jetTruncPoly ampTaylorCoeff
        have hd0 : iteratedDeriv 0 (fun t : ℂ => 12 * t) 0 = 0 := by simp
        have hd1 : iteratedDeriv 1 (fun t : ℂ => 12 * t) 0 = 12 := by
          rw [iteratedDeriv_one]
          simp
        simp [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one, hd0, hd1,
          Algebra.smul_def, Amplitude.parameter]
      have hres : Amplitude.residue 1
          (jetTrunc 1 (fun t => normalProlongationLambda i3FlatMetric (i3FlatTestDensity t) x)) = 0 := by
        rw [hjet, map_smul, Amplitude.residue_parameter, smul_zero]
      have hp_ne : Amplitude.parameter 1 ≠ 0 := by
        simpa [Amplitude.highestGenerator] using Amplitude.highestGenerator_ne_zero 0
      have hne0 : jetTrunc 1 (fun t => normalProlongationLambda i3FlatMetric (i3FlatTestDensity t) x) ≠ 0 := by
        rw [hjet]
        intro h
        have := congrArg ((12 : ℂ)⁻¹ • ·) h
        simp [smul_smul] at this
        exact hp_ne this
      exact ⟨hjet, hres, hne0⟩
  · -- Clause (5): Finite-jet Vandermonde projective fiber gluing
    refine ⟨fun R _ => i3b_vandermonde_ring, ?_, ?_⟩
    · intro k M N w₁ w₂ w₃ hM hN h12 h13 h23 hc1 hc2 hc3
      have hunit_of_res : ∀ x : Amplitude.JetAlgebra k, Amplitude.residue k x ≠ 0 → IsUnit x := by
        intro x hx
        by_contra hnu
        have hmem : x ∈ IsLocalRing.maximalIdeal (Amplitude.JetAlgebra k) :=
          (IsLocalRing.mem_maximalIdeal x).2 (mem_nonunits_iff.mpr hnu)
        have hmax_eq : IsLocalRing.maximalIdeal (Amplitude.JetAlgebra k) =
            Amplitude.parameterIdeal k :=
          (Amplitude.unique_maximalIdeal k).unique (IsLocalRing.maximalIdeal.isMaximal _)
            (Amplitude.parameterIdeal_isMaximal k)
        rw [hmax_eq, ← Amplitude.residue_kernel k] at hmem
        exact hx hmem
      have hu12 : IsUnit (w₂ - w₁) := hunit_of_res _ (by
        rw [map_sub]; exact sub_ne_zero.mpr h12.symm)
      have hu13 : IsUnit (w₃ - w₁) := hunit_of_res _ (by
        rw [map_sub]; exact sub_ne_zero.mpr h13.symm)
      have hu23 : IsUnit (w₃ - w₂) := hunit_of_res _ (by
        rw [map_sub]; exact sub_ne_zero.mpr h23.symm)
      obtain ⟨a, ha, hMeq, _⟩ := i3b_vandermonde_ring M N w₁ w₂ w₃ hM hN hu12 hu13 hu23 hc1 hc2 hc3
      exact ⟨a, ha, hMeq⟩
    · let M : Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra 1) := !![1, Amplitude.parameter 1; 0, 1]
      let N : Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra 1) := 1
      have hMdet : IsUnit M.det := by simp [M, Matrix.det_fin_two]
      have hNdet : IsUnit N.det := by simp [N]
      have hres : ∀ i j : Fin 2, Amplitude.residue 1 (M i j) = Amplitude.residue 1 (N i j) := by
        intro i j
        fin_cases i <;> fin_cases j <;> simp [M, N, Amplitude.residue_parameter]
      have hno : ¬ ∃ a : Amplitude.JetAlgebra 1, M = a • N := by
        rintro ⟨a, ha⟩
        have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra 1) => X 0 1) ha
        simp [M, N] at h01
        have hp_ne : Amplitude.parameter 1 ≠ 0 := by
          simpa [Amplitude.highestGenerator] using Amplitude.highestGenerator_ne_zero 0
        exact hp_ne h01
      exact ⟨hMdet, hNdet, hres, hno⟩
  · -- Clause (6): Naturality under rooted physical operator comparisons and OpNormalizedCompIsoV2
    refine ⟨?_, ?_⟩
    · -- (6a) Rooted physical operator comparisons
      intro Λ κ κ' hFinκ' O₂ S₂ g₂ hO₂ hrec₂ hS₂ hS₂rec hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm₂
      rcases hO₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC₂, _, _⟩
      obtain ⟨ρ₂', hρ₂'_pos, hρ₂'_le, _, h57_2b, _⟩ :=
        h57.2.1.2 Λ κ κ' hFinκ' (opToCalibratedAffine O₂) S₂ g₂ hC₂ hrec₂ hS₂ hS₂rec
          hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm₂
      refine ⟨ρ₂', hρ₂'_pos, hρ₂'_le, ?_⟩
      intro ι α β _ _ O₁ g₁ hO₁ hrec₁ ρ' hρ'_pos hρ'_le comp rs rt Cs Ct hComp
      rcases hO₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hC₁, _, _⟩
      have hEin₁ : IsMarkedEinsteinGerm Λ g₁ :=
        (h57d.2.2.1.2.2 Λ ι (opToCalibratedAffine O₁) hC₁).2 g₁ hrec₁
      obtain ⟨ι', hFinι', S₁, hS₁, hS₁rec, _⟩ := h42 Λ g₁ hEin₁
      have hArr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₂)
          ρ' E₂ φ₂ ψ₂ comp.affHom comp.spin := hComp.1
      have hIso : IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ comp.affHom.base comp.spin :=
        ((h57_2b ι ι' hFinι' (opToCalibratedAffine O₁) S₁ g₁ hC₁ hrec₁ hS₁ hS₁rec ρ' hρ'_pos hρ'_le).1
          comp.affHom comp.spin hArr).1
      have hSpinInv := i3b_fullSpin_invariance comp.spin (Λ / 6)
      exact ⟨hArr, hIso, hSpinInv.1, hSpinInv.2⟩
    · -- (6b) Normalized inner comparison units OpNormalizedCompIsoV2 act trivially on 𝒰₁ & classical data
      intro ι κ O₁ O₂ c₁ c₂ P hNorm
      rcases hNorm with ⟨⟨hAffGerm, hSpinEq⟩, W_op, hW_op, hW_sky, hP_cond, _⟩
      refine ⟨hAffGerm.1, hAffGerm, hSpinEq, congrArg i3FullSpinMatrix hSpinEq, W_op,
        hW_op, hW_sky, ?_⟩
      intro i j V_src V_tgt hVs_open hVs_con hVs_sub hVt_open hVt_con hVt_sub hMap1 hMap2 A hA hU1
      rcases hP_cond i j with ⟨_, hP_u1, hP_adjL, _, hP_conj, _⟩
      have hW_open : IsOpen (W_op i j) := (hW_op i j).1
      have hW_con : f1IsConic (W_op i j) := (hW_op i j).2.1
      have hconj := hP_conj V_src V_tgt hVs_open hVs_con hVs_sub hVt_open hVt_con hVt_sub
        hMap1 hMap2 0 A hA
      have hP0_Vt : ∀ q ∈ V_tgt, P i j 0 q.1 q.2 = 1 := fun q hq => hP_u1.2 q (hVt_sub hq)
      have hPadj0_Vt : ∀ q ∈ V_tgt, f1ZAdjoint 0 (P i j) 0 q.1 q.2 = 1 := fun q hq =>
        i3b_f1ZAdjoint_firstUnit_zero hW_con hP_u1.2 (hVt_sub hq)
      have hPadj_neg1 : ∀ q ∈ V_tgt,
          f1ZAdjoint 0 (P i j) (-1) q.1 q.2 = -(P i j (-1) q.1 q.2) := by
        intro q hq
        have hprod := (i3b_f1ZProd_firstUnit_pieces hW_open
          (fun x hx => i3b_f1ZAdjoint_firstUnit_zero hW_con hP_u1.2 hx) hP_u1.2 (hVt_sub hq)).2
        have hone := hP_adjL (-1) q (hVt_sub hq)
        have hf1one : f1ZOne (-1) q.1 q.2 = 0 := by simp [f1ZOne, f1OfDrop, f1DropOne]
        rw [hprod, hf1one] at hone
        linear_combination hone
      have hmod : f1ModFNeg2 V_tgt (c₂.kOp i j A) (c₁.kOp i j A) := by
        constructor
        · intro q hq
          rw [hconj 0 q hq]
          have hPH0 : ∀ x ∈ V_tgt, f1ZProd 0 0 (P i j) (c₁.kOp i j A) 0 x.1 x.2 = 1 := fun x hx =>
            (i3b_f1ZProd_firstUnit_pieces hVt_open hP0_Vt hU1.2 hx).1
          rw [(i3b_f1ZProd_firstUnit_pieces hVt_open hPH0 hPadj0_Vt hq).1, hU1.2 q hq]
        · intro q hq
          rw [hconj (-1) q hq]
          have hPH0 : ∀ x ∈ V_tgt, f1ZProd 0 0 (P i j) (c₁.kOp i j A) 0 x.1 x.2 = 1 := fun x hx =>
            (i3b_f1ZProd_firstUnit_pieces hVt_open hP0_Vt hU1.2 hx).1
          have hPHm1 := (i3b_f1ZProd_firstUnit_pieces hVt_open hP0_Vt hU1.2 hq).2
          rw [(i3b_f1ZProd_firstUnit_pieces hVt_open hPH0 hPadj0_Vt hq).2, hPHm1, hPadj_neg1 q hq]
          ring
      exact ⟨hmod, fun q hq => hmod.2 q hq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
