module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_1_normal_spin_transport_and_defect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of Proposition J.1 (`S_j_1_normal_spin_transport_and_defect_v1_v1`)

Proves `T_j_1_normal_spin_transport_and_defect_v1` (manuscript L5020–5108) with ZERO Einstein
assumption and ZERO division by `Λ`:
1. Conformal tractor splitting transformation, tractor inner-product preservation, conformal
   Schouten law, and conformal intertwining of `normalTractorD` (`NormalTractorChangeLaws.conformal`);
2. Pre-admission rank-4 normal spin connection, exterior-square Pfaffian, and exact covariant
   connection identity for arbitrary Schouten image `P_v_sharp`;
3. Exact off-shell normal-tractor defect `(0, E_{ab}, -(1/3) ∇^b E_{ab})`, selected-scale
   `σ = 1` specialization, and `D I = 0 ↔ E = 0` equivalence.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter
open ActualMetricCovariantSlotCommutator
  (ordinaryMetricInverse analyticAt_connection connection_torsion_free)
open ActualCoordinateCalculus
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped Topology BigOperators Matrix

/-! ### Section 1: Basic Metric, Tractor, and Coordinate-Derivative Helpers -/

private theorem j1_card_index : (∑ _ : Index, (1 : ℂ)) = 4 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4
  rw [Fintype.card_prod, Fintype.card_fin]
  norm_num

private theorem j1_trVec_zero (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 0 = σ := rfl
private theorem j1_trVec_five (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 5 = ρ := rfl

private theorem j1_trMu_trVec (σ : ℂ) (μ : Point) (ρ : ℂ) : trMu (trVec σ μ ρ) = μ := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

private theorem j1_trVec_eq_iff (u v : Fin 6 → ℂ) :
    u = v ↔ u 0 = v 0 ∧ trMu u = trMu v ∧ u 5 = v 5 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, hmu, h5⟩
    funext l
    fin_cases l
    · exact h0
    · exact congrFun hmu (0, 0)
    · exact congrFun hmu (0, 1)
    · exact congrFun hmu (1, 0)
    · exact congrFun hmu (1, 1)
    · exact h5

private theorem j1_inv_symm {M : Matrix Index Index ℂ}
    (hsym : ∀ a b, M a b = M b a) (a b : Index) :
    M⁻¹ a b = M⁻¹ b a := by
  have hT : M.transpose = M := Matrix.ext fun i j => hsym j i
  have hinvT : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hT]
  exact congrArg (fun N : Matrix Index Index ℂ => N b a) hinvT

private theorem j1_mul_inv_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M a m * M⁻¹ m b) = (1 : Matrix Index Index ℂ) a b :=
  congrArg (fun N : Matrix Index Index ℂ => N a b)
    (Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet))

private theorem j1_inv_mul_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M⁻¹ a m * M m b) = (1 : Matrix Index Index ℂ) a b :=
  congrArg (fun N : Matrix Index Index ℂ => N a b)
    (Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet))

private theorem j1_inv_smul {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hinv : (c⁻¹ • M⁻¹) * (c • M) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
  exact Matrix.inv_eq_left_inv hinv

private theorem j1_det_smul_ne_zero {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ}
    (hdet : M.det ≠ 0) : (c • M).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hdet

private theorem j1_metricPair_symm {M : Matrix Index Index ℂ}
    (hsym : ∀ a b, M a b = M b a) (u v : Point) :
    metricPair M u v = metricPair M v u := by
  simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym a b]; ring

private theorem j1_coordPartial_const (c : ℂ) (x : Point) (a : Index) :
    coordPartial a (fun _ => c) x = 0 := by
  rw [coordPartial_eq_fderiv _ x (differentiableAt_const c) a, (hasFDerivAt_const (𝕜 := ℂ) c x).fderiv]
  rfl

private theorem j1_coordPartial_neg {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a (fun y => -f y) x = -coordPartial a f x := by
  rw [coordPartial_eq_fderiv _ x hf.fun_neg a, coordPartial_eq_fderiv f x hf a, fderiv_fun_neg]
  rfl

private theorem j1_coordPartial_const_mul (c : ℂ) {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a (fun y => c * f y) x = c * coordPartial a f x := by
  rw [coordPartial_mul (fun _ => c) f x (differentiableAt_const c) hf a,
    j1_coordPartial_const, zero_mul, zero_add]

private theorem j1_coordPartial_div_const {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (c : ℂ) (a : Index) :
    coordPartial a (fun y => f y / c) x = coordPartial a f x / c := by
  simp_rw [div_eq_mul_inv]
  rw [coordPartial_mul f (fun _ => c⁻¹) x hf (differentiableAt_const _) a,
    j1_coordPartial_const, mul_zero, add_zero]

private theorem j1_coordPartial_inv {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (hx : f x ≠ 0) (a : Index) :
    coordPartial a (fun y => (f y)⁻¹) x = -(coordPartial a f x) / (f x ^ 2) := by
  have hev : (fun y => f y * (f y)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
    (hf.continuousAt.eventually_ne hx).mono fun y hy => mul_inv_cancel₀ hy
  have h0 : coordPartial a (fun y => f y * (f y)⁻¹) x = 0 :=
    (coordPartial_congr hev a).trans (j1_coordPartial_const 1 x a)
  rw [coordPartial_mul f (fun y => (f y)⁻¹) x hf (hf.inv hx) a] at h0
  have h1 : f x * coordPartial a (fun y => (f y)⁻¹) x = -(coordPartial a f x * (f x)⁻¹) :=
    eq_neg_of_add_eq_zero_right h0
  calc coordPartial a (fun y => (f y)⁻¹) x
      = (f x)⁻¹ * (f x * coordPartial a (fun y => (f y)⁻¹) x) := by
        rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = (f x)⁻¹ * (-(coordPartial a f x * (f x)⁻¹)) := by rw [h1]
    _ = -(coordPartial a f x) / (f x ^ 2) := by field_simp [hx]

private theorem j1_coordPartial_matInv (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a i j : Index) :
    coordPartial a (fun y => (g y)⁻¹ i j) x =
      -∑ p : Index, ∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j := by
  have hinvA : ∀ p q, AnalyticAt ℂ (fun y => (g y)⁻¹ p q) x :=
    fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  have hrow : ∀ p : Index,
      ∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x) = 0 := by
    intro p
    have hev : (fun y => ∑ q : Index, g y p q * (g y)⁻¹ q j) =ᶠ[𝓝 x]
        fun _ => (1 : Matrix Index Index ℂ) p j :=
      hdet_ev.mono fun y hy => j1_mul_inv_entry hy p j
    have h0 : coordPartial a (fun y => ∑ q : Index, g y p q * (g y)⁻¹ q j) x = 0 :=
      (coordPartial_congr hev a).trans (j1_coordPartial_const _ x a)
    rw [coordPartial_finset_sum Finset.univ _ x
      (fun q _ => (hg p q).differentiableAt.fun_mul (hinvA q j).differentiableAt) a] at h0
    refine (Finset.sum_congr rfl fun q _ => ?_).symm.trans h0
    exact coordPartial_mul (fun y => g y p q) (fun y => (g y)⁻¹ q j) x
      (hg p q).differentiableAt (hinvA q j).differentiableAt a
  have hsum : ∑ p : Index, (g x)⁻¹ i p *
      (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) = 0 := by
    simp_rw [hrow, mul_zero, Finset.sum_const_zero]
  have hsplit : ∑ p : Index, (g x)⁻¹ i p *
      (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
        g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) =
      (∑ p : Index, ∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j) +
      coordPartial a (fun y => (g y)⁻¹ i j) x := by
    have h1 : ∀ p : Index, (g x)⁻¹ i p *
        (∑ q : Index, (metricFirst g x a p q * (g x)⁻¹ q j +
          g x p q * coordPartial a (fun y => (g y)⁻¹ q j) x)) =
        (∑ q : Index, (g x)⁻¹ i p * metricFirst g x a p q * (g x)⁻¹ q j) +
        (∑ q : Index, ((g x)⁻¹ i p * g x p q) * coordPartial a (fun y => (g y)⁻¹ q j) x) := by
      intro p
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, j1_inv_mul_entry hdet, Matrix.one_apply]
    simp
  rw [hsplit] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem j1_metric_compat (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a b c : Index) :
    metricFirst g x a b c =
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * g x m c) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x b m) := by
  have hsx : ∀ i j, g x i j = g x j i := hsym.self_of_nhds
  have hgi : g x * ordinaryMetricInverse g x = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet)
  have h1 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * g x m c) =
      lowerConnection (metricFirst g x) a b c := by
    have hl := lower_connection g (ordinaryMetricInverse g) x hgi a b c
    rw [← hl]
    refine Finset.sum_congr rfl fun m _ => by rw [hsx m c, mul_comm]
  have h2 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x b m) =
      lowerConnection (metricFirst g x) a c b := by
    have hl := lower_connection g (ordinaryMetricInverse g) x hgi a c b
    rw [← hl]
    refine Finset.sum_congr rfl fun m _ => by rw [mul_comm]
  have hmf : ∀ i p q, metricFirst g x i p q = metricFirst g x i q p := fun i p q =>
    coordPartial_congr (hsym.mono fun y hy => hy p q) i
  rw [h1, h2]
  simp only [lowerConnection, hmf a c b, hmf c a b, hmf b a c]
  ring

private theorem j1_inv_metric_compat (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a p q : Index) :
    coordPartial a (fun y => (g y)⁻¹ p q) x =
      -(∑ m : Index, connection g (ordinaryMetricInverse g) x a m p * (g x)⁻¹ m q) -
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a m q * (g x)⁻¹ p m) := by
  rw [j1_coordPartial_matInv g x hg hdet a p q]
  have hmc : ∀ r s, metricFirst g x a r s =
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a r m * g x m s) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a s m * g x r m) :=
    fun r s => j1_metric_compat g x hdet hsym a r s
  have hsum : (∑ r : Index, ∑ s : Index, (g x)⁻¹ p r * metricFirst g x a r s * (g x)⁻¹ s q) =
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a m p * (g x)⁻¹ m q) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a m q * (g x)⁻¹ p m) := by
    have hsplit : ∀ r s, (g x)⁻¹ p r * metricFirst g x a r s * (g x)⁻¹ s q =
        (∑ m : Index, (g x)⁻¹ p r * connection g (ordinaryMetricInverse g) x a r m *
          (g x m s * (g x)⁻¹ s q)) +
        (∑ m : Index, ((g x)⁻¹ p r * g x r m) *
          connection g (ordinaryMetricInverse g) x a s m * (g x)⁻¹ s q) := by
      intro r s
      rw [hmc r s, mul_add, add_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : (∑ r : Index, ∑ s : Index, ∑ m : Index,
          (g x)⁻¹ p r * connection g (ordinaryMetricInverse g) x a r m *
            (g x m s * (g x)⁻¹ s q)) =
        ∑ m : Index, connection g (ordinaryMetricInverse g) x a m q * (g x)⁻¹ p m := by
      calc _ = ∑ r : Index, ∑ m : Index,
            (g x)⁻¹ p r * connection g (ordinaryMetricInverse g) x a r m *
              (∑ s : Index, g x m s * (g x)⁻¹ s q) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum]
        _ = ∑ r : Index, (g x)⁻¹ p r * connection g (ordinaryMetricInverse g) x a r q := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp_rw [j1_mul_inv_entry hdet, Matrix.one_apply, mul_ite, mul_one, mul_zero]
            simp
        _ = _ := Finset.sum_congr rfl fun r _ => mul_comm _ _
    have hB : (∑ r : Index, ∑ s : Index, ∑ m : Index,
          ((g x)⁻¹ p r * g x r m) *
            connection g (ordinaryMetricInverse g) x a s m * (g x)⁻¹ s q) =
        ∑ m : Index, connection g (ordinaryMetricInverse g) x a m p * (g x)⁻¹ m q := by
      calc _ = ∑ s : Index, ∑ m : Index,
            (∑ r : Index, (g x)⁻¹ p r * g x r m) *
              connection g (ordinaryMetricInverse g) x a s m * (g x)⁻¹ s q := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => by rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = ∑ s : Index, connection g (ordinaryMetricInverse g) x a s p * (g x)⁻¹ s q := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [j1_inv_mul_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
            simp
    rw [hA, hB, add_comm]
  rw [hsum]; ring

private theorem j1_generationRicci_eq_trace_raisedCurvature (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (b c : Index) :
    generationRicci g x b c =
      ∑ a : Index, raisedCurvature g (ordinaryMetricInverse g) x a b c a := by
  unfold generationRicci WaveMetricGeometry.ricci curvature
  calc ∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
        ∑ m : Index, g x d m * raisedCurvature g (ordinaryMetricInverse g) x a b c m
      = ∑ a : Index, ∑ m : Index,
          (∑ d : Index, (g x)⁻¹ a d * g x d m) *
            raisedCurvature g (ordinaryMetricInverse g) x a b c m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by
          change (g x)⁻¹ a d * (g x d m * raisedCurvature g (ordinaryMetricInverse g) x a b c m) = _
          ring
    _ = ∑ a : Index, raisedCurvature g (ordinaryMetricInverse g) x a b c a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [j1_inv_mul_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
        simp

private theorem j1_generationRicci_symm (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c : Index) :
    generationRicci g x b c = generationRicci g x c b := by
  rw [j1_generationRicci_eq_trace_raisedCurvature g x hdet b c,
    j1_generationRicci_eq_trace_raisedCurvature g x hdet c b]
  have hinvA : ∀ i j, AnalyticAt ℂ (fun y => (g y)⁻¹ i j) x :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i j
  have hsym_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i :=
    eventually_eventually_nhds.2 hsym
  have hconn_sym_ev : ∀ᶠ y in 𝓝 x, ∀ p q m,
      connection g (ordinaryMetricInverse g) y p q m =
        connection g (ordinaryMetricInverse g) y q p m :=
    hsym_ev.mono fun y hy p q m => connection_torsion_free g y hy p q m
  have hconn_sym := hconn_sym_ev.self_of_nhds
  have htr_ev : ∀ d : Index, (fun y => ∑ a : Index, connection g (ordinaryMetricInverse g) y a d a) =ᶠ[𝓝 x]
      fun y => (1 / 2 : ℂ) * ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y d a n := by
    intro d
    filter_upwards [hsym_ev] with y hy
    have hsy : ∀ i j, g y i j = g y j i := hy.self_of_nhds
    have hisy : ∀ i j, (g y)⁻¹ i j = (g y)⁻¹ j i := j1_inv_symm hsy
    have hmf : ∀ i p q, metricFirst g y i p q = metricFirst g y i q p := fun i p q =>
      coordPartial_congr (hy.mono fun z hz => hz p q) i
    have hzero : (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n *
        (metricFirst g y a d n - metricFirst g y n a d)) = 0 := by
      have hswap : (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y n a d) =
          ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y a d n := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
        rw [hisy a n, hmf n a d]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
    have hexp : (∑ a : Index, connection g (ordinaryMetricInverse g) y a d a) =
        (1 / 2 : ℂ) * (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y d a n) +
        (1 / 2 : ℂ) * (∑ a : Index, ∑ n : Index, (g y)⁻¹ a n *
          (metricFirst g y a d n - metricFirst g y n a d)) := by
      simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, ordinaryMetricInverse]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      change (g y)⁻¹ a n * ((metricFirst g y a d n + metricFirst g y d a n -
          metricFirst g y n a d) / 2) = _
      ring
    rw [hexp, hzero, mul_zero, add_zero]
  have hterm2_sym : (∑ a : Index, coordPartial b (fun y => connection g (ordinaryMetricInverse g) y a c a) x) =
      ∑ a : Index, coordPartial c (fun y => connection g (ordinaryMetricInverse g) y a b a) x := by
    have hcalc : ∀ p q : Index,
        (∑ a : Index, coordPartial p (fun y => connection g (ordinaryMetricInverse g) y a q a) x) =
        (1 / 2 : ℂ) * ((∑ a : Index, ∑ n : Index, (g x)⁻¹ a n *
            coordPartial p (coordPartial q (fun y => g y a n)) x) -
          (∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n)) := by
      intro p q
      rw [← coordPartial_finset_sum Finset.univ _ x
        (fun a _ => (analyticAt_connection g x hg hdet a q a).differentiableAt) p]
      rw [coordPartial_congr (htr_ev q) p]
      have htermA : ∀ a n : Index, AnalyticAt ℂ (fun y => (g y)⁻¹ a n * metricFirst g y q a n) x :=
        fun a n => (hinvA a n).fun_mul (analytic_coordPartial_at (fun y => g y a n) x (hg a n) q)
      rw [j1_coordPartial_const_mul (1 / 2 : ℂ)
        (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          Finset.analyticAt_fun_sum Finset.univ fun n _ => htermA a n).differentiableAt p]
      congr 1
      rw [coordPartial_finset_sum Finset.univ _ x
        (fun a _ => (Finset.analyticAt_fun_sum Finset.univ fun n _ => htermA a n).differentiableAt) p]
      have hinner : ∀ a : Index,
          coordPartial p (fun y => ∑ n : Index, (g y)⁻¹ a n * metricFirst g y q a n) x =
          (∑ n : Index, (g x)⁻¹ a n * coordPartial p (coordPartial q (fun y => g y a n)) x) -
          (∑ n : Index, ∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) := by
        intro a
        rw [coordPartial_finset_sum Finset.univ _ x (fun n _ => (htermA a n).differentiableAt) p,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [coordPartial_mul (fun y => (g y)⁻¹ a n) (fun y => metricFirst g y q a n) x
          (hinvA a n).differentiableAt
          (analytic_coordPartial_at (fun y => g y a n) x (hg a n) q).differentiableAt p,
          j1_coordPartial_matInv g x hg hdet p a n]
        have hsum_neg : -(∑ r : Index, ∑ s : Index, (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n) *
              metricFirst g x q a n =
            -(∑ r : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) := by
          rw [neg_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
        rw [hsum_neg]
        change -(∑ r : Index, ∑ s : Index,
            (g x)⁻¹ a r * metricFirst g x p r s * (g x)⁻¹ s n * metricFirst g x q a n) +
          (g x)⁻¹ a n * coordPartial p (coordPartial q (fun y => g y a n)) x = _
        ring
      simp_rw [hinner, Finset.sum_sub_distrib]
    rw [hcalc b c, hcalc c b]
    congr 1
    have h1 : (∑ a : Index, ∑ n : Index, (g x)⁻¹ a n *
          coordPartial b (coordPartial c (fun y => g y a n)) x) =
        ∑ a : Index, ∑ n : Index, (g x)⁻¹ a n *
          coordPartial c (coordPartial b (fun y => g y a n)) x :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by
        rw [coordPartial_commute (fun y => g y a n) x (hg a n) b c]
    have h2 : (∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
          (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n) =
        ∑ a : Index, ∑ n : Index, ∑ r : Index, ∑ s : Index,
          (g x)⁻¹ a r * metricFirst g x c r s * (g x)⁻¹ s n * metricFirst g x b a n := by
      have hisx : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := j1_inv_symm hsym.self_of_nhds
      calc _ = ∑ a : Index, ∑ r : Index, ∑ n : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ a : Index, ∑ n : Index, ∑ s : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_comm
        _ = ∑ r : Index, ∑ a : Index, ∑ s : Index, ∑ n : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ s : Index, ∑ a : Index, ∑ n : Index,
              (g x)⁻¹ a r * metricFirst g x b r s * (g x)⁻¹ s n * metricFirst g x c a n :=
            Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ r : Index, ∑ s : Index, ∑ a : Index, ∑ n : Index,
              (g x)⁻¹ r a * metricFirst g x c a n * (g x)⁻¹ n s * metricFirst g x b r s := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
            rw [hisx a r, hisx s n]; ring
    rw [h1, h2]
  unfold raisedCurvature
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ a : Index, coordPartial a (fun y => connection g (ordinaryMetricInverse g) y b c a) x) =
      ∑ a : Index, coordPartial a (fun y => connection g (ordinaryMetricInverse g) y c b a) x :=
    Finset.sum_congr rfl fun a _ => coordPartial_congr (hconn_sym_ev.mono fun y hy => hy b c a) a
  have ht3 : (∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x a n a *
          connection g (ordinaryMetricInverse g) x b c n) =
      ∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x a n a *
          connection g (ordinaryMetricInverse g) x c b n :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => by rw [hconn_sym b c n]
  have ht4 : (∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x b n a *
          connection g (ordinaryMetricInverse g) x a c n) =
      ∑ a : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x c n a *
          connection g (ordinaryMetricInverse g) x a b n := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hconn_sym a c n, hconn_sym b n a]; ring
  rw [ht1, hterm2_sym, ht3, ht4]

private theorem j1_normalSchouten_symm (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c : Index) :
    normalSchouten g x b c = normalSchouten g x c b := by
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
  have hr : WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x c b :=
    j1_generationRicci_symm g x hg hdet hsym b c
  rw [hr, hsym.self_of_nhds b c]

private theorem j1_normalSchoutenTrace_eq (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) :
    normalSchoutenTrace g x =
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 6 := by
  have his : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := j1_inv_symm hsym
  unfold normalSchoutenTrace normalSchoutenSharp normalSchouten
  simp only [Matrix.mul_apply, Matrix.of_apply, WaveMetricGeometry.schouten]
  have hsplit : ∀ i j : Index, (g x)⁻¹ i j *
      ((WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x j i -
        WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 6 * g x j i) / 2) =
      ((g x)⁻¹ j i * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x j i) / 2 -
      (WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 12) *
        ((g x)⁻¹ i j * g x j i) := by
    intro i j; rw [his i j]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have htr1 : (∑ i : Index, ∑ j : Index, (g x)⁻¹ i j * g x j i) = 4 := by
    simp_rw [j1_inv_mul_entry hdet, Matrix.one_apply, ite_true]
    exact j1_card_index
  have htr2 : (∑ i : Index, ∑ j : Index,
      (g x)⁻¹ j i * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x j i) =
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x := by
    rw [Finset.sum_comm]; rfl
  rw [htr1, htr2]; ring

private theorem j1_generationRicci_eq_normalSchouten (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) (b c : Index) :
    generationRicci g x b c =
      2 * normalSchouten g x b c + normalSchoutenTrace g x * g x b c := by
  rw [j1_normalSchoutenTrace_eq g x hdet hsym]
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten, generationRicci]
  ring

private theorem j1_generationEinsteinTrace_eq (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) :
    generationEinsteinTrace g x = (3 / 2 : ℂ) * normalSchoutenTrace g x := by
  rw [j1_normalSchoutenTrace_eq g x hdet hsym]
  unfold generationEinsteinTrace generationRicci WaveMetricGeometry.scalarCurvature
  ring

private theorem j1_generationTraceFreeSchouten_eq (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) (b c : Index) :
    generationTraceFreeSchouten g x b c =
      normalSchouten g x b c - (normalSchoutenTrace g x / 4) * g x b c := by
  unfold generationTraceFreeSchouten
  rw [j1_generationRicci_eq_normalSchouten g x hdet hsym b c,
    j1_generationEinsteinTrace_eq g x hdet hsym]
  ring

private theorem j1_analyticAt_normalSchouten (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y => normalSchouten g y b c) x := by
  have hinv := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hc := fun p q r => analyticAt_connection g x hg hdet p q r
  have hrc : ∀ p q r s, AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y p q r s) x := by
    intro p q r s
    unfold raisedCurvature
    exact ((analytic_coordPartial_at _ x (hc q r s) p).fun_sub
      (analytic_coordPartial_at _ x (hc p r s) q)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hc p n s).fun_mul (hc q r n)).fun_sub ((hc q n s).fun_mul (hc p r n)))
  have hric : ∀ p q, AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryMetricInverse g) y p q) x := by
    intro p q
    unfold WaveMetricGeometry.ricci curvature
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hinv a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hg d m).fun_mul (hrc a p q m))
  have hscal : AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y) x :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ => (hinv p q).fun_mul (hric p q)
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
  exact ((hric b c).fun_sub ((hscal.div_const).fun_mul (hg b c))).div_const

private theorem j1_analyticAt_normalSchoutenSharp (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a c : Index) :
    AnalyticAt ℂ (fun y => normalSchoutenSharp g y a c) x :=
  Finset.analyticAt_fun_sum Finset.univ fun d _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet a d).fun_mul
      (j1_analyticAt_normalSchouten g x hg hdet d c)

private theorem j1_analyticAt_normalSchoutenTrace (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) :
    AnalyticAt ℂ (normalSchoutenTrace g) x :=
  Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    j1_analyticAt_normalSchoutenSharp g x hg hdet i i

private theorem j1_normalGradient_eq (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hσ : DifferentiableAt ℂ σ x) (m : Index) :
    normalGradient g σ x m = ∑ b : Index, (g x)⁻¹ m b * coordPartial b σ x := by
  simp only [normalGradient, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => by rw [coordPartial_eq_fderiv σ x hσ b]

private theorem j1_analyticAt_normalGradient (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) (m : Index) :
    AnalyticAt ℂ (fun y => normalGradient g σ y m) x := by
  have hev : (fun y => normalGradient g σ y m) =ᶠ[𝓝 x]
      fun y => ∑ b : Index, (g y)⁻¹ m b * coordPartial b σ y :=
    hσ.eventually_analyticAt.mono fun y hy => j1_normalGradient_eq g σ y hy.differentiableAt m
  exact (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m b).fun_mul
      (analytic_coordPartial_at σ x hσ b)).congr hev.symm

private theorem j1_metricPair_grad (g : MetricField) (σ : Point → ℂ) (x v : Point)
    (hdet : (g x).det ≠ 0) :
    metricPair (g x) v (normalGradient g σ x) = fderiv ℂ σ x v := by
  unfold metricPair normalGradient
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet),
    Matrix.one_mulVec, dotProduct, clm_apply_coordinate_sum (fderiv ℂ σ x) v]
  refine Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem j1_metricPair_grad_basis (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hdet : (g x).det ≠ 0) (hσ : DifferentiableAt ℂ σ x) (a : Index) :
    (∑ b : Index, g x a b * normalGradient g σ x b) = coordPartial a σ x := by
  have h := j1_metricPair_grad g σ x (Pi.single a 1) hdet
  rw [coordPartial_eq_fderiv σ x hσ a, ← h]
  unfold metricPair Matrix.mulVec dotProduct
  symm
  rw [Finset.sum_eq_single a]
  · simp
  · intro r _ hra; simp [Pi.single_eq_of_ne hra]
  · intro hm; exact absurd (Finset.mem_univ a) hm

private theorem j1_covDeriv_basis (g : MetricField) (V : Point → Point) (x : Point)
    (hV : DifferentiableAt ℂ V x) (a m : Index) :
    normalCovariantDerivative g V x (Pi.single a 1) m =
      coordPartial a (fun y => V y m) x +
        ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * V x n := by
  change fderiv ℂ V x (Pi.single a 1) m + christoffelAction g x (Pi.single a 1) (V x) m = _
  rw [← coordPartial_component V x hV a m]
  congr 1
  unfold christoffelAction
  rw [Finset.sum_eq_single a]
  · simp
  · intro r _ hra; simp [Pi.single_eq_of_ne hra]
  · intro hm; exact absurd (Finset.mem_univ a) hm

private theorem j1_covDeriv_linear (g : MetricField) (V : Point → Point) (x v : Point) (m : Index) :
    normalCovariantDerivative g V x v m =
      ∑ a : Index, v a * normalCovariantDerivative g V x (Pi.single a 1) m := by
  have hv : v = ∑ a : Index, v a • (Pi.single a (1 : ℂ) : Point) := pi_eq_sum_univ' v
  have hfd : fderiv ℂ V x v m = ∑ a : Index, v a * fderiv ℂ V x (Pi.single a 1) m := by
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply]
  have hch : christoffelAction g x v (V x) m =
      ∑ a : Index, v a * christoffelAction g x (Pi.single a 1) (V x) m := by
    unfold christoffelAction
    refine Finset.sum_congr rfl fun a _ => ?_
    symm
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    · intro r _ hra; simp [Pi.single_eq_of_ne hra]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  unfold normalCovariantDerivative
  simp only [Pi.add_apply]
  rw [hfd, hch, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

private theorem j1_fderiv_metricPair (g : MetricField) (V₁ V₂ : Point → Point) (x v : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hV₁ : ∀ m, AnalyticAt ℂ (fun y => V₁ y m) x)
    (hV₂ : ∀ m, AnalyticAt ℂ (fun y => V₂ y m) x) :
    fderiv ℂ (fun y => metricPair (g y) (V₁ y) (V₂ y)) x v =
      metricPair (g x) (normalCovariantDerivative g V₁ x v) (V₂ x) +
      metricPair (g x) (V₁ x) (normalCovariantDerivative g V₂ x v) := by
  have hF_an : AnalyticAt ℂ (fun y => metricPair (g y) (V₁ y) (V₂ y)) x := by
    have heq : (fun y => metricPair (g y) (V₁ y) (V₂ y)) =
        fun y => ∑ p : Index, ∑ q : Index, g y p q * V₁ y p * V₂ y q := by
      funext y
      simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [heq]
    exact Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ =>
        ((hg p q).fun_mul (hV₁ p)).fun_mul (hV₂ q)
  have hbasis : ∀ a : Index,
      coordPartial a (fun y => metricPair (g y) (V₁ y) (V₂ y)) x =
        metricPair (g x) (normalCovariantDerivative g V₁ x (Pi.single a 1)) (V₂ x) +
        metricPair (g x) (V₁ x) (normalCovariantDerivative g V₂ x (Pi.single a 1)) := by
    intro a
    have heq : (fun y => metricPair (g y) (V₁ y) (V₂ y)) =
        fun y => ∑ p : Index, ∑ q : Index, g y p q * V₁ y p * V₂ y q := by
      funext y
      simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [heq, coordPartial_finset_sum Finset.univ _ x
      (fun p _ => (Finset.analyticAt_fun_sum Finset.univ fun q _ =>
        ((hg p q).fun_mul (hV₁ p)).fun_mul (hV₂ q)).differentiableAt) a]
    have hinner : ∀ p : Index,
        coordPartial a (fun y => ∑ q : Index, g y p q * V₁ y p * V₂ y q) x =
        ∑ q : Index, (metricFirst g x a p q * V₁ x p * V₂ x q +
          g x p q * coordPartial a (fun y => V₁ y p) x * V₂ x q +
          g x p q * V₁ x p * coordPartial a (fun y => V₂ y q) x) := by
      intro p
      rw [coordPartial_finset_sum Finset.univ _ x
        (fun q _ => (((hg p q).fun_mul (hV₁ p)).fun_mul (hV₂ q)).differentiableAt) a]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [coordPartial_mul (fun y => g y p q * V₁ y p) (fun y => V₂ y q) x
          ((hg p q).fun_mul (hV₁ p)).differentiableAt (hV₂ q).differentiableAt a,
        coordPartial_mul (fun y => g y p q) (fun y => V₁ y p) x
          (hg p q).differentiableAt (hV₁ p).differentiableAt a]
      change (metricFirst g x a p q * V₁ x p + g x p q * coordPartial a (fun y => V₁ y p) x) *
          V₂ x q + g x p q * V₁ x p * coordPartial a (fun y => V₂ y q) x = _
      ring
    simp_rw [hinner, j1_metric_compat g x hdet hsym a, Finset.sum_add_distrib]
    simp only [metricPair, Matrix.mulVec, dotProduct,
      j1_covDeriv_basis g V₁ x (AnalyticAt.pi hV₁).differentiableAt a,
      j1_covDeriv_basis g V₂ x (AnalyticAt.pi hV₂).differentiableAt a]
    have h1 : (∑ p : Index, ∑ q : Index,
          ((∑ m : Index, connection g (ordinaryMetricInverse g) x a p m * g x m q) +
           (∑ m : Index, connection g (ordinaryMetricInverse g) x a q m * g x p m)) *
            V₁ x p * V₂ x q) =
        (∑ m : Index, ∑ q : Index,
          (∑ p : Index, connection g (ordinaryMetricInverse g) x a p m * V₁ x p) *
            (g x m q * V₂ x q)) +
        (∑ p : Index, ∑ m : Index,
          V₁ x p * (g x p m * ∑ q : Index, connection g (ordinaryMetricInverse g) x a q m * V₂ x q)) := by
      have hexp : ∀ p q : Index,
          ((∑ m : Index, connection g (ordinaryMetricInverse g) x a p m * g x m q) +
           (∑ m : Index, connection g (ordinaryMetricInverse g) x a q m * g x p m)) *
            V₁ x p * V₂ x q =
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a p m * V₁ x p * (g x m q * V₂ x q)) +
          (∑ m : Index, V₁ x p * (g x p m * (connection g (ordinaryMetricInverse g) x a q m * V₂ x q))) := by
        intro p q
        rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1 <;> refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hexp, Finset.sum_add_distrib]
      congr 1
      · calc ∑ p : Index, ∑ q : Index, ∑ m : Index,
              connection g (ordinaryMetricInverse g) x a p m * V₁ x p * (g x m q * V₂ x q)
            = ∑ p : Index, ∑ m : Index, ∑ q : Index,
              connection g (ordinaryMetricInverse g) x a p m * V₁ x p * (g x m q * V₂ x q) :=
                Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ m : Index, ∑ p : Index, ∑ q : Index,
              connection g (ordinaryMetricInverse g) x a p m * V₁ x p * (g x m q * V₂ x q) :=
                Finset.sum_comm
          _ = ∑ m : Index, ∑ q : Index, ∑ p : Index,
              connection g (ordinaryMetricInverse g) x a p m * V₁ x p * (g x m q * V₂ x q) :=
                Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun q _ =>
                (Finset.sum_mul _ _ _).symm
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    have hL1 : (∑ p : Index, (coordPartial a (fun y => V₁ y p) x +
          ∑ n : Index, connection g (ordinaryMetricInverse g) x a n p * V₁ x n) *
          ∑ q : Index, g x p q * V₂ x q) =
        (∑ p : Index, ∑ q : Index, g x p q * coordPartial a (fun y => V₁ y p) x * V₂ x q) +
        (∑ m : Index, ∑ q : Index,
          (∑ p : Index, connection g (ordinaryMetricInverse g) x a p m * V₁ x p) * (g x m q * V₂ x q)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
    have hL2 : (∑ p : Index, V₁ x p * ∑ m : Index, g x p m *
          (coordPartial a (fun y => V₂ y m) x +
            ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * V₂ x n)) =
        (∑ p : Index, ∑ q : Index, g x p q * V₁ x p * coordPartial a (fun y => V₂ y q) x) +
        (∑ p : Index, ∑ m : Index,
          V₁ x p * (g x p m * ∑ q : Index, connection g (ordinaryMetricInverse g) x a q m * V₂ x q)) := by
      have hi : ∀ p : Index, V₁ x p * ∑ m : Index, g x p m *
            (coordPartial a (fun y => V₂ y m) x +
              ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * V₂ x n) =
          (∑ m : Index, g x p m * V₁ x p * coordPartial a (fun y => V₂ y m) x) +
          (∑ m : Index, V₁ x p * (g x p m * ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * V₂ x n)) := by
        intro p
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hi, Finset.sum_add_distrib]
    rw [h1, hL1, hL2]; ring
  rw [clm_apply_coordinate_sum (fderiv ℂ (fun y => metricPair (g y) (V₁ y) (V₂ y)) x) v]
  have hstep : ∀ a : Index, fderiv ℂ (fun y => metricPair (g y) (V₁ y) (V₂ y)) x (Pi.single a 1) * v a =
      v a * metricPair (g x) (normalCovariantDerivative g V₁ x (Pi.single a 1)) (V₂ x) +
      v a * metricPair (g x) (V₁ x) (normalCovariantDerivative g V₂ x (Pi.single a 1)) := fun a => by
    rw [← coordPartial_eq_fderiv _ x hF_an.differentiableAt a, hbasis a]; ring
  simp_rw [hstep, Finset.sum_add_distrib]
  congr 1
  · simp only [metricPair, Matrix.mulVec, dotProduct, j1_covDeriv_linear g V₁ x v]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => by ring
  · simp only [metricPair, Matrix.mulVec, dotProduct, j1_covDeriv_linear g V₂ x v]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => by ring

/-! ### Section 2: Conformal Splitting, Conformal Schouten, and `normalTractorD` Intertwining -/

private theorem j1_trFormAt_scaleChange (g : MetricField) (Ω : Point → ℂ) (x : Point)
    (s₁ s₂ : Fin 6 → ℂ) (hsym : ∀ i j, g x i j = g x j i) (hΩ0 : Ω x ≠ 0) :
    trFormAt (normalRescaledMetric g Ω x)
      (normalTractorScaleChange g Ω x s₁) (normalTractorScaleChange g Ω x s₂) =
      trFormAt (g x) s₁ s₂ := by
  unfold trFormAt normalTractorScaleChange normalRescaledMetric
  simp only [j1_trVec_zero, j1_trVec_five, j1_trMu_trVec]
  set U := normalScaleUpsilon g Ω x
  have hmp : metricPair (Ω x ^ 2 • g x) ((Ω x)⁻¹ • (trMu s₁ + s₁ 0 • U))
        ((Ω x)⁻¹ • (trMu s₂ + s₂ 0 • U)) =
      metricPair (g x) (trMu s₁) (trMu s₂) + s₁ 0 * metricPair (g x) U (trMu s₂) +
        s₂ 0 * metricPair (g x) U (trMu s₁) + s₁ 0 * s₂ 0 * metricPair (g x) U U := by
    have hlin : metricPair (Ω x ^ 2 • g x) ((Ω x)⁻¹ • (trMu s₁ + s₁ 0 • U))
          ((Ω x)⁻¹ • (trMu s₂ + s₂ 0 • U)) =
        metricPair (g x) (trMu s₁ + s₁ 0 • U) (trMu s₂ + s₂ 0 • U) := by
      simp only [metricPair, Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      field_simp [hΩ0]
    rw [hlin]
    have hbil : metricPair (g x) (trMu s₁ + s₁ 0 • U) (trMu s₂ + s₂ 0 • U) =
        metricPair (g x) (trMu s₁) (trMu s₂) + s₂ 0 * metricPair (g x) (trMu s₁) U +
        s₁ 0 * metricPair (g x) U (trMu s₂) + s₁ 0 * s₂ 0 * metricPair (g x) U U := by
      simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hbil, j1_metricPair_symm hsym (trMu s₁) U]
    ring
  rw [hmp]
  field_simp [hΩ0]
  ring

private theorem j1_exp_upsilon (g : MetricField) (ω : Point → ℂ) (x : Point)
    (hω : DifferentiableAt ℂ ω x) :
    normalScaleUpsilon g (fun y => Complex.exp (ω y)) x = j1ConfUpsilon g ω x := by
  have hexp : HasFDerivAt (fun y => Complex.exp (ω y)) (Complex.exp (ω x) • fderiv ℂ ω x) x :=
    (Complex.hasDerivAt_exp (ω x)).comp_hasFDerivAt x hω.hasFDerivAt
  unfold normalScaleUpsilon j1ConfUpsilon normalGradient
  rw [hexp.fderiv]
  have hfun : (fun i => (Complex.exp (ω x) • fderiv ℂ ω x) (Pi.single i 1)) =
      Complex.exp (ω x) • (fun i => fderiv ℂ ω x (Pi.single i 1)) := by
    funext i; simp [smul_apply]
  rw [hfun, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]

private theorem j1_conformal_connection_shift (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ i j, g x i j = g x j i)
    (hσ : AnalyticAt ℂ σ x) (hσ0 : σ x ≠ 0) (b c m : Index) :
    let g_phys := normalRescaledMetric g (fun y => (σ y)⁻¹)
    let α : Index → ℂ := fun i => -(coordPartial i σ x) / σ x
    connection g_phys (ordinaryMetricInverse g_phys) x b c m =
      connection g (ordinaryMetricInverse g) x b c m +
        (if m = b then 1 else 0) * α c + (if m = c then 1 else 0) * α b -
        g x b c * (-(σ x)⁻¹ * normalGradient g σ x m) := by
  intro g_phys α
  have hω0 : ((σ x)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hσ0)
  have hinv_p : (g_phys x)⁻¹ = (σ x ^ 2) • (g x)⁻¹ := by
    change (((σ x)⁻¹) ^ 2 • g x)⁻¹ = _
    rw [j1_inv_smul hω0 hdet, inv_pow, inv_inv]
  have hmf_p : ∀ a p q, metricFirst g_phys x a p q =
      ((σ x)⁻¹) ^ 2 * (metricFirst g x a p q + 2 * α a * g x p q) := by
    intro a p q
    change coordPartial a (fun y => ((σ y)⁻¹) ^ 2 * g y p q) x = _
    have hω2 : DifferentiableAt ℂ (fun y => ((σ y)⁻¹) ^ 2) x := (hσ.differentiableAt.inv hσ0).pow 2
    rw [coordPartial_mul _ _ x hω2 (hg p q).differentiableAt a]
    have hpow : coordPartial a (fun y => ((σ y)⁻¹) ^ 2) x = 2 * ((σ x)⁻¹) ^ 2 * α a := by
      have hsq : (fun y => ((σ y)⁻¹) ^ 2) = fun y => (σ y)⁻¹ * (σ y)⁻¹ := funext fun y => sq _
      rw [hsq, coordPartial_mul (fun y => (σ y)⁻¹) (fun y => (σ y)⁻¹) x
        (hσ.differentiableAt.inv hσ0) (hσ.differentiableAt.inv hσ0) a,
        j1_coordPartial_inv hσ.differentiableAt hσ0 a]
      dsimp only [α]; field_simp [hσ0]; ring
    rw [hpow]; change _ + _ * metricFirst g x a p q = _; ring
  have hlow_p : ∀ n : Index, lowerConnection (metricFirst g_phys x) b c n =
      ((σ x)⁻¹) ^ 2 * (lowerConnection (metricFirst g x) b c n +
        α b * g x c n + α c * g x b n - α n * g x b c) := fun n => by
    simp only [lowerConnection, hmf_p]; ring
  simp only [connection, Matrix.mulVec, dotProduct, ordinaryMetricInverse]
  simp_rw [hinv_p, Matrix.smul_apply, smul_eq_mul, hlow_p]
  have hcancel : ∀ n : Index, (σ x ^ 2 * (g x)⁻¹ m n) * (((σ x)⁻¹) ^ 2 *
        (lowerConnection (metricFirst g x) b c n + α b * g x c n + α c * g x b n - α n * g x b c)) =
      (g x)⁻¹ m n * lowerConnection (metricFirst g x) b c n +
      ((g x)⁻¹ m n * g x n b) * α c + ((g x)⁻¹ m n * g x n c) * α b -
      g x b c * ((g x)⁻¹ m n * α n) := by
    intro n
    rw [hsym c n, hsym b n]
    have h1 : σ x ^ 2 * ((σ x)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hσ0, one_pow]
    linear_combination h1 * ((g x)⁻¹ m n * (lowerConnection (metricFirst g x) b c n +
      α b * g x n c + α c * g x n b - α n * g x b c))
  simp_rw [hcancel, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, j1_inv_mul_entry hdet, Matrix.one_apply]
  have hαUp : (∑ n : Index, (g x)⁻¹ m n * α n) = -(σ x)⁻¹ * normalGradient g σ x m := by
    rw [j1_normalGradient_eq g σ x hσ.differentiableAt m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [α]; ring
  rw [hαUp]

private theorem j1_raisedCurvature_shift (Γ D : Point → Index → Index → Index → ℂ) (x : Point)
    (hΓ : ∀ p q r, DifferentiableAt ℂ (fun y => Γ y p q r) x)
    (hD : ∀ p q r, DifferentiableAt ℂ (fun y => D y p q r) x)
    (hΓ_sym : ∀ p q r, Γ x p q r = Γ x q p r) (b c : Index) :
    (∑ m : Index,
      (coordPartial m (fun y => Γ y b c m + D y b c m) x -
       coordPartial b (fun y => Γ y m c m + D y m c m) x +
       ∑ n : Index, ((Γ x m n m + D x m n m) * (Γ x b c n + D x b c n) -
         (Γ x b n m + D x b n m) * (Γ x m c n + D x m c n)))) -
    (∑ m : Index,
      (coordPartial m (fun y => Γ y b c m) x -
       coordPartial b (fun y => Γ y m c m) x +
       ∑ n : Index, (Γ x m n m * Γ x b c n - Γ x b n m * Γ x m c n))) =
    (∑ m : Index,
      (coordPartial m (fun y => D y b c m) x +
        (∑ n : Index, Γ x m n m * D x b c n) -
        (∑ n : Index, Γ x m b n * D x n c m) -
        (∑ n : Index, Γ x m c n * D x b n m))) -
    (∑ m : Index,
      (coordPartial b (fun y => D y m c m) x +
        (∑ n : Index, Γ x b n m * D x m c n) -
        (∑ n : Index, Γ x b m n * D x n c m) -
        (∑ n : Index, Γ x b c n * D x m n m))) +
    (∑ m : Index, ∑ n : Index, (D x m n m * D x b c n - D x b n m * D x m c n)) := by
  have hp1 : ∀ m : Index, coordPartial m (fun y => Γ y b c m + D y b c m) x =
      coordPartial m (fun y => Γ y b c m) x + coordPartial m (fun y => D y b c m) x :=
    fun m => coordPartial_add _ _ x (hΓ b c m) (hD b c m) m
  have hp2 : ∀ m : Index, coordPartial b (fun y => Γ y m c m + D y m c m) x =
      coordPartial b (fun y => Γ y m c m) x + coordPartial b (fun y => D y m c m) x :=
    fun m => coordPartial_add _ _ x (hΓ m c m) (hD m c m) b
  simp_rw [hp1, hp2]
  have hcancel_mb : (∑ m : Index, ∑ n : Index, Γ x m b n * D x n c m) =
      ∑ m : Index, ∑ n : Index, Γ x b m n * D x n c m :=
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by rw [hΓ_sym m b n]
  have hswap_mc : (∑ m : Index, ∑ n : Index, Γ x m c n * D x b n m) =
      ∑ m : Index, ∑ n : Index, D x b n m * Γ x m c n :=
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => mul_comm _ _
  have hswap_bc : (∑ m : Index, ∑ n : Index, Γ x b c n * D x m n m) =
      ∑ m : Index, ∑ n : Index, D x m n m * Γ x b c n :=
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => mul_comm _ _
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hcancel_mb, hswap_mc, hswap_bc]
  ring

private theorem j1_conformal_ricci_part1_alg (gmat : Matrix Index Index ℂ)
    (Γ : Index → Index → Index → ℂ) (α αUp : Index → ℂ) (b c : Index) :
    let D : Index → Index → Index → ℂ := fun p q m =>
      (if m = p then 1 else 0) * α q + (if m = q then 1 else 0) * α p - gmat p q * αUp m
    (∑ m : Index, ∑ n : Index, Γ m n m * D b c n) -
    (∑ m : Index, ∑ n : Index, Γ m b n * D n c m) -
    (∑ m : Index, ∑ n : Index, Γ m c n * D b n m) =
      -(∑ n : Index, Γ c b n * α n) - (∑ n : Index, Γ b c n * α n) -
      gmat b c * (∑ m : Index, ∑ n : Index, Γ m n m * αUp n) +
      (∑ m : Index, ∑ n : Index, Γ m b n * gmat n c * αUp m) +
      (∑ m : Index, ∑ n : Index, Γ m c n * gmat b n * αUp m) := by
  intro D
  have hsum_ite : ∀ (i : Index) (f : Index → ℂ),
      (∑ n : Index, (if n = i then (1 : ℂ) else 0) * f n) = f i := fun i f => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro n _ hni; simp [hni]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hs_g1 : (∑ m : Index, ∑ n : Index, Γ m n m * D b c n) =
      (∑ m : Index, Γ m b m * α c) + (∑ m : Index, Γ m c m * α b) -
      gmat b c * (∑ m : Index, ∑ n : Index, Γ m n m * αUp n) := by
    dsimp only [D]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_eq_single b]
          · simp
          · intro n _ hnb; simp [hnb]
          · intro hm; exact absurd (Finset.mem_univ b) hm
      · refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_eq_single c]
          · simp
          · intro n _ hnc; simp [hnc]
          · intro hm; exact absurd (Finset.mem_univ c) hm
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
  have hs_g2 : (∑ m : Index, ∑ n : Index, Γ m b n * D n c m) =
      (∑ m : Index, Γ m b m * α c) + (∑ n : Index, Γ c b n * α n) -
      (∑ m : Index, ∑ n : Index, Γ m b n * gmat n c * αUp m) := by
    dsimp only [D]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_eq_single m]
          · simp
          · intro n _ hnm; simp [hnm.symm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => by
          have := hsum_ite c (fun m => Γ m b n * α n)
          rw [Finset.sum_eq_single c]
          · simp
          · intro m _ hmc; simp [hmc]
          · intro hm; exact absurd (Finset.mem_univ c) hm
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  have hs_g3 : (∑ m : Index, ∑ n : Index, Γ m c n * D b n m) =
      (∑ n : Index, Γ b c n * α n) + (∑ m : Index, Γ m c m * α b) -
      (∑ m : Index, ∑ n : Index, Γ m c n * gmat b n * αUp m) := by
    dsimp only [D]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => by
          rw [Finset.sum_eq_single b]
          · simp
          · intro m _ hmb; simp [hmb]
          · intro hm; exact absurd (Finset.mem_univ b) hm
      · refine Finset.sum_congr rfl fun m _ => by
          rw [Finset.sum_eq_single m]
          · simp
          · intro n _ hnm; simp [hnm.symm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
    · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  rw [hs_g1, hs_g2, hs_g3]; ring

private theorem j1_conformal_ricci_quad (gmat : Matrix Index Index ℂ)
    (α αUp : Index → ℂ) (normα : ℂ)
    (hgsy : ∀ i j, gmat i j = gmat j i)
    (hα_pair : (∑ n : Index, α n * αUp n) = normα)
    (hα_low : ∀ p : Index, (∑ n : Index, gmat p n * αUp n) = α p) (b c : Index) :
    let D : Index → Index → Index → ℂ := fun p q m =>
      (if m = p then 1 else 0) * α q + (if m = q then 1 else 0) * α p - gmat p q * αUp m
    (∑ m : Index, ∑ n : Index, (D m n m * D b c n - D b n m * D m c n)) =
      2 * (α b * α c) - 2 * gmat b c * normα := by
  intro D
  have h4 : (Fintype.card Index : ℂ) = 4 := by
    have := j1_card_index
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
    exact this
  have htrD : ∀ p : Index, (∑ m : Index, D m p m) = 4 * α p := fun p => by
    dsimp only [D]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_true, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (∑ m : Index, (if m = p then (1 : ℂ) else 0) * α m) = α p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [hrp]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    have h2 : (∑ m : Index, gmat m p * αUp m) = α p := by
      calc ∑ m : Index, gmat m p * αUp m
          = ∑ m : Index, gmat p m * αUp m := Finset.sum_congr rfl fun m _ => by rw [hgsy m p]
        _ = α p := hα_low p
    rw [h1, h2, h4]; ring
  simp_rw [Finset.sum_sub_distrib]
  have hQ1 : (∑ m : Index, ∑ n : Index, D m n m * D b c n) =
      8 * (α b * α c) - 4 * gmat b c * normα := by
    rw [Finset.sum_comm]
    have htr : ∀ n : Index, (∑ m : Index, D m n m * D b c n) = (4 * α n) * D b c n := fun n => by
      rw [← Finset.sum_mul, htrD n]
    simp_rw [htr]
    dsimp only [D]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ n : Index, 4 * α n * ((if n = b then 1 else 0) * α c)) = 4 * (α b * α c) := by
      rw [Finset.sum_eq_single b]
      · simp; ring
      · intro n _ hnb; simp [hnb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have hb : (∑ n : Index, 4 * α n * ((if n = c then 1 else 0) * α b)) = 4 * (α b * α c) := by
      rw [Finset.sum_eq_single c]
      · simp; ring
      · intro n _ hnc; simp [hnc]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    have hc : (∑ n : Index, 4 * α n * (gmat b c * αUp n)) = 4 * gmat b c * normα := by
      rw [← hα_pair, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    rw [ha, hb, hc]; ring
  have hQ2 : (∑ m : Index, ∑ n : Index, D b n m * D m c n) =
      6 * (α b * α c) - 2 * gmat b c * normα := by
    have hrow : ∀ m : Index, (∑ n : Index, D b n m * D m c n) =
        (if m = b then 1 else 0) * (2 * (α m * α c) - gmat m c * normα) +
        α b * (α c + (if m = c then 1 else 0) * α m - gmat c m * αUp m) -
        αUp m * (gmat b m * α c + gmat b c * α m - gmat b m * (gmat m c * 0) -
          (∑ n : Index, gmat b n * gmat m c * αUp n)) := by
      intro m
      dsimp only [D]
      have h1 : (∑ n : Index, ((if m = b then 1 else 0) * α n) *
          ((if n = m then 1 else 0) * α c + (if n = c then 1 else 0) * α m - gmat m c * αUp n)) =
          (if m = b then 1 else 0) * (2 * (α m * α c) - gmat m c * normα) := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : (∑ n : Index, (if m = b then (1 : ℂ) else 0) * α n * ((if n = m then 1 else 0) * α c)) =
            (if m = b then 1 else 0) * (α m * α c) := by
          rw [Finset.sum_eq_single m]
          · simp only [ite_true, one_mul]; ring
          · intro n _ hnm; simp [hnm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        have s2 : (∑ n : Index, (if m = b then (1 : ℂ) else 0) * α n * ((if n = c then 1 else 0) * α m)) =
            (if m = b then 1 else 0) * (α m * α c) := by
          rw [Finset.sum_eq_single c]
          · simp only [ite_true, one_mul]; ring
          · intro n _ hnc; simp [hnc]
          · intro hm; exact absurd (Finset.mem_univ c) hm
        have s3 : (∑ n : Index, (if m = b then (1 : ℂ) else 0) * α n * (gmat m c * αUp n)) =
            (if m = b then 1 else 0) * (gmat m c * normα) := by
          rw [← hα_pair, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [s1, s2, s3]; ring
      have h2 : (∑ n : Index, ((if m = n then 1 else 0) * α b) *
          ((if n = m then 1 else 0) * α c + (if n = c then 1 else 0) * α m - gmat m c * αUp n)) =
          α b * (α c + (if m = c then 1 else 0) * α m - gmat c m * αUp m) := by
        rw [Finset.sum_eq_single m]
        · simp [hgsy m c]
        · intro n _ hnm; simp [hnm.symm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      have h3 : (∑ n : Index, (gmat b n * αUp m) *
          ((if n = m then 1 else 0) * α c + (if n = c then 1 else 0) * α m - gmat m c * αUp n)) =
          αUp m * (gmat b m * α c + gmat b c * α m - ∑ n : Index, gmat b n * gmat m c * αUp n) := by
        simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : (∑ n : Index, gmat b n * αUp m * ((if n = m then 1 else 0) * α c)) =
            αUp m * (gmat b m * α c) := by
          rw [Finset.sum_eq_single m]
          · simp; ring
          · intro n _ hnm; simp [hnm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        have s2 : (∑ n : Index, gmat b n * αUp m * ((if n = c then 1 else 0) * α m)) =
            αUp m * (gmat b c * α m) := by
          rw [Finset.sum_eq_single c]
          · simp; ring
          · intro n _ hnc; simp [hnc]
          · intro hm; exact absurd (Finset.mem_univ c) hm
        have s3 : (∑ n : Index, gmat b n * αUp m * (gmat m c * αUp n)) =
            αUp m * ∑ n : Index, gmat b n * gmat m c * αUp n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        rw [s1, s2, s3]
      have hexp : ∀ n : Index,
          ((if m = b then 1 else 0) * α n + (if m = n then 1 else 0) * α b - gmat b n * αUp m) *
            ((if n = m then 1 else 0) * α c + (if n = c then 1 else 0) * α m - gmat m c * αUp n) =
          ((if m = b then 1 else 0) * α n) *
            ((if n = m then 1 else 0) * α c + (if n = c then 1 else 0) * α m - gmat m c * αUp n) +
          ((if m = n then 1 else 0) * α b) *
            ((if n = m then 1 else 0) * α c + (if n = c then 1 else 0) * α m - gmat m c * αUp n) -
          (gmat b n * αUp m) *
            ((if n = m then 1 else 0) * α c + (if n = c then 1 else 0) * α m - gmat m c * αUp n) :=
        fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h1, h2, h3]; ring
    simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have t1 : (∑ m : Index, (if m = b then (1 : ℂ) else 0) * (2 * (α m * α c) - gmat m c * normα)) =
        2 * (α b * α c) - gmat b c * normα := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro m _ hmb; simp [hmb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have t2 : (∑ m : Index, α b * (α c + (if m = c then 1 else 0) * α m - gmat c m * αUp m)) =
        4 * (α b * α c) := by
      rw [← Finset.mul_sum]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, h4, hα_low c]
      have hsc : (∑ m : Index, (if m = c then (1 : ℂ) else 0) * α m) = α c := by
        rw [Finset.sum_eq_single c]
        · simp
        · intro m _ hmc; simp [hmc]
        · intro hm; exact absurd (Finset.mem_univ c) hm
      rw [hsc]; ring
    have t3 : (∑ m : Index, αUp m * (gmat b m * α c + gmat b c * α m - gmat b m * (gmat m c * 0) -
          ∑ n : Index, gmat b n * gmat m c * αUp n)) = gmat b c * normα := by
      have hi : ∀ m : Index, αUp m * (gmat b m * α c + gmat b c * α m - gmat b m * (gmat m c * 0) -
            ∑ n : Index, gmat b n * gmat m c * αUp n) =
          (gmat b m * αUp m) * α c + gmat b c * (α m * αUp m) -
            (gmat c m * αUp m) * (∑ n : Index, gmat b n * αUp n) := by
        intro m
        have hsn : (∑ n : Index, gmat b n * gmat m c * αUp n) =
            gmat c m * ∑ n : Index, gmat b n * αUp n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by rw [hgsy m c]; ring
        rw [hsn]; ring
      simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hα_low b, hα_low c, hα_pair]
      ring
    rw [t1, t2, t3]; ring
  rw [hQ1, hQ2]; ring

private theorem j1_lower_grad_covDeriv (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    (∑ m : Index, g x b m * normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m) =
      normalHessian g σ x a b := by
  have hμA := fun m => j1_analyticAt_normalGradient g σ x hg hdet hσ m
  have hμ_diff : DifferentiableAt ℂ (normalGradient g σ) x := (AnalyticAt.pi hμA).differentiableAt
  have hpair_ev : ∀ c : Index, (fun y => ∑ m : Index, g y c m * normalGradient g σ y m) =ᶠ[𝓝 x]
      coordPartial c σ := by
    intro c
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hdet_ev, hσ.eventually_analyticAt] with y hyd hyσ
    exact j1_metricPair_grad_basis g σ y hyd hyσ.differentiableAt c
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
  simp_rw [j1_covDeriv_basis g (normalGradient g σ) x hμ_diff a, mul_add, Finset.sum_add_distrib]
  have hsum_mc : (∑ m : Index, metricFirst g x a b m * normalGradient g σ x m) =
      (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * coordPartial p σ x) +
      (∑ m : Index, g x b m *
        ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n) := by
    have h1 : ∀ m, metricFirst g x a b m * normalGradient g σ x m =
        (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * (g x p m * normalGradient g σ x m)) +
        (∑ p : Index, g x b p * (connection g (ordinaryMetricInverse g) x a m p * normalGradient g σ x m)) := by
      intro m
      rw [j1_metric_compat g x hdet hsym a b m, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.mul_sum, j1_metricPair_grad_basis g σ x hdet hσ.differentiableAt p]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
  unfold normalHessian
  linear_combination -hpd_pair - hsum_mc

private theorem j1_grad_covDeriv_eq_raised_hessian (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a m : Index) :
    normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m =
      ∑ b : Index, (g x)⁻¹ m b * normalHessian g σ x a b := by
  simp_rw [← j1_lower_grad_covDeriv g σ x hg hdet hsym hσ a, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m
      = ∑ n : Index, (1 : Matrix Index Index ℂ) m n *
          normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) n := by
        simp [Matrix.one_apply]
    _ = ∑ n : Index, (∑ b : Index, (g x)⁻¹ m b * g x b n) *
          normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) n :=
        Finset.sum_congr rfl fun n _ => by rw [j1_inv_mul_entry hdet m n]
    _ = _ := Finset.sum_congr rfl fun n _ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring

private theorem j1_normalLaplacian_eq_trace_hessian (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) :
    normalLaplacian g σ x = ∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * normalHessian g σ x a b :=
  Finset.sum_congr rfl fun a _ =>
    j1_grad_covDeriv_eq_raised_hessian g σ x hg hdet hsym hσ a a

private theorem j1_conformal_ricci_formula (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hσ : AnalyticAt ℂ σ x) (hσ0 : σ x ≠ 0) (b c : Index) :
    generationRicci (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      generationRicci g x b c +
      2 * (σ x)⁻¹ * normalHessian g σ x b c +
      ((σ x)⁻¹ * normalLaplacian g σ x -
        3 * ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) *
        g x b c := by
  set g_phys := normalRescaledMetric g (fun y => (σ y)⁻¹)
  have hdet_p : (g_phys x).det ≠ 0 :=
    j1_det_smul_ne_zero (pow_ne_zero 2 (inv_ne_zero hσ0)) hdet
  have hgsy := hsym.self_of_nhds
  have hconn_sym := connection_torsion_free g x hsym
  let α : Point → Index → ℂ := fun y i => -(coordPartial i σ y) / σ y
  let αUp : Point → Index → ℂ := fun y m => -(σ y)⁻¹ * normalGradient g σ y m
  let Γ : Point → Index → Index → Index → ℂ := fun y p q m =>
    connection g (ordinaryMetricInverse g) y p q m
  let D : Point → Index → Index → Index → ℂ := fun y p q m =>
    (if m = p then 1 else 0) * α y q + (if m = q then 1 else 0) * α y p - g y p q * αUp y m
  have hαA : ∀ i : Index, AnalyticAt ℂ (fun y => α y i) x := fun i =>
    (analytic_coordPartial_at σ x hσ i).fun_neg.fun_div hσ hσ0
  have hαUpA : ∀ m : Index, AnalyticAt ℂ (fun y => αUp y m) x := fun m =>
    (hσ.fun_inv hσ0).fun_neg.fun_mul (j1_analyticAt_normalGradient g σ x hg hdet hσ m)
  have hΓA : ∀ p q r, AnalyticAt ℂ (fun y => Γ y p q r) x :=
    fun p q r => analyticAt_connection g x hg hdet p q r
  have hDA : ∀ p q r, AnalyticAt ℂ (fun y => D y p q r) x := fun p q r =>
    ((analyticAt_const.fun_mul (hαA q)).fun_add (analyticAt_const.fun_mul (hαA p))).fun_sub
      ((hg p q).fun_mul (hαUpA r))
  have hconn_ev : ∀ p q r,
      (fun y => connection g_phys (ordinaryMetricInverse g_phys) y p q r) =ᶠ[𝓝 x]
      fun y => Γ y p q r + D y p q r := by
    intro p q r
    have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (hg i j).eventually_analyticAt
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hg_ev, hdet_ev, hsym, hσ.eventually_analyticAt,
      hσ.continuousAt.eventually_ne hσ0] with y hy hyd hsy hyσ hy0
    have hsh := j1_conformal_connection_shift g σ y hy hyd hsy hyσ hy0 p q r
    dsimp only [Γ, D, α, αUp]
    linear_combination hsh
  have hRic_diff : generationRicci g_phys x b c - generationRicci g x b c =
      (∑ m : Index,
        (coordPartial m (fun y => D y b c m) x +
          (∑ n : Index, Γ x m n m * D x b c n) -
          (∑ n : Index, Γ x m b n * D x n c m) -
          (∑ n : Index, Γ x m c n * D x b n m))) -
      (∑ m : Index,
        (coordPartial b (fun y => D y m c m) x +
          (∑ n : Index, Γ x b n m * D x m c n) -
          (∑ n : Index, Γ x b m n * D x n c m) -
          (∑ n : Index, Γ x b c n * D x m n m))) +
      (∑ m : Index, ∑ n : Index, (D x m n m * D x b c n - D x b n m * D x m c n)) := by
    rw [j1_generationRicci_eq_trace_raisedCurvature g_phys x hdet_p b c,
      j1_generationRicci_eq_trace_raisedCurvature g x hdet b c]
    have h1 : (∑ m : Index, raisedCurvature g_phys (ordinaryMetricInverse g_phys) x m b c m) =
        ∑ m : Index,
          (coordPartial m (fun y => Γ y b c m + D y b c m) x -
           coordPartial b (fun y => Γ y m c m + D y m c m) x +
           ∑ n : Index, ((Γ x m n m + D x m n m) * (Γ x b c n + D x b c n) -
             (Γ x b n m + D x b n m) * (Γ x m c n + D x m c n))) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold raisedCurvature
      rw [coordPartial_congr (hconn_ev b c m) m, coordPartial_congr (hconn_ev m c m) b]
      congr 1
      refine Finset.sum_congr rfl fun n _ => by
        have hce : ∀ p q r, connection g_phys (ordinaryMetricInverse g_phys) x p q r =
            Γ x p q r + D x p q r := fun p q r => (hconn_ev p q r).self_of_nhds
        rw [hce m n m, hce b c n, hce b n m, hce m c n]
    rw [h1]
    exact j1_raisedCurvature_shift Γ D x (fun p q r => (hΓA p q r).differentiableAt)
      (fun p q r => (hDA p q r).differentiableAt) hconn_sym b c
  let normα : ℂ := ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)
  have hα_pair : (∑ n : Index, α x n * αUp x n) = normα := by
    have hmp : metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) =
        ∑ n : Index, coordPartial n σ x * normalGradient g σ x n := by
      simp only [metricPair, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun n _ => by
        rw [j1_metricPair_grad_basis g σ x hdet hσ.differentiableAt n, mul_comm]
    dsimp only [normα]
    rw [hmp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [α, αUp]; ring
  have hα_low : ∀ p : Index, (∑ n : Index, g x p n * αUp x n) = α x p := fun p => by
    have hpair := j1_metricPair_grad_basis g σ x hdet hσ.differentiableAt p
    dsimp only [α, αUp]
    calc ∑ n : Index, g x p n * (-(σ x)⁻¹ * normalGradient g σ x n)
        = -(σ x)⁻¹ * ∑ n : Index, g x p n * normalGradient g σ x n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ = -(coordPartial p σ x) / σ x := by rw [hpair]; ring
  have hnabla_alpha : ∀ p q : Index,
      coordPartial p (fun y => α y q) x - ∑ n : Index, Γ x p q n * α x n =
        -(σ x)⁻¹ * normalHessian g σ x p q + α x p * α x q := by
    intro p q
    have hpd : coordPartial p (fun y => α y q) x =
        -(coordPartial p (coordPartial q σ) x) / σ x + α x p * α x q := by
      have heq : (fun y => α y q) = fun y => -(coordPartial q σ y) * (σ y)⁻¹ := funext fun y => by
        dsimp only [α]; ring
      have hσinv : DifferentiableAt ℂ (fun y => (σ y)⁻¹) x := hσ.differentiableAt.inv hσ0
      rw [heq, coordPartial_mul (fun y => -(coordPartial q σ y)) (fun y => (σ y)⁻¹) x
        (analytic_coordPartial_at σ x hσ q).fun_neg.differentiableAt hσinv p,
        j1_coordPartial_neg (analytic_coordPartial_at σ x hσ q).differentiableAt p,
        j1_coordPartial_inv hσ.differentiableAt hσ0 p]
      dsimp only [α]; field_simp [hσ0]
    rw [hpd]
    unfold normalHessian
    have hsum : (∑ n : Index, Γ x p q n * α x n) =
        -(σ x)⁻¹ * ∑ n : Index, Γ x p q n * coordPartial n σ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by dsimp only [α]; ring
    rw [hsum]; dsimp only [Γ]; ring
  have hdivα : (∑ m : Index, (coordPartial m (fun y => αUp y m) x + ∑ n : Index, Γ x m n m * αUp x n)) =
      -(σ x)⁻¹ * normalLaplacian g σ x + normα := by
    have hμA := fun m => j1_analyticAt_normalGradient g σ x hg hdet hσ m
    have hμ_diff : DifferentiableAt ℂ (normalGradient g σ) x := (AnalyticAt.pi hμA).differentiableAt
    have hpd : ∀ m : Index, coordPartial m (fun y => αUp y m) x =
        ((σ x)⁻¹) ^ 2 * coordPartial m σ x * normalGradient g σ x m -
        (σ x)⁻¹ * coordPartial m (fun y => normalGradient g σ y m) x := by
      intro m
      dsimp only [αUp]
      have hσinv : DifferentiableAt ℂ (fun y => (σ y)⁻¹) x := hσ.differentiableAt.inv hσ0
      rw [coordPartial_mul (fun y => -(σ y)⁻¹) (fun y => normalGradient g σ y m) x
        hσinv.fun_neg (hμA m).differentiableAt m,
        j1_coordPartial_neg hσinv m, j1_coordPartial_inv hσ.differentiableAt hσ0 m]
      field_simp [hσ0]; ring
    simp_rw [hpd]
    have hlap : normalLaplacian g σ x = ∑ m : Index,
        (coordPartial m (fun y => normalGradient g σ y m) x +
          ∑ n : Index, Γ x m n m * normalGradient g σ x n) :=
      Finset.sum_congr rfl fun m _ => j1_covDeriv_basis g (normalGradient g σ) x hμ_diff m m
    have hsum1 : (∑ m : Index, ((σ x)⁻¹) ^ 2 * coordPartial m σ x * normalGradient g σ x m) = normα := by
      rw [← hα_pair]; refine Finset.sum_congr rfl fun m _ => by dsimp only [α, αUp]; ring
    have hsum2 : (∑ m : Index, ∑ n : Index, Γ x m n m * αUp x n) =
        -(σ x)⁻¹ * ∑ m : Index, ∑ n : Index, Γ x m n m * normalGradient g σ x n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by dsimp only [αUp]; ring
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2, hlap, Finset.sum_add_distrib]; ring
  have htrD_ev : ∀ p : Index, (fun y => ∑ m : Index, D y m p m) =ᶠ[𝓝 x] fun y => 4 * α y p := by
    intro p
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hdet_ev, hsym, hσ.eventually_analyticAt,
      hσ.continuousAt.eventually_ne hσ0] with y hyd hsy hyσ _
    dsimp only [D]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_true, one_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : (Fintype.card Index : ℂ) = 4 := by
      have := j1_card_index; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this; exact this
    have h1 : (∑ m : Index, (if m = p then (1 : ℂ) else 0) * α y m) = α y p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [hrp]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    have h2 : (∑ m : Index, g y m p * αUp y m) = α y p := by
      have hpair := j1_metricPair_grad_basis g σ y hyd hyσ.differentiableAt p
      calc ∑ m : Index, g y m p * αUp y m
          = -(σ y)⁻¹ * ∑ m : Index, g y p m * normalGradient g σ y m := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hsy m p]; dsimp only [αUp]; ring
        _ = α y p := by rw [hpair]; dsimp only [α]; ring
    rw [h1, h2]
    change (Fintype.card Index : ℂ) * α y p + α y p - α y p = 4 * α y p
    rw [h4]; ring
  have hPart1 : (∑ m : Index,
        (coordPartial m (fun y => D y b c m) x +
          (∑ n : Index, Γ x m n m * D x b c n) -
          (∑ n : Index, Γ x m b n * D x n c m) -
          (∑ n : Index, Γ x m c n * D x b n m))) =
      2 * (-(σ x)⁻¹ * normalHessian g σ x b c + α x b * α x c) -
      g x b c * (-(σ x)⁻¹ * normalLaplacian g σ x + normα) := by
    have hpdD : ∀ m : Index, coordPartial m (fun y => D y b c m) x =
        (if m = b then 1 else 0) * coordPartial m (fun y => α y c) x +
        (if m = c then 1 else 0) * coordPartial m (fun y => α y b) x -
        (metricFirst g x m b c * αUp x m + g x b c * coordPartial m (fun y => αUp y m) x) := by
      intro m
      dsimp only [D]
      rw [coordPartial_sub _ _ x
          ((analyticAt_const.fun_mul (hαA c)).fun_add (analyticAt_const.fun_mul (hαA b))).differentiableAt
          ((hg b c).fun_mul (hαUpA m)).differentiableAt m,
        coordPartial_add _ _ x (analyticAt_const.fun_mul (hαA c)).differentiableAt
          (analyticAt_const.fun_mul (hαA b)).differentiableAt m,
        j1_coordPartial_const_mul _ (hαA c).differentiableAt m,
        j1_coordPartial_const_mul _ (hαA b).differentiableAt m,
        coordPartial_mul (fun y => g y b c) (fun y => αUp y m) x
          (hg b c).differentiableAt (hαUpA m).differentiableAt m]
      rfl
    have hhess_sym : normalHessian g σ x c b = normalHessian g σ x b c := by
      unfold normalHessian
      rw [coordPartial_commute σ x hσ c b]
      congr 1; refine Finset.sum_congr rfl fun m _ => by rw [hconn_sym c b m]
    simp_rw [hpdD]
    have hs_pd : (∑ m : Index, (if m = b then 1 else 0) * coordPartial m (fun y => α y c) x) +
          (∑ m : Index, (if m = c then 1 else 0) * coordPartial m (fun y => α y b) x) =
        coordPartial b (fun y => α y c) x + coordPartial c (fun y => α y b) x := by
      congr 1
      · rw [Finset.sum_eq_single b]
        · simp
        · intro m _ hmb; simp [hmb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      · rw [Finset.sum_eq_single c]
        · simp
        · intro m _ hmc; simp [hmc]
        · intro hm; exact absurd (Finset.mem_univ c) hm
    have hs_mc : (∑ m : Index, metricFirst g x m b c * αUp x m) =
        (∑ m : Index, ∑ n : Index, Γ x m b n * g x n c * αUp x m) +
        (∑ m : Index, ∑ n : Index, Γ x m c n * g x b n * αUp x m) := by
      have h1 : ∀ m, metricFirst g x m b c * αUp x m =
          (∑ n : Index, Γ x m b n * g x n c * αUp x m) +
          (∑ n : Index, Γ x m c n * g x b n * αUp x m) := fun m => by
        rw [j1_metric_compat g x hdet hsym m b c, add_mul, Finset.sum_mul, Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
    have halg := j1_conformal_ricci_part1_alg (g x) (Γ x) (α x) (αUp x) b c
    dsimp only at halg
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hs_pd, hs_mc]
    have h1 := hnabla_alpha b c
    have h2 := hnabla_alpha c b
    rw [hhess_sym] at h2
    have hdiv_exp : (∑ m : Index, coordPartial m (fun y => αUp y m) x) +
        (∑ m : Index, ∑ n : Index, Γ x m n m * αUp x n) =
        -(σ x)⁻¹ * normalLaplacian g σ x + normα := by
      rw [← Finset.sum_add_distrib]; exact hdivα
    linear_combination halg + h1 + h2 - g x b c * hdiv_exp
  have hPart2 : (∑ m : Index,
        (coordPartial b (fun y => D y m c m) x +
          (∑ n : Index, Γ x b n m * D x m c n) -
          (∑ n : Index, Γ x b m n * D x n c m) -
          (∑ n : Index, Γ x b c n * D x m n m))) =
      4 * (-(σ x)⁻¹ * normalHessian g σ x b c + α x b * α x c) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ m : Index, coordPartial b (fun y => D y m c m) x) =
        4 * coordPartial b (fun y => α y c) x := by
      rw [← coordPartial_finset_sum Finset.univ (fun m y => D y m c m) x
        (fun m _ => (hDA m c m).differentiableAt) b,
        coordPartial_congr (htrD_ev c) b,
        j1_coordPartial_const_mul 4 (hαA c).differentiableAt b]
    have h2 : (∑ m : Index, ∑ n : Index, Γ x b n m * D x m c n) =
        ∑ m : Index, ∑ n : Index, Γ x b m n * D x n c m := Finset.sum_comm
    have h3 : (∑ m : Index, ∑ n : Index, Γ x b c n * D x m n m) =
        4 * ∑ n : Index, Γ x b c n * α x n := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have htr_n : (∑ m : Index, D x m n m) = 4 * α x n := (htrD_ev n).self_of_nhds
      rw [← Finset.mul_sum, htr_n]; ring
    rw [h1, h2, h3]
    linear_combination 4 * hnabla_alpha b c
  have hPart3 := j1_conformal_ricci_quad (g x) (α x) (αUp x) normα hgsy hα_pair hα_low b c
  rw [hPart1, hPart2, hPart3] at hRic_diff
  dsimp only [normα] at hRic_diff
  linear_combination hRic_diff

private theorem j1_conformal_schouten_formula (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hσ : AnalyticAt ℂ σ x) (hσ0 : σ x ≠ 0) (b c : Index) :
    normalSchouten (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      normalSchouten g x b c + (σ x)⁻¹ * normalHessian g σ x b c -
        (1 / 2 : ℂ) * ((σ x)⁻¹) ^ 2 *
          metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) * g x b c := by
  set g_phys := normalRescaledMetric g (fun y => (σ y)⁻¹)
  have hω0 : ((σ x)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hσ0)
  have hinv_p : (g_phys x)⁻¹ = (σ x ^ 2) • (g x)⁻¹ := by
    change (((σ x)⁻¹) ^ 2 • g x)⁻¹ = _
    rw [j1_inv_smul hω0 hdet, inv_pow, inv_inv]
  have hscal_p : WaveMetricGeometry.scalarCurvature g_phys (ordinaryMetricInverse g_phys) x =
      σ x ^ 2 * WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x +
      6 * σ x * normalLaplacian g σ x -
      12 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) := by
    unfold WaveMetricGeometry.scalarCurvature
    have hric_p : ∀ p q, generationRicci g_phys x p q =
        generationRicci g x p q + 2 * (σ x)⁻¹ * normalHessian g σ x p q +
        ((σ x)⁻¹ * normalLaplacian g σ x -
          3 * ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) * g x p q :=
      fun p q => j1_conformal_ricci_formula g σ x hg hdet hsym hσ hσ0 p q
    change (∑ p : Index, ∑ q : Index, (g_phys x)⁻¹ p q * generationRicci g_phys x p q) = _
    simp only [hinv_p, Matrix.smul_apply, smul_eq_mul, hric_p, mul_add, Finset.sum_add_distrib]
    have hs1 : (∑ p : Index, ∑ q : Index, σ x ^ 2 * (g x)⁻¹ p q * generationRicci g x p q) =
        σ x ^ 2 * WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x := by
      unfold WaveMetricGeometry.scalarCurvature
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by
        change σ x ^ 2 * (g x)⁻¹ p q * generationRicci g x p q =
          σ x ^ 2 * ((g x)⁻¹ p q * generationRicci g x p q)
        ring
    have hs2 : (∑ p : Index, ∑ q : Index,
          σ x ^ 2 * (g x)⁻¹ p q * (2 * (σ x)⁻¹ * normalHessian g σ x p q)) =
        2 * σ x * normalLaplacian g σ x := by
      rw [j1_normalLaplacian_eq_trace_hessian g σ x hg hdet hsym hσ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by field_simp [hσ0]
    have hs3 : (∑ p : Index, ∑ q : Index,
          σ x ^ 2 * (g x)⁻¹ p q * (((σ x)⁻¹ * normalLaplacian g σ x -
            3 * ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) *
            g x p q)) =
        4 * σ x * normalLaplacian g σ x -
          12 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) := by
      have htr : (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * g x p q) = 4 := by
        have hsy := hsym.self_of_nhds
        calc _ = ∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * g x q p :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hsy p q]
          _ = ∑ p : Index, (1 : Matrix Index Index ℂ) p p :=
              Finset.sum_congr rfl fun p _ => j1_inv_mul_entry hdet p p
          _ = 4 := by simp only [Matrix.one_apply_eq]; exact j1_card_index
      calc _ = σ x ^ 2 * ((σ x)⁻¹ * normalLaplacian g σ x -
              3 * ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) *
              (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * g x p q) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = _ := by rw [htr]; field_simp [hσ0]; ring
    unfold WaveMetricGeometry.scalarCurvature at hs1
    rw [hs1, hs2, hs3]; ring
  have hric_p := j1_conformal_ricci_formula g σ x hg hdet hsym hσ hσ0 b c
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
  change (generationRicci g_phys x b c -
      WaveMetricGeometry.scalarCurvature g_phys (ordinaryMetricInverse g_phys) x / 6 *
        (((σ x)⁻¹) ^ 2 * g x b c)) / 2 =
    (generationRicci g x b c -
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 6 * g x b c) / 2 +
    (σ x)⁻¹ * normalHessian g σ x b c -
    (1 / 2 : ℂ) * ((σ x)⁻¹) ^ 2 *
      metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) * g x b c
  rw [hric_p, hscal_p]
  field_simp [hσ0]; ring

private theorem j1_normalTractorD_conformal (g : MetricField) (Ω : Point → ℂ) (s : Point → Fin 6 → ℂ)
    (x : Point) (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hΩ : AnalyticAt ℂ Ω x) (hΩ0 : Ω x ≠ 0) (hs : AnalyticAt ℂ s x) (v : Point) :
    normalTractorD (normalRescaledMetric g Ω) (fun y => normalTractorScaleChange g Ω y (s y)) x v =
      normalTractorScaleChange g Ω x (normalTractorD g s x v) := by
  have hgsy : ∀ i j, g x i j = g x j i := hsym.self_of_nhds
  set ghat := normalRescaledMetric g Ω
  let σ : Point → ℂ := fun y => (Ω y)⁻¹
  have hσ : AnalyticAt ℂ σ x := hΩ.fun_inv hΩ0
  have hσ0 : σ x ≠ 0 := inv_ne_zero hΩ0
  have hghat_eq : normalRescaledMetric g (fun y => (σ y)⁻¹) = ghat := by
    funext y; simp [normalRescaledMetric, σ, ghat]
  let U : Point → Point := normalScaleUpsilon g Ω
  have hUA : ∀ m : Index, AnalyticAt ℂ (fun y => U y m) x := fun m =>
    (hΩ.fun_inv hΩ0).fun_mul (j1_analyticAt_normalGradient g Ω x hg hdet hΩ m)
  have hU_an : AnalyticAt ℂ U x := AnalyticAt.pi hUA
  let α : Point → Index → ℂ := fun y i => coordPartial i Ω y / Ω y
  have hα_eq : ∀ y, (g y).det ≠ 0 → DifferentiableAt ℂ Ω y → ∀ i : Index,
      ∑ m : Index, g y i m * U y m = α y i := by
    intro y hyd hyΩ i
    have hpair := j1_metricPair_grad_basis g Ω y hyd hyΩ i
    dsimp only [U, normalScaleUpsilon, α]
    calc ∑ m : Index, g y i m * ((Ω y)⁻¹ * normalGradient g Ω y m)
        = (Ω y)⁻¹ * ∑ m : Index, g y i m * normalGradient g Ω y m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = coordPartial i Ω y / Ω y := by rw [hpair]; ring
  have hα_pair : ∀ w : Point, metricPair (g x) w (U x) = ∑ a : Index, w a * α x a := fun w => by
    simp only [metricPair, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a _ => by rw [hα_eq x hdet hΩ.differentiableAt a]
  have hfderiv_Ω : fderiv ℂ Ω x v = Ω x * metricPair (g x) v (U x) := by
    rw [hα_pair v, clm_apply_coordinate_sum (fderiv ℂ Ω x) v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← coordPartial_eq_fderiv Ω x hΩ.differentiableAt a]
    dsimp only [α]; field_simp [hΩ0]
  have hfderiv_Ωinv : fderiv ℂ σ x v = -(Ω x)⁻¹ * metricPair (g x) v (U x) := by
    have h1 : HasFDerivAt σ ((-(Ω x ^ 2)⁻¹) • fderiv ℂ Ω x) x :=
      (hasDerivAt_inv hΩ0).comp_hasFDerivAt x hΩ.differentiableAt.hasFDerivAt
    rw [h1.fderiv, smul_apply, smul_eq_mul, hfderiv_Ω]
    field_simp [hΩ0]
  have hgrad_σ : ∀ m : Index, normalGradient g σ x m = -((Ω x)⁻¹) * U x m := fun m => by
    rw [j1_normalGradient_eq g σ x hσ.differentiableAt m]
    dsimp only [U, normalScaleUpsilon]
    rw [Pi.smul_apply, smul_eq_mul, j1_normalGradient_eq g Ω x hΩ.differentiableAt m,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [j1_coordPartial_inv hΩ.differentiableAt hΩ0 b]; field_simp [hΩ0]
  have hneg_α : ∀ i : Index, -(coordPartial i σ x) / σ x = α x i := fun i => by
    rw [j1_coordPartial_inv hΩ.differentiableAt hΩ0 i]
    dsimp only [σ, α]; field_simp [hΩ0]
  -- Conformal Christoffel action on any vector `W`
  have hchrist_hat : ∀ W : Point,
      christoffelAction ghat x v W =
        christoffelAction g x v W + metricPair (g x) W (U x) • v +
          metricPair (g x) v (U x) • W - metricPair (g x) v W • U x := by
    intro W
    funext m
    unfold christoffelAction
    have hconn_sh : ∀ a b : Index,
        connection ghat (ordinaryMetricInverse ghat) x a b m =
          connection g (ordinaryMetricInverse g) x a b m +
            (if m = a then 1 else 0) * α x b + (if m = b then 1 else 0) * α x a -
            g x a b * U x m := by
      intro a b
      have hsh := j1_conformal_connection_shift g σ x hg hdet hgsy hσ hσ0 a b m
      dsimp only at hsh
      rw [hghat_eq] at hsh
      rw [hsh, hneg_α b, hneg_α a, hgrad_σ m]
      dsimp only [σ]; field_simp [hΩ0]
    simp_rw [hconn_sh, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ a : Index, ∑ b : Index, ((if m = a then 1 else 0) * α x b) * v a * W b) =
        metricPair (g x) W (U x) * v m := by
      rw [Finset.sum_eq_single m]
      · simp only [ite_true, one_mul, hα_pair W, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro a _ ham; refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm ham]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hs2 : (∑ a : Index, ∑ b : Index, ((if m = b then 1 else 0) * α x a) * v a * W b) =
        metricPair (g x) v (U x) * W m := by
      rw [Finset.sum_comm, Finset.sum_eq_single m]
      · simp only [ite_true, one_mul, hα_pair v, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by ring
      · intro b _ hbm; refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hbm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hs3 : (∑ a : Index, ∑ b : Index, (g x a b * U x m) * v a * W b) =
        metricPair (g x) v W * U x m := by
      simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hs1, hs2, hs3]
  -- Lowered `∇_a U` vs `(σ x)⁻¹ * normalHessian g σ x a b`
  have hhess_σ : ∀ a b : Index,
      (σ x)⁻¹ * normalHessian g σ x a b =
        α x a * α x b - ∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m := by
    intro a b
    have hpd_α : coordPartial a (fun y => α y b) x =
        ∑ m : Index, metricFirst g x a b m * U x m +
        ∑ m : Index, g x b m * coordPartial a (fun y => U y m) x := by
      have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
      have hev : (fun y => α y b) =ᶠ[𝓝 x] fun y => ∑ m : Index, g y b m * U y m := by
        filter_upwards [hdet_ev, hΩ.eventually_analyticAt] with y hyd hyΩ
        exact (hα_eq y hyd hyΩ.differentiableAt b).symm
      rw [coordPartial_congr hev a,
        coordPartial_finset_sum Finset.univ _ x
          (fun m _ => (hg b m).differentiableAt.fun_mul (hUA m).differentiableAt) a,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ =>
        coordPartial_mul (fun y => g y b m) (fun y => U y m) x
          (hg b m).differentiableAt (hUA m).differentiableAt a
    have hlowU : (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) =
        coordPartial a (fun y => α y b) x -
          ∑ n : Index, connection g (ordinaryMetricInverse g) x a b n * α x n := by
      simp_rw [j1_covDeriv_basis g U x hU_an.differentiableAt a, mul_add, Finset.sum_add_distrib]
      have hmc_sum : (∑ m : Index, metricFirst g x a b m * U x m) =
          (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * α x p) +
          (∑ m : Index, g x b m * ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * U x n) := by
        have h1 : ∀ m, metricFirst g x a b m * U x m =
            (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * (g x p m * U x m)) +
            (∑ p : Index, g x b p * (connection g (ordinaryMetricInverse g) x a m p * U x m)) := fun m => by
          rw [j1_metric_compat g x hdet hsym a b m, add_mul, Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => by
            rw [← Finset.mul_sum, hα_eq x hdet hΩ.differentiableAt p]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum]
      linear_combination -hpd_α - hmc_sum
    have hpd_σ : coordPartial a (coordPartial b σ) x =
        σ x * (α x a * α x b - coordPartial a (fun y => α y b) x) := by
      have hev : coordPartial b σ =ᶠ[𝓝 x] fun y => -(σ y * α y b) := by
        filter_upwards [hΩ.eventually_analyticAt, hΩ.continuousAt.eventually_ne hΩ0] with y hy hy0
        rw [j1_coordPartial_inv hy.differentiableAt hy0 b]
        dsimp only [σ, α]; field_simp [hy0]
      have hαA : AnalyticAt ℂ (fun y => α y b) x :=
        (analytic_coordPartial_at Ω x hΩ b).fun_div hΩ hΩ0
      rw [coordPartial_congr hev a,
        j1_coordPartial_neg (hσ.fun_mul hαA).differentiableAt a,
        coordPartial_mul σ (fun y => α y b) x hσ.differentiableAt hαA.differentiableAt a,
        j1_coordPartial_inv hΩ.differentiableAt hΩ0 a]
      dsimp only [σ, α]; field_simp [hΩ0]; ring
    rw [hlowU]
    unfold normalHessian
    rw [hpd_σ]
    have hconn_σ : (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * coordPartial m σ x) =
        -σ x * ∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * α x m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [j1_coordPartial_inv hΩ.differentiableAt hΩ0 m]
      dsimp only [σ, α]; field_simp [hΩ0]
    rw [hconn_σ]
    field_simp [hσ0]; ring
  -- Conformal Schouten bilinear form and raised endomorphism
  have hP_hat_entry : ∀ a b : Index,
      normalSchouten ghat x a b =
        normalSchouten g x a b -
          (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) +
          α x a * α x b - (1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * g x a b := by
    intro a b
    have hP := j1_conformal_schouten_formula g σ x hg hdet hsym hσ hσ0 a b
    rw [hghat_eq] at hP
    have hnorm : ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) =
        metricPair (g x) (U x) (U x) := by
      have h1 : normalGradient g σ x = -((Ω x)⁻¹) • U x := funext hgrad_σ
      rw [h1]
      simp only [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, σ]
      field_simp [hΩ0]
    rw [hP, hhess_σ a b, mul_assoc (1 / 2 : ℂ), hnorm]; ring
  have hP_hat_pair : ∀ w : Point,
      metricPair (normalSchouten ghat x) v w =
        metricPair (normalSchouten g x) v w -
        metricPair (g x) (normalCovariantDerivative g U x v) w +
        metricPair (g x) v (U x) * metricPair (g x) (U x) w -
        (1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * metricPair (g x) v w := by
    intro w
    have h1 : (∑ a : Index, v a * ∑ b : Index,
          (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) * w b) =
        metricPair (g x) (normalCovariantDerivative g U x v) w := by
      simp only [metricPair, Matrix.mulVec, dotProduct, j1_covDeriv_linear g U x v]
      calc ∑ a : Index, v a * ∑ b : Index,
              (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) * w b
          = ∑ a : Index, ∑ b : Index, ∑ m : Index,
              v a * normalCovariantDerivative g U x (Pi.single a 1) m * (g x m b * w b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by rw [hgsy b m]; ring
        _ = ∑ a : Index, ∑ m : Index, ∑ b : Index,
              v a * normalCovariantDerivative g U x (Pi.single a 1) m * (g x m b * w b) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ m : Index, ∑ a : Index, ∑ b : Index,
              v a * normalCovariantDerivative g U x (Pi.single a 1) m * (g x m b * w b) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    have h2 : (∑ a : Index, v a * ∑ b : Index, (α x a * α x b) * w b) =
        metricPair (g x) v (U x) * metricPair (g x) (U x) w := by
      rw [hα_pair v, j1_metricPair_symm hgsy (U x) w, hα_pair w, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have h3 : (∑ a : Index, v a * ∑ b : Index,
          ((1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * g x a b) * w b) =
        (1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * metricPair (g x) v w := by
      set c : ℂ := (1 / 2 : ℂ) * metricPair (g x) (U x) (U x)
      simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hsplit : ∀ a : Index,
        v a * ∑ b : Index,
          (normalSchouten g x a b -
            (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) +
            α x a * α x b - (1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * g x a b) * w b =
        (v a * ∑ b : Index, normalSchouten g x a b * w b) -
        (v a * ∑ b : Index,
          (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) * w b) +
        (v a * ∑ b : Index, (α x a * α x b) * w b) -
        (v a * ∑ b : Index, ((1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * g x a b) * w b) := by
      intro a
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add]
    calc metricPair (normalSchouten ghat x) v w
        = ∑ a : Index, v a * ∑ b : Index, normalSchouten ghat x a b * w b := rfl
      _ = ∑ a : Index, v a * ∑ b : Index,
            (normalSchouten g x a b -
              (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) +
              α x a * α x b - (1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * g x a b) * w b := by
          simp_rw [hP_hat_entry]
      _ = (∑ a : Index, v a * ∑ b : Index, normalSchouten g x a b * w b) -
          (∑ a : Index, v a * ∑ b : Index,
            (∑ m : Index, g x b m * normalCovariantDerivative g U x (Pi.single a 1) m) * w b) +
          (∑ a : Index, v a * ∑ b : Index, (α x a * α x b) * w b) -
          (∑ a : Index, v a * ∑ b : Index,
            ((1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * g x a b) * w b) := by
          simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = _ := by
          rw [h1, h2, h3]; rfl
  have hP_hat_sharp : (normalSchoutenSharp ghat x).mulVec v =
      ((Ω x)⁻¹ ^ 2) •
        ((normalSchoutenSharp g x).mulVec v - normalCovariantDerivative g U x v +
          metricPair (g x) v (U x) • U x -
          ((1 / 2 : ℂ) * metricPair (g x) (U x) (U x)) • v) := by
    have hdet_hat : (ghat x).det ≠ 0 := j1_det_smul_ne_zero (pow_ne_zero 2 hΩ0) hdet
    have hP_hat_sym : ∀ p q, normalSchouten ghat x p q = normalSchouten ghat x q p := by
      have hg_hat_an : ∀ i j, AnalyticAt ℂ (fun y => ghat y i j) x := fun i j =>
        (hΩ.pow 2).fun_mul (hg i j)
      have hsym_hat : ∀ᶠ y in 𝓝 x, ∀ i j, ghat y i j = ghat y j i :=
        hsym.mono fun y hy i j => by
          change Ω y ^ 2 * g y i j = Ω y ^ 2 * g y j i; rw [hy i j]
      exact j1_normalSchouten_symm ghat x hg_hat_an hdet_hat hsym_hat
    have hP_sym := j1_normalSchouten_symm g x hg hdet hsym
    have hlow_eq : (ghat x).mulVec ((normalSchoutenSharp ghat x).mulVec v) =
        (ghat x).mulVec (((Ω x)⁻¹ ^ 2) •
          ((normalSchoutenSharp g x).mulVec v - normalCovariantDerivative g U x v +
            metricPair (g x) v (U x) • U x -
            ((1 / 2 : ℂ) * metricPair (g x) (U x) (U x)) • v)) := by
      funext b
      have hlhs : ((ghat x).mulVec ((normalSchoutenSharp ghat x).mulVec v)) b =
          metricPair (normalSchouten ghat x) v (Pi.single b 1) := by
        rw [normalSchoutenSharp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (ghat x) (isUnit_iff_ne_zero.2 hdet_hat), Matrix.one_mul]
        simp only [metricPair, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b]
        · simp [hP_hat_sym b a, mul_comm]
        · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      have hrhs : ((ghat x).mulVec (((Ω x)⁻¹ ^ 2) •
            ((normalSchoutenSharp g x).mulVec v - normalCovariantDerivative g U x v +
              metricPair (g x) v (U x) • U x -
              ((1 / 2 : ℂ) * metricPair (g x) (U x) (U x)) • v))) b =
          metricPair (normalSchouten g x) v (Pi.single b 1) -
          metricPair (g x) (normalCovariantDerivative g U x v) (Pi.single b 1) +
          metricPair (g x) v (U x) * metricPair (g x) (U x) (Pi.single b 1) -
          (1 / 2 : ℂ) * metricPair (g x) (U x) (U x) * metricPair (g x) v (Pi.single b 1) := by
        have hcancel : ghat x = (Ω x ^ 2) • g x := rfl
        rw [hcancel, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul,
          show (Ω x)⁻¹ ^ 2 * Ω x ^ 2 = 1 by rw [← mul_pow, inv_mul_cancel₀ hΩ0, one_pow], one_smul]
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
          Matrix.mulVec_smul, normalSchoutenSharp, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
        have hpair_e : ∀ (M : Matrix Index Index ℂ) (hsM : ∀ i j, M i j = M j i) (u : Point),
            (M.mulVec u) b = metricPair M u (Pi.single b 1) := fun M hsM u => by
          simp only [metricPair, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single b]
          · simp [hsM b a, mul_comm]
          · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hpair_e (normalSchouten g x) hP_sym v,
          hpair_e (g x) hgsy (normalCovariantDerivative g U x v),
          hpair_e (g x) hgsy (U x), hpair_e (g x) hgsy v]
      rw [hlhs, hrhs, hP_hat_pair (Pi.single b 1)]
    have hinv_l := congrArg ((ghat x)⁻¹.mulVec) hlow_eq
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (ghat x) (isUnit_iff_ne_zero.2 hdet_hat)] using hinv_l
  -- Analyticity of components of `s`
  have hs_comp : ∀ l : Fin 6, AnalyticAt ℂ (fun y => s y l) x := fun l =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) l).analyticAt (s x) |>.comp hs
  have hs0 : AnalyticAt ℂ (fun y => s y 0) x := hs_comp 0
  have hs5 : AnalyticAt ℂ (fun y => s y 5) x := hs_comp 5
  have hsmu : ∀ m : Index, AnalyticAt ℂ (fun y => trMu (s y) m) x := fun ⟨i, j⟩ => by
    fin_cases i <;> fin_cases j <;> exact hs_comp _
  have hsmu_an : AnalyticAt ℂ (fun y => trMu (s y)) x := AnalyticAt.pi hsmu
  -- Check all three tractor slots via `j1_trVec_eq_iff`
  rw [j1_trVec_eq_iff]
  unfold normalTractorD normalTractorScaleChange
  simp only [j1_trVec_zero, j1_trVec_five, j1_trMu_trVec]
  refine ⟨?_, ?_, ?_⟩
  · -- Slot 0
    have hfd0 : fderiv ℂ (fun y => Ω y * s y 0) x v =
        fderiv ℂ Ω x v * s x 0 + Ω x * fderiv ℂ (fun y => s y 0) x v := by
      have h := hΩ.differentiableAt.hasFDerivAt.fun_mul hs0.differentiableAt.hasFDerivAt
      rw [h.fderiv]
      simp [add_apply, smul_apply, smul_eq_mul]; ring
    have hmp0 : metricPair (ghat x) v ((Ω x)⁻¹ • (trMu (s x) + s x 0 • U x)) =
        Ω x * (metricPair (g x) v (trMu (s x)) + s x 0 * metricPair (g x) v (U x)) := by
      have hgh : ghat x = (Ω x ^ 2) • g x := rfl
      rw [hgh]
      simp only [metricPair, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_add,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      field_simp [hΩ0]
    rw [hfd0, hfderiv_Ω, hmp0]; ring
  · -- Slot μ
    let W : Point → Point := fun y => trMu (s y) + s y 0 • U y
    have hW_an : AnalyticAt ℂ W x := hsmu_an.fun_add (hs0.fun_smul hU_an)
    have hfd_W : fderiv ℂ W x v =
        fderiv ℂ (fun y => trMu (s y)) x v +
          fderiv ℂ (fun y => s y 0) x v • U x + s x 0 • fderiv ℂ U x v := by
      have h := hsmu_an.differentiableAt.hasFDerivAt.fun_add
        (hs0.differentiableAt.hasFDerivAt.fun_smul hU_an.differentiableAt.hasFDerivAt)
      rw [h.fderiv]
      funext m
      simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
    have hfd_hat : fderiv ℂ (fun y => (Ω y)⁻¹ • W y) x v =
        fderiv ℂ σ x v • W x + (Ω x)⁻¹ • fderiv ℂ W x v := by
      have h := hσ.differentiableAt.hasFDerivAt.fun_smul hW_an.differentiableAt.hasFDerivAt
      rw [h.fderiv]
      funext m
      simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, σ]; ring
    have hch_W : christoffelAction g x v (W x) =
        christoffelAction g x v (trMu (s x)) + s x 0 • christoffelAction g x v (U x) := by
      funext m
      simp only [W, christoffelAction, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hch_smul : christoffelAction ghat x v ((Ω x)⁻¹ • W x) =
        (Ω x)⁻¹ • christoffelAction ghat x v (W x) := by
      funext m
      simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hmp_WU : metricPair (g x) (W x) (U x) =
        metricPair (g x) (U x) (trMu (s x)) + s x 0 * metricPair (g x) (U x) (U x) := by
      rw [← j1_metricPair_symm hgsy (trMu (s x)) (U x)]
      simp only [W, metricPair, add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hmp_vW : metricPair (g x) v (W x) =
        metricPair (g x) v (trMu (s x)) + s x 0 * metricPair (g x) v (U x) := by
      simp only [W, metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    unfold normalCovariantDerivative
    change (fderiv ℂ (fun y => (Ω y)⁻¹ • W y) x v + christoffelAction ghat x v ((Ω x)⁻¹ • W x)) +
        (Ω x * s x 0) • (normalSchoutenSharp ghat x).mulVec v +
        ((Ω x)⁻¹ * (s x 5 - metricPair (g x) (U x) (trMu (s x)) -
          s x 0 / 2 * metricPair (g x) (U x) (U x))) • v = _
    rw [hfd_hat, hfderiv_Ωinv, hfd_W, hch_smul, hchrist_hat (W x), hch_W, hmp_WU, hmp_vW,
      hP_hat_sharp]
    funext m
    simp only [W, U, normalCovariantDerivative, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hΩ0]; ring
  · -- Slot 5
    let R : Point → ℂ := fun y =>
      s y 5 - metricPair (g y) (U y) (trMu (s y)) - s y 0 / 2 * metricPair (g y) (U y) (U y)
    have hpair1_an : AnalyticAt ℂ (fun y => metricPair (g y) (U y) (trMu (s y))) x := by
      have heq : (fun y => metricPair (g y) (U y) (trMu (s y))) =
          fun y => ∑ p : Index, ∑ q : Index, g y p q * U y p * trMu (s y) q := by
        funext y; simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [heq]
      exact Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hg p q).fun_mul (hUA p)).fun_mul (hsmu q)
    have hpair2_an : AnalyticAt ℂ (fun y => metricPair (g y) (U y) (U y)) x := by
      have heq : (fun y => metricPair (g y) (U y) (U y)) =
          fun y => ∑ p : Index, ∑ q : Index, g y p q * U y p * U y q := by
        funext y; simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [heq]
      exact Finset.analyticAt_fun_sum Finset.univ fun p _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q _ => ((hg p q).fun_mul (hUA p)).fun_mul (hUA q)
    have hR_an : AnalyticAt ℂ R x :=
      (hs5.fun_sub hpair1_an).fun_sub ((hs0.div_const).fun_mul hpair2_an)
    have hfd_R : fderiv ℂ R x v =
        fderiv ℂ (fun y => s y 5) x v -
        (metricPair (g x) (normalCovariantDerivative g U x v) (trMu (s x)) +
          metricPair (g x) (U x) (normalCovariantDerivative g (fun y => trMu (s y)) x v)) -
        (fderiv ℂ (fun y => s y 0) x v / 2 * metricPair (g x) (U x) (U x) +
          s x 0 * metricPair (g x) (normalCovariantDerivative g U x v) (U x)) := by
      have hfd_half : HasFDerivAt (fun y => s y 0 / 2) ((1 / 2 : ℂ) • fderiv ℂ (fun y => s y 0) x) x := by
        have h := hs0.differentiableAt.hasFDerivAt.const_mul (1 / 2 : ℂ)
        have hfun : (fun y => s y 0 / 2) = fun y => (1 / 2 : ℂ) * s y 0 := funext fun y => by ring
        rw [hfun]; exact h
      have hfd_term3 := hfd_half.fun_mul hpair2_an.differentiableAt.hasFDerivAt
      have htot := (hs5.differentiableAt.hasFDerivAt.fun_sub
        hpair1_an.differentiableAt.hasFDerivAt).fun_sub hfd_term3
      rw [htot.fderiv]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
        j1_fderiv_metricPair g U (fun y => trMu (s y)) x v hg hdet hsym hUA hsmu,
        j1_fderiv_metricPair g U U x v hg hdet hsym hUA hUA,
        j1_metricPair_symm hgsy (U x) (normalCovariantDerivative g U x v)]
      ring
    have hfd_hat5 : fderiv ℂ (fun y => (Ω y)⁻¹ * R y) x v =
        fderiv ℂ σ x v * R x + (Ω x)⁻¹ * fderiv ℂ R x v := by
      have h := hσ.differentiableAt.hasFDerivAt.fun_mul hR_an.differentiableAt.hasFDerivAt
      rw [h.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, σ]; ring
    have hP_smul : metricPair (normalSchouten ghat x) v ((Ω x)⁻¹ • (trMu (s x) + s x 0 • U x)) =
        (Ω x)⁻¹ * (metricPair (normalSchouten ghat x) v (trMu (s x)) +
          s x 0 * metricPair (normalSchouten ghat x) v (U x)) := by
      simp only [metricPair, Matrix.mulVec_smul, Matrix.mulVec_add, dotProduct_smul,
        dotProduct_add, smul_eq_mul]
    have hP_sym := j1_normalSchouten_symm g x hg hdet hsym
    have hP_U : metricPair (g x) (U x) ((normalSchoutenSharp g x).mulVec v) =
        metricPair (normalSchouten g x) v (U x) := by
      unfold metricPair normalSchoutenSharp
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet), Matrix.one_mul]
      exact j1_metricPair_symm hP_sym (U x) v
    have hU_mul : metricPair (g x) (U x)
          (normalCovariantDerivative g (fun y => trMu (s y)) x v +
            s x 0 • (normalSchoutenSharp g x).mulVec v + s x 5 • v) =
        metricPair (g x) (U x) (normalCovariantDerivative g (fun y => trMu (s y)) x v) +
        s x 0 * metricPair (normalSchouten g x) v (U x) +
        s x 5 * metricPair (g x) v (U x) := by
      calc metricPair (g x) (U x)
            (normalCovariantDerivative g (fun y => trMu (s y)) x v +
              s x 0 • (normalSchoutenSharp g x).mulVec v + s x 5 • v)
          = metricPair (g x) (U x) (normalCovariantDerivative g (fun y => trMu (s y)) x v) +
            s x 0 * metricPair (g x) (U x) ((normalSchoutenSharp g x).mulVec v) +
            s x 5 * metricPair (g x) (U x) v := by
            simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
              dotProduct_smul, smul_eq_mul]
        _ = _ := by rw [hP_U, j1_metricPair_symm hgsy (U x) v]
    change fderiv ℂ (fun y => (Ω y)⁻¹ * R y) x v -
        metricPair (normalSchouten ghat x) v ((Ω x)⁻¹ • (trMu (s x) + s x 0 • U x)) = _
    rw [hfd_hat5, hfderiv_Ωinv, hfd_R, hP_smul, hP_hat_pair (trMu (s x)), hP_hat_pair (U x),
      hU_mul]
    dsimp only [R]
    ring

private theorem j1_exp_schouten (g : MetricField) (ω : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hω : AnalyticAt ℂ ω x) (b c : Index) :
    normalSchouten (j1ConfMetric g ω) x b c =
      normalSchouten g x b c - normalHessian g ω x b c +
        coordPartial b ω x * coordPartial c ω x -
        (1 / 2 : ℂ) * metricPair (g x) (j1ConfUpsilon g ω x) (j1ConfUpsilon g ω x) * g x b c := by
  let σ : Point → ℂ := fun y => Complex.exp (-ω y)
  have hσ : AnalyticAt ℂ σ x := hω.fun_neg.cexp
  have hσ0 : σ x ≠ 0 := Complex.exp_ne_zero _
  have hresc : normalRescaledMetric g (fun y => (σ y)⁻¹) = j1ConfMetric g ω := by
    funext y
    simp only [normalRescaledMetric, j1ConfMetric, σ, ← Complex.exp_neg, neg_neg]
  have hpd1 : ∀ y, AnalyticAt ℂ ω y → ∀ d : Index, coordPartial d σ y = -(σ y * coordPartial d ω y) := by
    intro y hy d
    have hfd : HasFDerivAt σ (σ y • (-fderiv ℂ ω y)) y :=
      (Complex.hasDerivAt_exp (-ω y)).comp_hasFDerivAt y hy.differentiableAt.hasFDerivAt.neg
    rw [coordPartial_eq_fderiv σ y hfd.differentiableAt d, hfd.fderiv,
      coordPartial_eq_fderiv ω y hy.differentiableAt d]
    simp [smul_apply, smul_eq_mul]
  have hpd2 : coordPartial b (coordPartial c σ) x =
      σ x * (coordPartial b ω x * coordPartial c ω x - coordPartial b (coordPartial c ω) x) := by
    have hev : coordPartial c σ =ᶠ[𝓝 x] fun y => -(σ y * coordPartial c ω y) :=
      hω.eventually_analyticAt.mono fun y hy => hpd1 y hy c
    have hcA := analytic_coordPartial_at ω x hω c
    rw [coordPartial_congr hev b,
      j1_coordPartial_neg (hσ.fun_mul hcA).differentiableAt b,
      coordPartial_mul σ (coordPartial c ω) x hσ.differentiableAt hcA.differentiableAt b,
      hpd1 x hω b]
    ring
  have hhess : normalHessian g σ x b c =
      σ x * (coordPartial b ω x * coordPartial c ω x - normalHessian g ω x b c) := by
    unfold normalHessian
    rw [hpd2]
    have hsum : (∑ m : Index, connection g (ordinaryMetricInverse g) x b c m * coordPartial m σ x) =
        -σ x * ∑ m : Index, connection g (ordinaryMetricInverse g) x b c m * coordPartial m ω x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by rw [hpd1 x hω m]; ring
    rw [hsum]; ring
  have hgrad : normalGradient g σ x = (-σ x) • j1ConfUpsilon g ω x := by
    funext m
    rw [j1_normalGradient_eq g σ x hσ.differentiableAt m]
    dsimp only [j1ConfUpsilon]
    rw [Pi.smul_apply, smul_eq_mul, j1_normalGradient_eq g ω x hω.differentiableAt m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by rw [hpd1 x hω d]; ring
  have hP := j1_conformal_schouten_formula g σ x hg hdet hsym hσ hσ0 b c
  rw [hresc, hhess, hgrad] at hP
  have hmp : metricPair (g x) ((-σ x) • j1ConfUpsilon g ω x) ((-σ x) • j1ConfUpsilon g ω x) =
      σ x ^ 2 * metricPair (g x) (j1ConfUpsilon g ω x) (j1ConfUpsilon g ω x) := by
    simp only [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hmp] at hP
  rw [hP]; field_simp [hσ0]; ring

/-! ### Section 3: Pre-Admission Rank-4 Normal Spin Connection and Exterior Square -/

private theorem j1_block4_mul {R : Type*} [CommRing R]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    j1Block4 A₁ B₁ C₁ D₁ * j1Block4 A₂ B₂ C₂ D₂ =
      j1Block4 (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [j1Block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private theorem j1_block4_transpose {R : Type*} (A B C D : Matrix (Fin 2) (Fin 2) R) :
    (j1Block4 A B C D).transpose = j1Block4 A.transpose C.transpose B.transpose D.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j1_block4_add {R : Type*} [Add R]
    (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin 2) (Fin 2) R) :
    j1Block4 A₁ B₁ C₁ D₁ + j1Block4 A₂ B₂ C₂ D₂ =
      j1Block4 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j1_block4_neg {R : Type*} [Neg R] (A B C D : Matrix (Fin 2) (Fin 2) R) :
    -j1Block4 A B C D = j1Block4 (-A) (-B) (-C) (-D) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem j1_spinMetricPair_eq (u v : Point) :
    j1SpinMetricPair (j1PointToMat u) (j1PointToMat v) = metricPair FixedTangent.metric u v := by
  simp only [j1SpinMetricPair, Matrix.trace, Matrix.diag, j1PointToMat, j1Adj2,
    Matrix.mul_apply, Fin.sum_univ_two, metricPair, Matrix.mulVec, dotProduct]
  simp_rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower]

private theorem j1_exteriorSquareMap_eq (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) :
    j1ExteriorSquareMap σ μ ρ =
      !![0, ρ, -Complex.I * μ 1 0, -Complex.I * μ 1 1;
         -ρ, 0, Complex.I * μ 0 0, Complex.I * μ 0 1;
         Complex.I * μ 1 0, -Complex.I * μ 0 0, 0, σ;
         Complex.I * μ 1 1, -Complex.I * μ 0 1, -σ, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [j1ExteriorSquareMap, j1Block4, j1SymplecticJ, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem j1_det_skew4 (a b c d e f : ℂ) :
    (!![0, a, b, c;
        -a, 0, d, e;
        -b, -d, 0, f;
        -c, -e, -f, 0] : Matrix (Fin 4) (Fin 4) ℂ).det =
      (a * f - b * e + c * d) ^ 2 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

private theorem j1_exteriorSquare_algebra (σ ρ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) :
    (j1ExteriorSquareMap σ μ ρ).transpose = -j1ExteriorSquareMap σ μ ρ ∧
    2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) = 2 * σ * ρ + j1SpinMetricPair μ μ ∧
    2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) =
      trFormAt FixedTangent.metric (trVec σ (j1MatToPoint μ) ρ) (trVec σ (j1MatToPoint μ) ρ) ∧
    (j1ExteriorSquareMap σ μ ρ).det = (j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ)) ^ 2 := by
  have hskew : (j1ExteriorSquareMap σ μ ρ).transpose = -j1ExteriorSquareMap σ μ ρ := by
    rw [j1_exteriorSquareMap_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hpf : 2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) = 2 * σ * ρ + j1SpinMetricPair μ μ := by
    rw [j1_exteriorSquareMap_eq]
    simp [j1Pfaffian4, j1SpinMetricPair, j1Adj2, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    rw [Complex.I_sq]
    ring
  have htr : 2 * j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ) =
      trFormAt FixedTangent.metric (trVec σ (j1MatToPoint μ) ρ) (trVec σ (j1MatToPoint μ) ρ) := by
    rw [hpf]
    unfold trFormAt
    rw [j1_trVec_zero, j1_trVec_five, j1_trMu_trVec]
    have hmp := j1_spinMetricPair_eq (j1MatToPoint μ) (j1MatToPoint μ)
    have hid : j1PointToMat (j1MatToPoint μ) = μ := by ext a b; rfl
    rw [hid] at hmp
    rw [hmp]; ring
  have hdet : (j1ExteriorSquareMap σ μ ρ).det = (j1Pfaffian4 (j1ExteriorSquareMap σ μ ρ)) ^ 2 := by
    rw [j1_exteriorSquareMap_eq]
    have hd := j1_det_skew4 ρ (-Complex.I * μ 1 0) (-Complex.I * μ 1 1)
      (Complex.I * μ 0 0) (Complex.I * μ 0 1) σ
    have hmat :
        (!![0, ρ, -Complex.I * μ 1 0, -Complex.I * μ 1 1;
            -ρ, 0, Complex.I * μ 0 0, Complex.I * μ 0 1;
            Complex.I * μ 1 0, -Complex.I * μ 0 0, 0, σ;
            Complex.I * μ 1 1, -Complex.I * μ 0 1, -σ, 0] : Matrix (Fin 4) (Fin 4) ℂ) =
        !![0, ρ, -Complex.I * μ 1 0, -Complex.I * μ 1 1;
           -ρ, 0, Complex.I * μ 0 0, Complex.I * μ 0 1;
           -(-Complex.I * μ 1 0), -(Complex.I * μ 0 0), 0, σ;
           -(-Complex.I * μ 1 1), -(Complex.I * μ 0 1), -σ, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmat, hd]
    simp [j1Pfaffian4]
  exact ⟨hskew, hpf, htr, hdet⟩

private theorem j1_exterior_conn_identity
    (U V P_v_sharp θ_v μ dμ : Matrix (Fin 2) (Fin 2) ℂ) (σ ρ dσ dρ : ℂ)
    (hU : U.trace = 0) (hV : V.trace = 0) :
    (j1FullSpinConn U V P_v_sharp θ_v).trace = 0 ∧
    j1ExteriorSquareMap dσ dμ dρ +
      j1ExteriorConnAction (j1FullSpinConn U V P_v_sharp θ_v) (j1ExteriorSquareMap σ μ ρ) =
    j1ExteriorSquareMap
      (dσ - j1SpinMetricPair θ_v μ)
      (dμ + U * μ + μ * V.transpose + σ • P_v_sharp + ρ • θ_v)
      (dρ - j1SpinMetricPair P_v_sharp μ) := by
  have hUtr : U 0 0 + U 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hU
  have hVtr : V 0 0 + V 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hV
  have hΩ : j1FullSpinConn U V P_v_sharp θ_v =
      j1Block4 U (Complex.I • θ_v) (Complex.I • j1Adj2 P_v_sharp) (-V.transpose) := by
    simp [j1FullSpinConn, j1SpinConnBlock, j1_block4_add]
  have htr_full : (j1FullSpinConn U V P_v_sharp θ_v).trace = 0 := by
    rw [hΩ]
    simp [Matrix.trace, Matrix.diag, j1Block4, Fin.sum_univ_four]
    linear_combination hUtr - hVtr
  have hUJ : U.transpose * j1SymplecticJ + j1SymplecticJ * U = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j1SymplecticJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination hUtr
    · linear_combination -hUtr
  have hVJ : V * j1SymplecticJ + j1SymplecticJ * V.transpose = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j1SymplecticJ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    · linear_combination hVtr
    · linear_combination -hVtr
  have hAdjJ : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (j1Adj2 M).transpose * j1SymplecticJ = j1SymplecticJ * M := by
    intro M; ext i j
    fin_cases i <;> fin_cases j <;> simp [j1Adj2, j1SymplecticJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hJAdj : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, j1SymplecticJ * j1Adj2 M = M.transpose * j1SymplecticJ := by
    intro M; ext i j
    fin_cases i <;> fin_cases j <;> simp [j1Adj2, j1SymplecticJ, Matrix.mul_apply, Fin.sum_univ_two]
  have hPairTL : (j1Adj2 P_v_sharp).transpose * μ.transpose * j1SymplecticJ +
      j1SymplecticJ * μ * j1Adj2 P_v_sharp = j1SpinMetricPair P_v_sharp μ • j1SymplecticJ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j1SpinMetricPair, j1Adj2, j1SymplecticJ, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  have hPairBR : θ_v.transpose * j1SymplecticJ * μ + μ.transpose * j1SymplecticJ * θ_v =
      j1SpinMetricPair θ_v μ • j1SymplecticJ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j1SpinMetricPair, j1Adj2, j1SymplecticJ, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨htr_full, ?_⟩
  unfold j1ExteriorConnAction j1ExteriorSquareMap
  rw [hΩ, j1_block4_transpose, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_smul, j1_block4_mul, j1_block4_mul,
    j1_block4_neg, sub_eq_add_neg, j1_block4_neg, j1_block4_add, j1_block4_add]
  have hI2 : Complex.I * (-Complex.I) = 1 := by
    calc Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hI2' : (-Complex.I) * Complex.I = 1 := by rw [mul_comm, hI2]
  have hTL : dρ • j1SymplecticJ +
      (-(U.transpose * (ρ • j1SymplecticJ) +
        (Complex.I • (j1Adj2 P_v_sharp).transpose) * ((-Complex.I) • (μ.transpose * j1SymplecticJ))) +
      -((ρ • j1SymplecticJ) * U +
        ((-Complex.I) • (j1SymplecticJ * μ)) * (Complex.I • j1Adj2 P_v_sharp))) =
      (dρ - j1SpinMetricPair P_v_sharp μ) • j1SymplecticJ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, hI2, hI2', one_smul, one_smul,
      ← Matrix.mul_assoc]
    calc dρ • j1SymplecticJ +
          (-(ρ • (U.transpose * j1SymplecticJ) + (j1Adj2 P_v_sharp).transpose * μ.transpose * j1SymplecticJ) +
          -(ρ • (j1SymplecticJ * U) + j1SymplecticJ * μ * j1Adj2 P_v_sharp))
        = dρ • j1SymplecticJ - ρ • (U.transpose * j1SymplecticJ + j1SymplecticJ * U) -
          ((j1Adj2 P_v_sharp).transpose * μ.transpose * j1SymplecticJ +
            j1SymplecticJ * μ * j1Adj2 P_v_sharp) := by
            rw [smul_add]; abel
      _ = (dρ - j1SpinMetricPair P_v_sharp μ) • j1SymplecticJ := by
            rw [hUJ, smul_zero, sub_zero, hPairTL, sub_smul]
  have hBR : dσ • j1SymplecticJ +
      (-((Complex.I • θ_v.transpose) * ((-Complex.I) • (j1SymplecticJ * μ)) + (-V) * (σ • j1SymplecticJ)) +
      -(((-Complex.I) • (μ.transpose * j1SymplecticJ)) * (Complex.I • θ_v) +
        (σ • j1SymplecticJ) * (-V.transpose))) =
      (dσ - j1SpinMetricPair θ_v μ) • j1SymplecticJ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, smul_smul, hI2, hI2', one_smul, one_smul,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, smul_neg,
      ← Matrix.mul_assoc]
    calc dσ • j1SymplecticJ +
          (-(θ_v.transpose * j1SymplecticJ * μ + -(σ • (V * j1SymplecticJ))) +
          -(μ.transpose * j1SymplecticJ * θ_v + -(σ • (j1SymplecticJ * V.transpose))))
        = dσ • j1SymplecticJ + σ • (V * j1SymplecticJ + j1SymplecticJ * V.transpose) -
          (θ_v.transpose * j1SymplecticJ * μ + μ.transpose * j1SymplecticJ * θ_v) := by
            rw [smul_add]; abel
      _ = (dσ - j1SpinMetricPair θ_v μ) • j1SymplecticJ := by
            rw [hVJ, smul_zero, add_zero, hPairBR, sub_smul]
  have hTR : (-Complex.I) • (j1SymplecticJ * dμ) +
      (-(U.transpose * ((-Complex.I) • (j1SymplecticJ * μ)) +
        (Complex.I • (j1Adj2 P_v_sharp).transpose) * (σ • j1SymplecticJ)) +
      -((ρ • j1SymplecticJ) * (Complex.I • θ_v) +
        ((-Complex.I) • (j1SymplecticJ * μ)) * (-V.transpose))) =
      (-Complex.I) • (j1SymplecticJ * (dμ + U * μ + μ * V.transpose + σ • P_v_sharp + ρ • θ_v)) := by
    have hUJ' : U.transpose * j1SymplecticJ = -(j1SymplecticJ * U) := eq_neg_of_add_eq_zero_left hUJ
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hUJ', Matrix.neg_mul,
      hAdjJ P_v_sharp, smul_smul, smul_smul, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hBL : (-Complex.I) • (dμ.transpose * j1SymplecticJ) +
      (-((Complex.I • θ_v.transpose) * (ρ • j1SymplecticJ) +
        (-V) * ((-Complex.I) • (μ.transpose * j1SymplecticJ))) +
      -(((-Complex.I) • (μ.transpose * j1SymplecticJ)) * U +
        (σ • j1SymplecticJ) * (Complex.I • j1Adj2 P_v_sharp))) =
      (-Complex.I) • ((dμ + U * μ + μ * V.transpose + σ • P_v_sharp + ρ • θ_v).transpose * j1SymplecticJ) := by
    have hUJ' : j1SymplecticJ * U = -(U.transpose * j1SymplecticJ) := eq_neg_of_add_eq_zero_right hUJ
    have hVJ' : V * j1SymplecticJ = -(j1SymplecticJ * V.transpose) := eq_neg_of_add_eq_zero_left hVJ
    have hVμ : V * (μ.transpose * j1SymplecticJ) = (μ * V.transpose).transpose * j1SymplecticJ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hμU : μ.transpose * j1SymplecticJ * U = -(U * μ).transpose * j1SymplecticJ := by
      rw [Matrix.mul_assoc, hUJ', Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.transpose_mul,
        Matrix.neg_mul]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      hJAdj P_v_sharp, hVμ, hμU]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      smul_add, smul_smul, Matrix.neg_mul]
    ext i j
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hTL, hTR, hBL, hBR]

/-! ### Section 4: Exact Pre-Admission Defect Formula (Proposition J.1) -/

private theorem j1_normalSchouten_contracted_bianchi (hFT13 : T_5_ft13_linearized_curvature_v1)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (c : Index) :
    (∑ a : Index,
      (coordPartial a (fun y => normalSchoutenSharp g y a c) x +
        (∑ m : Index, connection g (ordinaryMetricInverse g) x a m a *
          normalSchoutenSharp g x m c) -
        (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
          normalSchoutenSharp g x a m))) =
      coordPartial c (normalSchoutenTrace g) x := by
  have hbianchi := hFT13.2.2.2.2.2.2.2.1 g x hg hdet hsym c
  have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  have hJ_A := j1_analyticAt_normalSchoutenTrace g x hg hdet
  have hP_A := fun p q => j1_analyticAt_normalSchouten g x hg hdet p q
  have hinv_A := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hev_E : generationEinsteinTrace g =ᶠ[𝓝 x] fun y => (3 / 2 : ℂ) * normalSchoutenTrace g y := by
    filter_upwards [hdet_ev, hsym] with y hyd hsy
    exact j1_generationEinsteinTrace_eq g y hyd hsy
  have hev_TF : ∀ p q, (fun y => generationTraceFreeSchouten g y p q) =ᶠ[𝓝 x]
      fun y => normalSchouten g y p q - (normalSchoutenTrace g y / 4) * g y p q := fun p q => by
    filter_upwards [hdet_ev, hsym] with y hyd hsy
    exact j1_generationTraceFreeSchouten_eq g y hyd hsy p q
  have hlow : (∑ a : Index, ∑ d : Index, (g x)⁻¹ a d *
        (coordPartial a (fun y => normalSchouten g y c d) x -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
            normalSchouten g x m d) -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a d m *
            normalSchouten g x c m))) =
      coordPartial c (normalSchoutenTrace g) x := by
    rw [coordPartial_congr hev_E c, j1_coordPartial_const_mul (3 / 2 : ℂ) hJ_A.differentiableAt c]
      at hbianchi
    have hterm : ∀ a d : Index,
        coordPartial a (fun y => generationTraceFreeSchouten g y c d) x -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
            generationTraceFreeSchouten g x m d) -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a d m *
            generationTraceFreeSchouten g x c m) =
        (coordPartial a (fun y => normalSchouten g y c d) x -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
            normalSchouten g x m d) -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a d m *
            normalSchouten g x c m)) -
        (coordPartial a (normalSchoutenTrace g) x / 4) * g x c d := by
      intro a d
      rw [coordPartial_congr (hev_TF c d) a,
        coordPartial_sub _ _ x (hP_A c d).differentiableAt
          ((hJ_A.div_const).fun_mul (hg c d)).differentiableAt a,
        coordPartial_mul _ _ x (hJ_A.div_const).differentiableAt (hg c d).differentiableAt a,
        j1_coordPartial_div_const hJ_A.differentiableAt 4 a]
      have htf_x := fun p q => (hev_TF p q).self_of_nhds
      simp_rw [htf_x, mul_sub, Finset.sum_sub_distrib]
      have hmc : coordPartial a (fun y => g y c d) x =
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x m d) +
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a d m * g x c m) :=
        j1_metric_compat g x hdet hsym a c d
      rw [hmc]
      have hsum1 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
            (normalSchoutenTrace g x / 4 * g x m d)) =
          normalSchoutenTrace g x / 4 *
            ∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x m d := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      have hsum2 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a d m *
            (normalSchoutenTrace g x / 4 * g x c m)) =
          normalSchoutenTrace g x / 4 *
            ∑ m : Index, connection g (ordinaryMetricInverse g) x a d m * g x c m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      rw [hsum1, hsum2]; ring
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib] at hbianchi
    have htrace_J : (∑ a : Index, ∑ d : Index,
          ordinaryMetricInverse g x a d * (coordPartial a (normalSchoutenTrace g) x / 4 * g x c d)) =
        coordPartial c (normalSchoutenTrace g) x / 4 := by
      have hsy := hsym.self_of_nhds
      calc _ = ∑ a : Index, (coordPartial a (normalSchoutenTrace g) x / 4) *
              (∑ d : Index, (g x)⁻¹ a d * g x d c) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by
              change (g x)⁻¹ a d * (coordPartial a (normalSchoutenTrace g) x / 4 * g x c d) = _
              rw [hsy c d]; ring
        _ = coordPartial c (normalSchoutenTrace g) x / 4 := by
            simp_rw [j1_inv_mul_entry hdet, Matrix.one_apply, mul_ite, mul_one, mul_zero]
            simp
    rw [htrace_J] at hbianchi
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change (∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d * coordPartial a (fun y => normalSchouten g y c d) x) -
        (∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
          ∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * normalSchouten g x m d) -
        (∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
          ∑ m : Index, connection g (ordinaryMetricInverse g) x a d m * normalSchouten g x c m) = _
    linear_combination -hbianchi / 2
  rw [← hlow]
  have hP_sym := fun p q => j1_normalSchouten_symm g x hg hdet hsym p q
  have hP_sym_ev : ∀ p q, (fun y => normalSchouten g y p q) =ᶠ[𝓝 x] fun y => normalSchouten g y q p :=
    fun p q => by
      have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
        Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (hg i j).eventually_analyticAt
      filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym] with y hy hyd hsy
      exact j1_normalSchouten_symm g y hy hyd hsy p q
  have hconn_sym := connection_torsion_free g x hsym
  have hexp : ∀ a : Index,
      coordPartial a (fun y => normalSchoutenSharp g y a c) x =
      (∑ d : Index, (g x)⁻¹ a d * coordPartial a (fun y => normalSchouten g y c d) x) -
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a m a * normalSchoutenSharp g x m c) -
      (∑ d : Index, ∑ m : Index, (g x)⁻¹ a d *
        connection g (ordinaryMetricInverse g) x a d m * normalSchouten g x c m) := by
    intro a
    change coordPartial a (fun y => ∑ d : Index, (g y)⁻¹ a d * normalSchouten g y d c) x = _
    rw [coordPartial_finset_sum Finset.univ _ x
      (fun d _ => (hinv_A a d).differentiableAt.fun_mul (hP_A d c).differentiableAt) a]
    have hmul : ∀ d : Index,
        coordPartial a (fun y => (g y)⁻¹ a d * normalSchouten g y d c) x =
        (g x)⁻¹ a d * coordPartial a (fun y => normalSchouten g y c d) x -
        (∑ m : Index, connection g (ordinaryMetricInverse g) x a m a *
          ((g x)⁻¹ m d * normalSchouten g x d c)) -
        (∑ m : Index, connection g (ordinaryMetricInverse g) x a m d *
          ((g x)⁻¹ a m * normalSchouten g x d c)) := by
      intro d
      rw [coordPartial_mul _ _ x (hinv_A a d).differentiableAt (hP_A d c).differentiableAt a,
        coordPartial_congr (hP_sym_ev d c) a,
        j1_inv_metric_compat g x hg hdet hsym a a d]
      have hs1 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a m a * (g x)⁻¹ m d) *
            normalSchouten g x d c =
          ∑ m : Index, connection g (ordinaryMetricInverse g) x a m a *
            ((g x)⁻¹ m d * normalSchouten g x d c) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      have hs2 : (∑ m : Index, connection g (ordinaryMetricInverse g) x a m d * (g x)⁻¹ a m) *
            normalSchouten g x d c =
          ∑ m : Index, connection g (ordinaryMetricInverse g) x a m d *
            ((g x)⁻¹ a m * normalSchouten g x d c) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      linear_combination -hs1 - hs2
    simp_rw [hmul, Finset.sum_sub_distrib]
    congr 1
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => by
        rw [hP_sym d c, hconn_sym a m d]; ring
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hexp a]
  have hmid : (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
        normalSchoutenSharp g x a m) =
      ∑ d : Index, (g x)⁻¹ a d *
        (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * normalSchouten g x m d) := by
    change ∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
        (∑ d : Index, (g x)⁻¹ a d * normalSchouten g x d m) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by
      rw [hP_sym d m]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← hmid, Finset.mul_sum]
  have htr_mul : (∑ d : Index, ∑ m : Index, (g x)⁻¹ a d * connection g (ordinaryMetricInverse g) x a d m * normalSchouten g x c m) =
      ∑ d : Index, ∑ m : Index, (g x)⁻¹ a d * (connection g (ordinaryMetricInverse g) x a d m * normalSchouten g x c m) :=
    Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
  rw [htr_mul]
  ring

private theorem j1_covDeriv_div_comm (g : MetricField) (V : Point → Point) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hV : ∀ m : Index, AnalyticAt ℂ (fun y => V y m) x) (a : Index) :
    let T : Point → Index → Index → ℂ := fun y p m =>
      normalCovariantDerivative g V y (Pi.single p 1) m
    (∑ m : Index,
      (coordPartial m (fun y => T y a m) x +
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * T x a n) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * T x n m))) -
    coordPartial a (fun y => ∑ m : Index, T y m m) x =
      ∑ b : Index, generationRicci g x a b * V x b := by
  intro T
  have hconnA := fun p q r => analyticAt_connection g x hg hdet p q r
  have hconn_sym := connection_torsion_free g x hsym
  have hV_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ V y :=
    (AnalyticAt.pi hV).eventually_analyticAt.mono fun _ hy => hy.differentiableAt
  have hT_eq : ∀ p m : Index, (fun y => T y p m) =ᶠ[𝓝 x] fun y =>
      coordPartial p (fun z => V z m) y +
        ∑ b : Index, connection g (ordinaryMetricInverse g) y p b m * V y b := fun p m =>
    hV_ev.mono fun y hy => j1_covDeriv_basis g V y hy p m
  have hTA : ∀ p m : Index, AnalyticAt ℂ (fun y => T y p m) x := fun p m =>
    ((analytic_coordPartial_at _ x (hV m) p).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hconnA p b m).fun_mul (hV b))).congr
      (hT_eq p m).symm
  have hpdT : ∀ q p m : Index, coordPartial q (fun y => T y p m) x =
      coordPartial q (coordPartial p (fun z => V z m)) x +
      ∑ b : Index, (coordPartial q (fun y => connection g (ordinaryMetricInverse g) y p b m) x * V x b +
        connection g (ordinaryMetricInverse g) x p b m * coordPartial q (fun z => V z b) x) := by
    intro q p m
    rw [coordPartial_congr (hT_eq p m) q,
      coordPartial_add _ _ x (analytic_coordPartial_at _ x (hV m) p).differentiableAt
        (Finset.analyticAt_fun_sum Finset.univ fun b _ => (hconnA p b m).fun_mul (hV b)).differentiableAt q,
      coordPartial_finset_sum Finset.univ _ x
        (fun b _ => ((hconnA p b m).fun_mul (hV b)).differentiableAt) q]
    congr 1
    refine Finset.sum_congr rfl fun b _ =>
      coordPartial_mul _ _ x (hconnA p b m).differentiableAt (hV b).differentiableAt q
  rw [coordPartial_finset_sum Finset.univ _ x (fun m _ => (hTA m m).differentiableAt) a]
  simp_rw [hpdT, (hT_eq _ _).self_of_nhds]
  rw [show (∑ b : Index, generationRicci g x a b * V x b) =
      ∑ m : Index, ∑ b : Index,
        raisedCurvature g (ordinaryMetricInverse g) x m a b m * V x b by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => by
      rw [j1_generationRicci_eq_trace_raisedCurvature g x hdet a b, Finset.sum_mul]]
  unfold raisedCurvature
  have h2nd : (∑ m : Index, coordPartial m (coordPartial a (fun z => V z m)) x) =
      ∑ m : Index, coordPartial a (coordPartial m (fun z => V z m)) x :=
    Finset.sum_congr rfl fun m _ => coordPartial_commute (fun z => V z m) x (hV m) m a
  have h1stA : (∑ m : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * coordPartial m (fun z => V z b) x) =
      ∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x m a n * coordPartial n (fun z => V z m) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by rw [hconn_sym a b m]
  have hquad1 : (∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x m n m *
          (∑ b : Index, connection g (ordinaryMetricInverse g) x a b n * V x b)) =
      ∑ m : Index, ∑ b : Index,
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m *
          connection g (ordinaryMetricInverse g) x a b n) * V x b := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
  have hquad2 : (∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x m a n *
          (∑ b : Index, connection g (ordinaryMetricInverse g) x n b m * V x b)) =
      ∑ m : Index, ∑ b : Index,
        (∑ n : Index, connection g (ordinaryMetricInverse g) x a n m *
          connection g (ordinaryMetricInverse g) x m b n) * V x b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by rw [hconn_sym m a n, hconn_sym n b m]; ring
  simp only [mul_add, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h2nd, h1stA, hquad1, hquad2]
  ring

private theorem j1_analyticAt_prolongationRho (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) :
    AnalyticAt ℂ (normalProlongationRho g σ) x := by
  have hhess : ∀ a b, AnalyticAt ℂ (fun y => normalHessian g σ y a b) x := fun a b =>
    (analytic_coordPartial_at _ x (analytic_coordPartial_at σ x hσ b) a).fun_sub
      (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
        (analyticAt_connection g x hg hdet a b m).fun_mul (analytic_coordPartial_at σ x hσ m))
  have hlap : AnalyticAt ℂ (normalLaplacian g σ) x := by
    have hev : normalLaplacian g σ =ᶠ[𝓝 x]
        fun y => ∑ a : Index, ∑ b : Index, (g y)⁻¹ a b * normalHessian g σ y a b := by
      have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
        Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (hg i j).eventually_analyticAt
      have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
      filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym,
        hσ.eventually_analyticAt] with y hy hyd hsy hyσ
      exact j1_normalLaplacian_eq_trace_hessian g σ y hy hyd hsy hyσ
    exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet a b).fun_mul
          (hhess a b)).congr hev.symm
  exact ((hlap.fun_add ((j1_analyticAt_normalSchoutenTrace g x hg hdet).fun_mul hσ)).fun_neg).div_const

private theorem j1_defect_slot0 (g : MetricField) (σ : Point → ℂ) (x v : Point)
    (hdet : (g x).det ≠ 0) :
    j1NormalTractorDefect g σ x v 0 = 0 := by
  unfold j1NormalTractorDefect normalTractorD normalProlongationI
  simp only [j1_trVec_zero, j1_trMu_trVec]
  rw [j1_metricPair_grad g σ x v hdet, sub_self]

private theorem j1_defect_slotMu_basis (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a m : Index) :
    trMu (j1NormalTractorDefect g σ x (Pi.single a 1)) m = j1RaisedDefect g σ x a m := by
  have hP_sym := fun p q => j1_normalSchouten_symm g x hg hdet hsym p q
  have hg_sym := hsym.self_of_nhds
  unfold j1NormalTractorDefect normalTractorD j1RaisedDefect j1TraceFreeHessSchouten
  rw [j1_trMu_trVec]
  have htrmu : (fun y => trMu (normalProlongationI g σ y)) = normalGradient g σ :=
    funext fun y => j1_trMu_trVec _ _ _
  have h0_eq : normalProlongationI g σ x 0 = σ x := j1_trVec_zero _ _ _
  have h5_eq : normalProlongationI g σ x 5 = normalProlongationRho g σ x := j1_trVec_five _ _ _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htrmu, h0_eq, h5_eq]
  rw [j1_grad_covDeriv_eq_raised_hessian g σ x hg hdet hsym hσ a m]
  have hPterm : ((normalSchoutenSharp g x).mulVec (Pi.single a 1)) m =
      ∑ b : Index, (g x)⁻¹ m b * normalSchouten g x a b := by
    simp only [Matrix.mulVec, dotProduct, normalSchoutenSharp, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, mul_one]
      refine Finset.sum_congr rfl fun b _ => by rw [hP_sym b a]
    · intro r _ hra; simp [Pi.single_eq_of_ne hra]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hδterm : (Pi.single a (1 : ℂ) : Point) m = ∑ b : Index, (g x)⁻¹ m b * g x a b := by
    have h1 := j1_inv_mul_entry hdet m a
    rw [Matrix.one_apply] at h1
    calc (Pi.single a (1 : ℂ) : Point) m
        = if m = a then 1 else 0 := Pi.single_apply a 1 m
      _ = ∑ b : Index, (g x)⁻¹ m b * g x b a := h1.symm
      _ = ∑ b : Index, (g x)⁻¹ m b * g x a b :=
          Finset.sum_congr rfl fun b _ => by rw [hg_sym b a]
  rw [hPterm, hδterm]
  unfold normalTraceFreeHessianSchouten normalProlongationRho
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

private theorem j1_defect_slot5_div (hFT13 : T_5_ft13_linearized_curvature_v1)
    (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a : Index) :
    j1DefectCovDiv g σ x a = -3 * j1NormalTractorDefect g σ x (Pi.single a 1) 5 := by
  have hμA := fun m => j1_analyticAt_normalGradient g σ x hg hdet hσ m
  have hPA := fun p q => j1_analyticAt_normalSchoutenSharp g x hg hdet p q
  have hJA := j1_analyticAt_normalSchoutenTrace g x hg hdet
  have hρA := j1_analyticAt_prolongationRho g σ x hg hdet hsym hσ
  let T : Point → Index → Index → ℂ := fun y p m =>
    normalCovariantDerivative g (normalGradient g σ) y (Pi.single p 1) m
  have hW_ev : ∀ p m : Index, (fun y => j1RaisedDefect g σ y p m) =ᶠ[𝓝 x] fun y =>
      T y p m + σ y * normalSchoutenSharp g y m p +
        normalProlongationRho g σ y * (Pi.single p (1 : ℂ) : Point) m := by
    intro p m
    have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (hg i j).eventually_analyticAt
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym,
      hσ.eventually_analyticAt] with y hy hyd hsy hyσ
    have hmb := j1_defect_slotMu_basis g σ y hy hyd hsy hyσ p m
    have htrmu : (fun z => trMu (normalProlongationI g σ z)) = normalGradient g σ :=
      funext fun z => j1_trMu_trVec _ _ _
    have hPmul : ((normalSchoutenSharp g y).mulVec (Pi.single p 1)) m = normalSchoutenSharp g y m p := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [Pi.single_eq_of_ne hrp]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    rw [← hmb]
    unfold j1NormalTractorDefect normalTractorD
    simp only [j1_trMu_trVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, htrmu, hPmul]
    rfl
  have hTA : ∀ p m : Index, AnalyticAt ℂ (fun y => T y p m) x := fun p m => by
    have hhess : ∀ b, AnalyticAt ℂ (fun y => normalHessian g σ y p b) x := fun b =>
      (analytic_coordPartial_at _ x (analytic_coordPartial_at σ x hσ b) p).fun_sub
        (Finset.analyticAt_fun_sum Finset.univ fun r _ =>
          (analyticAt_connection g x hg hdet p b r).fun_mul (analytic_coordPartial_at σ x hσ r))
    have h1 := Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m b).fun_mul (hhess b)
    have hev : (fun y => T y p m) =ᶠ[𝓝 x]
        fun y => ∑ b : Index, (g y)⁻¹ m b * normalHessian g σ y p b := by
      have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
        Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (hg i j).eventually_analyticAt
      have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
      filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym,
        hσ.eventually_analyticAt] with y hy hyd hsy hyσ
      exact j1_grad_covDeriv_eq_raised_hessian g σ y hy hyd hsy hyσ p m
    exact h1.congr hev.symm
  unfold j1DefectCovDiv
  have hsplit : ∀ m : Index,
      coordPartial m (fun y => j1RaisedDefect g σ y a m) x +
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * j1RaisedDefect g σ x a n) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * j1RaisedDefect g σ x n m) =
      (coordPartial m (fun y => T y a m) x +
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * T x a n) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * T x n m)) +
      (coordPartial m (fun y => σ y * normalSchoutenSharp g y m a) x +
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * (σ x * normalSchoutenSharp g x n a)) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * (σ x * normalSchoutenSharp g x m n))) +
      (coordPartial m (fun y => normalProlongationRho g σ y * (Pi.single a (1 : ℂ) : Point) m) x +
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m *
          (normalProlongationRho g σ x * (Pi.single a (1 : ℂ) : Point) n)) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n *
          (normalProlongationRho g σ x * (Pi.single n (1 : ℂ) : Point) m))) := by
    intro m
    rw [coordPartial_congr (hW_ev a m) m,
      coordPartial_add _ _ x ((hTA a m).fun_add (hσ.fun_mul (hPA m a))).differentiableAt
        (hρA.fun_mul analyticAt_const).differentiableAt m,
      coordPartial_add _ _ x (hTA a m).differentiableAt (hσ.fun_mul (hPA m a)).differentiableAt m]
    simp_rw [(hW_ev _ _).self_of_nhds, mul_add, Finset.sum_add_distrib]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hTerm1 : (∑ m : Index,
        (coordPartial m (fun y => T y a m) x +
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * T x a n) -
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * T x n m))) =
      -4 * coordPartial a (normalProlongationRho g σ) x -
      σ x * coordPartial a (normalSchoutenTrace g) x +
      2 * metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) := by
    have hcomm := j1_covDeriv_div_comm g (normalGradient g σ) x hg hdet hsym hμA a
    have hlap_eq : (fun y => ∑ m : Index, T y m m) =
        fun y => -4 * normalProlongationRho g σ y - normalSchoutenTrace g y * σ y := funext fun y => by
      change normalLaplacian g σ y = -4 * (-(normalLaplacian g σ y + normalSchoutenTrace g y * σ y) / 4) -
        normalSchoutenTrace g y * σ y
      ring
    have hpd_lap : coordPartial a (fun y => ∑ m : Index, T y m m) x =
        -4 * coordPartial a (normalProlongationRho g σ) x -
        (coordPartial a (normalSchoutenTrace g) x * σ x +
          normalSchoutenTrace g x * coordPartial a σ x) := by
      rw [hlap_eq,
        coordPartial_sub _ _ x (analyticAt_const.fun_mul hρA).differentiableAt
          (hJA.fun_mul hσ).differentiableAt a,
        j1_coordPartial_const_mul (-4 : ℂ) hρA.differentiableAt a,
        coordPartial_mul _ _ x hJA.differentiableAt hσ.differentiableAt a]
    have hric_sum : (∑ b : Index, generationRicci g x a b * normalGradient g σ x b) =
        2 * metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) +
        normalSchoutenTrace g x * coordPartial a σ x := by
      have hpair_P : metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) =
          ∑ b : Index, normalSchouten g x a b * normalGradient g σ x b := by
        unfold metricPair Matrix.mulVec dotProduct
        rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hra; simp [Pi.single_eq_of_ne hra]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have hpair_g := j1_metricPair_grad_basis g σ x hdet hσ.differentiableAt a
      simp_rw [j1_generationRicci_eq_normalSchouten g x hdet hsym.self_of_nhds a, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hpair_P, hpair_g]
    linear_combination hcomm + hpd_lap + hric_sum
  have hTerm2 : (∑ m : Index,
        (coordPartial m (fun y => σ y * normalSchoutenSharp g y m a) x +
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * (σ x * normalSchoutenSharp g x n a)) -
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * (σ x * normalSchoutenSharp g x m n)))) =
      metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) +
      σ x * coordPartial a (normalSchoutenTrace g) x := by
    have hmul : ∀ m : Index, coordPartial m (fun y => σ y * normalSchoutenSharp g y m a) x =
        coordPartial m σ x * normalSchoutenSharp g x m a +
        σ x * coordPartial m (fun y => normalSchoutenSharp g y m a) x := fun m =>
      coordPartial_mul σ (fun y => normalSchoutenSharp g y m a) x
        hσ.differentiableAt (hPA m a).differentiableAt m
    simp_rw [hmul]
    have hsplit2 : (∑ m : Index,
          ((coordPartial m σ x * normalSchoutenSharp g x m a +
            σ x * coordPartial m (fun y => normalSchoutenSharp g y m a) x) +
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * (σ x * normalSchoutenSharp g x n a)) -
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * (σ x * normalSchoutenSharp g x m n)))) =
        (∑ m : Index, coordPartial m σ x * normalSchoutenSharp g x m a) +
        σ x * (∑ m : Index,
          (coordPartial m (fun y => normalSchoutenSharp g y m a) x +
            (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * normalSchoutenSharp g x n a) -
            (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * normalSchoutenSharp g x m n))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hs1 : (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * (σ x * normalSchoutenSharp g x n a)) =
          σ x * ∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * normalSchoutenSharp g x n a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      have hs2 : (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * (σ x * normalSchoutenSharp g x m n)) =
          σ x * ∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * normalSchoutenSharp g x m n := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hs1, hs2]; ring
    rw [hsplit2, j1_normalSchouten_contracted_bianchi hFT13 g x hg hdet hsym a]
    congr 1
    have hP_sym := fun p q => j1_normalSchouten_symm g x hg hdet hsym p q
    have his := j1_inv_symm hsym.self_of_nhds
    have hpair_P : metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) =
        ∑ d : Index, normalSchouten g x a d * normalGradient g σ x d := by
      unfold metricPair Matrix.mulVec dotProduct
      rw [Finset.sum_eq_single a]
      · simp
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hpair_P]
    simp only [normalSchoutenSharp, Matrix.mul_apply, j1_normalGradient_eq g σ x hσ.differentiableAt,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by
      rw [hP_sym d a, his m d]; ring
  have hTerm3 : (∑ m : Index,
        (coordPartial m (fun y => normalProlongationRho g σ y * (Pi.single a (1 : ℂ) : Point) m) x +
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m *
            (normalProlongationRho g σ x * (Pi.single a (1 : ℂ) : Point) n)) -
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n *
            (normalProlongationRho g σ x * (Pi.single n (1 : ℂ) : Point) m)))) =
      coordPartial a (normalProlongationRho g σ) x := by
    have hp : ∀ m : Index,
        coordPartial m (fun y => normalProlongationRho g σ y * (Pi.single a (1 : ℂ) : Point) m) x =
        coordPartial m (normalProlongationRho g σ) x * (Pi.single a (1 : ℂ) : Point) m := fun m => by
      rw [coordPartial_mul _ _ x hρA.differentiableAt (differentiableAt_const _) m,
        j1_coordPartial_const, mul_zero, add_zero]
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ m : Index, coordPartial m (normalProlongationRho g σ) x *
        (Pi.single a (1 : ℂ) : Point) m) = coordPartial a (normalProlongationRho g σ) x := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hs2 : (∑ m : Index, ∑ n : Index, connection g (ordinaryMetricInverse g) x m n m *
          (normalProlongationRho g σ x * (Pi.single a (1 : ℂ) : Point) n)) =
        ∑ m : Index, connection g (ordinaryMetricInverse g) x m a m * normalProlongationRho g σ x :=
      Finset.sum_congr rfl fun m _ => by
        rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hra; simp [Pi.single_eq_of_ne hra]
        · intro hm; exact absurd (Finset.mem_univ a) hm
    have hs3 : (∑ m : Index, ∑ n : Index, connection g (ordinaryMetricInverse g) x m a n *
          (normalProlongationRho g σ x * (Pi.single n (1 : ℂ) : Point) m)) =
        ∑ m : Index, connection g (ordinaryMetricInverse g) x m a m * normalProlongationRho g σ x :=
      Finset.sum_congr rfl fun m _ => by
        rw [Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [Pi.single_eq_of_ne hrm.symm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hs1, hs2, hs3]; ring
  rw [hTerm1, hTerm2, hTerm3]
  unfold j1NormalTractorDefect normalTractorD normalProlongationI
  simp only [j1_trVec_five, j1_trMu_trVec]
  rw [← coordPartial_eq_fderiv _ x hρA.differentiableAt a]
  ring

/-! ### Section 5: Main Theorem (`S_j_1_normal_spin_transport_and_defect_v1_v1`) -/

theorem S_j_1_normal_spin_transport_and_defect_v1_v1
    (h54 : T_5_4_normal_tractor_prolongation_v1)
    (hFT13 : T_5_ft13_linearized_curvature_v1) :
    T_j_1_normal_spin_transport_and_defect_v1 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- (1a) General trFormAt preservation
    exact j1_trFormAt_scaleChange
  · -- (1b) Exponential splitting components and trFormAt preservation
    intro g ω x s s₁ s₂ hdet hsym hω
    have hU := j1_exp_upsilon g ω x hω
    refine ⟨?_, ?_, ?_, ?_⟩
    · rfl
    · intro b
      unfold j1LowerMu j1ConfMetric j1ConfSplitting normalRescaledMetric normalTractorScaleChange
      rw [j1_trMu_trVec, hU]
      dsimp only
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul,
        show (Complex.exp (ω x))⁻¹ * Complex.exp (ω x) ^ 2 = Complex.exp (ω x) by
          field_simp [Complex.exp_ne_zero _],
        Matrix.mulVec_add, Matrix.mulVec_smul]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      congr 1; congr 1
      change s 0 * ∑ m : Index, g x b m * normalGradient g ω x m = s 0 * coordPartial b ω x
      rw [j1_metricPair_grad_basis g ω x hdet hω b]
    · unfold j1ConfSplitting normalTractorScaleChange
      rw [j1_trVec_five, hU]
    · exact j1_trFormAt_scaleChange g (fun y => Complex.exp (ω y)) x s₁ s₂ hsym
        (Complex.exp_ne_zero _)
  · -- (1c) Exponential conformal Schouten law
    exact j1_exp_schouten
  · -- (1d) General conformal intertwining of normalTractorD
    exact j1_normalTractorD_conformal
  · -- (1e) Exponential conformal intertwining of normalTractorD
    intro g ω s x hg hdet hsym hω hs v
    exact j1_normalTractorD_conformal g (fun y => Complex.exp (ω y)) s x hg hdet hsym
      hω.cexp (Complex.exp_ne_zero _) hs v
  · -- (2a) Einstein reduction P = c g
    intro c θ_v
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [j1SpinConnBlock, j1Block4, j1Adj2] <;> ring
  · -- (2b) j1SpinMetricPair = metricPair FixedTangent.metric
    exact j1_spinMetricPair_eq
  · -- (2c) Schouten pairing compatibility
    intro P v μ hPsym
    rw [j1_spinMetricPair_eq,
      j1_metricPair_symm FixedTangent.metric_symmetric ((FixedTangent.metric⁻¹ * P).mulVec v) μ]
    unfold metricPair
    have hmul : FixedTangent.metric * (FixedTangent.metric⁻¹ * P) = P := by
      have hdet_eta : FixedTangent.metric.det ≠ 0 := by
        intro h
        have h1 : (FixedTangent.metric * FixedTangent.metric).det = 1 := by
          rw [FixedTangent.metric_mul_self, Matrix.det_one]
        rw [Matrix.det_mul, h, zero_mul] at h1
        exact zero_ne_one h1
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet_eta), Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hmul]
    exact j1_metricPair_symm hPsym μ v
  · -- (2d) Skew-symmetry, Pfaffian, trFormAt, det = Pf^2
    exact j1_exteriorSquare_algebra
  · -- (2e) Injectivity of j1ExteriorSquareMap
    intro σ₁ σ₂ ρ₁ ρ₂ μ₁ μ₂
    constructor
    · intro h
      rw [j1_exteriorSquareMap_eq, j1_exteriorSquareMap_eq] at h
      have hσ : σ₁ = σ₂ := by
        have h23 := congrFun (congrFun h 2) 3
        simpa using h23
      have hρ : ρ₁ = ρ₂ := by
        have h01 := congrFun (congrFun h 0) 1
        simpa using h01
      have hμ : μ₁ = μ₂ := by
        ext a b
        fin_cases a <;> fin_cases b
        · simpa using congrFun (congrFun h 1) 2
        · simpa using congrFun (congrFun h 1) 3
        · simpa using congrFun (congrFun h 0) 2
        · simpa using congrFun (congrFun h 0) 3
      exact ⟨hσ, hμ, hρ⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  · -- (2f) Pre-admission exterior-square connection identity
    exact j1_exterior_conn_identity
  · -- (3) Exact pre-admission defect formula (Proposition J.1)
    intro g σ x hg hdet hsym hσ
    have hP_sym := fun p q => j1_normalSchouten_symm g x hg hdet hsym p q
    have hconn_sym := connection_torsion_free g x hsym
    have hgsy := hsym.self_of_nhds
    have hSlot0 := fun v => j1_defect_slot0 g σ x v hdet
    have hSlotMuB := fun a m => j1_defect_slotMu_basis g σ x hg hdet hsym hσ a m
    have hSlotMuV : ∀ (v : Point) (m : Index),
        trMu (j1NormalTractorDefect g σ x v) m = ∑ a : Index, v a * j1RaisedDefect g σ x a m := by
      intro v m
      have htrmu : (fun y => trMu (normalProlongationI g σ y)) = normalGradient g σ :=
        funext fun y => j1_trMu_trVec _ _ _
      have h0_eq : normalProlongationI g σ x 0 = σ x := j1_trVec_zero _ _ _
      have h5_eq : normalProlongationI g σ x 5 = normalProlongationRho g σ x := j1_trVec_five _ _ _
      have hP : ((normalSchoutenSharp g x).mulVec v) m =
          ∑ a : Index, v a * ((normalSchoutenSharp g x).mulVec (Pi.single a 1)) m := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        symm; rw [Finset.sum_eq_single a]
        · simp; ring
        · intro r _ hra; simp [Pi.single_eq_of_ne hra]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      have hδ : v m = ∑ a : Index, v a * (Pi.single a (1 : ℂ) : Point) m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [Pi.single_eq_of_ne hrm.symm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      have hlin : trMu (j1NormalTractorDefect g σ x v) m =
          ∑ a : Index, v a * trMu (j1NormalTractorDefect g σ x (Pi.single a 1)) m := by
        unfold j1NormalTractorDefect normalTractorD
        simp only [j1_trMu_trVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, htrmu, h0_eq, h5_eq]
        rw [j1_covDeriv_linear g (normalGradient g σ) x v m, hP, hδ]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hlin]
      exact Finset.sum_congr rfl fun a _ => by rw [hSlotMuB a m]
    have hLowE : ∀ a b : Index,
        j1LowerMu (g x) (j1NormalTractorDefect g σ x (Pi.single a 1)) b =
          j1TraceFreeHessSchouten g σ x a b ∧
        j1TraceFreeHessSchouten g σ x a b = j1TraceFreeHessSchouten g σ x b a := by
      intro a b
      constructor
      · unfold j1LowerMu
        simp only [Matrix.mulVec, dotProduct, hSlotMuB a, j1RaisedDefect]
        calc ∑ m : Index, g x b m * ∑ c : Index, (g x)⁻¹ m c * j1TraceFreeHessSchouten g σ x a c
            = ∑ c : Index, (∑ m : Index, g x b m * (g x)⁻¹ m c) * j1TraceFreeHessSchouten g σ x a c := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = j1TraceFreeHessSchouten g σ x a b := by
              simp_rw [j1_mul_inv_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
              simp
      · unfold j1TraceFreeHessSchouten normalTraceFreeHessianSchouten normalHessian
        rw [coordPartial_commute σ x hσ a b, hP_sym a b, hgsy a b]
        have hcs : (∑ m : Index, connection g (ordinaryMetricInverse g) x a b m * coordPartial m σ x) =
            ∑ m : Index, connection g (ordinaryMetricInverse g) x b a m * coordPartial m σ x :=
          Finset.sum_congr rfl fun m _ => by rw [hconn_sym a b m]
        rw [hcs]
    have hTrace0 : (∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * j1TraceFreeHessSchouten g σ x a b) = 0 := by
      unfold j1TraceFreeHessSchouten normalTraceFreeHessianSchouten
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * normalHessian g σ x a b) =
          normalLaplacian g σ x := (j1_normalLaplacian_eq_trace_hessian g σ x hg hdet hsym hσ).symm
      have h2 : (∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * (normalSchouten g x a b * σ x)) =
          normalSchoutenTrace g x * σ x := by
        unfold normalSchoutenTrace normalSchoutenSharp
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [hP_sym b a]; ring
      have h3 : (∑ a : Index, ∑ b : Index,
            (g x)⁻¹ a b * ((normalLaplacian g σ x + normalSchoutenTrace g x * σ x) / 4 * g x a b)) =
          normalLaplacian g σ x + normalSchoutenTrace g x * σ x := by
        have htr : (∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * g x a b) = 4 := by
          calc _ = ∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * g x b a :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hgsy a b]
            _ = ∑ a : Index, (1 : Matrix Index Index ℂ) a a :=
                Finset.sum_congr rfl fun a _ => j1_inv_mul_entry hdet a a
            _ = 4 := by simp only [Matrix.one_apply_eq]; exact j1_card_index
        calc _ = ((normalLaplacian g σ x + normalSchoutenTrace g x * σ x) / 4) *
                (∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * g x a b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = _ := by rw [htr]; ring
      rw [h1, h2, h3]; ring
    have hSlot5B : ∀ a : Index,
        j1DefectCovDiv g σ x a = -3 * j1NormalTractorDefect g σ x (Pi.single a 1) 5 ∧
        j1NormalTractorDefect g σ x (Pi.single a 1) 5 = -(1 / 3 : ℂ) * j1DefectCovDiv g σ x a := by
      intro a
      have h := j1_defect_slot5_div hFT13 g σ x hg hdet hsym hσ a
      exact ⟨h, by linear_combination h / 3⟩
    have hSlot5V : ∀ v : Point,
        j1NormalTractorDefect g σ x v 5 = -(1 / 3 : ℂ) * ∑ a : Index, v a * j1DefectCovDiv g σ x a := by
      intro v
      have hlin : j1NormalTractorDefect g σ x v 5 =
          ∑ a : Index, v a * j1NormalTractorDefect g σ x (Pi.single a 1) 5 := by
        unfold j1NormalTractorDefect normalTractorD normalProlongationI
        simp only [j1_trVec_five, j1_trMu_trVec]
        rw [clm_apply_coordinate_sum (fderiv ℂ (normalProlongationRho g σ) x) v]
        simp only [metricPair, Matrix.mulVec, dotProduct]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hpa : (∑ r : Index, (Pi.single a (1 : ℂ) : Point) r *
              ∑ b : Index, normalSchouten g x r b * normalGradient g σ x b) =
            ∑ b : Index, normalSchouten g x a b * normalGradient g σ x b := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro r _ hra; simp [Pi.single_eq_of_ne hra]
          · intro hm; exact absurd (Finset.mem_univ a) hm
        rw [hpa, mul_sub]; ring
      rw [hlin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [(hSlot5B a).2]; ring
    refine ⟨hSlot0, hSlotMuB, hSlotMuV, hLowE, hTrace0, hSlot5B, hSlot5V, ?_, ?_, ?_, ?_, ?_⟩
    · -- (3d) Selected scale σ = 1 specialization
      intro a b
      have h0_1 := j1_defect_slot0 g (fun _ => 1) x (Pi.single a 1) hdet
      have hgrad1 : ∀ y, normalGradient g (fun _ => 1) y = 0 := fun y => by
        unfold normalGradient
        have hfd : fderiv ℂ (fun _ : Point => (1 : ℂ)) y = 0 := (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) y).fderiv
        funext m; simp [hfd, Matrix.mulVec, dotProduct]
      have hlap1 : ∀ y, normalLaplacian g (fun _ => 1) y = 0 := fun y => by
        unfold normalLaplacian normalCovariantDerivative
        have hgr0 : normalGradient g (fun _ => 1) = fun _ => 0 := funext hgrad1
        rw [hgr0]
        simp [(hasFDerivAt_const (𝕜 := ℂ) (0 : Point) y).fderiv, christoffelAction]
      have hE1 : j1TraceFreeHessSchouten g (fun _ => 1) x a b = generationTraceFreeSchouten g x a b := by
        rw [j1_generationTraceFreeSchouten_eq g x hdet hgsy a b]
        unfold j1TraceFreeHessSchouten normalTraceFreeHessianSchouten normalHessian
        have hpd0 : ∀ c, coordPartial c (fun _ : Point => (1 : ℂ)) = fun _ => 0 := fun c =>
          funext fun y => j1_coordPartial_const 1 y c
        simp [hpd0, j1_coordPartial_const, hlap1]
      have hLow1 : j1LowerMu (g x) (j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1)) b =
          generationTraceFreeSchouten g x a b := by
        rw [← hE1]
        have hmu1 := fun m => j1_defect_slotMu_basis g (fun _ => 1) x hg hdet hsym analyticAt_const a m
        unfold j1LowerMu
        simp only [Matrix.mulVec, dotProduct, hmu1, j1RaisedDefect]
        calc ∑ m : Index, g x b m * ∑ c : Index, (g x)⁻¹ m c * j1TraceFreeHessSchouten g (fun _ => 1) x a c
            = ∑ c : Index, (∑ m : Index, g x b m * (g x)⁻¹ m c) * j1TraceFreeHessSchouten g (fun _ => 1) x a c := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
          _ = j1TraceFreeHessSchouten g (fun _ => 1) x a b := by
              simp_rw [j1_mul_inv_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
              simp
      have h5_1 : j1NormalTractorDefect g (fun _ => 1) x (Pi.single a 1) 5 =
          -(1 / 4 : ℂ) * coordPartial a (normalSchoutenTrace g) x := by
        have hrho1 : normalProlongationRho g (fun _ => 1) =
            fun y => (-(1 / 4 : ℂ)) * normalSchoutenTrace g y := funext fun y => by
          unfold normalProlongationRho; rw [hlap1 y]; ring
        have hJ_A := j1_analyticAt_normalSchoutenTrace g x hg hdet
        unfold j1NormalTractorDefect normalTractorD normalProlongationI
        simp only [j1_trVec_five, j1_trMu_trVec, hgrad1, metricPair, Matrix.mulVec_zero,
          dotProduct_zero, sub_zero, hrho1]
        rw [← coordPartial_eq_fderiv _ x (analyticAt_const.fun_mul hJ_A).differentiableAt a,
          j1_coordPartial_const_mul (-(1 / 4 : ℂ)) hJ_A.differentiableAt a]
      exact ⟨h0_1, hLow1, h5_1⟩
    · -- (3e1) Pointwise D I = 0 → E = 0
      intro hD0 a b
      rw [← (hLowE a b).1, hD0 (Pi.single a 1)]
      unfold j1LowerMu
      have hmu0 : trMu (0 : Fin 6 → ℂ) = 0 := by funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
      rw [hmu0, Matrix.mulVec_zero]; rfl
    · -- (3e2) Neighborhood equivalence (∀ᶠ y, D I = 0) ↔ (∀ᶠ y, E = 0)
      have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
        Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (hg i j).eventually_analyticAt
      have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
      constructor
      · intro hD_ev
        filter_upwards [hD_ev, hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym,
          hσ.eventually_analyticAt] with y hyD hyg hyd hys hyσ a b
        have hmuB := fun m => j1_defect_slotMu_basis g σ y hyg hyd hys hyσ a m
        have h0 : trMu (j1NormalTractorDefect g σ y (Pi.single a 1)) = 0 := by
          rw [hyD (Pi.single a 1)]; funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl
        have hE : j1TraceFreeHessSchouten g σ y a b = 0 := by
          calc j1TraceFreeHessSchouten g σ y a b
              = ∑ c : Index, (∑ m : Index, g y b m * (g y)⁻¹ m c) * j1TraceFreeHessSchouten g σ y a c := by
                simp_rw [j1_mul_inv_entry hyd, Matrix.one_apply, ite_mul, one_mul, zero_mul]
                simp
            _ = ∑ m : Index, g y b m * j1RaisedDefect g σ y a m := by
                unfold j1RaisedDefect
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ => by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
            _ = ∑ m : Index, g y b m * trMu (j1NormalTractorDefect g σ y (Pi.single a 1)) m :=
                Finset.sum_congr rfl fun m _ => by rw [hmuB m]
            _ = 0 := by simp [h0]
        exact hE
      · intro hE_ev
        filter_upwards [eventually_eventually_nhds.2 hE_ev, hg_ev, hdet_ev,
          eventually_eventually_nhds.2 hsym, hσ.eventually_analyticAt] with y hyE hyg hyd hys hyσ v
        exact (h54.1 g σ y hyg hyd hys hyσ hyE).1 v
    · -- (3e3) Off-shell norm
      exact h54.2.1 g σ x
    · -- (3e4) Off-shell scale change & conformal trace-free Schouten
      intro hσ0
      exact ⟨h54.2.2.1 g σ x hσ.differentiableAt hσ0,
        fun b c => h54.2.2.2.1 g σ x hg hdet hsym hσ hσ0 b c⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
