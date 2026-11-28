module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_normal_tractor_prolongation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_linearized_curvature_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_5_4_normal_tractor_prolongation_v1` (Section 5, Prop 5.4, v1)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Metric Matrix Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse analyticAt_connection connection_torsion_free)
open ActualCoordinateCalculus
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped BigOperators Topology

private class ProlongHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_ft13_linearized_curvature_v1 [ProlongHyp T_5_ft13_linearized_curvature_v1] :
    T_5_ft13_linearized_curvature_v1 := ProlongHyp.out

private abbrev C_5_ft14_step_jet_calculus_v1 [ProlongHyp T_5_ft14_step_jet_calculus_v1] :
    T_5_ft14_step_jet_calculus_v1 := ProlongHyp.out

private theorem ntp_card_index : (∑ _ : Index, (1 : ℂ)) = 4 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4
  rw [Fintype.card_prod, Fintype.card_fin]
  norm_num

private theorem ntp_trVec_zero (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 0 = σ := rfl

private theorem ntp_trVec_five (σ : ℂ) (μ : Point) (ρ : ℂ) : trVec σ μ ρ 5 = ρ := rfl

private theorem ntp_trMu_trVec (σ : ℂ) (μ : Point) (ρ : ℂ) : trMu (trVec σ μ ρ) = μ := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

private theorem ntp_trVec_eq_iff (u v : Fin 6 → ℂ) :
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

private theorem ntp_inv_symm {M : Matrix Index Index ℂ}
    (hsym : ∀ a b, M a b = M b a) (a b : Index) :
    M⁻¹ a b = M⁻¹ b a := by
  have hT : M.transpose = M := Matrix.ext fun i j => hsym j i
  have hinvT : (M⁻¹).transpose = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hT]
  exact congrArg (fun N : Matrix Index Index ℂ => N b a) hinvT

private theorem ntp_mul_inv_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M a m * M⁻¹ m b) = (1 : Matrix Index Index ℂ) a b := by
  have h := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet)
  exact congrArg (fun N : Matrix Index Index ℂ => N a b) h

private theorem ntp_inv_mul_entry {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) (a b : Index) :
    (∑ m : Index, M⁻¹ a m * M m b) = (1 : Matrix Index Index ℂ) a b := by
  have h := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet)
  exact congrArg (fun N : Matrix Index Index ℂ => N a b) h

private theorem ntp_inv_smul {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ} (hdet : M.det ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hinv : (c⁻¹ • M⁻¹) * (c • M) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
  exact Matrix.inv_eq_left_inv hinv

private theorem ntp_det_smul_ne_zero {c : ℂ} (hc : c ≠ 0) {M : Matrix Index Index ℂ}
    (hdet : M.det ≠ 0) : (c • M).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) hdet

private theorem ntp_coordPartial_const (c : ℂ) (x : Point) (a : Index) :
    coordPartial a (fun _ => c) x = 0 := by
  rw [coordPartial_eq_fderiv _ x (differentiableAt_const c) a, (hasFDerivAt_const (𝕜 := ℂ) c x).fderiv]
  rfl

private theorem ntp_coordPartial_neg {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a (fun y => -f y) x = -coordPartial a f x := by
  rw [coordPartial_eq_fderiv _ x hf.fun_neg a, coordPartial_eq_fderiv f x hf a, fderiv_fun_neg]
  rfl

private theorem ntp_coordPartial_const_mul (c : ℂ) {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (a : Index) :
    coordPartial a (fun y => c * f y) x = c * coordPartial a f x := by
  rw [coordPartial_mul (fun _ => c) f x (differentiableAt_const c) hf a,
    ntp_coordPartial_const, zero_mul, zero_add]

private theorem ntp_coordPartial_div_const {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (c : ℂ) (a : Index) :
    coordPartial a (fun y => f y / c) x = coordPartial a f x / c := by
  simp_rw [div_eq_mul_inv]
  rw [coordPartial_mul f (fun _ => c⁻¹) x hf (differentiableAt_const _) a,
    ntp_coordPartial_const, mul_zero, add_zero]

private theorem ntp_coordPartial_inv {f : Point → ℂ} {x : Point}
    (hf : DifferentiableAt ℂ f x) (hx : f x ≠ 0) (a : Index) :
    coordPartial a (fun y => (f y)⁻¹) x = -(coordPartial a f x) / (f x ^ 2) := by
  have hev : (fun y => f y * (f y)⁻¹) =ᶠ[𝓝 x] fun _ => (1 : ℂ) :=
    (hf.continuousAt.eventually_ne hx).mono fun y hy => mul_inv_cancel₀ hy
  have h0 : coordPartial a (fun y => f y * (f y)⁻¹) x = 0 :=
    (coordPartial_congr hev a).trans (ntp_coordPartial_const 1 x a)
  rw [coordPartial_mul f (fun y => (f y)⁻¹) x hf (hf.inv hx) a] at h0
  have h1 : f x * coordPartial a (fun y => (f y)⁻¹) x = -(coordPartial a f x * (f x)⁻¹) :=
    eq_neg_of_add_eq_zero_right h0
  calc coordPartial a (fun y => (f y)⁻¹) x
      = (f x)⁻¹ * (f x * coordPartial a (fun y => (f y)⁻¹) x) := by
        rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = (f x)⁻¹ * (-(coordPartial a f x * (f x)⁻¹)) := by rw [h1]
    _ = -(coordPartial a f x) / (f x ^ 2) := by field_simp [hx]

private theorem ntp_coordPartial_matInv (g : MetricField) (x : Point)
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
      hdet_ev.mono fun y hy => ntp_mul_inv_entry hy p j
    have h0 : coordPartial a (fun y => ∑ q : Index, g y p q * (g y)⁻¹ q j) x = 0 :=
      (coordPartial_congr hev a).trans (ntp_coordPartial_const _ x a)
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
    simp_rw [← Finset.sum_mul, ntp_inv_mul_entry hdet, Matrix.one_apply]
    simp
  rw [hsplit] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

private theorem ntp_metric_compat (g : MetricField) (x : Point)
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

private theorem ntp_inv_metric_compat (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (a p q : Index) :
    coordPartial a (fun y => (g y)⁻¹ p q) x =
      -(∑ m : Index, connection g (ordinaryMetricInverse g) x a m p * (g x)⁻¹ m q) -
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a m q * (g x)⁻¹ p m) := by
  rw [ntp_coordPartial_matInv g x hg hdet a p q]
  have hmc : ∀ r s, metricFirst g x a r s =
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a r m * g x m s) +
      (∑ m : Index, connection g (ordinaryMetricInverse g) x a s m * g x r m) :=
    fun r s => ntp_metric_compat g x hdet hsym a r s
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
            simp_rw [ntp_mul_inv_entry hdet, Matrix.one_apply, mul_ite, mul_one, mul_zero]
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
            simp_rw [ntp_inv_mul_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
            simp
    rw [hA, hB, add_comm]
  rw [hsum]; ring

/-! ### Section 1: Ricci trace, symmetry, Schouten relations, and contracted Bianchi -/

private theorem generationRicci_eq_trace_raisedCurvature (g : MetricField) (x : Point)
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
        simp_rw [ntp_inv_mul_entry hdet, Matrix.one_apply, ite_mul, one_mul, zero_mul]
        simp

private theorem generationRicci_symm (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c : Index) :
    generationRicci g x b c = generationRicci g x c b := by
  rw [generationRicci_eq_trace_raisedCurvature g x hdet b c,
    generationRicci_eq_trace_raisedCurvature g x hdet c b]
  have hinvA : ∀ i j, AnalyticAt ℂ (fun y => (g y)⁻¹ i j) x :=
    fun i j => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet i j
  have hsym_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ∀ i j, g z i j = g z j i :=
    eventually_eventually_nhds.2 hsym
  have hconn_sym_ev : ∀ᶠ y in 𝓝 x, ∀ p q m,
      connection g (ordinaryMetricInverse g) y p q m =
        connection g (ordinaryMetricInverse g) y q p m :=
    hsym_ev.mono fun y hy p q m => connection_torsion_free g y hy p q m
  have hconn_sym : ∀ p q m,
      connection g (ordinaryMetricInverse g) x p q m =
        connection g (ordinaryMetricInverse g) x q p m :=
    hconn_sym_ev.self_of_nhds
  -- Voss-Weyl identity: `∑ a, Γ^a_{a d}(y) = (1/2) ∑ a, ∑ n, (g y)⁻¹ a n * ∂_d g_{an}(y)` near `x`
  have htr_ev : ∀ d : Index, (fun y => ∑ a : Index, connection g (ordinaryMetricInverse g) y a d a) =ᶠ[𝓝 x]
      fun y => (1 / 2 : ℂ) * ∑ a : Index, ∑ n : Index, (g y)⁻¹ a n * metricFirst g y d a n := by
    intro d
    filter_upwards [hsym_ev] with y hy
    have hsy : ∀ i j, g y i j = g y j i := hy.self_of_nhds
    have hisy : ∀ i j, (g y)⁻¹ i j = (g y)⁻¹ j i := ntp_inv_symm hsy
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
  -- Hence `∂_b (∑ a, Γ^a_{a c})` is symmetric in `(b, c)`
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
      rw [ntp_coordPartial_const_mul (1 / 2 : ℂ)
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
          ntp_coordPartial_matInv g x hg hdet p a n]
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
      have hisx : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := ntp_inv_symm hsym.self_of_nhds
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
  -- Now compare all four terms of `∑ a, raisedCurvature a b c a`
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

private theorem normalSchouten_symm (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (b c : Index) :
    normalSchouten g x b c = normalSchouten g x c b := by
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
  have hr : WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c =
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x c b :=
    generationRicci_symm g x hg hdet hsym b c
  rw [hr, hsym.self_of_nhds b c]

private theorem normalSchoutenTrace_eq (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) :
    normalSchoutenTrace g x =
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x / 6 := by
  have his : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i := ntp_inv_symm hsym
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
    simp_rw [ntp_inv_mul_entry hdet, Matrix.one_apply, ite_true]
    exact ntp_card_index
  have htr2 : (∑ i : Index, ∑ j : Index,
      (g x)⁻¹ j i * WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x j i) =
      WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x := by
    rw [Finset.sum_comm]; rfl
  rw [htr1, htr2]; ring

private theorem generationEinsteinTrace_eq_normalSchoutenTrace (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) :
    generationEinsteinTrace g x = (3 / 2 : ℂ) * normalSchoutenTrace g x := by
  rw [normalSchoutenTrace_eq g x hdet hsym]
  unfold generationEinsteinTrace generationRicci WaveMetricGeometry.scalarCurvature
  ring

private theorem generationRicci_eq_normalSchouten (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) (b c : Index) :
    generationRicci g x b c =
      2 * normalSchouten g x b c + normalSchoutenTrace g x * g x b c := by
  rw [normalSchoutenTrace_eq g x hdet hsym]
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten, generationRicci]
  ring

private theorem generationTraceFreeSchouten_eq_normalSchouten (g : MetricField) (x : Point)
    (hdet : (g x).det ≠ 0) (hsym : ∀ i j, g x i j = g x j i) (b c : Index) :
    generationTraceFreeSchouten g x b c =
      normalSchouten g x b c - (normalSchoutenTrace g x / 4) * g x b c := by
  unfold generationTraceFreeSchouten
  rw [generationRicci_eq_normalSchouten g x hdet hsym b c,
    generationEinsteinTrace_eq_normalSchoutenTrace g x hdet hsym]
  ring

private theorem ntp_analyticAt_raisedCurvature (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a b c m : Index) :
    AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryMetricInverse g) y a b c m) x := by
  have hc := fun p q r => analyticAt_connection g x hg hdet p q r
  unfold raisedCurvature
  exact ((analytic_coordPartial_at _ x (hc b c m) a).fun_sub
    (analytic_coordPartial_at _ x (hc a c m) b)).fun_add
    (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      ((hc a n m).fun_mul (hc b c n)).fun_sub ((hc b n m).fun_mul (hc a c n)))

private theorem ntp_analyticAt_ricci (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y => generationRicci g y b c) x := by
  have hinv := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  unfold generationRicci WaveMetricGeometry.ricci curvature
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun d _ =>
      (hinv a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
        (hg d m).fun_mul (ntp_analyticAt_raisedCurvature g x hg hdet a b c m))

private theorem ntp_analyticAt_normalSchouten (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (b c : Index) :
    AnalyticAt ℂ (fun y => normalSchouten g y b c) x := by
  have hinv := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hric := fun p q => ntp_analyticAt_ricci g x hg hdet p q
  have hscal : AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) y) x :=
    Finset.analyticAt_fun_sum Finset.univ fun p _ =>
      Finset.analyticAt_fun_sum Finset.univ fun q _ => (hinv p q).fun_mul (hric p q)
  simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
  exact ((hric b c).fun_sub ((hscal.div_const).fun_mul (hg b c))).div_const

private theorem ntp_analyticAt_normalSchoutenSharp (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) (a c : Index) :
    AnalyticAt ℂ (fun y => normalSchoutenSharp g y a c) x :=
  Finset.analyticAt_fun_sum Finset.univ fun d _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet a d).fun_mul
      (ntp_analyticAt_normalSchouten g x hg hdet d c)

private theorem ntp_analyticAt_normalSchoutenTrace (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0) :
    AnalyticAt ℂ (normalSchoutenTrace g) x :=
  Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    ntp_analyticAt_normalSchoutenSharp g x hg hdet i i

/-- Contracted Bianchi identity for `normalSchouten` in lowered and raised forms:
`∇^a P_{ca} = ∂_c J_g`, derived from `C_5_ft13_linearized_curvature_v1` (part 8). -/
private theorem normalSchouten_contracted_bianchi [ProlongHyp T_5_ft13_linearized_curvature_v1] (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (c : Index) :
    (∑ a : Index,
      (coordPartial a (fun y => normalSchoutenSharp g y a c) x +
        (∑ m : Index, connection g (ordinaryMetricInverse g) x a m a *
          normalSchoutenSharp g x m c) -
        (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
          normalSchoutenSharp g x a m))) =
      coordPartial c (normalSchoutenTrace g) x := by
  have hbianchi := C_5_ft13_linearized_curvature_v1.2.2.2.2.2.2.2.1 g x hg hdet hsym c
  have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
  have hJ_A := ntp_analyticAt_normalSchoutenTrace g x hg hdet
  have hP_A := fun p q => ntp_analyticAt_normalSchouten g x hg hdet p q
  have hinv_A := fun p q => AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet p q
  have hev_E : generationEinsteinTrace g =ᶠ[𝓝 x] fun y => (3 / 2 : ℂ) * normalSchoutenTrace g y := by
    filter_upwards [hdet_ev, hsym] with y hyd hsy
    exact generationEinsteinTrace_eq_normalSchoutenTrace g y hyd hsy
  have hev_TF : ∀ p q, (fun y => generationTraceFreeSchouten g y p q) =ᶠ[𝓝 x]
      fun y => normalSchouten g y p q - (normalSchoutenTrace g y / 4) * g y p q := fun p q => by
    filter_upwards [hdet_ev, hsym] with y hyd hsy
    exact generationTraceFreeSchouten_eq_normalSchouten g y hyd hsy p q
  -- Lowered Bianchi: `∑ a, ∑ d, (g x)⁻¹ a d * ∇_a P_{cd} = ∂_c J_g`
  have hlow : (∑ a : Index, ∑ d : Index, (g x)⁻¹ a d *
        (coordPartial a (fun y => normalSchouten g y c d) x -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m *
            normalSchouten g x m d) -
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a d m *
            normalSchouten g x c m))) =
      coordPartial c (normalSchoutenTrace g) x := by
    rw [coordPartial_congr hev_E c, ntp_coordPartial_const_mul (3 / 2 : ℂ) hJ_A.differentiableAt c]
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
        ntp_coordPartial_div_const hJ_A.differentiableAt 4 a]
      have htf_x := fun p q => (hev_TF p q).self_of_nhds
      simp_rw [htf_x, mul_sub, Finset.sum_sub_distrib]
      have hmc : coordPartial a (fun y => g y c d) x =
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * g x m d) +
          (∑ m : Index, connection g (ordinaryMetricInverse g) x a d m * g x c m) :=
        ntp_metric_compat g x hdet hsym a c d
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
            simp_rw [ntp_inv_mul_entry hdet, Matrix.one_apply, mul_ite, mul_one, mul_zero]
            simp
    rw [htrace_J] at hbianchi
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    change (∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d * coordPartial a (fun y => normalSchouten g y c d) x) -
        (∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
          ∑ m : Index, connection g (ordinaryMetricInverse g) x a c m * normalSchouten g x m d) -
        (∑ a : Index, ∑ d : Index, ordinaryMetricInverse g x a d *
          ∑ m : Index, connection g (ordinaryMetricInverse g) x a d m * normalSchouten g x c m) = _
    linear_combination -hbianchi / 2
  -- Convert lowered divergence to raised divergence via `∇_a (g⁻¹)^{ad} = 0`
  rw [← hlow]
  have hP_sym : ∀ p q, normalSchouten g x p q = normalSchouten g x q p :=
    fun p q => normalSchouten_symm g x hg hdet hsym p q
  have hP_sym_ev : ∀ p q, (fun y => normalSchouten g y p q) =ᶠ[𝓝 x] fun y => normalSchouten g y q p :=
    fun p q => by
      have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
        exact (hg i j).eventually_analyticAt
      filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym] with y hy hyd hsy
      exact normalSchouten_symm g y hy hyd hsy p q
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
        ntp_inv_metric_compat g x hg hdet hsym a a d]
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
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
      rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun d _ => ?_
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
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hP_sym d m]; ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← hmid, Finset.mul_sum]
  ring

/-- Ricci divergence commutator for any analytic vector field `V : Point → Point`:
`∑ m, (∇_m (∇_a V^m) - ∇_a (∇_m V^m)) = ∑ b, Ric_{ab} V^b`. -/
private theorem normalCovariantDerivative_div_comm (g : MetricField) (V : Point → Point) (x : Point)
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
  have hV_ev : ∀ m : Index, ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ V y := fun _ =>
    (AnalyticAt.pi hV).eventually_analyticAt.mono fun _ hy => hy.differentiableAt
  have hT_eq : ∀ p m : Index, (fun y => T y p m) =ᶠ[𝓝 x] fun y =>
      coordPartial p (fun z => V z m) y +
        ∑ b : Index, connection g (ordinaryMetricInverse g) y p b m * V y b := by
    intro p m
    filter_upwards [hV_ev m] with y hy
    change fderiv ℂ V y (Pi.single p 1) m + christoffelAction g y (Pi.single p 1) (V y) m = _
    have hf : fderiv ℂ V y (Pi.single p 1) m = coordPartial p (fun z => V z m) y :=
      (coordPartial_component V y hy p m).symm
    have hch : christoffelAction g y (Pi.single p 1) (V y) m =
        ∑ b : Index, connection g (ordinaryMetricInverse g) y p b m * V y b := by
      unfold christoffelAction
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [Pi.single_eq_of_ne hrp]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    rw [hf, hch]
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
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [generationRicci_eq_trace_raisedCurvature g x hdet a b, Finset.sum_mul]]
  unfold raisedCurvature
  -- Separate all terms cleanly:
  -- 1) Second derivatives of `V` cancel by Schwarz symmetry
  have h2nd : (∑ m : Index, coordPartial m (coordPartial a (fun z => V z m)) x) =
      ∑ m : Index, coordPartial a (coordPartial m (fun z => V z m)) x :=
    Finset.sum_congr rfl fun m _ => coordPartial_commute (fun z => V z m) x (hV m) m a
  -- 2) First derivatives of `V` times `Γ` cancel
  have h1stA : (∑ m : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m * coordPartial m (fun z => V z b) x) =
      ∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x m a n * coordPartial n (fun z => V z m) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hconn_sym a b m]
  have h1stB : (∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x m n m * coordPartial a (fun z => V z n) x) =
      ∑ m : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x m b m * coordPartial a (fun z => V z b) x := rfl
  -- 3) Quadratic `Γ * Γ * V` terms match `raisedCurvature`
  have hquad1 : (∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x m n m *
          (∑ b : Index, connection g (ordinaryMetricInverse g) x a b n * V x b)) =
      ∑ m : Index, ∑ b : Index,
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m *
          connection g (ordinaryMetricInverse g) x a b n) * V x b := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hquad2 : (∑ m : Index, ∑ n : Index,
        connection g (ordinaryMetricInverse g) x m a n *
          (∑ b : Index, connection g (ordinaryMetricInverse g) x n b m * V x b)) =
      ∑ m : Index, ∑ b : Index,
        (∑ n : Index, connection g (ordinaryMetricInverse g) x a n m *
          connection g (ordinaryMetricInverse g) x m b n) * V x b := by
    have hsw : (∑ m : Index, ∑ n : Index, ∑ b : Index,
          connection g (ordinaryMetricInverse g) x m a n *
            (connection g (ordinaryMetricInverse g) x n b m * V x b)) =
        ∑ n : Index, ∑ m : Index, ∑ b : Index,
          connection g (ordinaryMetricInverse g) x m a n *
            (connection g (ordinaryMetricInverse g) x n b m * V x b) := Finset.sum_comm
    simp_rw [Finset.mul_sum]
    rw [hsw]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hconn_sym m a n, hconn_sym n b m]; ring
  simp only [mul_add, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h2nd, h1stA, h1stB, hquad1, hquad2]
  ring

/-! ### Section 2: Off-shell prolongation identities and Exact Proposition 5.4 -/

private theorem ntp_normalGradient_eq (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hσ : DifferentiableAt ℂ σ x) (m : Index) :
    normalGradient g σ x m = ∑ b : Index, (g x)⁻¹ m b * coordPartial b σ x := by
  simp only [normalGradient, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => by rw [coordPartial_eq_fderiv σ x hσ b]

private theorem ntp_analyticAt_normalGradient (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) (m : Index) :
    AnalyticAt ℂ (fun y => normalGradient g σ y m) x := by
  have hev : (fun y => normalGradient g σ y m) =ᶠ[𝓝 x]
      fun y => ∑ b : Index, (g y)⁻¹ m b * coordPartial b σ y :=
    hσ.eventually_analyticAt.mono fun y hy => ntp_normalGradient_eq g σ y hy.differentiableAt m
  exact (Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m b).fun_mul
      (analytic_coordPartial_at σ x hσ b)).congr hev.symm

private theorem ntp_lower_grad_covDeriv (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    (∑ m : Index, g x b m * normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m) =
      normalHessian g σ x a b := by
  have hμA := fun m => ntp_analyticAt_normalGradient g σ x hg hdet hσ m
  have hμ_diff : DifferentiableAt ℂ (normalGradient g σ) x := (AnalyticAt.pi hμA).differentiableAt
  have hpair_ev : ∀ c : Index, (fun y => ∑ m : Index, g y c m * normalGradient g σ y m) =ᶠ[𝓝 x]
      coordPartial c σ := by
    intro c
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hdet_ev, hσ.eventually_analyticAt] with y hyd hyσ
    simp_rw [ntp_normalGradient_eq g σ y hyσ.differentiableAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ d : Index, ∑ m : Index, g y c m * ((g y)⁻¹ m d * coordPartial d σ y)
        = ∑ d : Index, (∑ m : Index, g y c m * (g y)⁻¹ m d) * coordPartial d σ y :=
          Finset.sum_congr rfl fun d _ => by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => by ring
      _ = coordPartial c σ y := by
          simp_rw [ntp_mul_inv_entry hyd, Matrix.one_apply, ite_mul, one_mul, zero_mul]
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
    fun m => ntp_metric_compat g x hdet hsym a b m
  have hsum_mc : (∑ m : Index, metricFirst g x a b m * normalGradient g σ x m) =
      (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * coordPartial p σ x) +
      (∑ m : Index, g x b m *
        ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n) := by
    have h1 : ∀ m, metricFirst g x a b m * normalGradient g σ x m =
        (∑ p : Index, connection g (ordinaryMetricInverse g) x a b p * (g x p m * normalGradient g σ x m)) +
        (∑ p : Index, g x b p * (connection g (ordinaryMetricInverse g) x a m p * normalGradient g σ x m)) := by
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

private theorem ntp_grad_covDeriv_eq_raised_hessian (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a m : Index) :
    normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m =
      ∑ b : Index, (g x)⁻¹ m b * normalHessian g σ x a b := by
  simp_rw [← ntp_lower_grad_covDeriv g σ x hg hdet hsym hσ a, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m
      = ∑ n : Index, (1 : Matrix Index Index ℂ) m n *
          normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) n := by
        simp [Matrix.one_apply]
    _ = ∑ n : Index, (∑ b : Index, (g x)⁻¹ m b * g x b n) *
          normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) n :=
        Finset.sum_congr rfl fun n _ => by rw [ntp_inv_mul_entry hdet m n]
    _ = _ := Finset.sum_congr rfl fun n _ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring

private theorem normalLaplacian_eq_trace_hessian (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) :
    normalLaplacian g σ x = ∑ a : Index, ∑ b : Index, (g x)⁻¹ a b * normalHessian g σ x a b :=
  Finset.sum_congr rfl fun a _ =>
    ntp_grad_covDeriv_eq_raised_hessian g σ x hg hdet hsym hσ a a

private theorem ntp_analyticAt_normalHessian (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    AnalyticAt ℂ (fun y => normalHessian g σ y a b) x :=
  (analytic_coordPartial_at _ x (analytic_coordPartial_at σ x hσ b) a).fun_sub
    (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      (analyticAt_connection g x hg hdet a b m).fun_mul (analytic_coordPartial_at σ x hσ m))

private theorem ntp_analyticAt_normalLaplacian (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) :
    AnalyticAt ℂ (normalLaplacian g σ) x := by
  have hev : normalLaplacian g σ =ᶠ[𝓝 x]
      fun y => ∑ a : Index, ∑ b : Index, (g y)⁻¹ a b * normalHessian g σ y a b := by
    have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (hg i j).eventually_analyticAt
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym,
      hσ.eventually_analyticAt] with y hy hyd hsy hyσ
    exact normalLaplacian_eq_trace_hessian g σ y hy hyd hsy hyσ
  exact (Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet a b).fun_mul
        (ntp_analyticAt_normalHessian g σ x hg hdet hσ a b)).congr hev.symm

private theorem ntp_analyticAt_prolongationRho (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) :
    AnalyticAt ℂ (normalProlongationRho g σ) x :=
  (((ntp_analyticAt_normalLaplacian g σ x hg hdet hsym hσ).fun_add
    ((ntp_analyticAt_normalSchoutenTrace g x hg hdet).fun_mul hσ)).fun_neg).div_const

private theorem ntp_analyticAt_traceFreeHessianSchouten (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a b : Index) :
    AnalyticAt ℂ (fun y => normalTraceFreeHessianSchouten g σ y a b) x :=
  ((ntp_analyticAt_normalHessian g σ x hg hdet hσ a b).fun_add
    ((ntp_analyticAt_normalSchouten g x hg hdet a b).fun_mul hσ)).fun_sub
    ((((ntp_analyticAt_normalLaplacian g σ x hg hdet hsym hσ).fun_add
      ((ntp_analyticAt_normalSchoutenTrace g x hg hdet).fun_mul hσ)).div_const).fun_mul (hg a b))

/-- Slot 0 of `normalTractorD g (normalProlongationI g σ) x v` vanishes identically. -/
private theorem normalProlongation_slot0 (g : MetricField) (σ : Point → ℂ) (x v : Point)
    (hdet : (g x).det ≠ 0) :
    normalTractorD g (normalProlongationI g σ) x v 0 = 0 := by
  unfold normalTractorD normalProlongationI
  simp only [ntp_trVec_zero, ntp_trMu_trVec]
  have hpair : metricPair (g x) v (normalGradient g σ x) = fderiv ℂ σ x v := by
    unfold metricPair normalGradient
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec, dotProduct]
    rw [clm_apply_coordinate_sum (fderiv ℂ σ x) v]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hpair, sub_self]

private theorem ntp_metricPair_grad_basis (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hdet : (g x).det ≠ 0) (hσ : DifferentiableAt ℂ σ x) (a : Index) :
    (∑ b : Index, g x a b * normalGradient g σ x b) = coordPartial a σ x := by
  have h0 := normalProlongation_slot0 g σ x (Pi.single a 1) hdet
  unfold normalTractorD normalProlongationI at h0
  simp only [ntp_trVec_zero, ntp_trMu_trVec] at h0
  have heq : fderiv ℂ σ x (Pi.single a 1) = metricPair (g x) (Pi.single a 1) (normalGradient g σ x) :=
    sub_eq_zero.1 h0
  rw [coordPartial_eq_fderiv σ x hσ a, heq]
  unfold metricPair Matrix.mulVec dotProduct
  symm
  rw [Finset.sum_eq_single a]
  · simp
  · intro r _ hra; simp [Pi.single_eq_of_ne hra]
  · intro hm; exact absurd (Finset.mem_univ a) hm

/-- Off-shell middle slot of `normalTractorD g (normalProlongationI g σ)`:
in basis direction `e_a`, slot `m` equals `(g⁻¹)^{mb} (∇²σ + Pσ)_0_{ab}`. -/
private theorem normalProlongation_slotMu_basis (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a m : Index) :
    trMu (normalTractorD g (normalProlongationI g σ) x (Pi.single a 1)) m =
      ∑ b : Index, (g x)⁻¹ m b * normalTraceFreeHessianSchouten g σ x a b := by
  have hP_sym := fun p q => normalSchouten_symm g x hg hdet hsym p q
  have hg_sym := hsym.self_of_nhds
  unfold normalTractorD
  rw [ntp_trMu_trVec]
  have htrmu : (fun y => trMu (normalProlongationI g σ y)) = normalGradient g σ :=
    funext fun y => ntp_trMu_trVec _ _ _
  have h0_eq : normalProlongationI g σ x 0 = σ x := ntp_trVec_zero _ _ _
  have h5_eq : normalProlongationI g σ x 5 = normalProlongationRho g σ x := ntp_trVec_five _ _ _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, htrmu, h0_eq, h5_eq]
  rw [ntp_grad_covDeriv_eq_raised_hessian g σ x hg hdet hsym hσ a m]
  have hPterm : ((normalSchoutenSharp g x).mulVec (Pi.single a 1)) m =
      ∑ b : Index, (g x)⁻¹ m b * normalSchouten g x a b := by
    simp only [Matrix.mulVec, dotProduct, normalSchoutenSharp, Matrix.mul_apply]
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, mul_one]
      refine Finset.sum_congr rfl fun b _ => by rw [hP_sym b a]
    · intro r _ hra; simp [Pi.single_eq_of_ne hra]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hδterm : (Pi.single a (1 : ℂ) : Point) m = ∑ b : Index, (g x)⁻¹ m b * g x a b := by
    have h1 := ntp_inv_mul_entry hdet m a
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

/-- Off-shell middle slot linearity in `v`. -/
private theorem normalProlongation_slotMu (g : MetricField) (σ : Point → ℂ) (x v : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (m : Index) :
    trMu (normalTractorD g (normalProlongationI g σ) x v) m =
      ∑ a : Index, v a * ∑ b : Index, (g x)⁻¹ m b * normalTraceFreeHessianSchouten g σ x a b := by
  have htrmu : (fun y => trMu (normalProlongationI g σ y)) = normalGradient g σ :=
    funext fun y => ntp_trMu_trVec _ _ _
  have h0_eq : normalProlongationI g σ x 0 = σ x := ntp_trVec_zero _ _ _
  have h5_eq : normalProlongationI g σ x 5 = normalProlongationRho g σ x := ntp_trVec_five _ _ _
  have hlin : trMu (normalTractorD g (normalProlongationI g σ) x v) m =
      ∑ a : Index, v a * trMu (normalTractorD g (normalProlongationI g σ) x (Pi.single a 1)) m := by
    have hv : v = ∑ a : Index, v a • (Pi.single a (1 : ℂ) : Point) := pi_eq_sum_univ' v
    have hfd : fderiv ℂ (normalGradient g σ) x v m =
        ∑ a : Index, v a * fderiv ℂ (normalGradient g σ) x (Pi.single a 1) m := by
      conv_lhs => rw [hv, map_sum]
      simp [Finset.sum_apply]
    have hch : christoffelAction g x v (normalGradient g σ x) m =
        ∑ a : Index, v a * christoffelAction g x (Pi.single a 1) (normalGradient g σ x) m := by
      unfold christoffelAction
      refine Finset.sum_congr rfl fun a _ => ?_
      symm
      rw [Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hP : ((normalSchoutenSharp g x).mulVec v) m =
        ∑ a : Index, v a * ((normalSchoutenSharp g x).mulVec (Pi.single a 1)) m := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      symm
      rw [Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, mul_one]; ring
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    have hδ : v m = ∑ a : Index, v a * (Pi.single a (1 : ℂ) : Point) m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro r _ hrm; simp [Pi.single_eq_of_ne hrm.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have htrmu_x : trMu (normalProlongationI g σ x) = normalGradient g σ x := ntp_trMu_trVec _ _ _
    unfold normalTractorD normalCovariantDerivative
    simp only [ntp_trMu_trVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, htrmu, htrmu_x, h0_eq, h5_eq]
    rw [hfd, hch, hP, hδ]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hlin]
  refine Finset.sum_congr rfl fun a _ => by rw [normalProlongation_slotMu_basis g σ x hg hdet hsym hσ a m]

/-- Exact off-shell divergence identity for slot 5 of `normalTractorD g (normalProlongationI g σ)`:
letting `W(y, a, m) := ∑ b, (g y)⁻¹ m b * normalTraceFreeHessianSchouten g σ y a b`,
its covariant divergence `∑ m, ∇_m W^m_a` equals `-3 * (normalTractorD g I_σ x (e_a) 5)`. -/
private theorem normalProlongation_slot5_offshell [ProlongHyp T_5_ft13_linearized_curvature_v1] (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a : Index) :
    let W : Point → Index → Index → ℂ := fun y p m =>
      ∑ b : Index, (g y)⁻¹ m b * normalTraceFreeHessianSchouten g σ y p b
    (∑ m : Index,
      (coordPartial m (fun y => W y a m) x +
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * W x a n) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * W x n m))) =
      -3 * normalTractorD g (normalProlongationI g σ) x (Pi.single a 1) 5 := by
  intro W
  have hμA := fun m => ntp_analyticAt_normalGradient g σ x hg hdet hσ m
  have hPA := fun p q => ntp_analyticAt_normalSchoutenSharp g x hg hdet p q
  have hJA := ntp_analyticAt_normalSchoutenTrace g x hg hdet
  have hρA := ntp_analyticAt_prolongationRho g σ x hg hdet hsym hσ
  let T : Point → Index → Index → ℂ := fun y p m =>
    normalCovariantDerivative g (normalGradient g σ) y (Pi.single p 1) m
  have hW_ev : ∀ p m : Index, (fun y => W y p m) =ᶠ[𝓝 x] fun y =>
      T y p m + σ y * normalSchoutenSharp g y m p +
        normalProlongationRho g σ y * (Pi.single p (1 : ℂ) : Point) m := by
    intro p m
    have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (hg i j).eventually_analyticAt
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym,
      hσ.eventually_analyticAt] with y hy hyd hsy hyσ
    have hmb := normalProlongation_slotMu_basis g σ y hy hyd hsy hyσ p m
    have htrmu : (fun z => trMu (normalProlongationI g σ z)) = normalGradient g σ :=
      funext fun z => ntp_trMu_trVec _ _ _
    have hPmul : ((normalSchoutenSharp g y).mulVec (Pi.single p 1)) m = normalSchoutenSharp g y m p := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [Pi.single_eq_of_ne hrp]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    dsimp only [W]
    rw [← hmb]
    unfold normalTractorD
    simp only [ntp_trMu_trVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, htrmu, hPmul]
    rfl
  have hTA : ∀ p m : Index, AnalyticAt ℂ (fun y => T y p m) x := fun p m => by
    have h1 := Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component g hg hdet m b).fun_mul
        (ntp_analyticAt_normalHessian g σ x hg hdet hσ p b)
    have hev : (fun y => T y p m) =ᶠ[𝓝 x]
        fun y => ∑ b : Index, (g y)⁻¹ m b * normalHessian g σ y p b := by
      have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y := by
        rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
        exact (hg i j).eventually_analyticAt
      have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
        (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
      filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 hsym,
        hσ.eventually_analyticAt] with y hy hyd hsy hyσ
      exact ntp_grad_covDeriv_eq_raised_hessian g σ y hy hyd hsy hyσ p m
    exact h1.congr hev.symm
  -- Split `∑ m, ∇_m W^m_a` into 3 covariant divergences
  have hsplit : ∀ m : Index,
      coordPartial m (fun y => W y a m) x +
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * W x a n) -
        (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * W x n m) =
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
  -- Term 1: `∑ m, ∇_m T^m_a = ∂_a (Δσ) + ∑ b, Ric_{ab} μ^b`
  have hTerm1 : (∑ m : Index,
        (coordPartial m (fun y => T y a m) x +
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m * T x a n) -
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n * T x n m))) =
      -4 * coordPartial a (normalProlongationRho g σ) x -
      σ x * coordPartial a (normalSchoutenTrace g) x +
      2 * metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) := by
    have hcomm := normalCovariantDerivative_div_comm g (normalGradient g σ) x hg hdet hsym hμA a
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
        ntp_coordPartial_const_mul (-4 : ℂ) hρA.differentiableAt a,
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
      have hpair_g : (∑ b : Index, g x a b * normalGradient g σ x b) = coordPartial a σ x :=
        ntp_metricPair_grad_basis g σ x hdet hσ.differentiableAt a
      simp_rw [generationRicci_eq_normalSchouten g x hdet hsym.self_of_nhds a, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hpair_P, hpair_g]
    linear_combination hcomm + hpd_lap + hric_sum
  -- Term 2: `∑ m, ∇_m (σ P^m_a) = P(e_a, μ) + σ ∂_a J_g`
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
    rw [hsplit2, normalSchouten_contracted_bianchi g x hg hdet hsym a]
    congr 1
    have hP_sym := fun p q => normalSchouten_symm g x hg hdet hsym p q
    have his := ntp_inv_symm hsym.self_of_nhds
    have hpair_P : metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) =
        ∑ d : Index, normalSchouten g x a d * normalGradient g σ x d := by
      unfold metricPair Matrix.mulVec dotProduct
      rw [Finset.sum_eq_single a]
      · simp
      · intro r _ hra; simp [Pi.single_eq_of_ne hra]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hpair_P]
    simp only [normalSchoutenSharp, Matrix.mul_apply, ntp_normalGradient_eq g σ x hσ.differentiableAt,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hP_sym d a, his m d]; ring
  -- Term 3: `∑ m, ∇_m (ρ δ^m_a) = ∂_a ρ`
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
        ntp_coordPartial_const, mul_zero, add_zero]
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
  unfold normalTractorD normalProlongationI
  simp only [ntp_trVec_five, ntp_trMu_trVec]
  rw [← coordPartial_eq_fderiv _ x hρA.differentiableAt a]
  ring

/-- Off-shell derivative of `normalProlongationLambda g σ`:
`∂_a λ_σ = -6 * (σ * D_a(I_σ)_5 + ∑ b, (∇²σ + Pσ)_0_{ab} μ^b)`. -/
private theorem normalProlongationLambda_partial_offshell (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x) (a : Index) :
    coordPartial a (normalProlongationLambda g σ) x =
      -6 * (σ x * normalTractorD g (normalProlongationI g σ) x (Pi.single a 1) 5 +
        ∑ b : Index, normalTraceFreeHessianSchouten g σ x a b * normalGradient g σ x b) := by
  have hμA := fun m => ntp_analyticAt_normalGradient g σ x hg hdet hσ m
  have hρA := ntp_analyticAt_prolongationRho g σ x hg hdet hsym hσ
  have hgnorm : (fun y => metricPair (g y) (normalGradient g σ y) (normalGradient g σ y)) =
      fun y => ∑ m : Index, ∑ n : Index, g y m n * normalGradient g σ y m * normalGradient g σ y n :=
    funext fun y => by
      simp only [metricPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
  have hgnormA : AnalyticAt ℂ (fun y => metricPair (g y) (normalGradient g σ y) (normalGradient g σ y)) x := by
    rw [hgnorm]
    exact Finset.analyticAt_fun_sum Finset.univ fun m _ =>
      Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hg m n).fun_mul (hμA m)).fun_mul (hμA n)
  unfold normalProlongationLambda
  rw [ntp_coordPartial_const_mul (-3 : ℂ)
      (((analyticAt_const.fun_mul hσ).fun_mul hρA).fun_add hgnormA).differentiableAt a,
    coordPartial_add _ _ x ((analyticAt_const.fun_mul hσ).fun_mul hρA).differentiableAt
      hgnormA.differentiableAt a,
    coordPartial_mul _ _ x (analyticAt_const.fun_mul hσ).differentiableAt hρA.differentiableAt a,
    ntp_coordPartial_const_mul 2 hσ.differentiableAt a]
  -- Compute `∂_a (g(μ, μ)) = 2 ∑ b, normalHessian g σ x a b * μ^b`
  have hpd_norm : coordPartial a (fun y => metricPair (g y) (normalGradient g σ y) (normalGradient g σ y)) x =
      2 * ∑ b : Index, normalHessian g σ x a b * normalGradient g σ x b := by
    have hgsy := hsym.self_of_nhds
    have hlow := fun b => ntp_lower_grad_covDeriv g σ x hg hdet hsym hσ a b
    have hμ_diff : DifferentiableAt ℂ (normalGradient g σ) x := (AnalyticAt.pi hμA).differentiableAt
    have hcov_exp : ∀ b : Index, normalHessian g σ x a b =
        (∑ m : Index, g x b m * coordPartial a (fun y => normalGradient g σ y m) x) +
        (∑ m : Index, ∑ n : Index, g x b m *
          connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n) := by
      intro b
      rw [← hlow b]
      have hcov : ∀ m : Index,
          normalCovariantDerivative g (normalGradient g σ) x (Pi.single a 1) m =
          coordPartial a (fun y => normalGradient g σ y m) x +
          ∑ n : Index, connection g (ordinaryMetricInverse g) x a n m * normalGradient g σ x n := by
        intro m
        change fderiv ℂ (normalGradient g σ) x (Pi.single a 1) m +
          christoffelAction g x (Pi.single a 1) (normalGradient g σ x) m = _
        rw [← coordPartial_component (normalGradient g σ) x hμ_diff a m]
        congr 1; unfold christoffelAction
        rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hra; simp [Pi.single_eq_of_ne hra]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      simp_rw [hcov, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    rw [hgnorm, coordPartial_finset_sum Finset.univ _ x
      (fun m _ => (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        ((hg m n).fun_mul (hμA m)).fun_mul (hμA n)).differentiableAt) a]
    have hinner : ∀ m : Index,
        coordPartial a (fun y => ∑ n : Index, g y m n * normalGradient g σ y m * normalGradient g σ y n) x =
        (∑ n : Index, metricFirst g x a m n * normalGradient g σ x m * normalGradient g σ x n) +
        (∑ n : Index, g x m n * coordPartial a (fun y => normalGradient g σ y m) x * normalGradient g σ x n) +
        (∑ n : Index, g x m n * normalGradient g σ x m * coordPartial a (fun y => normalGradient g σ y n) x) := by
      intro m
      rw [coordPartial_finset_sum Finset.univ _ x
        (fun n _ => (((hg m n).fun_mul (hμA m)).fun_mul (hμA n)).differentiableAt) a,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [coordPartial_mul _ _ x ((hg m n).fun_mul (hμA m)).differentiableAt (hμA n).differentiableAt a,
        coordPartial_mul _ _ x (hg m n).differentiableAt (hμA m).differentiableAt a]
      change (metricFirst g x a m n * normalGradient g σ x m +
          g x m n * coordPartial a (fun y => normalGradient g σ y m) x) * normalGradient g σ x n + _ = _
      ring
    simp_rw [hinner, Finset.sum_add_distrib]
    have hmc_sum : (∑ m : Index, ∑ n : Index,
          metricFirst g x a m n * normalGradient g σ x m * normalGradient g σ x n) =
        2 * ∑ b : Index, ∑ m : Index, ∑ n : Index,
          g x b m * connection g (ordinaryMetricInverse g) x a n m *
            normalGradient g σ x n * normalGradient g σ x b := by
      have h1 : ∀ m n, metricFirst g x a m n * normalGradient g σ x m * normalGradient g σ x n =
          (∑ p : Index, g x n p * connection g (ordinaryMetricInverse g) x a m p *
            normalGradient g σ x m * normalGradient g σ x n) +
          (∑ p : Index, g x m p * connection g (ordinaryMetricInverse g) x a n p *
            normalGradient g σ x n * normalGradient g σ x m) := by
        intro m n
        rw [ntp_metric_compat g x hdet hsym a m n, add_mul, add_mul,
          Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        congr 1
        · refine Finset.sum_congr rfl fun p _ => by rw [hgsy n p]; ring
        · refine Finset.sum_congr rfl fun p _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hA : (∑ m : Index, ∑ n : Index, ∑ p : Index,
            g x n p * connection g (ordinaryMetricInverse g) x a m p *
              normalGradient g σ x m * normalGradient g σ x n) =
          ∑ b : Index, ∑ p : Index, ∑ m : Index,
            g x b p * connection g (ordinaryMetricInverse g) x a m p *
              normalGradient g σ x m * normalGradient g σ x b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      have hB : (∑ m : Index, ∑ n : Index, ∑ p : Index,
            g x m p * connection g (ordinaryMetricInverse g) x a n p *
              normalGradient g σ x n * normalGradient g σ x m) =
          ∑ b : Index, ∑ p : Index, ∑ n : Index,
            g x b p * connection g (ordinaryMetricInverse g) x a n p *
              normalGradient g σ x n * normalGradient g σ x b :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
      rw [hA, hB]; ring
    have hd_sym : (∑ m : Index, ∑ n : Index,
          g x m n * coordPartial a (fun y => normalGradient g σ y m) x * normalGradient g σ x n) =
        ∑ m : Index, ∑ n : Index,
          g x m n * normalGradient g σ x m * coordPartial a (fun y => normalGradient g σ y n) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by
        rw [hgsy m n]; ring
    rw [hmc_sum, ← hd_sym]
    simp_rw [hcov_exp, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    have hreord : (∑ m : Index, ∑ n : Index,
          g x m n * coordPartial a (fun y => normalGradient g σ y m) x * normalGradient g σ x n) =
        ∑ b : Index, ∑ m : Index,
          g x b m * coordPartial a (fun y => normalGradient g σ y m) x * normalGradient g σ x b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by
        rw [hgsy m b]
    rw [hreord]; ring
  rw [hpd_norm]
  -- Rewrite `normalTraceFreeHessianSchouten` and `normalTractorD ... 5`
  have hpair_P : metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) =
      ∑ b : Index, normalSchouten g x a b * normalGradient g σ x b := by
    unfold metricPair Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hra; simp [Pi.single_eq_of_ne hra]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  have hpair_g : (∑ b : Index, g x a b * normalGradient g σ x b) = coordPartial a σ x :=
    ntp_metricPair_grad_basis g σ x hdet hσ.differentiableAt a
  have hslot5 : normalTractorD g (normalProlongationI g σ) x (Pi.single a 1) 5 =
      coordPartial a (normalProlongationRho g σ) x -
      ∑ b : Index, normalSchouten g x a b * normalGradient g σ x b := by
    unfold normalTractorD normalProlongationI
    simp only [ntp_trVec_five, ntp_trMu_trVec]
    rw [← coordPartial_eq_fderiv _ x hρA.differentiableAt a, hpair_P]
  have htf_sum : (∑ b : Index, normalTraceFreeHessianSchouten g σ x a b * normalGradient g σ x b) =
      (∑ b : Index, normalHessian g σ x a b * normalGradient g σ x b) +
      σ x * (∑ b : Index, normalSchouten g x a b * normalGradient g σ x b) +
      normalProlongationRho g σ x * coordPartial a σ x := by
    unfold normalTraceFreeHessianSchouten normalProlongationRho
    rw [← hpair_g, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hslot5, htf_sum]; ring

/-- Exact Proposition 5.4 prolongation: if `(∇²σ + Pσ)_0 = 0` on a neighborhood of `x`, then
`I_σ = (σ, ∇σ, -(Δσ + J_g σ)/4)` is parallel for `normalTractorD g` and `d λ_σ = 0` at `x`. -/
private theorem normalProlongation_parallel_and_const_lambda [ProlongHyp T_5_ft13_linearized_curvature_v1] (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) (hσ : AnalyticAt ℂ σ x)
    (htf : ∀ᶠ y in 𝓝 x, ∀ a b : Index, normalTraceFreeHessianSchouten g σ y a b = 0) :
    (∀ v : Point, normalTractorD g (normalProlongationI g σ) x v = 0) ∧
    (∀ v : Point, fderiv ℂ (normalProlongationLambda g σ) x v = 0) := by
  have hslot5_basis : ∀ a : Index, normalTractorD g (normalProlongationI g σ) x (Pi.single a 1) 5 = 0 := by
    intro a
    have hdiv := normalProlongation_slot5_offshell g σ x hg hdet hsym hσ a
    have hW0 : ∀ p m : Index,
        (fun y => ∑ b : Index, (g y)⁻¹ m b * normalTraceFreeHessianSchouten g σ y p b) =ᶠ[𝓝 x]
        fun _ => (0 : ℂ) := fun p m =>
      htf.mono fun y hy => Finset.sum_eq_zero fun b _ => by rw [hy p b, mul_zero]
    have hlhs : (∑ m : Index,
        (coordPartial m (fun y => ∑ b : Index, (g y)⁻¹ m b * normalTraceFreeHessianSchouten g σ y a b) x +
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m n m *
            ∑ b : Index, (g x)⁻¹ n b * normalTraceFreeHessianSchouten g σ x a b) -
          (∑ n : Index, connection g (ordinaryMetricInverse g) x m a n *
            ∑ b : Index, (g x)⁻¹ m b * normalTraceFreeHessianSchouten g σ x n b))) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [coordPartial_congr (hW0 a m) m, ntp_coordPartial_const]
      simp_rw [(hW0 _ _).self_of_nhds, mul_zero, Finset.sum_const_zero, add_zero, sub_self]
    dsimp only at hdiv
    rw [hlhs] at hdiv
    have h3 : (-3 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.1 hdiv.symm).resolve_left h3
  have hρA := ntp_analyticAt_prolongationRho g σ x hg hdet hsym hσ
  have hμA := fun m => ntp_analyticAt_normalGradient g σ x hg hdet hσ m
  have hlamA : AnalyticAt ℂ (normalProlongationLambda g σ) x := by
    unfold normalProlongationLambda
    exact analyticAt_const.fun_mul (((analyticAt_const.fun_mul hσ).fun_mul hρA).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
        (hμA m).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun n _ => (hg m n).fun_mul (hμA n))))
  constructor
  · intro v
    rw [ntp_trVec_eq_iff]
    refine ⟨normalProlongation_slot0 g σ x v hdet, ?_, ?_⟩
    · funext m
      rw [normalProlongation_slotMu g σ x v hg hdet hsym hσ m]
      exact Finset.sum_eq_zero fun a _ => by
        rw [Finset.sum_eq_zero fun b _ => by rw [htf.self_of_nhds a b, mul_zero], mul_zero]
    · unfold normalTractorD normalProlongationI
      simp only [ntp_trVec_five, ntp_trMu_trVec]
      rw [clm_apply_coordinate_sum (fderiv ℂ (normalProlongationRho g σ) x) v]
      have hpair : metricPair (normalSchouten g x) v (normalGradient g σ x) =
          ∑ a : Index, v a * metricPair (normalSchouten g x) (Pi.single a 1) (normalGradient g σ x) := by
        unfold metricPair Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun a _ => ?_
        symm
        rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hra; simp [Pi.single_eq_of_ne hra]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      rw [hpair, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h5 := hslot5_basis a
      unfold normalTractorD normalProlongationI at h5
      simp only [ntp_trVec_five, ntp_trMu_trVec] at h5
      linear_combination v a * h5
  · intro v
    rw [clm_apply_coordinate_sum (fderiv ℂ (normalProlongationLambda g σ) x) v]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← coordPartial_eq_fderiv _ x hlamA.differentiableAt a,
      normalProlongationLambda_partial_offshell g σ x hg hdet hsym hσ a,
      hslot5_basis a, mul_zero, zero_add]
    rw [Finset.sum_eq_zero fun b _ => by rw [htf.self_of_nhds a b, zero_mul]]
    ring

/-- Tractor norm of the prolongation: `H_g(I_σ, I_σ) = -λ_σ / 3`. -/
private theorem normalProlongation_norm (g : MetricField) (σ : Point → ℂ) (x : Point) :
    trFormAt (g x) (normalProlongationI g σ x) (normalProlongationI g σ x) =
      -(normalProlongationLambda g σ x) / 3 := by
  unfold trFormAt normalProlongationI normalProlongationLambda
  rw [ntp_trVec_zero, ntp_trVec_five, ntp_trMu_trVec]
  ring

/-- Scale comparison (Proposition 5.4): transforming `I_σ = (σ, ∇σ, ρ)` to the physical scale
`g_phys = σ⁻² g` yields `trI λ_σ = (1, 0, -λ_σ / 6)` identically, without dividing by `λ_σ`. -/
private theorem normalProlongation_scaleChange_eq_trI (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hσ : DifferentiableAt ℂ σ x) (hσ0 : σ x ≠ 0) :
    normalTractorScaleChange g (fun y => (σ y)⁻¹) x (normalProlongationI g σ x) =
      trI (normalProlongationLambda g σ x) := by
  have hU : normalScaleUpsilon g (fun y => (σ y)⁻¹) x = -(σ x)⁻¹ • normalGradient g σ x := by
    funext m
    unfold normalScaleUpsilon
    simp only [Pi.smul_apply, smul_eq_mul, inv_inv]
    rw [ntp_normalGradient_eq g (fun y => (σ y)⁻¹) x (hσ.inv hσ0) m,
      ntp_normalGradient_eq g σ x hσ m, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ntp_coordPartial_inv hσ hσ0 b]
    field_simp [hσ0]
  unfold normalTractorScaleChange normalProlongationI trI normalProlongationLambda
  rw [hU, ntp_trVec_zero, ntp_trVec_five, ntp_trMu_trVec, ntp_trVec_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [ntp_trVec_zero]; exact inv_mul_cancel₀ hσ0
  · rw [ntp_trMu_trVec, ntp_trMu_trVec]
    funext m
    simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul, neg_mul]
    field_simp [hσ0]; ring
  · simp only [ntp_trVec_five, inv_inv]
    have hmp1 : metricPair (g x) (-(σ x)⁻¹ • normalGradient g σ x) (normalGradient g σ x) =
        -(σ x)⁻¹ * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) := by
      simp only [metricPair, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hmp2 : metricPair (g x) (-(σ x)⁻¹ • normalGradient g σ x) (-(σ x)⁻¹ • normalGradient g σ x) =
        ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) := by
      simp only [metricPair, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    rw [hmp1, hmp2]
    field_simp [hσ0]; ring

/-! ### Section 3: Exact Conformal Transformation Laws (eq. (30'')) -/

/-- Conformal Christoffel shift for `g_phys = σ⁻² g`:
`Γ(σ⁻² g)^m_{bc} = Γ(g)^m_{bc} + δ^m_b α_c + δ^m_c α_b - g_{bc} α^m`, where `α_c = -∂_c σ / σ`. -/
private theorem conformal_connection_shift (g : MetricField) (σ : Point → ℂ) (x : Point)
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
    rw [ntp_inv_smul hω0 hdet, inv_pow, inv_inv]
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
        ntp_coordPartial_inv hσ.differentiableAt hσ0 a]
      dsimp only [α]; field_simp [hσ0]; ring
    rw [hpow]; change _ + _ * metricFirst g x a p q = _; ring
  have hlow_p : ∀ n : Index, lowerConnection (metricFirst g_phys x) b c n =
      ((σ x)⁻¹) ^ 2 * (lowerConnection (metricFirst g x) b c n +
        α b * g x c n + α c * g x b n - α n * g x b c) := by
    intro n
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
    ← Finset.mul_sum, ntp_inv_mul_entry hdet, Matrix.one_apply]
  have hαUp : (∑ n : Index, (g x)⁻¹ m n * α n) = -(σ x)⁻¹ * normalGradient g σ x m := by
    rw [ntp_normalGradient_eq g σ x hσ.differentiableAt m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [α]; ring
  rw [hαUp]

private theorem ntp_raisedCurvature_shift (Γ D : Point → Index → Index → Index → ℂ) (x : Point)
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

private theorem ntp_conformal_ricci_part1_alg (gmat : Matrix Index Index ℂ)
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

private theorem ntp_conformal_ricci_quad (gmat : Matrix Index Index ℂ)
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
    have := ntp_card_index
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
    have htr : ∀ n : Index, (∑ m : Index, D m n m * D b c n) = (4 * α n) * D b c n := by
      intro n; rw [← Finset.sum_mul, htrD n]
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
      rw [← hα_pair, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [ha, hb, hc]; ring
  have hQ2 : (∑ m : Index, ∑ n : Index, D b n m * D m c n) =
      6 * (α b * α c) - 2 * gmat b c * normα := by
    have hexp : ∀ m n : Index, D b n m * D m c n =
        ((if m = b then 1 else 0) * α n) * ((if n = m then 1 else 0) * α c) +
        ((if m = b then 1 else 0) * α n) * ((if n = c then 1 else 0) * α m) -
        ((if m = b then 1 else 0) * α n) * (gmat m c * αUp n) +
        ((if m = n then 1 else 0) * α b) * ((if n = m then 1 else 0) * α c) +
        ((if m = n then 1 else 0) * α b) * ((if n = c then 1 else 0) * α m) -
        ((if m = n then 1 else 0) * α b) * (gmat m c * αUp n) -
        (gmat b n * αUp m) * ((if n = m then 1 else 0) * α c) -
        (gmat b n * αUp m) * ((if n = c then 1 else 0) * α m) +
        (gmat b n * αUp m) * (gmat m c * αUp n) := by
      intro m n; dsimp only [D]; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : (∑ m : Index, ∑ n : Index, ((if m = b then 1 else 0) * α n) *
        ((if n = m then 1 else 0) * α c)) = α b * α c := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro n _ hnb; simp [hnb]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      · intro m _ hmb; simp [hmb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have ht2 : (∑ m : Index, ∑ n : Index, ((if m = b then 1 else 0) * α n) *
        ((if n = c then 1 else 0) * α m)) = α b * α c := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp; ring
        · intro n _ hnc; simp [hnc]
        · intro hm; exact absurd (Finset.mem_univ c) hm
      · intro m _ hmb; simp [hmb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have ht3 : (∑ m : Index, ∑ n : Index, ((if m = b then 1 else 0) * α n) *
        (gmat m c * αUp n)) = gmat b c * normα := by
      rw [Finset.sum_eq_single b]
      · rw [← hα_pair, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by simp; ring
      · intro m _ hmb; simp [hmb]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    have ht4 : (∑ m : Index, ∑ n : Index, ((if m = n then 1 else 0) * α b) *
        ((if n = m then 1 else 0) * α c)) = 4 * (α b * α c) := by
      have hi : ∀ m : Index, (∑ n : Index, ((if m = n then 1 else 0) * α b) *
          ((if n = m then 1 else 0) * α c)) = α b * α c := fun m => by
        rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hnm; simp [hnm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      simp_rw [hi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h4]
    have ht5 : (∑ m : Index, ∑ n : Index, ((if m = n then 1 else 0) * α b) *
        ((if n = c then 1 else 0) * α m)) = α b * α c := by
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro n _ hnc; simp [hnc]
        · intro hm; exact absurd (Finset.mem_univ c) hm
      · intro m _ hmc; refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hmn : m = n
        · subst hmn; simp [hmc]
        · simp [hmn]
      · intro hm; exact absurd (Finset.mem_univ c) hm
    have ht6 : (∑ m : Index, ∑ n : Index, ((if m = n then 1 else 0) * α b) *
        (gmat m c * αUp n)) = α b * α c := by
      have hi : ∀ m : Index, (∑ n : Index, ((if m = n then 1 else 0) * α b) *
          (gmat m c * αUp n)) = α b * (gmat c m * αUp m) := fun m => by
        rw [Finset.sum_eq_single m]
        · simp [hgsy m c]
        · intro n _ hnm; simp [hnm.symm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      simp_rw [hi, ← Finset.mul_sum, hα_low c]
    have ht7 : (∑ m : Index, ∑ n : Index, (gmat b n * αUp m) *
        ((if n = m then 1 else 0) * α c)) = α b * α c := by
      have hi : ∀ m : Index, (∑ n : Index, (gmat b n * αUp m) *
          ((if n = m then 1 else 0) * α c)) = (gmat b m * αUp m) * α c := fun m => by
        rw [Finset.sum_eq_single m]
        · simp
        · intro n _ hnm; simp [hnm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      simp_rw [hi, ← Finset.sum_mul, hα_low b]
    have ht8 : (∑ m : Index, ∑ n : Index, (gmat b n * αUp m) *
        ((if n = c then 1 else 0) * α m)) = gmat b c * normα := by
      have hi : ∀ m : Index, (∑ n : Index, (gmat b n * αUp m) *
          ((if n = c then 1 else 0) * α m)) = gmat b c * (α m * αUp m) := fun m => by
        rw [Finset.sum_eq_single c]
        · simp; ring
        · intro n _ hnc; simp [hnc]
        · intro hm; exact absurd (Finset.mem_univ c) hm
      simp_rw [hi, ← Finset.mul_sum, hα_pair]
    have ht9 : (∑ m : Index, ∑ n : Index, (gmat b n * αUp m) * (gmat m c * αUp n)) =
        α b * α c := by
      calc _ = (∑ m : Index, gmat c m * αUp m) * (∑ n : Index, gmat b n * αUp n) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by rw [hgsy m c]; ring
        _ = α c * α b := by rw [hα_low c, hα_low b]
        _ = α b * α c := mul_comm _ _
    rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9]; ring
  rw [hQ1, hQ2]; ring

/-- Exact conformal Ricci transformation formula for `g_phys = σ⁻² g` (dimension 4):
`Ric(σ⁻² g)_{bc} = Ric(g)_{bc} + 2 σ⁻¹ ∇_b ∇_c σ + (σ⁻¹ Δσ - 3 σ⁻² |∇σ|²) g_{bc}`. -/
private theorem conformal_ricci_formula (g : MetricField) (σ : Point → ℂ) (x : Point)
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
    ntp_det_smul_ne_zero (pow_ne_zero 2 (inv_ne_zero hσ0)) hdet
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
    (hσ.fun_inv hσ0).fun_neg.fun_mul (ntp_analyticAt_normalGradient g σ x hg hdet hσ m)
  have hΓA : ∀ p q r, AnalyticAt ℂ (fun y => Γ y p q r) x :=
    fun p q r => analyticAt_connection g x hg hdet p q r
  have hDA : ∀ p q r, AnalyticAt ℂ (fun y => D y p q r) x := fun p q r =>
    ((analyticAt_const.fun_mul (hαA q)).fun_add (analyticAt_const.fun_mul (hαA p))).fun_sub
      ((hg p q).fun_mul (hαUpA r))
  -- Near `x`, `connection g_phys = Γ + D`
  have hconn_ev : ∀ p q r,
      (fun y => connection g_phys (ordinaryMetricInverse g_phys) y p q r) =ᶠ[𝓝 x]
      fun y => Γ y p q r + D y p q r := by
    intro p q r
    have hg_ev : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (hg i j).eventually_analyticAt
    have hdet_ev : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdet
    filter_upwards [hg_ev, hdet_ev, hsym, hσ.eventually_analyticAt,
      hσ.continuousAt.eventually_ne hσ0] with y hy hyd hsy hyσ hy0
    have hsh := conformal_connection_shift g σ y hy hyd hsy hyσ hy0 p q r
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
    rw [generationRicci_eq_trace_raisedCurvature g_phys x hdet_p b c,
      generationRicci_eq_trace_raisedCurvature g x hdet b c]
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
    exact ntp_raisedCurvature_shift Γ D x (fun p q r => (hΓA p q r).differentiableAt)
      (fun p q r => (hDA p q r).differentiableAt) hconn_sym b c
  -- Auxiliary identities for `α`, `αUp`, and `|α|²`
  let normα : ℂ := ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)
  have hα_pair : (∑ n : Index, α x n * αUp x n) = normα := by
    have hmp : metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) =
        ∑ n : Index, coordPartial n σ x * normalGradient g σ x n := by
      simp only [metricPair, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun n _ => by
        rw [ntp_metricPair_grad_basis g σ x hdet hσ.differentiableAt n, mul_comm]
    dsimp only [normα]
    rw [hmp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [α, αUp]; ring
  have hα_low : ∀ p : Index, (∑ n : Index, g x p n * αUp x n) = α x p := by
    intro p
    have hpair := ntp_metricPair_grad_basis g σ x hdet hσ.differentiableAt p
    dsimp only [α, αUp]
    calc ∑ n : Index, g x p n * (-(σ x)⁻¹ * normalGradient g σ x n)
        = -(σ x)⁻¹ * ∑ n : Index, g x p n * normalGradient g σ x n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ = -(coordPartial p σ x) / σ x := by rw [hpair]; ring
  -- Covariant derivative of `α`: `∇_p α_q = -σ⁻¹ H_{pq} + α_p α_q`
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
        ntp_coordPartial_neg (analytic_coordPartial_at σ x hσ q).differentiableAt p,
        ntp_coordPartial_inv hσ.differentiableAt hσ0 p]
      dsimp only [α]; field_simp [hσ0]
    rw [hpd]
    unfold normalHessian
    have hsum : (∑ n : Index, Γ x p q n * α x n) =
        -(σ x)⁻¹ * ∑ n : Index, Γ x p q n * coordPartial n σ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by dsimp only [α]; ring
    rw [hsum]; dsimp only [Γ]; ring
  -- Divergence of `αUp`: `∑ m, (∂_m α^m + ∑ n, Γ^m_{mn} α^n) = -σ⁻¹ Δσ + |α|²`
  have hdivα : (∑ m : Index, (coordPartial m (fun y => αUp y m) x + ∑ n : Index, Γ x m n m * αUp x n)) =
      -(σ x)⁻¹ * normalLaplacian g σ x + normα := by
    have hμA := fun m => ntp_analyticAt_normalGradient g σ x hg hdet hσ m
    have hμ_diff : DifferentiableAt ℂ (normalGradient g σ) x := (AnalyticAt.pi hμA).differentiableAt
    have hpd : ∀ m : Index, coordPartial m (fun y => αUp y m) x =
        ((σ x)⁻¹) ^ 2 * coordPartial m σ x * normalGradient g σ x m -
        (σ x)⁻¹ * coordPartial m (fun y => normalGradient g σ y m) x := by
      intro m
      dsimp only [αUp]
      have hσinv : DifferentiableAt ℂ (fun y => (σ y)⁻¹) x := hσ.differentiableAt.inv hσ0
      rw [coordPartial_mul (fun y => -(σ y)⁻¹) (fun y => normalGradient g σ y m) x
        hσinv.fun_neg (hμA m).differentiableAt m,
        ntp_coordPartial_neg hσinv m,
        ntp_coordPartial_inv hσ.differentiableAt hσ0 m]
      field_simp [hσ0]; ring
    simp_rw [hpd]
    have hlap : normalLaplacian g σ x = ∑ m : Index,
        (coordPartial m (fun y => normalGradient g σ y m) x +
          ∑ n : Index, Γ x m n m * normalGradient g σ x n) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      change fderiv ℂ (normalGradient g σ) x (Pi.single m 1) m +
        christoffelAction g x (Pi.single m 1) (normalGradient g σ x) m = _
      rw [← coordPartial_component (normalGradient g σ) x hμ_diff m m]
      congr 1; unfold christoffelAction
      rw [Finset.sum_eq_single m]
      · simp [Γ]
      · intro r _ hrm; simp [Pi.single_eq_of_ne hrm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hsum1 : (∑ m : Index, ((σ x)⁻¹) ^ 2 * coordPartial m σ x * normalGradient g σ x m) = normα := by
      rw [← hα_pair]
      refine Finset.sum_congr rfl fun m _ => by dsimp only [α, αUp]; ring
    have hsum2 : (∑ m : Index, ∑ n : Index, Γ x m n m * αUp x n) =
        -(σ x)⁻¹ * ∑ m : Index, ∑ n : Index, Γ x m n m * normalGradient g σ x n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [αUp]; ring
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum1, hsum2, hlap, Finset.sum_add_distrib]; ring
  -- Trace of `D`: `∑ m, D y m p m = 4 * α y p` near `x`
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
      have := ntp_card_index
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
      exact this
    have h1 : (∑ m : Index, (if m = p then (1 : ℂ) else 0) * α y m) = α y p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hrp; simp [hrp]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    have h2 : (∑ m : Index, g y m p * αUp y m) = α y p := by
      have hpair := ntp_metricPair_grad_basis g σ y hyd hyσ.differentiableAt p
      calc ∑ m : Index, g y m p * αUp y m
          = -(σ y)⁻¹ * ∑ m : Index, g y p m * normalGradient g σ y m := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by rw [hsy m p]; dsimp only [αUp]; ring
        _ = α y p := by rw [hpair]; dsimp only [α]; ring
    rw [h1, h2]
    change (Fintype.card Index : ℂ) * α y p + α y p - α y p = 4 * α y p
    rw [h4]; ring
  -- Part 1: `∑ m, ∇_m D^m_{bc} = ∇_b α_c + ∇_c α_b - g_{bc} (∇_m α^m)`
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
        ntp_coordPartial_const_mul _ (hαA c).differentiableAt m,
        ntp_coordPartial_const_mul _ (hαA b).differentiableAt m,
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
        rw [ntp_metric_compat g x hdet hsym m b c, add_mul, Finset.sum_mul, Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
    have halg := ntp_conformal_ricci_part1_alg (g x) (Γ x) (α x) (αUp x) b c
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
  -- Part 2: `∑ m, ∇_b D^m_{mc} = 4 ∇_b α_c`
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
        ntp_coordPartial_const_mul 4 (hαA c).differentiableAt b]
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
  -- Part 3: Quadratic term via factored abstract algebra lemma
  have hPart3 : (∑ m : Index, ∑ n : Index, (D x m n m * D x b c n - D x b n m * D x m c n)) =
      2 * (α x b * α x c) - 2 * g x b c * normα :=
    ntp_conformal_ricci_quad (g x) (α x) (αUp x) normα hgsy hα_pair hα_low b c
  rw [hPart1, hPart2, hPart3] at hRic_diff
  dsimp only [normα] at hRic_diff
  linear_combination hRic_diff

/-- Exact conformal Schouten transformation formula (Proposition 5.4, eq. (30'')):
`P^{σ⁻² g}_{bc} = P^g_{bc} + σ⁻¹ ∇_b ∇_c σ - (1/2) σ⁻² |∇σ|² g_{bc}`. -/
private theorem conformal_schouten_formula (g : MetricField) (σ : Point → ℂ) (x : Point)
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
    rw [ntp_inv_smul hω0 hdet, inv_pow, inv_inv]
  have hscal_p : WaveMetricGeometry.scalarCurvature g_phys (ordinaryMetricInverse g_phys) x =
      σ x ^ 2 * WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) x +
      6 * σ x * normalLaplacian g σ x -
      12 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) := by
    unfold WaveMetricGeometry.scalarCurvature
    have hric_p : ∀ p q : Index, generationRicci g_phys x p q =
        generationRicci g x p q +
        2 * (σ x)⁻¹ * normalHessian g σ x p q +
        ((σ x)⁻¹ * normalLaplacian g σ x -
          3 * ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) *
          g x p q := fun p q => conformal_ricci_formula g σ x hg hdet hsym hσ hσ0 p q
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
      rw [normalLaplacian_eq_trace_hessian g σ x hg hdet hsym hσ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by field_simp [hσ0]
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
              Finset.sum_congr rfl fun p _ => ntp_inv_mul_entry hdet p p
          _ = 4 := by simp only [Matrix.one_apply_eq]; exact ntp_card_index
      calc _ = σ x ^ 2 * ((σ x)⁻¹ * normalLaplacian g σ x -
              3 * ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) *
              (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * g x p q) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = _ := by rw [htr]; field_simp [hσ0]; ring
    unfold WaveMetricGeometry.scalarCurvature at hs1
    rw [hs1, hs2, hs3]; ring
  have hric_p : generationRicci g_phys x b c =
      generationRicci g x b c +
      2 * (σ x)⁻¹ * normalHessian g σ x b c +
      ((σ x)⁻¹ * normalLaplacian g σ x -
        3 * ((σ x)⁻¹) ^ 2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) *
        g x b c := conformal_ricci_formula g σ x hg hdet hsym hσ hσ0 b c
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

/-- Exact identity relating the trace-free Schouten tensor of `g_phys = σ⁻² g` to the
trace-free Hessian-Schouten operator on `(g, σ)`:
`generationTraceFreeSchouten (σ⁻² g) x b c = σ(x)⁻¹ * normalTraceFreeHessianSchouten g σ x b c`. -/
private theorem conformal_traceFreeSchouten_eq (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hσ : AnalyticAt ℂ σ x) (hσ0 : σ x ≠ 0) (b c : Index) :
    generationTraceFreeSchouten (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      (σ x)⁻¹ * normalTraceFreeHessianSchouten g σ x b c := by
  set g_phys := normalRescaledMetric g (fun y => (σ y)⁻¹)
  have hω0 : ((σ x)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hσ0)
  have hdet_p : (g_phys x).det ≠ 0 := ntp_det_smul_ne_zero hω0 hdet
  have hsym_p : ∀ i j, g_phys x i j = g_phys x j i := fun i j => by
    change ((σ x)⁻¹) ^ 2 * g x i j = ((σ x)⁻¹) ^ 2 * g x j i
    rw [hsym.self_of_nhds i j]
  rw [generationTraceFreeSchouten_eq_normalSchouten g_phys x hdet_p hsym_p b c]
  have hP_p : ∀ p q : Index, normalSchouten g_phys x p q =
      normalSchouten g x p q + (σ x)⁻¹ * normalHessian g σ x p q -
        (1 / 2 : ℂ) * ((σ x)⁻¹) ^ 2 *
          metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) * g x p q :=
    fun p q => conformal_schouten_formula g σ x hg hdet hsym hσ hσ0 p q
  have hinv_p : (g_phys x)⁻¹ = (σ x ^ 2) • (g x)⁻¹ := by
    change (((σ x)⁻¹) ^ 2 • g x)⁻¹ = _
    rw [ntp_inv_smul hω0 hdet, inv_pow, inv_inv]
  have hJ_p : normalSchoutenTrace g_phys x =
      σ x ^ 2 * normalSchoutenTrace g x + σ x * normalLaplacian g σ x -
      2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) := by
    unfold normalSchoutenTrace normalSchoutenSharp
    simp only [Matrix.mul_apply, hinv_p, Matrix.smul_apply, smul_eq_mul, hP_p]
    have htr : (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * g x q p) = 4 := by
      simp_rw [ntp_inv_mul_entry hdet, Matrix.one_apply, ite_true]
      exact ntp_card_index
    have his := ntp_inv_symm hsym.self_of_nhds
    have hhess_tr : (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * normalHessian g σ x q p) =
        normalLaplacian g σ x := by
      rw [normalLaplacian_eq_trace_hessian g σ x hg hdet hsym hσ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [his p q]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ p : Index, ∑ q : Index, σ x ^ 2 * (g x)⁻¹ p q * normalSchouten g x q p) =
        σ x ^ 2 * normalSchoutenTrace g x := by
      unfold normalSchoutenTrace normalSchoutenSharp
      simp only [Matrix.mul_apply]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have hs2 : (∑ p : Index, ∑ q : Index,
          σ x ^ 2 * (g x)⁻¹ p q * ((σ x)⁻¹ * normalHessian g σ x q p)) =
        σ x * normalLaplacian g σ x := by
      rw [← hhess_tr, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by field_simp [hσ0]
    have hs3 : (∑ p : Index, ∑ q : Index,
          σ x ^ 2 * (g x)⁻¹ p q * ((1 / 2 : ℂ) * ((σ x)⁻¹) ^ 2 *
            metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) * g x q p)) =
        2 * metricPair (g x) (normalGradient g σ x) (normalGradient g σ x) := by
      calc _ = σ x ^ 2 * ((1 / 2 : ℂ) * ((σ x)⁻¹) ^ 2 *
              metricPair (g x) (normalGradient g σ x) (normalGradient g σ x)) *
              (∑ p : Index, ∑ q : Index, (g x)⁻¹ p q * g x q p) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = _ := by rw [htr]; field_simp [hσ0]; ring
    unfold normalSchoutenTrace normalSchoutenSharp at hs1
    simp only [Matrix.mul_apply] at hs1
    rw [hs1, hs2, hs3]
  rw [hP_p b c, hJ_p]
  change _ - _ * (((σ x)⁻¹) ^ 2 * g x b c) = _
  unfold normalTraceFreeHessianSchouten
  field_simp [hσ0]; ring

/-- Exact Proposition 5.4 Einstein conclusion (eq. (30'')):
if `(∇²σ + Pσ)_0 = 0` at `x` with `σ x ≠ 0`, then WITHOUT dividing by `λ_σ`,
`P^{σ⁻² g} = (λ_σ / 6) (σ⁻² g)` and `Ric(σ⁻² g) = λ_σ (σ⁻² g)`. -/
private theorem conformal_einstein_of_prolongation (g : MetricField) (σ : Point → ℂ) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i)
    (hσ : AnalyticAt ℂ σ x) (hσ0 : σ x ≠ 0)
    (htf : ∀ a b : Index, normalTraceFreeHessianSchouten g σ x a b = 0) (b c : Index) :
    normalSchouten (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      (normalProlongationLambda g σ x / 6) * normalRescaledMetric g (fun y => (σ y)⁻¹) x b c ∧
    generationRicci (normalRescaledMetric g (fun y => (σ y)⁻¹)) x b c =
      normalProlongationLambda g σ x * normalRescaledMetric g (fun y => (σ y)⁻¹) x b c := by
  set g_phys := normalRescaledMetric g (fun y => (σ y)⁻¹)
  have hP_p : normalSchouten g_phys x b c = (normalProlongationLambda g σ x / 6) * g_phys x b c := by
    rw [conformal_schouten_formula g σ x hg hdet hsym hσ hσ0 b c]
    have h0 := htf b c
    unfold normalTraceFreeHessianSchouten at h0
    have hH : normalHessian g σ x b c =
        -normalSchouten g x b c * σ x + ((normalLaplacian g σ x + normalSchoutenTrace g x * σ x) / 4) * g x b c := by
      linear_combination h0
    rw [hH]
    change _ = _ * (((σ x)⁻¹) ^ 2 * g x b c)
    unfold normalProlongationLambda normalProlongationRho
    field_simp [hσ0]; ring
  refine ⟨hP_p, ?_⟩
  have hω0 : ((σ x)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hσ0)
  have hdet_p : (g_phys x).det ≠ 0 := ntp_det_smul_ne_zero hω0 hdet
  have hsym_p : ∀ i j, g_phys x i j = g_phys x j i := fun i j => by
    change ((σ x)⁻¹) ^ 2 * g x i j = ((σ x)⁻¹) ^ 2 * g x j i
    rw [hsym.self_of_nhds i j]
  rw [generationRicci_eq_normalSchouten g_phys x hdet_p hsym_p b c, hP_p]
  have hJ_p : normalSchoutenTrace g_phys x = (2 / 3 : ℂ) * normalProlongationLambda g σ x := by
    have hP_all : ∀ p q : Index,
        normalSchouten g_phys x p q = (normalProlongationLambda g σ x / 6) * g_phys x p q := by
      intro p q
      rw [conformal_schouten_formula g σ x hg hdet hsym hσ hσ0 p q]
      have h0 := htf p q
      unfold normalTraceFreeHessianSchouten at h0
      have hH : normalHessian g σ x p q =
          -normalSchouten g x p q * σ x + ((normalLaplacian g σ x + normalSchoutenTrace g x * σ x) / 4) * g x p q := by
        linear_combination h0
      rw [hH]
      change _ = _ * (((σ x)⁻¹) ^ 2 * g x p q)
      unfold normalProlongationLambda normalProlongationRho
      field_simp [hσ0]; ring
    unfold normalSchoutenTrace normalSchoutenSharp
    simp only [Matrix.mul_apply, hP_all]
    have htr : (∑ p : Index, ∑ q : Index, (g_phys x)⁻¹ p q * g_phys x q p) = 4 := by
      simp_rw [ntp_inv_mul_entry hdet_p, Matrix.one_apply, ite_true]
      exact ntp_card_index
    calc ∑ p : Index, ∑ q : Index, (g_phys x)⁻¹ p q * ((normalProlongationLambda g σ x / 6) * g_phys x q p)
        = (normalProlongationLambda g σ x / 6) * ∑ p : Index, ∑ q : Index, (g_phys x)⁻¹ p q * g_phys x q p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ = (2 / 3 : ℂ) * normalProlongationLambda g σ x := by rw [htr]; ring
  rw [hJ_p]; ring

/-! ### Section 4: Modulo-`ε^(N+1)` Jet Version of Proposition 5.4 for Analytic Families -/

private theorem ntp_param_coordPartial_analyticAt {F : ℂ × Point → ℂ} {p₀ : ℂ × Point}
    (hF : AnalyticAt ℂ F p₀) (a : Index) :
    AnalyticAt ℂ (fun p : ℂ × Point => coordPartial a (fun y => F (p.1, y)) p.2) p₀ := by
  let ev : (ℂ × Point →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a (1 : ℂ) : Point))
  have hlin : AnalyticAt ℂ (fun p : ℂ × Point => fderiv ℂ F p ((0 : ℂ), Pi.single a (1 : ℂ))) p₀ :=
    AnalyticAt.comp (g := ev) (f := fderiv ℂ F) (ev.analyticAt _) hF.fderiv
  refine hlin.congr ?_
  filter_upwards [hF.eventually_analyticAt] with p hp
  have hcomp : HasFDerivAt (fun y => F (p.1, y))
      ((fderiv ℂ F p).comp ((0 : Point →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ Point))) p.2 :=
    hp.differentiableAt.hasFDerivAt.comp p.2 ((hasFDerivAt_const (𝕜 := ℂ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [coordPartial_eq_fderiv _ p.2 hcomp.differentiableAt a, hcomp.fderiv]
  rfl

private theorem ntp_slice_eps {F : ℂ × Point → ℂ} {x : Point} (hF : AnalyticAt ℂ F (0, x)) :
    AnalyticAt ℂ (fun ε => F (ε, x)) 0 :=
  AnalyticAt.comp (g := F) (f := fun ε : ℂ => (ε, x)) hF (analyticAt_id.prod analyticAt_const)

private theorem ntp_slice_space {F : ℂ × Point → ℂ} {ε : ℂ} {x : Point} (hF : AnalyticAt ℂ F (ε, x)) :
    AnalyticAt ℂ (fun y => F (ε, y)) x :=
  AnalyticAt.comp (g := F) (f := fun y : Point => (ε, y)) hF (analyticAt_const.prod analyticAt_id)

/-- Modulo-`ε^(N+1)` jet version of Proposition 5.4: for an analytic family `(g ε, σ ε)` on
`ball (0 : MPt) r` (flat at `ε = 0`, symmetric nearby), vanishing of the trace-free Hessian-Schouten
tensor modulo `ε^(N+1)` implies:
1. `normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v ≡ 0 (mod ε^(N+1))`;
2. `normalProlongationLambda (g ε) (σ ε) x ≡ normalProlongationLambda (g ε) (σ ε) 0 (mod ε^(N+1))`;
3. `generationRicci (σ⁻² g) x a b ≡ λ_σ(0) * (σ⁻² g) x a b (mod ε^(N+1))`;
4. `normalTractorScaleChange (g ε) (σ ε)⁻¹ x (I_σ x) ≡ trI (λ_σ(0)) (mod ε^(N+1))`. -/
private theorem normalProlongation_jet_of_traceFree [ProlongHyp T_5_ft13_linearized_curvature_v1] [ProlongHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {r : ℝ} (hr : 0 < r)
    (g : ℂ → MetricField) (σ : ℂ → Point → ℂ)
    (hgA : ∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x))
    (hg0 : ∀ x ∈ ball (0 : MPt) r, g 0 x = FixedTangent.metric)
    (hgsym : ∀ x ∈ ball (0 : MPt) r, ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), ∀ a b : Index,
      g p.1 p.2 a b = g p.1 p.2 b a)
    (hσA : ∀ x ∈ ball (0 : MPt) r, AnalyticAt ℂ (fun p : ℂ × MPt => σ p.1 p.2) (0, x))
    (hσ0 : ∀ x ∈ ball (0 : MPt) r, σ 0 x ≠ 0)
    (htf : ∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => normalTraceFreeHessianSchouten (g ε) (σ ε) x a b) = 0) :
    let g_phys : ℂ → MetricField := fun ε => normalRescaledMetric (g ε) (fun y => (σ ε y)⁻¹)
    (∀ x ∈ ball (0 : MPt) r, ∀ v : Point, ∀ q : Fin 6,
      jetTrunc N (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v q) = 0) ∧
    (∀ x ∈ ball (0 : MPt) r,
      jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) x) =
        jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) 0)) ∧
    (∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      jetTrunc N (fun ε => generationRicci (g_phys ε) x a b) =
        jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) 0 * g_phys ε x a b)) ∧
    (∀ x ∈ ball (0 : MPt) r, ∀ q : Fin 6,
      jetTrunc N (fun ε => normalTractorScaleChange (g ε) (fun y => (σ ε y)⁻¹) x
          (normalProlongationI (g ε) (σ ε) x) q) =
        jetTrunc N (fun ε => trI (normalProlongationLambda (g ε) (σ ε) 0) q)) := by
  intro g_phys
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hdet0 : ∀ x ∈ ball (0 : MPt) r, (g 0 x).det ≠ 0 := fun x hx => by
    rw [hg0 x hx]
    have hη : FixedTangent.metric.det ≠ 0 := by
      have h1 : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
        ext ⟨a1, a2⟩ ⟨b1, b2⟩
        fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
          simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
            FixedTangent.metric, FixedTangent.metricInverse, FixedTangent.epsilonLower,
            FixedTangent.epsilonUpper]
      intro h0
      have hd := congrArg Matrix.det h1
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
      exact zero_ne_one hd
    exact hη
  -- Joint analyticity of inverse metric, connection, curvature, Schouten, gradient, Hessian, Laplacian, `ρ`, `W`, `λ`
  have hginvA : ∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => (g p.1 p.2)⁻¹ a b) (0, x) := fun x hx a b =>
    AnalyticMatrixInverse.analyticAt_inverse_component (fun p : ℂ × MPt => g p.1 p.2)
      (hgA x hx) (hdet0 x hx) a b
  have hconnA : ∀ x ∈ ball (0 : MPt) r, ∀ a b m : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => connection (g p.1) (ordinaryMetricInverse (g p.1)) p.2 a b m) (0, x) := by
    intro x hx a b m
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, metricFirst]
    exact Finset.analyticAt_fun_sum Finset.univ fun n _ =>
      (hginvA x hx m n).fun_mul
        ((((ntp_param_coordPartial_analyticAt (hgA x hx b n) a).fun_add
          (ntp_param_coordPartial_analyticAt (hgA x hx a n) b)).fun_sub
          (ntp_param_coordPartial_analyticAt (hgA x hx a b) n)).div_const)
  have hricA : ∀ x ∈ ball (0 : MPt) r, ∀ b c : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => generationRicci (g p.1) p.2 b c) (0, x) := by
    intro x hx b c
    unfold generationRicci WaveMetricGeometry.ricci curvature raisedCurvature
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun d _ =>
        (hginvA x hx a d).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
          (hgA x hx d m).fun_mul
            (((ntp_param_coordPartial_analyticAt (hconnA x hx b c m) a).fun_sub
              (ntp_param_coordPartial_analyticAt (hconnA x hx a c m) b)).fun_add
              (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
                ((hconnA x hx a n m).fun_mul (hconnA x hx b c n)).fun_sub
                  ((hconnA x hx b n m).fun_mul (hconnA x hx a c n)))))
  have hPA : ∀ x ∈ ball (0 : MPt) r, ∀ b c : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => normalSchouten (g p.1) p.2 b c) (0, x) := by
    intro x hx b c
    have hscal : AnalyticAt ℂ (fun p : ℂ × MPt =>
        WaveMetricGeometry.scalarCurvature (g p.1) (ordinaryMetricInverse (g p.1)) p.2) (0, x) :=
      Finset.analyticAt_fun_sum Finset.univ fun p' _ =>
        Finset.analyticAt_fun_sum Finset.univ fun q' _ =>
          (hginvA x hx p' q').fun_mul (hricA x hx p' q')
    simp only [normalSchouten, Matrix.of_apply, WaveMetricGeometry.schouten]
    exact ((hricA x hx b c).fun_sub ((hscal.div_const).fun_mul (hgA x hx b c))).div_const
  have hJA : ∀ x ∈ ball (0 : MPt) r, AnalyticAt ℂ (fun p : ℂ × MPt => normalSchoutenTrace (g p.1) p.2) (0, x) :=
    fun x hx => Finset.analyticAt_fun_sum Finset.univ fun i _ =>
      Finset.analyticAt_fun_sum Finset.univ fun j _ =>
        (hginvA x hx i j).fun_mul (hPA x hx j i)
  have hμA : ∀ x ∈ ball (0 : MPt) r, ∀ m : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => normalGradient (g p.1) (σ p.1) p.2 m) (0, x) := by
    intro x hx m
    have h1 := Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (hginvA x hx m b).fun_mul (ntp_param_coordPartial_analyticAt (hσA x hx) b)
    refine h1.congr ?_
    filter_upwards [(hσA x hx).eventually_analyticAt] with p hp
    exact (ntp_normalGradient_eq (g p.1) (σ p.1) p.2 (ntp_slice_space hp).differentiableAt m).symm
  have hHessA : ∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => normalHessian (g p.1) (σ p.1) p.2 a b) (0, x) := fun x hx a b =>
    (ntp_param_coordPartial_analyticAt (ntp_param_coordPartial_analyticAt (hσA x hx) b) a).fun_sub
      (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
        (hconnA x hx a b m).fun_mul (ntp_param_coordPartial_analyticAt (hσA x hx) m))
  have hLapA : ∀ x ∈ ball (0 : MPt) r,
      AnalyticAt ℂ (fun p : ℂ × MPt => normalLaplacian (g p.1) (σ p.1) p.2) (0, x) := by
    intro x hx
    have h1 := Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      Finset.analyticAt_fun_sum Finset.univ fun b _ =>
        (hginvA x hx a b).fun_mul (hHessA x hx a b)
    refine h1.congr ?_
    have hg_ev : ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), ∀ i j, AnalyticAt ℂ (fun q : ℂ × MPt => g q.1 q.2 i j) p := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (hgA x hx i j).eventually_analyticAt
    have hdet_ev : ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), (g p.1 p.2).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun p : ℂ × MPt => g p.1 p.2) (hgA x hx)).continuousAt.eventually_ne
        (hdet0 x hx)
    filter_upwards [hg_ev, hdet_ev, eventually_eventually_nhds.2 (hgsym x hx),
      (hσA x hx).eventually_analyticAt] with p hp hpd hps hpσ
    have hsym_p : ∀ᶠ y in 𝓝 p.2, ∀ i j, g p.1 y i j = g p.1 y j i :=
      (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => (p.1, y)) p.2).eventually hps
    exact (normalLaplacian_eq_trace_hessian (g p.1) (σ p.1) p.2
      (fun i j => ntp_slice_space (hp i j)) hpd hsym_p (ntp_slice_space hpσ)).symm
  have hρA : ∀ x ∈ ball (0 : MPt) r,
      AnalyticAt ℂ (fun p : ℂ × MPt => normalProlongationRho (g p.1) (σ p.1) p.2) (0, x) := fun x hx =>
    (((hLapA x hx).fun_add ((hJA x hx).fun_mul (hσA x hx))).fun_neg).div_const
  have htfA : ∀ x ∈ ball (0 : MPt) r, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => normalTraceFreeHessianSchouten (g p.1) (σ p.1) p.2 a b) (0, x) :=
    fun x hx a b =>
      ((hHessA x hx a b).fun_add ((hPA x hx a b).fun_mul (hσA x hx))).fun_sub
        ((((hLapA x hx).fun_add ((hJA x hx).fun_mul (hσA x hx))).div_const).fun_mul (hgA x hx a b))
  have hWA : ∀ x ∈ ball (0 : MPt) r, ∀ a m : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt =>
        ∑ b : Index, (g p.1 p.2)⁻¹ m b * normalTraceFreeHessianSchouten (g p.1) (σ p.1) p.2 a b) (0, x) :=
    fun x hx a m => Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (hginvA x hx m b).fun_mul (htfA x hx a b)
  have hlamA : ∀ x ∈ ball (0 : MPt) r,
      AnalyticAt ℂ (fun p : ℂ × MPt => normalProlongationLambda (g p.1) (σ p.1) p.2) (0, x) := by
    intro x hx
    unfold normalProlongationLambda
    exact analyticAt_const.fun_mul (((analyticAt_const.fun_mul (hσA x hx)).fun_mul (hρA x hx)).fun_add
      (Finset.analyticAt_fun_sum Finset.univ fun m _ =>
        (hμA x hx m).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
          (hgA x hx m n).fun_mul (hμA x hx n))))
  -- Helper: small `ε` regularity at any `x ∈ ball 0 r`
  have hev_reg : ∀ x ∈ ball (0 : MPt) r, ∀ᶠ ε in 𝓝 (0 : ℂ),
      (∀ i j, AnalyticAt ℂ (fun y => g ε y i j) x) ∧ (g ε x).det ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, ∀ i j, g ε y i j = g ε y j i) ∧
      AnalyticAt ℂ (σ ε) x ∧ σ ε x ≠ 0 := by
    intro x hx
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun q : ℂ × MPt => g q.1 q.2 i j) (ε, x) := by
      rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; intro j
      exact (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
        (hgA x hx i j).eventually_analyticAt
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℂ), (g ε x).det ≠ 0 :=
      (AnalyticMatrixInverse.analyticAt_det (fun ε => g ε x)
        (fun i j => ntp_slice_eps (hgA x hx i j))).continuousAt.eventually_ne (hdet0 x hx)
    have h3 : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ q : ℂ × MPt in 𝓝 (ε, x), ∀ i j, g q.1 q.2 i j = g q.1 q.2 j i :=
      (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
        (eventually_eventually_nhds.2 (hgsym x hx))
    have h4 : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun q : ℂ × MPt => σ q.1 q.2) (ε, x) :=
      (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
        (hσA x hx).eventually_analyticAt
    have h5 : ∀ᶠ ε in 𝓝 (0 : ℂ), σ ε x ≠ 0 :=
      (ntp_slice_eps (hσA x hx)).continuousAt.eventually_ne (hσ0 x hx)
    filter_upwards [h1, h2, h3, h4, h5] with ε h1ε h2ε h3ε h4ε h5ε
    refine ⟨fun i j => ntp_slice_space (h1ε i j), h2ε, ?_, ntp_slice_space h4ε, h5ε⟩
    exact (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun y : MPt => (ε, y)) x).eventually h3ε
  -- Step 1: `W ≡ 0` and `∂_m W ≡ 0` on `ball 0 r` → slot 5 vanishes modulo `ε^(N+1)`
  have hW_zero : ∀ x ∈ ball (0 : MPt) r, ∀ a m : Index,
      jetTrunc N (fun ε => ∑ b : Index, (g ε x)⁻¹ m b *
        normalTraceFreeHessianSchouten (g ε) (σ ε) x a b) = 0 := by
    intro x hx a m
    rw [hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _
      (fun b _ => (ntp_slice_eps (hginvA x hx m b)).fun_mul (ntp_slice_eps (htfA x hx a b)))]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hJC.1.2.2.2.2.2.2.1 N (ntp_slice_eps (hginvA x hx m b)) (ntp_slice_eps (htfA x hx a b)),
      htf x hx a b, mul_zero]
  have hslot5_basis : ∀ x ∈ ball (0 : MPt) r, ∀ a : Index,
      jetTrunc N (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) = 0 := by
    intro x hx a
    have hpdW : ∀ m : Index, jetTrunc N (fun ε =>
        coordPartial m (fun y => ∑ b : Index, (g ε y)⁻¹ m b *
          normalTraceFreeHessianSchouten (g ε) (σ ε) y a b) x) = 0 := by
      intro m
      have hfd := (hJC.2.1.2.2.2.2.2.2.1 N
        (fun p : ℂ × MPt => ∑ b : Index, (g p.1 p.2)⁻¹ m b *
          normalTraceFreeHessianSchouten (g p.1) (σ p.1) p.2 a b)
        x (hWA x hx a m)
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => hW_zero y hy a m)
        (Pi.single m 1)).self_of_nhds
      rw [← hfd]
      refine hJC.1.2.1 N ?_
      have hevW := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => x) 0)).eventually
        (hWA x hx a m).eventually_analyticAt
      filter_upwards [hevW] with ε hεW
      have hcomp : HasFDerivAt (fun y => ∑ b : Index, (g ε y)⁻¹ m b *
            normalTraceFreeHessianSchouten (g ε) (σ ε) y a b)
          ((fderiv ℂ (fun p : ℂ × MPt => ∑ b : Index, (g p.1 p.2)⁻¹ m b *
              normalTraceFreeHessianSchouten (g p.1) (σ p.1) p.2 a b) (ε, x)).comp
            ((0 : Point →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ Point))) x :=
        hεW.differentiableAt.hasFDerivAt.comp x
          ((hasFDerivAt_const (𝕜 := ℂ) ε x).prodMk (hasFDerivAt_id x))
      rw [coordPartial_eq_fderiv _ x hcomp.differentiableAt m, hcomp.fderiv]
      rfl
    have hdiv_ev : (fun ε => -3 * normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => ∑ m : Index,
          (coordPartial m (fun y => ∑ b : Index, (g ε y)⁻¹ m b *
              normalTraceFreeHessianSchouten (g ε) (σ ε) y a b) x +
            (∑ n : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x m n m *
              ∑ b : Index, (g ε x)⁻¹ n b * normalTraceFreeHessianSchouten (g ε) (σ ε) x a b) -
            (∑ n : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x m a n *
              ∑ b : Index, (g ε x)⁻¹ m b * normalTraceFreeHessianSchouten (g ε) (σ ε) x n b)) :=
      (hev_reg x hx).mono fun ε ⟨h1, h2, h3, h4, _⟩ =>
        (normalProlongation_slot5_offshell (g ε) (σ ε) x h1 h2 h3 h4 a).symm
    have h5A : AnalyticAt ℂ (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) 0 := by
      have hev5 : (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => coordPartial a (normalProlongationRho (g ε) (σ ε)) x -
            metricPair (normalSchouten (g ε) x) (Pi.single a 1) (normalGradient (g ε) (σ ε) x) :=
        (hev_reg x hx).mono fun ε ⟨h1, h2, h3, h4, _⟩ => by
          unfold normalTractorD normalProlongationI
          simp only [ntp_trVec_five, ntp_trMu_trVec]
          rw [coordPartial_eq_fderiv _ x (ntp_analyticAt_prolongationRho (g ε) (σ ε) x h1 h2 h3 h4).differentiableAt a]
      have hpa : AnalyticAt ℂ (fun ε => coordPartial a (normalProlongationRho (g ε) (σ ε)) x) 0 :=
        ntp_slice_eps (ntp_param_coordPartial_analyticAt (hρA x hx) a)
      have hmp : AnalyticAt ℂ (fun ε => metricPair (normalSchouten (g ε) x) (Pi.single a 1) (normalGradient (g ε) (σ ε) x)) 0 :=
        Finset.analyticAt_fun_sum Finset.univ fun p' _ =>
          analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun q' _ =>
            (ntp_slice_eps (hPA x hx p' q')).fun_mul (ntp_slice_eps (hμA x hx q')))
      exact (hpa.fun_sub hmp).congr hev5.symm
    have hdiv0 : jetTrunc N (fun ε => -3 * normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) = 0 := by
      rw [hJC.1.2.1 N hdiv_ev]
      have htA : ∀ m : Index, AnalyticAt ℂ (fun ε =>
          coordPartial m (fun y => ∑ b : Index, (g ε y)⁻¹ m b *
              normalTraceFreeHessianSchouten (g ε) (σ ε) y a b) x +
            (∑ n : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x m n m *
              ∑ b : Index, (g ε x)⁻¹ n b * normalTraceFreeHessianSchouten (g ε) (σ ε) x a b) -
            (∑ n : Index, connection (g ε) (ordinaryMetricInverse (g ε)) x m a n *
              ∑ b : Index, (g ε x)⁻¹ m b * normalTraceFreeHessianSchouten (g ε) (σ ε) x n b)) 0 := fun m =>
        ((ntp_slice_eps (ntp_param_coordPartial_analyticAt (hWA x hx a m) m)).fun_add
          (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
            (ntp_slice_eps (hconnA x hx m n m)).fun_mul (ntp_slice_eps (hWA x hx a n)))).fun_sub
          (Finset.analyticAt_fun_sum Finset.univ fun n _ =>
            (ntp_slice_eps (hconnA x hx m a n)).fun_mul (ntp_slice_eps (hWA x hx n m)))
      rw [hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun m _ => htA m)]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hA1 := ntp_slice_eps (ntp_param_coordPartial_analyticAt (hWA x hx a m) m)
      have hA2 := Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (ntp_slice_eps (hconnA x hx m n m)).fun_mul (ntp_slice_eps (hWA x hx a n))
      have hA3 := Finset.analyticAt_fun_sum Finset.univ fun n _ =>
        (ntp_slice_eps (hconnA x hx m a n)).fun_mul (ntp_slice_eps (hWA x hx n m))
      rw [hJC.1.2.2.2.2.2.2.2.2.1 N (hA1.fun_add hA2) hA3,
        hJC.1.2.2.2.2.2.1 N hA1 hA2, hpdW m,
        hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun n _ =>
          (ntp_slice_eps (hconnA x hx m n m)).fun_mul (ntp_slice_eps (hWA x hx a n))),
        hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun n _ =>
          (ntp_slice_eps (hconnA x hx m a n)).fun_mul (ntp_slice_eps (hWA x hx n m)))]
      have hz2 : (∑ n : Index, jetTrunc N (fun ε => connection (g ε) (ordinaryMetricInverse (g ε)) x m n m *
          ∑ b : Index, (g ε x)⁻¹ n b * normalTraceFreeHessianSchouten (g ε) (σ ε) x a b)) = 0 :=
        Finset.sum_eq_zero fun n _ => by
          rw [hJC.1.2.2.2.2.2.2.1 N (ntp_slice_eps (hconnA x hx m n m)) (ntp_slice_eps (hWA x hx a n)),
            hW_zero x hx a n, mul_zero]
      have hz3 : (∑ n : Index, jetTrunc N (fun ε => connection (g ε) (ordinaryMetricInverse (g ε)) x m a n *
          ∑ b : Index, (g ε x)⁻¹ m b * normalTraceFreeHessianSchouten (g ε) (σ ε) x n b)) = 0 :=
        Finset.sum_eq_zero fun n _ => by
          rw [hJC.1.2.2.2.2.2.2.1 N (ntp_slice_eps (hconnA x hx m a n)) (ntp_slice_eps (hWA x hx n m)),
            hW_zero x hx n m, mul_zero]
      rw [hz2, hz3]; ring
    rw [hJC.1.2.2.2.2.2.2.1 N analyticAt_const h5A, hJC.1.2.2.1 N (-3 : ℂ)] at hdiv0
    have hmul := congrArg (fun u => algebraMap ℂ (JetAlgebra N) (-(1 / 3 : ℂ)) * u) hdiv0
    have h1 : algebraMap ℂ (JetAlgebra N) (-(1 / 3 : ℂ)) * algebraMap ℂ (JetAlgebra N) (-3 : ℂ) = 1 := by
      rw [← map_mul]; norm_num
    rw [← mul_assoc, h1, one_mul, mul_zero] at hmul
    exact hmul
  -- Step 2: `∂_a λ_σ ≡ 0` on `ball 0 r` → `λ_σ(x) ≡ λ_σ(0)` on `ball 0 r`
  have hlam_const : ∀ x ∈ ball (0 : MPt) r,
      jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) x) =
        jetTrunc N (fun ε => normalProlongationLambda (g ε) (σ ε) 0) := by
    have hpd_lam : ∀ x ∈ ball (0 : MPt) r, ∀ a : Index,
        jetTrunc N (fun ε => coordPartial a (normalProlongationLambda (g ε) (σ ε)) x) = 0 := by
      intro x hx a
      have hev : (fun ε => coordPartial a (normalProlongationLambda (g ε) (σ ε)) x) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => -6 * (σ ε x * normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5 +
            ∑ b : Index, normalTraceFreeHessianSchouten (g ε) (σ ε) x a b * normalGradient (g ε) (σ ε) x b) :=
        (hev_reg x hx).mono fun ε ⟨h1, h2, h3, h4, _⟩ =>
          normalProlongationLambda_partial_offshell (g ε) (σ ε) x h1 h2 h3 h4 a
      have h5A : AnalyticAt ℂ (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) 0 := by
        have hev5 : (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => coordPartial a (normalProlongationRho (g ε) (σ ε)) x -
              metricPair (normalSchouten (g ε) x) (Pi.single a 1) (normalGradient (g ε) (σ ε) x) :=
          (hev_reg x hx).mono fun ε ⟨h1, h2, h3, h4, _⟩ => by
            unfold normalTractorD normalProlongationI
            simp only [ntp_trVec_five, ntp_trMu_trVec]
            rw [coordPartial_eq_fderiv _ x (ntp_analyticAt_prolongationRho (g ε) (σ ε) x h1 h2 h3 h4).differentiableAt a]
        exact ((ntp_slice_eps (ntp_param_coordPartial_analyticAt (hρA x hx) a)).fun_sub
          (Finset.analyticAt_fun_sum Finset.univ fun p' _ =>
            analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun q' _ =>
              (ntp_slice_eps (hPA x hx p' q')).fun_mul (ntp_slice_eps (hμA x hx q'))))).congr hev5.symm
      have hsA : AnalyticAt ℂ (fun ε => ∑ b : Index,
          normalTraceFreeHessianSchouten (g ε) (σ ε) x a b * normalGradient (g ε) (σ ε) x b) 0 :=
        Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          (ntp_slice_eps (htfA x hx a b)).fun_mul (ntp_slice_eps (hμA x hx b))
      rw [hJC.1.2.1 N hev,
        hJC.1.2.2.2.2.2.2.1 N analyticAt_const (((ntp_slice_eps (hσA x hx)).fun_mul h5A).fun_add hsA),
        hJC.1.2.2.2.2.2.1 N ((ntp_slice_eps (hσA x hx)).fun_mul h5A) hsA,
        hJC.1.2.2.2.2.2.2.1 N (ntp_slice_eps (hσA x hx)) h5A, hslot5_basis x hx a, mul_zero,
        hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun b _ =>
          (ntp_slice_eps (htfA x hx a b)).fun_mul (ntp_slice_eps (hμA x hx b)))]
      have hs0 : (∑ b : Index, jetTrunc N (fun ε =>
          normalTraceFreeHessianSchouten (g ε) (σ ε) x a b * normalGradient (g ε) (σ ε) x b)) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          rw [hJC.1.2.2.2.2.2.2.1 N (ntp_slice_eps (htfA x hx a b)) (ntp_slice_eps (hμA x hx b)),
            htf x hx a b, zero_mul]
      rw [hs0, add_zero, mul_zero]
    -- Integrate along `t ↦ t • x` on `ball (0 : ℂ) 1.5` (wait: `t ∈ ball 0 ρ` where `ρ = 1 + δ` or `r / ‖x‖`!)
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; rfl
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hx
      let R : ℝ := r / ‖x‖
      have h1R : 1 < R := (one_lt_div hxn).2 hxr
      have h0R : 0 < R := zero_lt_one.trans h1R
      have htx : ∀ t ∈ ball (0 : ℂ) R, t • x ∈ ball (0 : MPt) r := fun t ht => by
        rw [mem_ball_zero_iff, norm_smul]
        calc ‖t‖ * ‖x‖ < R * ‖x‖ := mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 ht) hxn
          _ = r := div_mul_cancel₀ r hxn.ne'
      let F : ℂ → ℂ → ℂ := fun ε t => normalProlongationLambda (g ε) (σ ε) (t • x) -
        normalProlongationLambda (g ε) (σ ε) 0
      have hFA : ∀ t ∈ ball (0 : ℂ) R, AnalyticAt ℂ (fun p : ℂ × ℂ => F p.1 p.2) (0, t) := fun t ht =>
        (AnalyticAt.comp (g := fun q : ℂ × MPt => normalProlongationLambda (g q.1) (σ q.1) q.2)
          (f := fun p : ℂ × ℂ => (p.1, p.2 • x))
          (hlamA (t • x) (htx t ht)) (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const))).fun_sub
          (AnalyticAt.comp (g := fun ε => normalProlongationLambda (g ε) (σ ε) 0)
            (f := Prod.fst) (ntp_slice_eps (hlamA 0 (mem_ball_self hr))) analyticAt_fst)
      have hF0 : jetTrunc N (fun ε => F ε 0) = 0 := by
        simp only [F, zero_smul, sub_self]
        exact hJC.1.2.2.2.1 N
      have hFd : ∀ t ∈ ball (0 : ℂ) R, jetTrunc N (fun ε => deriv (F ε) t) = 0 := by
        intro t ht
        have hev_d : (fun ε => deriv (F ε) t) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => ∑ a : Index, x a * coordPartial a (normalProlongationLambda (g ε) (σ ε)) (t • x) := by
          have hevL := (continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => t • x) 0)).eventually
            (hlamA (t • x) (htx t ht)).eventually_analyticAt
          filter_upwards [hevL] with ε hεL
          have hl_diff : DifferentiableAt ℂ (normalProlongationLambda (g ε) (σ ε)) (t • x) :=
            (ntp_slice_space hεL).differentiableAt
          have hline : HasDerivAt (fun s : ℂ => s • x) x t := by
            simpa using (hasDerivAt_id t).smul_const x
          have hcomp : HasDerivAt (fun s : ℂ => normalProlongationLambda (g ε) (σ ε) (s • x))
              (fderiv ℂ (normalProlongationLambda (g ε) (σ ε)) (t • x) x) t := by
            simpa only [Function.comp_def] using hl_diff.hasFDerivAt.comp_hasDerivAt t hline
          have hsub : HasDerivAt (F ε) (fderiv ℂ (normalProlongationLambda (g ε) (σ ε)) (t • x) x) t :=
            hcomp.sub_const (normalProlongationLambda (g ε) (σ ε) 0)
          rw [hsub.deriv, clm_apply_coordinate_sum _ x]
          refine Finset.sum_congr rfl fun a _ => by
            rw [← coordPartial_eq_fderiv _ (t • x) hl_diff a, mul_comm]
        rw [hJC.1.2.1 N hev_d,
          hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a _ =>
            analyticAt_const.fun_mul (ntp_slice_eps (ntp_param_coordPartial_analyticAt (hlamA (t • x) (htx t ht)) a)))]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [hJC.1.2.2.2.2.2.2.1 N analyticAt_const
            (ntp_slice_eps (ntp_param_coordPartial_analyticAt (hlamA (t • x) (htx t ht)) a)),
          hpd_lam (t • x) (htx t ht) a, mul_zero]
      have h1in : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact h1R
      have hball0 := hJC.2.1.2.2.2.2.2.1 N h0R hFA hF0 hFd 1 h1in
      dsimp only [F] at hball0
      rw [one_smul, hJC.1.2.2.2.2.2.2.2.2.1 N (ntp_slice_eps (hlamA x hx))
        (ntp_slice_eps (hlamA 0 (mem_ball_self hr)))] at hball0
      exact sub_eq_zero.1 hball0
  -- Assemble all 4 clauses
  refine ⟨?_, hlam_const, ?_, ?_⟩
  · -- Clause 1: all 6 slots of `normalTractorD` vanish modulo `ε^(N+1)`
    intro x hx v q
    have hD0 : jetTrunc N (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v 0) = 0 := by
      have hev : (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v 0) =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
        (hev_reg x hx).mono fun ε ⟨_, h2, _, _, _⟩ =>
          normalProlongation_slot0 (g ε) (σ ε) x v h2
      rw [hJC.1.2.1 N hev]; exact hJC.1.2.2.2.1 N
    have hDmu : ∀ m : Index,
        jetTrunc N (fun ε => trMu (normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v) m) = 0 := by
      intro m
      have hev : (fun ε => trMu (normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v) m) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ a : Index, v a * ∑ b : Index, (g ε x)⁻¹ m b *
            normalTraceFreeHessianSchouten (g ε) (σ ε) x a b :=
        (hev_reg x hx).mono fun ε ⟨h1, h2, h3, h4, _⟩ =>
          normalProlongation_slotMu (g ε) (σ ε) x v h1 h2 h3 h4 m
      rw [hJC.1.2.1 N hev,
        hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a _ =>
          analyticAt_const.fun_mul (ntp_slice_eps (hWA x hx a m)))]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hJC.1.2.2.2.2.2.2.1 N analyticAt_const (ntp_slice_eps (hWA x hx a m)),
        hW_zero x hx a m, mul_zero]
    have hD5 : jetTrunc N (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v 5) = 0 := by
      have hev : (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x v 5) =ᶠ[𝓝 (0 : ℂ)]
          fun ε => ∑ a : Index, v a * normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5 :=
        (hev_reg x hx).mono fun ε _ => by
          unfold normalTractorD normalProlongationI
          simp only [ntp_trVec_five, ntp_trMu_trVec]
          rw [clm_apply_coordinate_sum (fderiv ℂ (normalProlongationRho (g ε) (σ ε)) x) v]
          have hpair : metricPair (normalSchouten (g ε) x) v (normalGradient (g ε) (σ ε) x) =
              ∑ a : Index, v a * metricPair (normalSchouten (g ε) x) (Pi.single a 1) (normalGradient (g ε) (σ ε) x) := by
            unfold metricPair Matrix.mulVec dotProduct
            refine Finset.sum_congr rfl fun a _ => ?_
            symm
            rw [Finset.sum_eq_single a]
            · simp
            · intro r _ hra; simp [Pi.single_eq_of_ne hra]
            · intro hm; exact absurd (Finset.mem_univ a) hm
          rw [hpair, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
      have h5A : ∀ a : Index, AnalyticAt ℂ (fun ε =>
          normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) 0 := fun a => by
        have hev5 : (fun ε => normalTractorD (g ε) (normalProlongationI (g ε) (σ ε)) x (Pi.single a 1) 5) =ᶠ[𝓝 (0 : ℂ)]
            fun ε => coordPartial a (normalProlongationRho (g ε) (σ ε)) x -
              metricPair (normalSchouten (g ε) x) (Pi.single a 1) (normalGradient (g ε) (σ ε) x) :=
          (hev_reg x hx).mono fun ε ⟨h1, h2, h3, h4, _⟩ => by
            unfold normalTractorD normalProlongationI
            simp only [ntp_trVec_five, ntp_trMu_trVec]
            rw [coordPartial_eq_fderiv _ x (ntp_analyticAt_prolongationRho (g ε) (σ ε) x h1 h2 h3 h4).differentiableAt a]
        exact ((ntp_slice_eps (ntp_param_coordPartial_analyticAt (hρA x hx) a)).fun_sub
          (Finset.analyticAt_fun_sum Finset.univ fun p' _ =>
            analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun q' _ =>
              (ntp_slice_eps (hPA x hx p' q')).fun_mul (ntp_slice_eps (hμA x hx q'))))).congr hev5.symm
      rw [hJC.1.2.1 N hev,
        hJC.1.2.2.2.2.2.2.2.2.2.1 N Finset.univ _ (fun a _ => analyticAt_const.fun_mul (h5A a))]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hJC.1.2.2.2.2.2.2.1 N analyticAt_const (h5A a), hslot5_basis x hx a, mul_zero]
    fin_cases q
    · exact hD0
    · exact hDmu (0, 0)
    · exact hDmu (0, 1)
    · exact hDmu (1, 0)
    · exact hDmu (1, 1)
    · exact hD5
  · -- Clause 3: `Ric(σ⁻² g) ≡ λ_σ(0) * (σ⁻² g) (mod ε^(N+1))`
    intro x hx a b
    have hgpA : AnalyticAt ℂ (fun ε => g_phys ε x a b) 0 :=
      (((ntp_slice_eps (hσA x hx)).fun_inv (hσ0 x hx)).pow 2).fun_mul (ntp_slice_eps (hgA x hx a b))
    have hσ_eps := ntp_slice_eps (hσA x hx)
    have hRic_off : (fun ε => generationRicci (g_phys ε) x a b) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => 2 * (σ ε x)⁻¹ * normalTraceFreeHessianSchouten (g ε) (σ ε) x a b +
          normalProlongationLambda (g ε) (σ ε) x * g_phys ε x a b := by
      filter_upwards [hev_reg x hx] with ε ⟨h1, h2, h3, h4, h5⟩
      have hric_p := conformal_ricci_formula (g ε) (σ ε) x h1 h2 h3 h4 h5 a b
      have hsch_g := generationRicci_eq_normalSchouten (g ε) x h2 h3.self_of_nhds a b
      change generationRicci (g_phys ε) x a b =
        2 * (σ ε x)⁻¹ * normalTraceFreeHessianSchouten (g ε) (σ ε) x a b +
        normalProlongationLambda (g ε) (σ ε) x * (((σ ε x)⁻¹) ^ 2 * g ε x a b)
      rw [hric_p, hsch_g]
      unfold normalTraceFreeHessianSchouten normalProlongationLambda normalProlongationRho
      field_simp [h5]; ring
    rw [hJC.1.2.1 N hRic_off,
      hJC.1.2.2.2.2.2.1 N ((analyticAt_const.fun_mul (hσ_eps.fun_inv (hσ0 x hx))).fun_mul
        (ntp_slice_eps (htfA x hx a b))) ((ntp_slice_eps (hlamA x hx)).fun_mul hgpA),
      hJC.1.2.2.2.2.2.2.1 N (analyticAt_const.fun_mul (hσ_eps.fun_inv (hσ0 x hx)))
        (ntp_slice_eps (htfA x hx a b)),
      htf x hx a b, mul_zero, zero_add,
      hJC.1.2.2.2.2.2.2.1 N (ntp_slice_eps (hlamA x hx)) hgpA,
      hJC.1.2.2.2.2.2.2.1 N (ntp_slice_eps (hlamA 0 (mem_ball_self hr))) hgpA,
      hlam_const x hx]
  · -- Clause 4: `normalTractorScaleChange ... (I_σ x) ≡ trI (λ_σ(0))`
    intro x hx q
    have hev : (fun ε => normalTractorScaleChange (g ε) (fun y => (σ ε y)⁻¹) x
          (normalProlongationI (g ε) (σ ε) x) q) =ᶠ[𝓝 (0 : ℂ)]
        fun ε => trI (normalProlongationLambda (g ε) (σ ε) x) q :=
      (hev_reg x hx).mono fun ε ⟨_, _, _, h4, h5⟩ =>
        congrFun (normalProlongation_scaleChange_eq_trI (g ε) (σ ε) x h4.differentiableAt h5) q
    rw [hJC.1.2.1 N hev]
    fin_cases q
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change jetTrunc N (fun ε => -(normalProlongationLambda (g ε) (σ ε) x) / 6) =
        jetTrunc N (fun ε => -(normalProlongationLambda (g ε) (σ ε) 0) / 6)
      have hdiv : ∀ y : Point, (fun ε => -(normalProlongationLambda (g ε) (σ ε) y) / 6) =
          fun ε => (-(1 / 6 : ℂ)) * normalProlongationLambda (g ε) (σ ε) y :=
        fun _ => funext fun _ => by ring
      rw [hdiv x, hdiv 0,
        hJC.1.2.2.2.2.2.2.1 N analyticAt_const (ntp_slice_eps (hlamA x hx)),
        hJC.1.2.2.2.2.2.2.1 N analyticAt_const (ntp_slice_eps (hlamA 0 (mem_ball_self hr))),
        hlam_const x hx]


@[expose] public section

theorem S_5_4_normal_tractor_prolongation_v1_v1
    (h_lin : T_5_ft13_linearized_curvature_v1)
    (h_jc : T_5_ft14_step_jet_calculus_v1) :
    T_5_4_normal_tractor_prolongation_v1 := by
  have : ProlongHyp T_5_ft13_linearized_curvature_v1 := ⟨h_lin⟩
  have : ProlongHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_jc⟩
  exact ⟨normalProlongation_parallel_and_const_lambda,
    normalProlongation_norm,
    normalProlongation_scaleChange_eq_trI,
    conformal_traceFreeSchouten_eq,
    conformal_einstein_of_prolongation,
    normalProlongation_jet_of_traceFree⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
