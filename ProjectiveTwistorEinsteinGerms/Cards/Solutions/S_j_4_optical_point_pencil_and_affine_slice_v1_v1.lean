module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_selected_physical_jacobi_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_projective_covariance
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_affine_optical_solution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_optical_potential_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_3_spin_local_twistor_algebra_and_lorentz_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLinearInitialData
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Proof of Proposition J.4 (`S_j_4_optical_point_pencil_and_affine_slice_v1_v1`)

Proves `T_j_4_optical_point_pencil_and_affine_slice_v1` (manuscript L5182–5233)
with zero division by `Λ`, `c`, or curvature, using closed cards
`T_5_3_selected_physical_jacobi_graph`, `T_5_3_projective_covariance`,
`T_5_3_clocked_affine_optical_solution`, `T_5_3_clocked_optical_potential_analytic`,
`T_5_7_d78_projective_jet_and_root_v1`, `T_i_3_spin_local_twistor_algebra_and_lorentz_v1`,
`T_6_jet_trunc_ring_hom`, and `T_6_jet_trunc_residue`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude Filter Set
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualSpinTaylor (coordPartial_eq_fderiv)
open scoped Topology BigOperators Matrix

/-! ### Section 1: Elementary Analysis, Tractor Algebra, and Jet Helpers -/

private theorem j4_const_on_convex {D : Set ℂ} {f : ℂ → ℂ} (hconv : Convex ℝ D)
    (hd : ∀ z ∈ D, HasDerivAt f 0 z) {s0 t : ℂ} (hs0 : s0 ∈ D) (ht : t ∈ D) :
    f t = f s0 := by
  let γ : ℝ → ℂ := fun u => (1 - u) • s0 + u • t
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ D := fun u hu =>
    hconv hs0 ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have hγ_deriv : ∀ u : ℝ, HasDerivAt γ (t - s0) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => (1 - x) • s0) ((-1 : ℝ) • s0) u :=
      (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).congr_deriv (by ring)).smul_const s0
    have h2 : HasDerivAt (fun x : ℝ => x • t) ((1 : ℝ) • t) u :=
      (hasDerivAt_id u).smul_const t
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  have hcomp : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (f ∘ γ) 0 u := by
    intro u hu
    simpa only [smul_zero] using (hd (γ u) (hγ_mem u hu)).scomp u (hγ_deriv u)
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (f := f ∘ γ)
    (fun u hu => (hcomp u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hfd := (hcomp u hu).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc 0 1)
      rw [hfd.fderivWithin (uniqueDiffOn_Icc (zero_lt_one' ℝ) u hu)]
      ext
      simp)
    (Set.right_mem_Icc.2 zero_le_one)
    (Set.left_mem_Icc.2 zero_le_one)
  have h1 : γ 1 = t := by simp [γ]
  have h0 : γ 0 = s0 := by simp [γ]
  simpa only [Function.comp_apply, h1, h0] using hconst

private lemma j4_trMu_trVec (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trMu (trVec σ μ ρ) = μ := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

private lemma j4_trVec_zero_eval (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trVec σ μ ρ 0 = σ := rfl

private lemma j4_trVec_five_eval (σ : ℂ) (μ : Point) (ρ : ℂ) :
    trVec σ μ ρ 5 = ρ := rfl

private lemma j4_trMu_linear (a b : ℂ) (u v : Fin 6 → ℂ) :
    trMu (a • u + b • v) = a • trMu u + b • trMu v := by
  funext p; rfl

private lemma j4_trMu_smul (a : ℂ) (u : Fin 6 → ℂ) :
    trMu (a • u) = a • trMu u := by
  funext p; rfl

private lemma j4_metricPair_zero_right (m : Matrix Index Index ℂ) (u : Point) :
    metricPair m u 0 = 0 := by
  simp [metricPair]

private lemma j4_metricPair_smul_left (m : Matrix Index Index ℂ) (c : ℂ) (u v : Point) :
    metricPair m (c • u) v = c * metricPair m u v := by
  simp [metricPair, dotProduct, Finset.mul_sum, mul_assoc]

private lemma j4_metricPair_smul_right (m : Matrix Index Index ℂ) (c : ℂ) (u v : Point) :
    metricPair m u (c • v) = c * metricPair m u v := by
  simp [metricPair, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma j4_metricPair_add_left (m : Matrix Index Index ℂ) (u₁ u₂ v : Point) :
    metricPair m (u₁ + u₂) v = metricPair m u₁ v + metricPair m u₂ v := by
  simp [metricPair, add_dotProduct]

private lemma j4_christoffelAction_zero_right (g : MetricField) (x v : Point) :
    christoffelAction g x v 0 = 0 := by
  funext m; simp [christoffelAction]

private lemma j4_christoffelAction_smul_right (g : MetricField) (x v : Point) (c : ℂ) (μ : Point) :
    christoffelAction g x v (c • μ) = c • christoffelAction g x v μ := by
  funext m
  simp only [christoffelAction, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma j4_jetTrunc_congr (N : ℕ) {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold ampTaylorCoeff
  rw [hfg.iteratedDeriv_eq n]

private lemma j4_isUnit_of_residue_ne_zero (N : ℕ) (x : Amplitude.JetAlgebra N)
    (hx : Amplitude.residue N x ≠ 0) : IsUnit x := by
  by_contra hnu
  have hmem : x ∈ IsLocalRing.maximalIdeal (Amplitude.JetAlgebra N) :=
    (IsLocalRing.mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hnu)
  have hmax_eq : IsLocalRing.maximalIdeal (Amplitude.JetAlgebra N) = Amplitude.parameterIdeal N := by
    obtain ⟨I, _, huniq⟩ := Amplitude.unique_maximalIdeal N
    exact (huniq _ (IsLocalRing.maximalIdeal.isMaximal _)).trans
      (huniq _ (Amplitude.parameterIdeal_isMaximal N)).symm
  rw [hmax_eq, ← Amplitude.residue_kernel] at hmem
  exact hx hmem

private lemma j4_sum4_reorder {α : Type} [Fintype α] (f : α → α → α → α → ℂ) :
    (∑ m : α, ∑ b : α, ∑ c : α, ∑ a : α, f m b c a) =
      ∑ a : α, ∑ b : α, ∑ c : α, ∑ m : α, f m b c a := by
  calc (∑ m : α, ∑ b : α, ∑ c : α, ∑ a : α, f m b c a)
      = ∑ m : α, ∑ b : α, ∑ a : α, ∑ c : α, f m b c a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m : α, ∑ a : α, ∑ b : α, ∑ c : α, f m b c a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : α, ∑ m : α, ∑ b : α, ∑ c : α, f m b c a := Finset.sum_comm
    _ = ∑ a : α, ∑ b : α, ∑ m : α, ∑ c : α, f m b c a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : α, ∑ b : α, ∑ c : α, ∑ m : α, f m b c a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma j4_sum3_reorder {α : Type} [Fintype α] (f : α → α → α → ℂ) :
    (∑ m : α, ∑ c : α, ∑ b : α, f m c b) =
      ∑ b : α, ∑ c : α, ∑ m : α, f m c b := by
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext c
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-! ### Section 2: Clause (1) Optical Two-Plane `V_γ = span(X, D_k X)` -/

private theorem j4_clause_1a :
    ∀ (g : MetricField) (η : ℂ → Point) (D : Set ℂ),
      IsOpen D →
      (∀ t ∈ D,
        deriv η t ≠ 0 ∧
        metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧
        HasDerivAt (deriv η) (-christoffelAction g (η t) (deriv η t) (deriv η t)) t) →
      ∀ t ∈ D,
        let k := deriv η t
        let κ := metricPair (normalSchouten g (η t)) k k
        j4CurveTractorD g η (fun _ => trX) t = trTheta k ∧
        j4CurveTractorD g η (fun s => trTheta (deriv η s)) t = (-κ) • trX ∧
        κ = (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
          (ordinaryMetricInverse g) (η t))) k k ∧
        LinearIndependent ℂ (![trX, trTheta k] : Fin 2 → Fin 6 → ℂ) ∧
        Module.finrank ℂ (j4OpticalPlane k) = 2 ∧
        (∀ u ∈ j4OpticalPlane k, ∀ v ∈ j4OpticalPlane k, trFormAt (g (η t)) u v = 0) ∧
        (∀ a b : ℂ → ℂ, DifferentiableAt ℂ a t → DifferentiableAt ℂ b t →
          j4CurveTractorD g η (fun s => a s • trX + b s • trTheta (deriv η s)) t =
            (deriv a t - κ * b t) • trX + (deriv b t + a t) • trTheta k ∧
          j4CurveTractorD g η (fun s => a s • trX + b s • trTheta (deriv η s)) t ∈
            j4OpticalPlane k) := by
  intro g η D _ hD t ht
  obtain ⟨hk_ne, hnull, hgeod⟩ := hD t ht
  dsimp only
  have htrX_mu : trMu trX = 0 := j4_trMu_trVec 0 0 1
  have htrTheta_mu : ∀ v : Point, trMu (trTheta v) = v := fun v => j4_trMu_trVec 0 v 0
  have hli : LinearIndependent ℂ (![trX, trTheta (deriv η t)] : Fin 2 → Fin 6 → ℂ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • trX + c 1 • trTheta (deriv η t) = 0 := by
      simpa [Fin.sum_univ_two] using hc
    have h5 := congrFun hc' 5
    have hc0 : c 0 = 0 := by
      simpa [trX, trTheta, j4_trVec_five_eval] using h5
    have hmu : c 1 • deriv η t = 0 := by
      have hm := congrArg trMu hc'
      rw [j4_trMu_linear, htrX_mu, htrTheta_mu, smul_zero, zero_add] at hm
      exact hm
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hmu).resolve_right hk_ne
    intro i; fin_cases i <;> assumption
  have hrange : Set.range (![trX, trTheta (deriv η t)] : Fin 2 → Fin 6 → ℂ) =
      {trX, trTheta (deriv η t)} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hfinrank : Module.finrank ℂ (j4OpticalPlane (deriv η t)) = 2 := by
    unfold j4OpticalPlane
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]
  have hnull_plane : ∀ u ∈ j4OpticalPlane (deriv η t), ∀ v ∈ j4OpticalPlane (deriv η t),
      trFormAt (g (η t)) u v = 0 := by
    intro u hu v hv
    obtain ⟨u₁, u₂, rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨v₁, v₂, rfl⟩ := Submodule.mem_span_pair.mp hv
    simp only [trFormAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      j4_trMu_linear, htrX_mu, htrTheta_mu, smul_zero, zero_add,
      j4_metricPair_smul_left, j4_metricPair_smul_right, hnull, mul_zero]
    simp [trX, trTheta, j4_trVec_zero_eval]
  refine ⟨?_, ?_, ?_, hli, hfinrank, hnull_plane, ?_⟩
  · unfold j4CurveTractorD
    simp only [trX, trTheta, j4_trVec_zero_eval, j4_trVec_five_eval, j4_trMu_trVec,
      deriv_const, j4_metricPair_zero_right, j4_christoffelAction_zero_right,
      sub_zero, zero_smul, one_smul, zero_add]
  · unfold j4CurveTractorD
    simp only [trTheta, j4_trVec_zero_eval, j4_trVec_five_eval, j4_trMu_trVec,
      deriv_const, zero_sub, zero_smul, add_zero, hnull, neg_zero]
    rw [hgeod.deriv, neg_add_cancel]
    funext l
    fin_cases l <;> simp [trX, trVec]
  · have hsplit : metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t) =
        (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci g
          (ordinaryMetricInverse g) (η t))) (deriv η t) (deriv η t) -
        (WaveMetricGeometry.scalarCurvature g (ordinaryMetricInverse g) (η t) / 12) *
          metricPair (g (η t)) (deriv η t) (deriv η t) := by
      simp only [metricPair, dotProduct, Matrix.mulVec, normalSchouten, Matrix.of_apply,
        WaveMetricGeometry.schouten, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hsplit, hnull, mul_zero, sub_zero]
  · intro a b ha hb
    have hcomb_eq : j4CurveTractorD g η (fun s => a s • trX + b s • trTheta (deriv η s)) t =
        (deriv a t - metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t) * b t) • trX +
        (deriv b t + a t) • trTheta (deriv η t) := by
      unfold j4CurveTractorD
      have h0 : (fun s => (a s • trX + b s • trTheta (deriv η s)) 0) = fun _ => 0 := by
        funext s; simp [trX, trTheta, j4_trVec_zero_eval]
      have h5 : (fun s => (a s • trX + b s • trTheta (deriv η s)) 5) = a := by
        funext s; simp [trX, trTheta, j4_trVec_five_eval]
      have hmu : (fun s => trMu (a s • trX + b s • trTheta (deriv η s))) =
          fun s => b s • deriv η s := by
        funext s; simp [j4_trMu_linear, htrX_mu, htrTheta_mu]
      have hmu_t : trMu (a t • trX + b t • trTheta (deriv η t)) = b t • deriv η t :=
        congrFun hmu t
      have h0_t : (a t • trX + b t • trTheta (deriv η t)) 0 = 0 := congrFun h0 t
      have h5_t : (a t • trX + b t • trTheta (deriv η t)) 5 = a t := congrFun h5 t
      have hmu_d : deriv (fun s => b s • deriv η s) t =
          deriv b t • deriv η t + b t • (-christoffelAction g (η t) (deriv η t) (deriv η t)) := by
        have hd := hb.hasDerivAt.fun_smul hgeod
        rw [hd.deriv, add_comm]
      dsimp only
      rw [h0, h5, hmu, hmu_t, h0_t, h5_t, hmu_d]
      simp only [deriv_const, j4_metricPair_smul_right, hnull, mul_zero, sub_zero,
        j4_christoffelAction_smul_right, smul_neg, zero_smul, add_zero]
      have hmid : deriv b t • deriv η t + -(b t • christoffelAction g (η t) (deriv η t) (deriv η t)) +
          b t • christoffelAction g (η t) (deriv η t) (deriv η t) + a t • deriv η t =
          (deriv b t + a t) • deriv η t := by
        rw [add_assoc (deriv b t • deriv η t), neg_add_cancel, add_zero, add_smul]
      rw [hmid]
      funext l
      fin_cases l <;> simp [trX, trTheta, trVec, trUnIdx, mul_comm]
    refine ⟨hcomb_eq, ?_⟩
    rw [hcomb_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private theorem j4_clause_1b
    (h53sel : T_5_3_selected_physical_jacobi_graph)
    (h53sym : T_5_3_screen_tidal_symmetric)
    (h53gr : T_5_3_normalized_jacobi_graph) :
    ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ),
      IsHitFlowData g F γ ρ R K T →
      ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart R c →
      let η := γ (hitBase c w) (canonDir F c w)
      ∃ (H : ℂ → Matrix Index Index ℂ)
        (Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ),
        let E : ℂ → Fin 2 → Point := fun t j => (H t).col (1, j)
        let Rκ : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
          fun t => opticalScreenCurvature g (η t) (deriv η t) (E t)
        let M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => (Y t)⁻¹ * Z t
        0 < δ ∧ δ ≤ T ∧
        (∀ t : ℂ, ‖t‖ < T →
          (H t).col (0, 0) = deriv η t ∧ (H t).det ≠ 0 ∧
          (H t).transpose * g (η t) * H t =
            Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
          (∀ a b : Fin 2, metricPair (g (η t)) (E t a) (E t b) = if a = b then 1 else 0) ∧
          (∀ a : Fin 2, metricPair (g (η t)) (deriv η t) (E t a) = 0) ∧
          (∀ i : Index, HasDerivAt (fun s => (H s).col i)
            (-christoffelAction g (η t) (deriv η t) ((H t).col i)) t) ∧
          (Rκ t).transpose = Rκ t) ∧
        IsNormalizedScreenJacobiPair T Rκ Y V Z W ∧
        (∀ i j : Fin 2, DifferentiableOn ℂ (fun t => Rκ t i j) (Metric.ball (0 : ℂ) T)) ∧
        ∀ t : ℂ, ‖t‖ < δ →
          (Y t).det ≠ 0 ∧ (M t).transpose = M t ∧
          AnalyticAt ℂ (fun s i j => M s i j) t ∧ (matDeriv 1 M t).det ≠ 0 ∧
          (∀ a b : Fin 2 → ℂ, (Y t).mulVec a + (Z t).mulVec b = 0 ↔ a = -((M t).mulVec b)) ∧
          matrixSchwarzian M t = ((Y t)⁻¹ * Rκ t * Y t).transpose ∧
          deriv η t ≠ 0 ∧
          metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧
          j4CurveTractorD g η (fun _ => trX) t = trTheta (deriv η t) ∧
          j4CurveTractorD g η (fun s => trTheta (deriv η s)) t = (-opticalPotential M t) • trX ∧
          metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t) = opticalPotential M t ∧
          opticalPotential M t = (1 / 2 : ℂ) * (Rκ t).trace ∧
          Module.finrank ℂ (j4OpticalPlane (deriv η t)) = 2 ∧
          ∀ u ∈ j4OpticalPlane (deriv η t), ∀ v ∈ j4OpticalPlane (deriv η t),
            trFormAt (g (η t)) u v = 0 := by
  intro g F γ ρ R K T hFlow c w hw
  have hFlow' := hFlow
  obtain ⟨hrPos, hbuf, _, _, hmetric, _, _, hspeed, hstay, _, _, _, _⟩ := hFlow'
  have hT_pos : 0 < T := (mul_pos (by norm_num : (0 : ℝ) < 3) hrPos).trans_le hbuf
  have hnr : ‖hitBase c w‖ < R := hw.1
  have hnk : ‖canonDir F c w‖ < K := hspeed c (hitBase c w) (hitDir w) hnr hw.2.1 hw.2.2
  obtain ⟨H, Y, V, Z, W, δ₁, hH, hPair, hRdiff, hδ1_pos, hδ1_le, hM1⟩ :=
    h53sel g F γ ρ R K T hFlow c w hw
  set η : ℂ → Point := γ (hitBase c w) (canonDir F c w)
  set E : ℂ → Fin 2 → Point := fun t j => (H t).col (1, j)
  set Rκ : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => opticalScreenCurvature g (η t) (deriv η t) (E t)
  set M : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => (Y t)⁻¹ * Z t
  have hRsym : ∀ t : ℂ, ‖t‖ < T → (Rκ t).transpose = Rκ t := by
    intro t ht
    have hηρ : ‖η t‖ < ρ := hstay (hitBase c w) (canonDir F c w) t hnr hnk ht
    have hwhereG : ∀ᶠ y : Point in 𝓝 (η t), ‖y‖ < ρ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hηρ
    have hgSym : ∀ᶠ y in 𝓝 (η t), ∀ i j : Index, g y i j = g y j i :=
      hwhereG.mono fun y hy => (hmetric y hy).2.1
    exact h53sym g (η t) (deriv η t) (E t) (hmetric (η t) hηρ).1 (hmetric (η t) hηρ).2.2 hgSym
  obtain ⟨δ₂, hδ2_pos, hδ2_le, hM2⟩ := h53gr T Rκ Y V Z W hT_pos hRsym hPair
  have hgram_pair : ∀ (t : ℂ) (p q : Index),
      metricPair (g (η t)) ((H t).col p) ((H t).col q) =
        ((H t).transpose * g (η t) * H t) p q := by
    intro t p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, metricPair, dotProduct, Matrix.mulVec,
      Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hgeo_ball : ∀ t ∈ Metric.ball (0 : ℂ) T,
      deriv η t ≠ 0 ∧
      metricPair (g (η t)) (deriv η t) (deriv η t) = 0 ∧
      HasDerivAt (deriv η) (-christoffelAction g (η t) (deriv η t) (deriv η t)) t := by
    intro t ht
    have ht_lt : ‖t‖ < T := by simpa [Metric.mem_ball] using ht
    obtain ⟨hcol, hdet, hgram, hpar⟩ := hH t ht_lt
    have hk_ne : deriv η t ≠ 0 := by
      intro h0
      apply hdet
      exact Matrix.det_eq_zero_of_column_eq_zero (0, 0) fun i => by
        change (H t).col (0, 0) i = 0
        rw [hcol, h0]; rfl
    have hnull : metricPair (g (η t)) (deriv η t) (deriv η t) = 0 := by
      have hent := congrArg (fun A : Matrix Index Index ℂ => A (0, 0) (0, 0)) hgram
      rw [← hgram_pair t (0, 0) (0, 0), hcol] at hent
      simpa using hent
    have hgeod : HasDerivAt (deriv η) (-christoffelAction g (η t) (deriv η t) (deriv η t)) t := by
      have hcol_d := hpar (0, 0)
      rw [hcol] at hcol_d
      have hev : deriv η =ᶠ[𝓝 t] fun s => (H s).col (0, 0) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun s hs =>
          (hH s (by simpa [Metric.mem_ball] using hs)).1.symm
      exact hcol_d.congr_of_eventuallyEq hev
    exact ⟨hk_ne, hnull, hgeod⟩
  refine ⟨H, Y, V, Z, W, min δ₁ δ₂, lt_min hδ1_pos hδ2_pos, le_trans (min_le_left _ _) hδ1_le,
    ?_, hPair, hRdiff, ?_⟩
  · intro t ht
    obtain ⟨hcol, hdet, hgram, hpar⟩ := hH t ht
    refine ⟨hcol, hdet, hgram, ?_, ?_, hpar, hRsym t ht⟩
    · intro a b
      have hent := congrArg (fun A : Matrix Index Index ℂ => A (1, a) (1, b)) hgram
      rw [← hgram_pair t (1, a) (1, b)] at hent
      have hswap : Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (0, 1) (1, a) = (1, a) := by
        rw [Equiv.swap_apply_of_ne_of_ne] <;> (fin_cases a <;> decide)
      simpa [E, hswap, eq_comm] using hent
    · intro a
      have hent := congrArg (fun A : Matrix Index Index ℂ => A (0, 0) (1, a)) hgram
      rw [← hgram_pair t (0, 0) (1, a), hcol] at hent
      have hswap : Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (0, 1) (0, 0) = (0, 1) :=
        Equiv.swap_apply_left _ _
      have hne : ((1 : Fin 2), a) ≠ (0, 1) := by fin_cases a <;> decide
      simpa [E, hswap, hne] using hent
  · intro t ht
    have ht1 : ‖t‖ < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : ‖t‖ < δ₂ := lt_of_lt_of_le ht (min_le_right _ _)
    have htT : t ∈ Metric.ball (0 : ℂ) T := by
      simpa [Metric.mem_ball] using lt_of_lt_of_le ht1 hδ1_le
    obtain ⟨hMan, hMdet, hGraph, hMpot⟩ := hM1 t ht1
    obtain ⟨hYdet, hMsym, _, _, hSchw, hPotTr⟩ := hM2 t ht2
    obtain ⟨hk_ne, hnull, _⟩ := hgeo_ball t htT
    obtain ⟨hDX, hDK, hSch, _, hrank, hnullP, _⟩ :=
      j4_clause_1a g η (Metric.ball 0 T) Metric.isOpen_ball hgeo_ball t htT
    have hκ_eq : metricPair (normalSchouten g (η t)) (deriv η t) (deriv η t) = opticalPotential M t :=
      hSch.trans hMpot.symm
    rw [hκ_eq] at hDK
    exact ⟨hYdet, hMsym, hMan, hMdet, hGraph, hSchw, hk_ne, hnull, hDX, hDK, hκ_eq, hPotTr,
      hrank, hnullP⟩

/-! ### Section 3: Clause (2) Canonical Cauchy Isomorphism `V_γ^* ≃ ℰ_{J,γ}` and Stored Clock -/

private theorem j4_clause_2a :
    ∀ (κ : ℂ → ℂ) (D : Set ℂ),
      (∀ lam : ℂ → Fin 2 → ℂ, J4IsParallelOpticalFunctional κ D lam →
        IsRayOpticalSolution κ D (fun t => lam t 0) ∧
        ∀ t ∈ D, deriv (fun s => lam s 0) t = lam t 1 ∧
          opticalCauchyJet (fun s => lam s 0) t = lam t) ∧
      (∀ y : ℂ → ℂ, IsRayOpticalSolution κ D y →
        J4IsParallelOpticalFunctional κ D (opticalCauchyJet y) ∧
        ∀ t ∈ D, opticalCauchyJet y t 0 = y t) := by
  intro κ D
  constructor
  · intro lam ⟨hopen, hpar⟩
    have hdy : ∀ t ∈ D, deriv (fun s => lam s 0) t = lam t 1 := fun t ht => (hpar t ht).1.deriv
    have hdiff : DifferentiableOn ℂ (fun s => lam s 0) D := fun t ht =>
      (hpar t ht).1.differentiableAt.differentiableWithinAt
    refine ⟨⟨hopen, hdiff, ?_⟩, fun t ht => ⟨hdy t ht, ?_⟩⟩
    · intro t ht
      have hev : deriv (fun s => lam s 0) =ᶠ[𝓝 t] fun s => lam s 1 :=
        Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => hdy s hs
      have hd2 : iteratedDeriv 2 (fun s => lam s 0) t = -(κ t * lam t 0) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, (hpar t ht).2.deriv]
      rw [hd2]; ring
    · funext i
      fin_cases i
      · rfl
      · simp [opticalCauchyJet, hdy t ht]
  · intro y ⟨hopen, hdiff, hode⟩
    have han : AnalyticOnNhd ℂ y D := hdiff.analyticOnNhd hopen
    refine ⟨⟨hopen, ?_⟩, fun _ _ => rfl⟩
    intro t ht
    have hy_an : AnalyticAt ℂ y t := han t ht
    have hdy_an : AnalyticAt ℂ (deriv y) t := hy_an.deriv
    refine ⟨hy_an.differentiableAt.hasDerivAt, ?_⟩
    have hd2 : iteratedDeriv 2 y t = -(κ t * y t) := eq_neg_of_add_eq_zero_left (hode t ht)
    have hdd : HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdy_an.differentiableAt.hasDerivAt
    rw [hd2] at hdd
    exact hdd

private theorem j4_clause_2b :
    ∀ (κ : ℂ → ℂ) (t0 : ℂ), AnalyticAt ℂ κ t0 →
      ∃ (δ : ℝ) (F : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
        0 < δ ∧ F t0 = 1 ∧
        (∀ t ∈ Metric.ball t0 δ, (F t).det = 1) ∧
        (∀ y0 p0 : ℂ,
          let lam : ℂ → Fin 2 → ℂ := fun t => (F t).mulVec ![y0, p0]
          let y : ℂ → ℂ := fun t => lam t 0
          J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam ∧
          IsRayOpticalSolution κ (Metric.ball t0 δ) y ∧
          y t0 = y0 ∧ deriv y t0 = p0 ∧
          (∀ lam' : ℂ → Fin 2 → ℂ, J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam' →
            lam' t0 = ![y0, p0] → ∀ t ∈ Metric.ball t0 δ, lam' t = lam t) ∧
          (∀ y' : ℂ → ℂ, IsRayOpticalSolution κ (Metric.ball t0 δ) y' →
            y' t0 = y0 → deriv y' t0 = p0 → ∀ t ∈ Metric.ball t0 δ, y' t = y t)) := by
  intro κ t0 hκ
  let Γ : Unit × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun p => !![0, -1; κ (t0 + p.2), 0]
  let A : Unit × ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    fun p => (Matrix.toLin' (Γ p)).toContinuousLinearMap
  have hA_an : AnalyticAt ℂ A ((), (0 : ℂ)) := by
    let M_to_CLM : (Fin 2 → Fin 2 → ℂ) →L[ℂ] ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => (Matrix.toLin' (Matrix.of M)).toContinuousLinearMap
          map_add' := fun M N => by
            ext v i
            simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, add_mul]
          map_smul' := fun c M => by
            ext v i
            simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_assoc]
            ring }
    have hκ_shift : AnalyticAt ℂ (fun p : Unit × ℂ => κ (t0 + p.2)) ((), (0 : ℂ)) := by
      have hadd : AnalyticAt ℂ (fun p : Unit × ℂ => t0 + p.2) ((), (0 : ℂ)) :=
        analyticAt_const.add analyticAt_snd
      exact hκ.comp_of_eq hadd (by simp)
    have hΓ_pi : AnalyticAt ℂ (fun p i j => Γ p i j) ((), (0 : ℂ)) :=
      AnalyticAt.pi fun i => AnalyticAt.pi fun j => by
        fin_cases i <;> fin_cases j
        · exact analyticAt_const
        · exact analyticAt_const
        · exact hκ_shift
        · exact analyticAt_const
    exact (M_to_CLM.analyticAt _).comp hΓ_pi
  obtain ⟨P, δ, hδ, _, hP0, hPd⟩ :=
    AnalyticLinearInitialData.exists_fundamental_operator A () hA_an
  let F : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun t => Matrix.of fun i j => P ((), t - t0) (Pi.single j 1) i
  have hmem_P : ∀ t ∈ Metric.ball t0 δ, ((), t - t0) ∈ Metric.ball ((), (0 : ℂ)) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm] at ht ⊢
    change max ‖(() : Unit) - ()‖ ‖(t - t0) - 0‖ < δ
    simpa using ht
  have hF0 : F t0 = 1 := by
    ext i j
    have hp0 := hP0 ((), 0) (by simpa [Metric.mem_ball] using hδ)
    simp only [F, sub_self, Matrix.of_apply, hp0, ContinuousLinearMap.id_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hF_deriv : ∀ t ∈ Metric.ball t0 δ, ∀ j : Fin 2,
      HasDerivAt (fun s => F s 0 j) (F t 1 j) t ∧
      HasDerivAt (fun s => F s 1 j) (-(κ t * F t 0 j)) t := by
    intro t ht j
    have hsub : HasDerivAt (fun s : ℂ => s - t0) 1 t := (hasDerivAt_id t).sub_const t0
    have hcomp_i : ∀ i : Fin 2,
        HasDerivAt (fun s => F s i j) (-(Γ ((), t - t0) * F t) i j) t := by
      intro i
      have hd_vec := (hPd ((), t - t0) (hmem_P t ht)).clm_apply
        (hasDerivAt_const (t - t0) (Pi.single j (1 : ℂ)))
      have hd_i := (ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
        (t - t0) hd_vec
      have hd_comp := hd_i.comp t hsub
      refine hd_comp.congr_deriv ?_
      simp [F, A, Matrix.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    refine ⟨(hcomp_i 0).congr_deriv ?_, (hcomp_i 1).congr_deriv ?_⟩
    · simp [Γ, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Γ, Matrix.mul_apply, Fin.sum_univ_two, add_sub_cancel]
  have hF_det : ∀ t ∈ Metric.ball t0 δ, (F t).det = 1 := by
    intro t ht
    have hd_det : ∀ z ∈ Metric.ball t0 δ, HasDerivAt (fun s => (F s).det) 0 z := by
      intro z hz
      have hdet_eq : (fun s => (F s).det) = fun s => F s 0 0 * F s 1 1 - F s 0 1 * F s 1 0 := by
        funext s; simp [Matrix.det_fin_two]
      rw [hdet_eq]
      have h0 := hF_deriv z hz 0
      have h1 := hF_deriv z hz 1
      have hd := (h0.1.mul h1.2).sub (h1.1.mul h0.2)
      refine hd.congr_deriv ?_
      ring
    have hc := j4_const_on_convex (convex_ball t0 δ) hd_det (Metric.mem_ball_self hδ) ht
    rw [hc, hF0, Matrix.det_one]
  refine ⟨δ, F, hδ, hF0, hF_det, ?_⟩
  intro y0 p0
  set lam : ℂ → Fin 2 → ℂ := fun t => (F t).mulVec ![y0, p0]
  set y : ℂ → ℂ := fun t => lam t 0
  have hlam_par : J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam := by
    refine ⟨Metric.isOpen_ball, fun t ht => ?_⟩
    have h0 := hF_deriv t ht 0
    have h1 := hF_deriv t ht 1
    constructor
    · have heq : (fun s => lam s 0) = fun s => F s 0 0 * y0 + F s 0 1 * p0 := by
        funext s; simp [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      refine ((h0.1.mul_const y0).add (h1.1.mul_const p0)).congr_deriv ?_
      simp [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · have heq : (fun s => lam s 1) = fun s => F s 1 0 * y0 + F s 1 1 * p0 := by
        funext s; simp [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [heq]
      refine ((h0.2.mul_const y0).add (h1.2.mul_const p0)).congr_deriv ?_
      simp [lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  obtain ⟨hy_sol, hy_jet⟩ := (j4_clause_2a κ (Metric.ball t0 δ)).1 lam hlam_par
  have hlam0 : lam t0 = ![y0, p0] := by simp [lam, hF0]
  have hy0 : y t0 = y0 := by simp [y, hlam0]
  have hdy0 : deriv y t0 = p0 := by
    rw [(hy_jet t0 (Metric.mem_ball_self hδ)).1, hlam0]; rfl
  have huniq_lam : ∀ lam' : ℂ → Fin 2 → ℂ,
      J4IsParallelOpticalFunctional κ (Metric.ball t0 δ) lam' →
      lam' t0 = ![y0, p0] → ∀ t ∈ Metric.ball t0 δ, lam' t = lam t := by
    intro lam' hpar' hinit' t ht
    let v0 : ℂ → ℂ := fun s => F s 1 1 * lam' s 0 - F s 0 1 * lam' s 1
    let v1 : ℂ → ℂ := fun s => -(F s 1 0 * lam' s 0) + F s 0 0 * lam' s 1
    have hv0_d : ∀ z ∈ Metric.ball t0 δ, HasDerivAt v0 0 z := fun z hz => by
      have h1 := hF_deriv z hz 1
      have hp := hpar'.2 z hz
      exact ((h1.2.mul hp.1).sub (h1.1.mul hp.2)).congr_deriv (by ring)
    have hv1_d : ∀ z ∈ Metric.ball t0 δ, HasDerivAt v1 0 z := fun z hz => by
      have h0 := hF_deriv z hz 0
      have hp := hpar'.2 z hz
      exact (((h0.2.mul hp.1).neg).add (h0.1.mul hp.2)).congr_deriv (by ring)
    have hv0_eq : v0 t = y0 := by
      rw [j4_const_on_convex (convex_ball t0 δ) hv0_d (Metric.mem_ball_self hδ) ht]
      simp [v0, hF0, hinit']
    have hv1_eq : v1 t = p0 := by
      rw [j4_const_on_convex (convex_ball t0 δ) hv1_d (Metric.mem_ball_self hδ) ht]
      simp [v1, hF0, hinit']
    have hdet_t : F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hF_det t ht
    funext i
    fin_cases i
    · change lam' t 0 = (F t).mulVec ![y0, p0] 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← hv0_eq, ← hv1_eq]
      dsimp only [v0, v1]
      linear_combination -lam' t 0 * hdet_t
    · change lam' t 1 = (F t).mulVec ![y0, p0] 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← hv0_eq, ← hv1_eq]
      dsimp only [v0, v1]
      linear_combination -lam' t 1 * hdet_t
  refine ⟨hlam_par, hy_sol, hy0, hdy0, huniq_lam, ?_⟩
  intro y' hy' hy'0 hdy'0 t ht
  have hpar' := ((j4_clause_2a κ (Metric.ball t0 δ)).2 y' hy').1
  have hinit' : opticalCauchyJet y' t0 = ![y0, p0] := by
    funext i; fin_cases i <;> simp [opticalCauchyJet, hy'0, hdy'0]
  have heq := huniq_lam (opticalCauchyJet y') hpar' hinit' t ht
  exact congrFun heq 0

private theorem j4_clause_2c (h53cov : T_5_3_projective_covariance) :
    ∀ (S : ℂ → Fin 2 → Fin 2 → ℂ) (f r y_t : ℂ → ℂ) (u : ℂ),
      AnalyticAt ℂ S (f u) → AnalyticAt ℂ f u → AnalyticAt ℂ r u → AnalyticAt ℂ y_t (f u) →
      deriv f u ≠ 0 → (matDeriv 1 S (f u)).det ≠ 0 → r u ≠ 0 →
      (∀ᶠ s in 𝓝 u, r s ^ 2 * deriv f s = 1) →
      let y_u : ℂ → ℂ := fun s => r s * y_t (f s)
      opticalPotential (S ∘ f) u =
        (deriv f u) ^ 2 * opticalPotential S (f u) + (1 / 2 : ℂ) * scalarSchwarzian f u ∧
      (j4ClockChangeMatrix r f u).det = 1 ∧
      (∀ a b : Fin 2 → ℂ,
        opticalJetWedge ((j4ClockChangeMatrix r f u).mulVec a)
          ((j4ClockChangeMatrix r f u).mulVec b) = opticalJetWedge a b) ∧
      opticalCauchyJet y_u u = (j4ClockChangeMatrix r f u).mulVec (opticalCauchyJet y_t (f u)) ∧
      iteratedDeriv 2 y_u u + opticalPotential (S ∘ f) u * y_u u =
        (r u * deriv f u ^ 2) * (iteratedDeriv 2 y_t (f u) + opticalPotential S (f u) * y_t (f u)) := by
  intro S f r y_t u hS hf hr hyt hdf hdet hru hrf
  set y_u : ℂ → ℂ := fun s => r s * y_t (f s)
  have hcov := (h53cov S f u hS hf hdf hdet).2
  have hopt : opticalPotential (S ∘ f) u =
      (deriv f u) ^ 2 * opticalPotential S (f u) + (1 / 2 : ℂ) * scalarSchwarzian f u := by
    have hdf2 : deriv f u ^ 2 ≠ 0 := pow_ne_zero 2 hdf
    have hmul := congrArg (fun z => deriv f u ^ 2 * z) hcov
    rw [← mul_assoc, mul_inv_cancel₀ hdf2, one_mul] at hmul
    unfold scalarSchwarzian
    linear_combination -hmul
  have hrf_u : r u ^ 2 * deriv f u = 1 := hrf.self_of_nhds
  have hdet_clk : (j4ClockChangeMatrix r f u).det = 1 := by
    simp only [j4ClockChangeMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination hrf_u
  have hwedge : ∀ a b : Fin 2 → ℂ,
      opticalJetWedge ((j4ClockChangeMatrix r f u).mulVec a)
        ((j4ClockChangeMatrix r f u).mulVec b) = opticalJetWedge a b := by
    intro a b
    simp only [opticalJetWedge, j4ClockChangeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (a 0 * b 1 - a 1 * b 0) * hrf_u
  have hdy_u : ∀ᶠ s in 𝓝 u,
      deriv y_u s = deriv r s * y_t (f s) + r s * (deriv y_t (f s) * deriv f s) := by
    filter_upwards [hr.eventually_analyticAt, hf.eventually_analyticAt,
      hf.continuousAt.eventually hyt.eventually_analyticAt] with s hrs hfs hyts
    have hcomp : HasDerivAt (fun x => y_t (f x)) (deriv y_t (f s) * deriv f s) s :=
      hyts.differentiableAt.hasDerivAt.comp s hfs.differentiableAt.hasDerivAt
    exact (hrs.differentiableAt.hasDerivAt.fun_mul hcomp).deriv
  have hjet : opticalCauchyJet y_u u =
      (j4ClockChangeMatrix r f u).mulVec (opticalCauchyJet y_t (f u)) := by
    funext i
    fin_cases i
    · change y_u u = (j4ClockChangeMatrix r f u).mulVec (opticalCauchyJet y_t (f u)) 0
      simp [opticalCauchyJet, j4ClockChangeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, y_u]
    · change deriv y_u u = (j4ClockChangeMatrix r f u).mulVec (opticalCauchyJet y_t (f u)) 1
      simp only [opticalCauchyJet, j4ClockChangeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hdy_u.self_of_nhds]
      ring
  have h1_ev : ∀ᶠ s in 𝓝 u, 2 * deriv r s * deriv f s + r s * iteratedDeriv 2 f s = 0 := by
    have hr_ne_ev : ∀ᶠ s in 𝓝 u, r s ≠ 0 := hr.continuousAt.eventually_ne hru
    have hrf_ev : ∀ᶠ s in 𝓝 u, (fun x => r x ^ 2 * deriv f x) =ᶠ[𝓝 s] fun _ => 1 :=
      eventually_eventually_nhds.mpr hrf
    filter_upwards [hr_ne_ev, hr.eventually_analyticAt, hf.eventually_analyticAt, hrf_ev] with
        s hrs_ne hrs hfs h1s
    have hd_lhs : HasDerivAt (fun x => r x ^ 2 * deriv f x)
        ((2 * r s * deriv r s) * deriv f s + r s ^ 2 * iteratedDeriv 2 f s) s := by
      have hr2 : HasDerivAt (fun x => r x ^ 2) (2 * r s * deriv r s) s := by
        have hrr := hrs.differentiableAt.hasDerivAt.fun_mul hrs.differentiableAt.hasDerivAt
        have hsq : (fun x => r x ^ 2) = fun x => r x * r x := funext fun x => sq (r x)
        rw [hsq]
        exact hrr.congr_deriv (by ring)
      have hfd2 : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact hfs.deriv.differentiableAt.hasDerivAt
      exact hr2.fun_mul hfd2
    have hd_zero : HasDerivAt (fun x => r x ^ 2 * deriv f x) 0 s :=
      (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq h1s
    have heq := hd_lhs.unique hd_zero
    have hfac : r s * (2 * deriv r s * deriv f s + r s * iteratedDeriv 2 f s) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hfac).resolve_left hrs_ne
  have h2u : 2 * deriv r u * deriv f u + r u * iteratedDeriv 2 f u = 0 := h1_ev.self_of_nhds
  have h3u : 2 * iteratedDeriv 2 r u * deriv f u + 3 * deriv r u * iteratedDeriv 2 f u +
      r u * iteratedDeriv 3 f u = 0 := by
    have hd_lhs : HasDerivAt (fun s => 2 * deriv r s * deriv f s + r s * iteratedDeriv 2 f s)
        (2 * iteratedDeriv 2 r u * deriv f u + 3 * deriv r u * iteratedDeriv 2 f u +
          r u * iteratedDeriv 3 f u) u := by
      have hr1 : HasDerivAt (deriv r) (iteratedDeriv 2 r u) u := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hr.deriv.differentiableAt.hasDerivAt
      have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hf.deriv.differentiableAt.hasDerivAt
      have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f u) u := by
        have hfan2 : AnalyticAt ℂ (iteratedDeriv 2 f) u := by
          have heq2 : iteratedDeriv 2 f = deriv (deriv f) := by
            funext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
          rw [heq2]; exact hf.deriv.deriv
        have h3 : iteratedDeriv 3 f u = deriv (iteratedDeriv 2 f) u :=
          congrFun (iteratedDeriv_succ (n := 2) (f := f)) u
        rw [h3]
        exact hfan2.differentiableAt.hasDerivAt
      have ha := ((hr1.const_mul 2).fun_mul hf1).fun_add (hr.differentiableAt.hasDerivAt.fun_mul hf2)
      refine ha.congr_deriv ?_
      ring
    have hd_zero : HasDerivAt (fun s => 2 * deriv r s * deriv f s + r s * iteratedDeriv 2 f s) 0 u :=
      (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq h1_ev
    exact hd_lhs.unique hd_zero
  have hr_schwarz : iteratedDeriv 2 r u + (1 / 2 : ℂ) * scalarSchwarzian f u * r u = 0 := by
    have h4 : 4 * deriv f u ^ 2 * (iteratedDeriv 2 r u + (1 / 2 : ℂ) * scalarSchwarzian f u * r u) = 0 := by
      unfold scalarSchwarzian
      have hclear : 4 * deriv f u ^ 2 *
          (iteratedDeriv 2 r u + (1 / 2 : ℂ) * (iteratedDeriv 3 f u / deriv f u -
            (3 / 2 : ℂ) * (iteratedDeriv 2 f u / deriv f u) ^ 2) * r u) =
          2 * deriv f u * (2 * iteratedDeriv 2 r u * deriv f u +
            3 * deriv r u * iteratedDeriv 2 f u + r u * iteratedDeriv 3 f u) -
          3 * iteratedDeriv 2 f u * (2 * deriv r u * deriv f u + r u * iteratedDeriv 2 f u) := by
        field_simp [hdf]
        ring
      rw [hclear, h3u, h2u]
      ring
    exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hdf))
  have hd2_yu : iteratedDeriv 2 y_u u =
      iteratedDeriv 2 r u * y_t (f u) +
      (2 * deriv r u * deriv f u + r u * iteratedDeriv 2 f u) * deriv y_t (f u) +
      r u * deriv f u ^ 2 * iteratedDeriv 2 y_t (f u) := by
    have hr1 : HasDerivAt (deriv r) (iteratedDeriv 2 r u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hr.deriv.differentiableAt.hasDerivAt
    have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f u) u := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hf.deriv.differentiableAt.hasDerivAt
    have hyt0 : HasDerivAt (fun s => y_t (f s)) (deriv y_t (f u) * deriv f u) u :=
      hyt.differentiableAt.hasDerivAt.comp u hf.differentiableAt.hasDerivAt
    have hyt1 : HasDerivAt (fun s => deriv y_t (f s)) (iteratedDeriv 2 y_t (f u) * deriv f u) u := by
      have hdd : HasDerivAt (deriv y_t) (iteratedDeriv 2 y_t (f u)) (f u) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hyt.deriv.differentiableAt.hasDerivAt
      exact hdd.comp u hf.differentiableAt.hasDerivAt
    have hterm1 := hr1.fun_mul hyt0
    have hterm2 := hr.differentiableAt.hasDerivAt.fun_mul (hyt1.fun_mul hf1)
    have hfull := (hterm1.fun_add hterm2).congr_of_eventuallyEq hdy_u
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfull.deriv]
    ring
  refine ⟨hopt, hdet_clk, hwedge, hjet, ?_⟩
  rw [hd2_yu, h2u, hopt]
  dsimp only [y_u]
  linear_combination y_t (f u) * hr_schwarz

/-! ### Section 4: Clauses (3) and (4) Exterior-Square Pencil and Completed Projective Pencil -/

private lemma j4_iR_sq {R : Type} [CommRing R] [Algebra ℂ R] :
    (algebraMap ℂ R Complex.I) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

private lemma j4_isUnit_iR {R : Type} [CommRing R] [Algebra ℂ R] :
    IsUnit (algebraMap ℂ R Complex.I) := by
  refine isUnit_iff_exists_inv.mpr ⟨-algebraMap ℂ R Complex.I, ?_⟩
  have h := j4_iR_sq (R := R)
  linear_combination -h

private lemma j4_pencilMat_eq {R : Type} [CommRing R] [Algebra ℂ R]
    (μ : Matrix (Fin 2) (Fin 2) R) (a b : R) :
    let iR : R := algebraMap ℂ R Complex.I
    j4PencilMat μ a b =
      !![0, a, -iR * b * μ 1 0, -iR * b * μ 1 1;
         -a, 0, iR * b * μ 0 0, iR * b * μ 0 1;
         iR * b * μ 1 0, -iR * b * μ 0 0, 0, 0;
         iR * b * μ 1 1, -iR * b * μ 0 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [j4PencilMat, i3ExteriorSquareMapOver, i3Block4, i3SympJOver,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two] <;>
    try ring

private lemma j4_pencilMat_mulVec {R : Type} [CommRing R] [Algebra ℂ R]
    (μ : Matrix (Fin 2) (Fin 2) R) (a b : R) (Z : Fin 4 → R) :
    let iR : R := algebraMap ℂ R Complex.I
    (j4PencilMat μ a b).mulVec Z =
      ![a * Z 1 - iR * b * (μ 1 0 * Z 2 + μ 1 1 * Z 3),
        -a * Z 0 + iR * b * (μ 0 0 * Z 2 + μ 0 1 * Z 3),
        iR * b * (μ 1 0 * Z 0 - μ 0 0 * Z 1),
        iR * b * (μ 1 1 * Z 0 - μ 0 1 * Z 1)] := by
  rw [j4_pencilMat_eq]
  funext r
  fin_cases r <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem j4_clause_3 (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1) :
    i3ExteriorSquareOfTractor trX = i3Block4 i3SympJ 0 0 0 ∧
    (∀ k : Point,
      i3ExteriorSquareOfTractor (trTheta k) =
        i3Block4 0 ((-Complex.I) • (i3SympJ * i3SolderMat k))
          ((-Complex.I) • ((i3SolderMat k).transpose * i3SympJ)) 0) ∧
    (∀ (a b : ℂ) (k : Point),
      a • i3ExteriorSquareOfTractor trX + b • i3ExteriorSquareOfTractor (trTheta k) =
        j4PencilMat (i3SolderMat k) a b) ∧
    LinearMap.ker (Matrix.toLin' (i3ExteriorSquareOfTractor trX)) = j4PointPlaneOver ℂ ∧
    (∀ k : Point, k ≠ 0 → metricPair FixedTangent.metric k k = 0 →
      j4IsNullWithUnit (i3SolderMat k) ∧
      ∀ z : ℂ,
        (j4PencilKer (i3SolderMat k) 1 z : Set (Fin 4 → ℂ)) =
          {Z | ∃ v : Fin 2 → ℂ, Z = i3TwistorCol ((Complex.I * z) • (i3SolderMat k).mulVec v) v}) := by
  have hX : i3ExteriorSquareOfTractor trX = i3Block4 i3SympJ 0 0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3ExteriorSquareOfTractor, i3ExteriorSquareMap, i3ExteriorSquareMapOver,
        trX, j4_trVec_zero_eval, j4_trVec_five_eval, j4_trMu_trVec, i3SolderMat,
        i3Block4, i3SympJ, i3SympJOver, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.transpose_apply]
  have hK : ∀ k : Point,
      i3ExteriorSquareOfTractor (trTheta k) =
        i3Block4 0 ((-Complex.I) • (i3SympJ * i3SolderMat k))
          ((-Complex.I) • ((i3SolderMat k).transpose * i3SympJ)) 0 := by
    intro k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [i3ExteriorSquareOfTractor, i3ExteriorSquareMap, i3ExteriorSquareMapOver,
        trTheta, j4_trVec_zero_eval, j4_trVec_five_eval, j4_trMu_trVec,
        i3Block4, i3SympJ, i3SympJOver]
  have hlin : ∀ (a b : ℂ) (k : Point),
      a • i3ExteriorSquareOfTractor trX + b • i3ExteriorSquareOfTractor (trTheta k) =
        j4PencilMat (i3SolderMat k) a b := by
    intro a b k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hX, hK, j4PencilMat, i3ExteriorSquareMapOver, i3Block4, i3SympJ, i3SympJOver]
  have hkerX : LinearMap.ker (Matrix.toLin' (i3ExteriorSquareOfTractor trX)) = j4PointPlaneOver ℂ := by
    ext Z
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply, hX, j4PointPlaneOver, Submodule.mem_span_pair]
    constructor
    · intro hZ
      have h0 : Z 1 = 0 := by
        simpa [i3Block4, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
          congrFun hZ 0
      have h1 : Z 0 = 0 := by
        simpa [i3Block4, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
          congrFun hZ 1
      refine ⟨Z 2, Z 3, ?_⟩
      funext i; fin_cases i <;> simp [j2Vec4Over, h0, h1]
    · rintro ⟨c, d, rfl⟩
      funext i
      fin_cases i <;>
        simp [j2Vec4Over, i3Block4, i3SympJ, i3SympJOver, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨hX, hK, hlin, hkerX, ?_⟩
  intro k hk_ne hnull
  have hdet0 : (i3SolderMat k).det = 0 := by
    have h1 := (hi3a.1.1 (i3SolderMat k)).2.1
    have h2 := hi3a.1.2.1 k k
    rw [h2, hnull] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left two_ne_zero
  have hunit : ∃ i j : Fin 2, IsUnit (i3SolderMat k i j) := by
    by_contra h
    push Not at h
    apply hk_ne
    funext ⟨a, b⟩
    simpa [i3SolderMat, isUnit_iff_ne_zero] using h a b
  refine ⟨⟨hdet0, hunit⟩, ?_⟩
  intro z
  ext Z
  simp only [SetLike.mem_coe, j4PencilKer, LinearMap.mem_ker, Matrix.toLin'_apply,
    Set.mem_ofPred_eq, j4_pencilMat_mulVec, Algebra.algebraMap_self, RingHom.id_apply]
  have hdet_eq : k (0, 0) * k (1, 1) - k (0, 1) * k (1, 0) = 0 := by
    simpa [Matrix.det_fin_two, i3SolderMat] using hdet0
  constructor
  · intro hZ
    have hr0 : Z 1 - Complex.I * z * (k (1, 0) * Z 2 + k (1, 1) * Z 3) = 0 := by
      simpa [i3SolderMat] using congrFun hZ 0
    have hr1 : -Z 0 + Complex.I * z * (k (0, 0) * Z 2 + k (0, 1) * Z 3) = 0 := by
      simpa [i3SolderMat] using congrFun hZ 1
    refine ⟨![Z 2, Z 3], ?_⟩
    funext i
    fin_cases i
    · change Z 0 = (Complex.I * z) * ((i3SolderMat k).mulVec ![Z 2, Z 3] 0)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, i3SolderMat, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -hr1
    · change Z 1 = (Complex.I * z) * ((i3SolderMat k).mulVec ![Z 2, Z 3] 1)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, i3SolderMat, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hr0
    · rfl
    · rfl
  · rintro ⟨v, rfl⟩
    funext i
    fin_cases i
    · simp [i3TwistorCol, i3SolderMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [i3TwistorCol, i3SolderMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · change Complex.I * z *
          (i3SolderMat k 1 0 * i3TwistorCol ((Complex.I * z) • (i3SolderMat k).mulVec v) v 0 -
            i3SolderMat k 0 0 * i3TwistorCol ((Complex.I * z) • (i3SolderMat k).mulVec v) v 1) = 0
      simp only [i3TwistorCol, i3SolderMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linear_combination -(Complex.I ^ 2 * z ^ 2 * v 1) * hdet_eq
    · change Complex.I * z *
          (i3SolderMat k 1 1 * i3TwistorCol ((Complex.I * z) • (i3SolderMat k).mulVec v) v 0 -
            i3SolderMat k 0 1 * i3TwistorCol ((Complex.I * z) • (i3SolderMat k).mulVec v) v 1) = 0
      simp only [i3TwistorCol, i3SolderMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linear_combination (Complex.I ^ 2 * z ^ 2 * v 0) * hdet_eq

private theorem j4_clause_4a :
    ∀ (R : Type) [CommRing R] (μ : Matrix (Fin 2) (Fin 2) R),
      j4IsNullWithUnit μ →
      ∃ (k α e w : Fin 2 → R),
        j4IsPrimitiveVec2 k ∧ j4IsPrimitiveVec2 α ∧
        μ = j4Outer2 k α ∧
        dotProduct α e = 0 ∧ dotProduct α w = 1 ∧
        (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 ∧
        (∀ v : Fin 2 → R, ∃ c : R, v = (dotProduct α v) • w + c • e) ∧
        {v : Fin 2 → R | dotProduct α v = 0} = (Submodule.span R {e} : Set (Fin 2 → R)) := by
  intro R _ μ ⟨hdet, i0, j0, ⟨u, hu⟩⟩
  have hdet' : μ 0 0 * μ 1 1 - μ 0 1 * μ 1 0 = 0 := by
    simpa [Matrix.det_fin_two] using hdet
  let k : Fin 2 → R := fun a => μ a j0
  let α : Fin 2 → R := fun b => (↑u⁻¹ : R) * μ i0 b
  have hk_prim : j4IsPrimitiveVec2 k := by
    fin_cases i0
    · exact Or.inl ⟨u, hu⟩
    · exact Or.inr ⟨u, hu⟩
  have hαj0 : α j0 = 1 := by
    change (↑u⁻¹ : R) * μ i0 j0 = 1
    rw [← hu]
    exact u.inv_mul
  have hα_prim : j4IsPrimitiveVec2 α := by
    fin_cases j0
    · exact Or.inl (by change IsUnit (α 0); rw [show α 0 = 1 from hαj0]; exact isUnit_one)
    · exact Or.inr (by change IsUnit (α 1); rw [show α 1 = 1 from hαj0]; exact isUnit_one)
  have hμ_eq : μ = j4Outer2 k α := by
    ext a b
    have hmul : (u : R) * μ a b = (u : R) * (k a * α b) := by
      have hu_mul : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
      have hrhs : (u : R) * (k a * α b) = μ a j0 * μ i0 b := by
        change (u : R) * (μ a j0 * ((↑u⁻¹ : R) * μ i0 b)) = μ a j0 * μ i0 b
        calc (u : R) * (μ a j0 * ((↑u⁻¹ : R) * μ i0 b))
            = ((u : R) * (↑u⁻¹ : R)) * (μ a j0 * μ i0 b) := by ring
          _ = μ a j0 * μ i0 b := by rw [hu_mul, one_mul]
      rw [hrhs, hu]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
      rcases hfin2 i0 with rfl | rfl <;> rcases hfin2 j0 with rfl | rfl <;>
        rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl <;>
        first | ring | linear_combination hdet' | linear_combination -hdet'
    calc μ a b = (↑u⁻¹ : R) * ((u : R) * μ a b) := by rw [← mul_assoc, u.inv_mul, one_mul]
      _ = (↑u⁻¹ : R) * ((u : R) * (k a * α b)) := by rw [hmul]
      _ = k a * α b := by rw [← mul_assoc, u.inv_mul, one_mul]
  have hbuild : ∀ (e w : Fin 2 → R),
      dotProduct α e = 0 → dotProduct α w = 1 →
      (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 →
      (∀ v : Fin 2 → R, ∃ c : R, v = (dotProduct α v) • w + c • e) ∧
      {v : Fin 2 → R | dotProduct α v = 0} = (Submodule.span R {e} : Set (Fin 2 → R)) := by
    intro e w hαe hαw hdew
    have hdew' : e 0 * w 1 - w 0 * e 1 = 1 := by simpa [Matrix.det_fin_two] using hdew
    have hαe' : α 0 * e 0 + α 1 * e 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hαe
    have hαw' : α 0 * w 0 + α 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hαw
    have hdecomp : ∀ v : Fin 2 → R, ∃ c : R, v = (dotProduct α v) • w + c • e := by
      intro v
      refine ⟨v 0 * w 1 - v 1 * w 0, ?_⟩
      have hα_form : α 0 = -e 1 ∧ α 1 = e 0 := by
        constructor
        · linear_combination w 1 * hαe' - e 1 * hαw' - α 0 * hdew'
        · linear_combination -w 0 * hαe' + e 0 * hαw' - α 1 * hdew'
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
      funext r
      rcases hfin2 r with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
          Fin.sum_univ_two, hα_form.1, hα_form.2]
        linear_combination -v 0 * hdew'
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
          Fin.sum_univ_two, hα_form.1, hα_form.2]
        linear_combination -v 1 * hdew'
    refine ⟨hdecomp, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · intro hv
      obtain ⟨c, hc⟩ := hdecomp v
      rw [hv, zero_smul, zero_add] at hc
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      linear_combination c * hαe'
  fin_cases j0
  · have hα0 : α 0 = 1 := hαj0
    let e : Fin 2 → R := ![α 1, -1]
    let w : Fin 2 → R := ![1, 0]
    have hαe : dotProduct α e = 0 := by simp [e, dotProduct, Fin.sum_univ_two, hα0]
    have hαw : dotProduct α w = 1 := by simp [w, dotProduct, Fin.sum_univ_two, hα0]
    have hdew : (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
      simp [e, w, Matrix.det_fin_two]
    exact ⟨k, α, e, w, hk_prim, hα_prim, hμ_eq, hαe, hαw, hdew, hbuild e w hαe hαw hdew⟩
  · have hα1 : α 1 = 1 := hαj0
    let e : Fin 2 → R := ![1, -α 0]
    let w : Fin 2 → R := ![0, 1]
    have hαe : dotProduct α e = 0 := by simp [e, dotProduct, Fin.sum_univ_two, hα1]
    have hαw : dotProduct α w = 1 := by simp [w, dotProduct, Fin.sum_univ_two, hα1]
    have hdew : (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 := by
      simp [e, w, Matrix.det_fin_two]
    exact ⟨k, α, e, w, hk_prim, hα_prim, hμ_eq, hαe, hαw, hdew, hbuild e w hαe hαw hdew⟩

private lemma j4_pencil_ker_prim {R : Type} [CommRing R] [Algebra ℂ R]
    (k α e w : Fin 2 → R) (hk_prim : j4IsPrimitiveVec2 k)
    (hαe : dotProduct α e = 0) (hαw : dotProduct α w = 1)
    (hdew : (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1)
    (a b : R) (hab : j4IsPrimitivePair a b) :
    j4PencilKer (j4Outer2 k α) a b = Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a b} := by
  set μ := j4Outer2 k α
  set iR : R := algebraMap ℂ R Complex.I
  have hiR_sq : iR ^ 2 = -1 := j4_iR_sq
  have hdew' : e 0 * w 1 - w 0 * e 1 = 1 := by simpa [Matrix.det_fin_two] using hdew
  have hαe' : α 0 * e 0 + α 1 * e 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hαe
  have hαw' : α 0 * w 0 + α 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hαw
  have hα_form : α 0 = -e 1 ∧ α 1 = e 0 := by
    constructor
    · linear_combination w 1 * hαe' - e 1 * hαw' - α 0 * hdew'
    · linear_combination -w 0 * hαe' + e 0 * hαw' - α 1 * hdew'
  have hk'_ex : ∃ k' : Fin 2 → R, k 0 * k' 1 - k 1 * k' 0 = 1 := by
    rcases hk_prim with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine ⟨![0, (↑u⁻¹ : R)], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      rw [← hu]; exact u.mul_inv
    · refine ⟨![-(↑u⁻¹ : R), 0], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub, mul_neg, neg_neg]
      rw [← hu]; exact u.mul_inv
  obtain ⟨k', hdkk'⟩ := hk'_ex
  have hk_cancel : ∀ c : R, c * k 0 = 0 → c * k 1 = 0 → c = 0 := by
    intro c h0 h1
    rcases hk_prim with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact u.mul_left_eq_zero.mp (by rwa [hu])
    · exact u.mul_left_eq_zero.mp (by rwa [hu])
  ext Z
  simp only [j4PencilKer, LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_pair,
    j4_pencilMat_mulVec]
  constructor
  · intro hZ
    have hr0 : a * Z 1 - iR * b * (k 1 * α 0 * Z 2 + k 1 * α 1 * Z 3) = 0 := by
      simpa [μ, j4Outer2] using congrFun hZ 0
    have hr1 : -a * Z 0 + iR * b * (k 0 * α 0 * Z 2 + k 0 * α 1 * Z 3) = 0 := by
      simpa [μ, j4Outer2] using congrFun hZ 1
    have hr2 : iR * b * (k 1 * α 0 * Z 0 - k 0 * α 0 * Z 1) = 0 := by
      simpa [μ, j4Outer2] using congrFun hZ 2
    have hr3 : iR * b * (k 1 * α 1 * Z 0 - k 0 * α 1 * Z 1) = 0 := by
      simpa [μ, j4Outer2] using congrFun hZ 3
    set s : R := α 0 * Z 2 + α 1 * Z 3
    have htop0 : a * Z 0 = iR * b * s * k 0 := by linear_combination -hr1
    have htop1 : a * Z 1 = iR * b * s * k 1 := by linear_combination hr0
    have hv0 : Z 2 = (Z 2 * w 1 - Z 3 * w 0) * e 0 + s * w 0 := by
      dsimp only [s]; rw [hα_form.1, hα_form.2]; linear_combination -Z 2 * hdew'
    have hv1 : Z 3 = (Z 2 * w 1 - Z 3 * w 0) * e 1 + s * w 1 := by
      dsimp only [s]; rw [hα_form.1, hα_form.2]; linear_combination -Z 3 * hdew'
    rcases hab with ⟨ua, hua⟩ | ⟨ub, hub⟩
    · refine ⟨Z 2 * w 1 - Z 3 * w 0, (↑ua⁻¹ : R) * s, ?_⟩
      have hua_inv : (↑ua⁻¹ : R) * a = 1 := by rw [← hua]; exact ua.inv_mul
      have hZ0 : Z 0 = (↑ua⁻¹ : R) * s * (iR * b * k 0) := by
        calc Z 0 = ((↑ua⁻¹ : R) * a) * Z 0 := by rw [hua_inv, one_mul]
          _ = (↑ua⁻¹ : R) * (a * Z 0) := by ring
          _ = (↑ua⁻¹ : R) * s * (iR * b * k 0) := by rw [htop0]; ring
      have hZ1 : Z 1 = (↑ua⁻¹ : R) * s * (iR * b * k 1) := by
        calc Z 1 = ((↑ua⁻¹ : R) * a) * Z 1 := by rw [hua_inv, one_mul]
          _ = (↑ua⁻¹ : R) * (a * Z 1) := by ring
          _ = (↑ua⁻¹ : R) * s * (iR * b * k 1) := by rw [htop1]; ring
      funext r
      fin_cases r
      · change (Z 2 * w 1 - Z 3 * w 0) * 0 + (↑ua⁻¹ : R) * s * (iR * b * k 0) = Z 0
        rw [hZ0]; ring
      · change (Z 2 * w 1 - Z 3 * w 0) * 0 + (↑ua⁻¹ : R) * s * (iR * b * k 1) = Z 1
        rw [hZ1]; ring
      · change (Z 2 * w 1 - Z 3 * w 0) * e 0 + (↑ua⁻¹ : R) * s * (a * w 0) = Z 2
        linear_combination -hv0 + (s * w 0) * hua_inv
      · change (Z 2 * w 1 - Z 3 * w 0) * e 1 + (↑ua⁻¹ : R) * s * (a * w 1) = Z 3
        linear_combination -hv1 + (s * w 1) * hua_inv
    · have hub_inv : (↑ub⁻¹ : R) * b = 1 := by rw [← hub]; exact ub.inv_mul
      have hku_cross : k 0 * Z 1 - k 1 * Z 0 = 0 := by
        have hcomb : iR * b * (k 0 * Z 1 - k 1 * Z 0) = 0 := by
          linear_combination -(w 0) * hr2 - (w 1) * hr3 -
            (iR * b * (k 0 * Z 1 - k 1 * Z 0)) * hαw'
        have hcancel_i : b * (k 0 * Z 1 - k 1 * Z 0) = 0 := by
          linear_combination (-iR) * hcomb + (b * (k 0 * Z 1 - k 1 * Z 0)) * hiR_sq
        linear_combination (↑ub⁻¹ : R) * hcancel_i - (k 0 * Z 1 - k 1 * Z 0) * hub_inv
      set lam : R := Z 0 * k' 1 - Z 1 * k' 0
      have hZ0_lam : Z 0 = lam * k 0 := by
        linear_combination -Z 0 * hdkk' + k' 0 * hku_cross
      have hZ1_lam : Z 1 = lam * k 1 := by
        linear_combination -Z 1 * hdkk' + k' 1 * hku_cross
      have ha_lam : a * lam = iR * b * s := by
        have hc0 : (a * lam - iR * b * s) * k 0 = 0 := by linear_combination htop0 - a * hZ0_lam
        have hc1 : (a * lam - iR * b * s) * k 1 = 0 := by linear_combination htop1 - a * hZ1_lam
        exact sub_eq_zero.mp (hk_cancel _ hc0 hc1)
      set d : R := (-iR) * (↑ub⁻¹ : R) * lam
      have hd_ib : iR * b * d = lam := by
        dsimp only [d]; linear_combination -(b * (↑ub⁻¹ : R) * lam) * hiR_sq + lam * hub_inv
      have hs_ad : s = a * d := by
        have h1 : iR * b * (s - a * d) = 0 := by linear_combination -ha_lam - a * hd_ib
        have h2 : b * (s - a * d) = 0 := by
          linear_combination (-iR) * h1 + (b * (s - a * d)) * hiR_sq
        apply sub_eq_zero.mp
        linear_combination (↑ub⁻¹ : R) * h2 - (s - a * d) * hub_inv
      refine ⟨Z 2 * w 1 - Z 3 * w 0, d, ?_⟩
      funext r
      fin_cases r
      · change (Z 2 * w 1 - Z 3 * w 0) * 0 + d * (iR * b * k 0) = Z 0
        rw [hZ0_lam, ← hd_ib]; ring
      · change (Z 2 * w 1 - Z 3 * w 0) * 0 + d * (iR * b * k 1) = Z 1
        rw [hZ1_lam, ← hd_ib]; ring
      · change (Z 2 * w 1 - Z 3 * w 0) * e 0 + d * (a * w 0) = Z 2
        linear_combination -hv0 - w 0 * hs_ad
      · change (Z 2 * w 1 - Z 3 * w 0) * e 1 + d * (a * w 1) = Z 3
        linear_combination -hv1 - w 1 * hs_ad
  · rintro ⟨c, d, rfl⟩
    funext r
    fin_cases r
    · change a * (c * 0 + d * (iR * b * k 1)) -
        iR * b * (k 1 * α 0 * (c * e 0 + d * (a * w 0)) + k 1 * α 1 * (c * e 1 + d * (a * w 1))) = 0
      linear_combination -(iR * b * c * k 1) * hαe' - (iR * b * d * a * k 1) * hαw'
    · change -a * (c * 0 + d * (iR * b * k 0)) +
        iR * b * (k 0 * α 0 * (c * e 0 + d * (a * w 0)) + k 0 * α 1 * (c * e 1 + d * (a * w 1))) = 0
      linear_combination (iR * b * c * k 0) * hαe' + (iR * b * d * a * k 0) * hαw'
    · change iR * b * (k 1 * α 0 * (c * 0 + d * (iR * b * k 0)) -
        k 0 * α 0 * (c * 0 + d * (iR * b * k 1))) = 0
      ring
    · change iR * b * (k 1 * α 1 * (c * 0 + d * (iR * b * k 0)) -
        k 0 * α 1 * (c * 0 + d * (iR * b * k 1))) = 0
      ring

private lemma j4_pencil_compl {R : Type} [CommRing R] [Algebra ℂ R]
    (k α e w : Fin 2 → R) (hk_prim : j4IsPrimitiveVec2 k)
    (hαe : dotProduct α e = 0) (hαw : dotProduct α w = 1)
    (hdew : (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1)
    (a b : R) (hab : j4IsPrimitivePair a b) :
    ∃ Q : Submodule R (Fin 4 → R),
      IsCompl (Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a b}) Q := by
  set iR : R := algebraMap ℂ R Complex.I
  have hiR_sq : iR ^ 2 = -1 := j4_iR_sq
  have hdew' : e 0 * w 1 - w 0 * e 1 = 1 := by simpa [Matrix.det_fin_two] using hdew
  have hαe' : α 0 * e 0 + α 1 * e 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hαe
  have hαw' : α 0 * w 0 + α 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hαw
  have hα_form : α 0 = -e 1 ∧ α 1 = e 0 := by
    constructor
    · linear_combination w 1 * hαe' - e 1 * hαw' - α 0 * hdew'
    · linear_combination -w 0 * hαe' + e 0 * hαw' - α 1 * hdew'
  have hk'_ex : ∃ k' : Fin 2 → R, k 0 * k' 1 - k 1 * k' 0 = 1 := by
    rcases hk_prim with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine ⟨![0, (↑u⁻¹ : R)], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      rw [← hu]; exact u.mul_inv
    · refine ⟨![-(↑u⁻¹ : R), 0], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub, mul_neg, neg_neg]
      rw [← hu]; exact u.mul_inv
  obtain ⟨k', hdkk'⟩ := hk'_ex
  have hew_zero : ∀ c d : R, c * e 0 + d * w 0 = 0 → c * e 1 + d * w 1 = 0 → c = 0 ∧ d = 0 := by
    intro c d h0 h1
    exact ⟨by linear_combination w 1 * h0 - w 0 * h1 - c * hdew',
      by linear_combination -e 1 * h0 + e 0 * h1 - d * hdew'⟩
  have hkk'_zero : ∀ c d : R, c * k 0 + d * k' 0 = 0 → c * k 1 + d * k' 1 = 0 → c = 0 ∧ d = 0 := by
    intro c d h0 h1
    exact ⟨by linear_combination k' 1 * h0 - k' 0 * h1 - c * hdkk',
      by linear_combination -k 1 * h0 + k 0 * h1 - d * hdkk'⟩
  rcases hab with ⟨ua, hua⟩ | ⟨ub, hub⟩
  · have hua_inv : (↑ua⁻¹ : R) * a = 1 := by rw [← hua]; exact ua.inv_mul
    refine ⟨Submodule.span R {j2Vec4Over k' 0, j2Vec4Over k 0}, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro Z ⟨hZ1, hZ2⟩
      obtain ⟨p1, p2, hp⟩ := Submodule.mem_span_pair.mp hZ1
      obtain ⟨q1, q2, hq⟩ := Submodule.mem_span_pair.mp hZ2
      have heq := hp.trans hq.symm
      have h2 : p1 * e 0 + (p2 * a) * w 0 = 0 := by
        have := congrFun heq 2
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] at this
        linear_combination this
      have h3 : p1 * e 1 + (p2 * a) * w 1 = 0 := by
        have := congrFun heq 3
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] at this
        linear_combination this
      obtain ⟨hp1, hp2a⟩ := hew_zero p1 (p2 * a) h2 h3
      have hp2 : p2 = 0 := ua.mul_left_eq_zero.mp (by rwa [hua])
      rw [← hp, hp1, hp2, zero_smul, zero_smul, add_zero]; rfl
    · rw [eq_top_iff]
      intro Z _
      set c1 : R := Z 0 * k' 1 - Z 1 * k' 0
      set c2 : R := k 0 * Z 1 - k 1 * Z 0
      set d1 : R := Z 2 * w 1 - Z 3 * w 0
      set d2 : R := α 0 * Z 2 + α 1 * Z 3
      have hZ_split : Z = (d1 • j4PencilGen1 e + ((↑ua⁻¹ : R) * d2) • j4PencilGen2 k w a b) +
          (c2 • j2Vec4Over k' 0 + (c1 - iR * b * (↑ua⁻¹ : R) * d2) • j2Vec4Over k 0) := by
        funext r; fin_cases r
        · change Z 0 = (d1 * 0 + (↑ua⁻¹ : R) * d2 * (iR * b * k 0)) +
            (c2 * k' 0 + (c1 - iR * b * (↑ua⁻¹ : R) * d2) * k 0)
          dsimp only [c1, c2]; linear_combination -Z 0 * hdkk'
        · change Z 1 = (d1 * 0 + (↑ua⁻¹ : R) * d2 * (iR * b * k 1)) +
            (c2 * k' 1 + (c1 - iR * b * (↑ua⁻¹ : R) * d2) * k 1)
          dsimp only [c1, c2]; linear_combination -Z 1 * hdkk'
        · change Z 2 = (d1 * e 0 + (↑ua⁻¹ : R) * d2 * (a * w 0)) + (c2 * 0 + _ * 0)
          dsimp only [d1, d2]; rw [hα_form.1, hα_form.2]
          linear_combination -Z 2 * hdew' - ((-e 1 * Z 2 + e 0 * Z 3) * w 0) * hua_inv
        · change Z 3 = (d1 * e 1 + (↑ua⁻¹ : R) * d2 * (a * w 1)) + (c2 * 0 + _ * 0)
          dsimp only [d1, d2]; rw [hα_form.1, hα_form.2]
          linear_combination -Z 3 * hdew' - ((-e 1 * Z 2 + e 0 * Z 3) * w 1) * hua_inv
      rw [hZ_split]
      exact Submodule.add_mem_sup
        (Submodule.mem_span_pair.mpr ⟨d1, (↑ua⁻¹ : R) * d2, rfl⟩)
        (Submodule.mem_span_pair.mpr ⟨c2, c1 - iR * b * (↑ua⁻¹ : R) * d2, rfl⟩)
  · have hub_inv : (↑ub⁻¹ : R) * b = 1 := by rw [← hub]; exact ub.inv_mul
    refine ⟨Submodule.span R {j2Vec4Over k' 0, j2Vec4Over 0 w}, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]
      intro Z ⟨hZ1, hZ2⟩
      obtain ⟨p1, p2, hp⟩ := Submodule.mem_span_pair.mp hZ1
      obtain ⟨q1, q2, hq⟩ := Submodule.mem_span_pair.mp hZ2
      have heq := hp.trans hq.symm
      have h0 : (p2 * iR * b) * k 0 + (-q1) * k' 0 = 0 := by
        have := congrFun heq 0
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at this
        linear_combination this
      have h1 : (p2 * iR * b) * k 1 + (-q1) * k' 1 = 0 := by
        have := congrFun heq 1
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at this
        linear_combination this
      obtain ⟨hp2ib, _⟩ := hkk'_zero _ _ h0 h1
      have hp2 : p2 = 0 := by
        have h1' : p2 * b = 0 := by linear_combination (-iR) * hp2ib + (p2 * b) * hiR_sq
        exact ub.mul_left_eq_zero.mp (by rwa [hub])
      have h2 : p1 * e 0 + (-q2) * w 0 = 0 := by
        have := congrFun heq 2
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val, hp2, zero_mul, add_zero] at this
        linear_combination this
      have h3 : p1 * e 1 + (-q2) * w 1 = 0 := by
        have := congrFun heq 3
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val, hp2, zero_mul, add_zero] at this
        linear_combination this
      obtain ⟨hp1, _⟩ := hew_zero _ _ h2 h3
      rw [← hp, hp1, hp2, zero_smul, zero_smul, add_zero]; rfl
    · rw [eq_top_iff]
      intro Z _
      set c1 : R := Z 0 * k' 1 - Z 1 * k' 0
      set c2 : R := k 0 * Z 1 - k 1 * Z 0
      set d1 : R := Z 2 * w 1 - Z 3 * w 0
      set d2 : R := α 0 * Z 2 + α 1 * Z 3
      set p2 : R := (-iR) * (↑ub⁻¹ : R) * c1
      have hp2_ib : p2 * (iR * b) = c1 := by
        dsimp only [p2]; linear_combination -(b * (↑ub⁻¹ : R) * c1) * hiR_sq + c1 * hub_inv
      have hZ_split : Z = (d1 • j4PencilGen1 e + p2 • j4PencilGen2 k w a b) +
          (c2 • j2Vec4Over k' 0 + (d2 - p2 * a) • j2Vec4Over 0 w) := by
        funext r; fin_cases r
        · change Z 0 = (d1 * 0 + p2 * (iR * b * k 0)) + (c2 * k' 0 + (d2 - p2 * a) * 0)
          linear_combination -Z 0 * hdkk' - k 0 * hp2_ib
        · change Z 1 = (d1 * 0 + p2 * (iR * b * k 1)) + (c2 * k' 1 + (d2 - p2 * a) * 0)
          linear_combination -Z 1 * hdkk' - k 1 * hp2_ib
        · change Z 2 = (d1 * e 0 + p2 * (a * w 0)) + (c2 * 0 + (d2 - p2 * a) * w 0)
          dsimp only [d1, d2]; rw [hα_form.1, hα_form.2]; linear_combination -Z 2 * hdew'
        · change Z 3 = (d1 * e 1 + p2 * (a * w 1)) + (c2 * 0 + (d2 - p2 * a) * w 1)
          dsimp only [d1, d2]; rw [hα_form.1, hα_form.2]; linear_combination -Z 3 * hdew'
      rw [hZ_split]
      exact Submodule.add_mem_sup
        (Submodule.mem_span_pair.mpr ⟨d1, p2, rfl⟩)
        (Submodule.mem_span_pair.mpr ⟨c2, d2 - p2 * a, rfl⟩)

private lemma j4_pencil_minor_unit {R : Type} [CommRing R] [Algebra ℂ R] [IsLocalRing R]
    (k α w : Fin 2 → R) (hk_prim : j4IsPrimitiveVec2 k) (hαw : dotProduct α w = 1)
    (a b : R) (hab : j4IsPrimitivePair a b) :
    ∃ r s : Fin 2 → Fin 4, IsUnit ((j4PencilMat (j4Outer2 k α) a b).submatrix r s).det := by
  set iR : R := algebraMap ℂ R Complex.I
  have hiR_sq : iR ^ 2 = -1 := j4_iR_sq
  have hαw' : α 0 * w 0 + α 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hαw
  have hα_prim : IsUnit (α 0) ∨ IsUnit (α 1) := by
    by_contra h
    push Not at h
    have h0 : α 0 * w 0 ∈ IsLocalRing.maximalIdeal R :=
      Ideal.mul_mem_right (w 0) _ ((IsLocalRing.mem_maximalIdeal (α 0)).mpr (mem_nonunits_iff.mpr h.1))
    have h1 : α 1 * w 1 ∈ IsLocalRing.maximalIdeal R :=
      Ideal.mul_mem_right (w 1) _ ((IsLocalRing.mem_maximalIdeal (α 1)).mpr (mem_nonunits_iff.mpr h.2))
    have hsum : α 0 * w 0 + α 1 * w 1 ∈ IsLocalRing.maximalIdeal R := Ideal.add_mem _ h0 h1
    rw [hαw'] at hsum
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hsum isUnit_one)
  rcases hab with ha | hb
  · refine ⟨![0, 1], ![0, 1], ?_⟩
    have hdet_eq : ((j4PencilMat (j4Outer2 k α) a b).submatrix ![0, 1] ![0, 1]).det = a * a := by
      rw [Matrix.det_fin_two]
      simp [Matrix.submatrix_apply, j4_pencilMat_eq]
    rw [hdet_eq]; exact ha.mul ha
  · rcases hk_prim with hk0 | hk1 <;> rcases hα_prim with hα0 | hα1
    · refine ⟨![1, 2], ![1, 2], ?_⟩
      have hdet_eq : ((j4PencilMat (j4Outer2 k α) a b).submatrix ![1, 2] ![1, 2]).det =
          -(b * k 0 * α 0) * (b * k 0 * α 0) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, j4_pencilMat_eq, j4Outer2, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        linear_combination (b ^ 2 * k 0 ^ 2 * α 0 ^ 2) * hiR_sq
      rw [hdet_eq]; exact ((hb.mul hk0).mul hα0).neg.mul ((hb.mul hk0).mul hα0)
    · refine ⟨![1, 3], ![1, 3], ?_⟩
      have hdet_eq : ((j4PencilMat (j4Outer2 k α) a b).submatrix ![1, 3] ![1, 3]).det =
          -(b * k 0 * α 1) * (b * k 0 * α 1) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, j4_pencilMat_eq, j4Outer2, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        linear_combination (b ^ 2 * k 0 ^ 2 * α 1 ^ 2) * hiR_sq
      rw [hdet_eq]; exact ((hb.mul hk0).mul hα1).neg.mul ((hb.mul hk0).mul hα1)
    · refine ⟨![0, 2], ![0, 2], ?_⟩
      have hdet_eq : ((j4PencilMat (j4Outer2 k α) a b).submatrix ![0, 2] ![0, 2]).det =
          -(b * k 1 * α 0) * (b * k 1 * α 0) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, j4_pencilMat_eq, j4Outer2, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        linear_combination (b ^ 2 * k 1 ^ 2 * α 0 ^ 2) * hiR_sq
      rw [hdet_eq]; exact ((hb.mul hk1).mul hα0).neg.mul ((hb.mul hk1).mul hα0)
    · refine ⟨![0, 3], ![0, 3], ?_⟩
      have hdet_eq : ((j4PencilMat (j4Outer2 k α) a b).submatrix ![0, 3] ![0, 3]).det =
          -(b * k 1 * α 1) * (b * k 1 * α 1) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, j4_pencilMat_eq, j4Outer2, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        linear_combination (b ^ 2 * k 1 ^ 2 * α 1 ^ 2) * hiR_sq
      rw [hdet_eq]; exact ((hb.mul hk1).mul hα1).neg.mul ((hb.mul hk1).mul hα1)

private theorem j4_clause_4b :
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] [IsLocalRing R]
      (k α e w : Fin 2 → R),
      j4IsPrimitiveVec2 k →
      dotProduct α e = 0 → dotProduct α w = 1 →
      (!![e 0, w 0; e 1, w 1] : Matrix (Fin 2) (Fin 2) R).det = 1 →
      let μ := j4Outer2 k α
      (∀ (a b : R), j4IsPrimitivePair a b →
        j4PencilKer μ a b = Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a b} ∧
        LinearIndependent R (![j4PencilGen1 e, j4PencilGen2 k w a b] : Fin 2 → Fin 4 → R) ∧
        (∃ Q : Submodule R (Fin 4 → R), IsCompl (j4PencilKer μ a b) Q) ∧
        i3Pfaffian4Over (j4PencilMat μ a b) = 0 ∧
        (∃ r s : Fin 2 → Fin 4, IsUnit ((j4PencilMat μ a b).submatrix r s).det) ∧
        j4PencilLineOver e ≤ j4PencilKer μ a b ∧
        j4PencilKer μ a b ≤ j4PencilHyperplaneOver k e w) ∧
      j4PencilKer μ 1 0 = j4PointPlaneOver R ∧
      j4PencilKer μ 0 1 = Submodule.span R {j4PencilGen1 e, j2Vec4Over k 0} ∧
      j4PencilKer μ 1 0 ⊓ j4PencilKer μ 0 1 = j4PencilLineOver e ∧
      j4PencilKer μ 1 0 ⊔ j4PencilKer μ 0 1 = j4PencilHyperplaneOver k e w ∧
      (∀ (a₁ b₁ a₂ b₂ : R), j4IsPrimitivePair a₁ b₁ → j4IsPrimitivePair a₂ b₂ →
        (j4PencilKer μ a₁ b₁ = j4PencilKer μ a₂ b₂ ↔
          ∃ u : Rˣ, a₂ = (u : R) * a₁ ∧ b₂ = (u : R) * b₁)) ∧
      (∀ K : Submodule R (Fin 4 → R),
        j4IsIntermediatePencilPlane k e w K ↔
          ∃ a b : R, j4IsPrimitivePair a b ∧ K = j4PencilKer μ a b) := by
  intro R _ _ _ k α e w hk_prim hαe hαw hdew
  set μ : Matrix (Fin 2) (Fin 2) R := j4Outer2 k α
  set iR : R := algebraMap ℂ R Complex.I
  have hiR_sq : iR ^ 2 = -1 := j4_iR_sq
  have hiR_u : IsUnit iR := j4_isUnit_iR
  have hdew' : e 0 * w 1 - w 0 * e 1 = 1 := by simpa [Matrix.det_fin_two] using hdew
  have hαe' : α 0 * e 0 + α 1 * e 1 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using hαe
  have hαw' : α 0 * w 0 + α 1 * w 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hαw
  have hα_form : α 0 = -e 1 ∧ α 1 = e 0 := by
    constructor
    · linear_combination w 1 * hαe' - e 1 * hαw' - α 0 * hdew'
    · linear_combination -w 0 * hαe' + e 0 * hαw' - α 1 * hdew'
  have hk_cancel : ∀ c : R, c * k 0 = 0 → c * k 1 = 0 → c = 0 := by
    intro c h0 h1
    rcases hk_prim with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact u.mul_left_eq_zero.mp (by rwa [hu])
    · exact u.mul_left_eq_zero.mp (by rwa [hu])
  have hew_zero : ∀ c d : R, c * e 0 + d * w 0 = 0 → c * e 1 + d * w 1 = 0 → c = 0 ∧ d = 0 := by
    intro c d h0 h1
    exact ⟨by linear_combination w 1 * h0 - w 0 * h1 - c * hdew',
      by linear_combination -e 1 * h0 + e 0 * h1 - d * hdew'⟩
  have hker_prim := j4_pencil_ker_prim k α e w hk_prim hαe hαw hdew
  have hprim_all : ∀ (a b : R), j4IsPrimitivePair a b →
      j4PencilKer μ a b = Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a b} ∧
      LinearIndependent R (![j4PencilGen1 e, j4PencilGen2 k w a b] : Fin 2 → Fin 4 → R) ∧
      (∃ Q : Submodule R (Fin 4 → R), IsCompl (j4PencilKer μ a b) Q) ∧
      i3Pfaffian4Over (j4PencilMat μ a b) = 0 ∧
      (∃ r s : Fin 2 → Fin 4, IsUnit ((j4PencilMat μ a b).submatrix r s).det) ∧
      j4PencilLineOver e ≤ j4PencilKer μ a b ∧
      j4PencilKer μ a b ≤ j4PencilHyperplaneOver k e w := by
    intro a b hab
    have hker := hker_prim a b hab
    have hli : LinearIndependent R (![j4PencilGen1 e, j4PencilGen2 k w a b] : Fin 2 → Fin 4 → R) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : c 0 • j4PencilGen1 e + c 1 • j4PencilGen2 k w a b = 0 := by
        simpa [Fin.sum_univ_two] using hc
      have h2 : c 0 * e 0 + (c 1 * a) * w 0 = 0 := by
        have := congrFun hc' 2
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] at this
        linear_combination this
      have h3 : c 0 * e 1 + (c 1 * a) * w 1 = 0 := by
        have := congrFun hc' 3
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val] at this
        linear_combination this
      obtain ⟨hc0, hc1a⟩ := hew_zero (c 0) (c 1 * a) h2 h3
      have htop0 : (c 1 * iR * b) * k 0 = 0 := by
        have := congrFun hc' 0
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at this
        linear_combination this
      have htop1 : (c 1 * iR * b) * k 1 = 0 := by
        have := congrFun hc' 1
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at this
        linear_combination this
      have hc1b : c 1 * b = 0 := by
        have h1 := hk_cancel _ htop0 htop1
        linear_combination (-iR) * h1 + (c 1 * b) * hiR_sq
      have hc1 : c 1 = 0 := by
        rcases hab with ⟨ua, hua⟩ | ⟨ub, hub⟩
        · exact ua.mul_left_eq_zero.mp (by rwa [hua])
        · exact ub.mul_left_eq_zero.mp (by rwa [hub])
      intro i; fin_cases i <;> assumption
    have hcompl : ∃ Q : Submodule R (Fin 4 → R), IsCompl (j4PencilKer μ a b) Q := by
      rw [hker]; exact j4_pencil_compl k α e w hk_prim hαe hαw hdew a b hab
    have hpf : i3Pfaffian4Over (j4PencilMat μ a b) = 0 := by
      rw [j4_pencilMat_eq]; simp [i3Pfaffian4Over, μ, j4Outer2]; ring
    have hminor := j4_pencil_minor_unit k α w hk_prim hαw a b hab
    have hline_le : j4PencilLineOver e ≤ j4PencilKer μ a b := by
      rw [hker, j4PencilLineOver]
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    have hle_hyp : j4PencilKer μ a b ≤ j4PencilHyperplaneOver k e w := by
      rw [hker, j4PencilHyperplaneOver, Submodule.span_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rcases Set.mem_singleton_iff.mp hx' with rfl
        have hgen2 : j4PencilGen2 k w a b =
            (iR * b) • j2Vec4Over k 0 + a • j2Vec4Over 0 w := by
          funext r; fin_cases r <;> simp [j4PencilGen2, j2Vec4Over, iR]
        rw [hgen2]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    exact ⟨hker, hli, hcompl, hpf, hminor, hline_le, hle_hyp⟩
  have h10 : j4PencilKer μ 1 0 = j4PointPlaneOver R := by
    rw [hker_prim 1 0 (Or.inl isUnit_one)]
    have hgen10 : j4PencilGen2 k w 1 0 = j2Vec4Over 0 w := by
      funext r; fin_cases r <;> simp [j4PencilGen2, j2Vec4Over]
    rw [hgen10]
    ext Z
    simp only [j4PointPlaneOver, Submodule.mem_span_pair]
    constructor
    · rintro ⟨c, d, rfl⟩
      refine ⟨c * e 0 + d * w 0, c * e 1 + d * w 1, ?_⟩
      funext r; fin_cases r <;> simp [j4PencilGen1, j2Vec4Over]
    · rintro ⟨c, d, rfl⟩
      refine ⟨c * w 1 - d * w 0, α 0 * c + α 1 * d, ?_⟩
      funext r; fin_cases r
      · simp [j4PencilGen1, j2Vec4Over]
      · simp [j4PencilGen1, j2Vec4Over]
      · change (c * w 1 - d * w 0) * e 0 + (α 0 * c + α 1 * d) * w 0 = c * 1 + d * 0
        rw [hα_form.1, hα_form.2]; linear_combination c * hdew'
      · change (c * w 1 - d * w 0) * e 1 + (α 0 * c + α 1 * d) * w 1 = c * 0 + d * 1
        rw [hα_form.1, hα_form.2]; linear_combination d * hdew'
  have h01 : j4PencilKer μ 0 1 = Submodule.span R {j4PencilGen1 e, j2Vec4Over k 0} := by
    rw [hker_prim 0 1 (Or.inr isUnit_one)]
    have hgen01 : j4PencilGen2 k w 0 1 = iR • j2Vec4Over k 0 := by
      funext r; fin_cases r <;> simp [j4PencilGen2, j2Vec4Over, iR]
    rw [hgen01]
    ext Z
    simp only [Submodule.mem_span_pair]
    constructor
    · rintro ⟨c, d, rfl⟩
      exact ⟨c, d * iR, by rw [mul_smul]⟩
    · rintro ⟨c, d, rfl⟩
      refine ⟨c, d * (-iR), ?_⟩
      rw [smul_smul]
      have : d * (-iR) * iR = d := by linear_combination -d * hiR_sq
      rw [this]
  have hinf : j4PencilKer μ 1 0 ⊓ j4PencilKer μ 0 1 = j4PencilLineOver e := by
    apply le_antisymm
    · intro Z ⟨hZ1, hZ2⟩
      rw [hker_prim 1 0 (Or.inl isUnit_one)] at hZ1
      rw [h01] at hZ2
      obtain ⟨c1, d1, h1⟩ := Submodule.mem_span_pair.mp hZ1
      obtain ⟨c2, d2, h2⟩ := Submodule.mem_span_pair.mp hZ2
      have heq := h1.trans h2.symm
      have hr2 : (c1 - c2) * e 0 + d1 * w 0 = 0 := by
        have := congrFun heq 2
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val, one_mul, mul_zero,
          add_zero] at this
        linear_combination this
      have hr3 : (c1 - c2) * e 1 + d1 * w 1 = 0 := by
        have := congrFun heq 3
        simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val, one_mul, mul_zero,
          add_zero] at this
        linear_combination this
      obtain ⟨_, hd1⟩ := hew_zero _ _ hr2 hr3
      rw [j4PencilLineOver, Submodule.mem_span_singleton]
      exact ⟨c1, by rw [← h1, hd1, zero_smul, add_zero]⟩
    · exact le_inf (hprim_all 1 0 (Or.inl isUnit_one)).2.2.2.2.2.1
        (hprim_all 0 1 (Or.inr isUnit_one)).2.2.2.2.2.1
  have hsup : j4PencilKer μ 1 0 ⊔ j4PencilKer μ 0 1 = j4PencilHyperplaneOver k e w := by
    apply le_antisymm
    · exact sup_le (hprim_all 1 0 (Or.inl isUnit_one)).2.2.2.2.2.2
        (hprim_all 0 1 (Or.inr isUnit_one)).2.2.2.2.2.2
    · rw [j4PencilHyperplaneOver, Submodule.span_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · refine Submodule.mem_sup_right ?_
        rw [h01]
        exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · rcases Set.mem_insert_iff.mp hx' with rfl | hx''
        · exact Submodule.mem_sup_left ((hprim_all 1 0 (Or.inl isUnit_one)).2.2.2.2.2.1
            (Submodule.subset_span (Set.mem_singleton _)))
        · rcases Set.mem_singleton_iff.mp hx'' with rfl
          refine Submodule.mem_sup_left ?_
          rw [hker_prim 1 0 (Or.inl isUnit_one)]
          have hgen10 : j2Vec4Over 0 w = j4PencilGen2 k w 1 0 := by
            funext r; fin_cases r <;> simp [j4PencilGen2, j2Vec4Over]
          rw [hgen10]
          exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hproj_eq : ∀ (a₁ b₁ a₂ b₂ : R), j4IsPrimitivePair a₁ b₁ → j4IsPrimitivePair a₂ b₂ →
      (j4PencilKer μ a₁ b₁ = j4PencilKer μ a₂ b₂ ↔
        ∃ u : Rˣ, a₂ = (u : R) * a₁ ∧ b₂ = (u : R) * b₁) := by
    intro a₁ b₁ a₂ b₂ h1 h2
    rw [hker_prim a₁ b₁ h1, hker_prim a₂ b₂ h2]
    constructor
    · intro hEq
      have hmem21 : j4PencilGen2 k w a₂ b₂ ∈
          Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a₁ b₁} := by
        rw [hEq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hmem12 : j4PencilGen2 k w a₁ b₁ ∈
          Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w a₂ b₂} := by
        rw [← hEq]; exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have extract_ratio : ∀ (x₁ y₁ x₂ y₂ : R),
          j4PencilGen2 k w x₂ y₂ ∈ Submodule.span R {j4PencilGen1 e, j4PencilGen2 k w x₁ y₁} →
          ∃ d : R, x₂ = d * x₁ ∧ y₂ = d * y₁ := by
        intro x₁ y₁ x₂ y₂ hm
        obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp hm
        have hr2 : c * e 0 + (d * x₁ - x₂) * w 0 = 0 := by
          have := congrFun hcd 2
          simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Fin.isValue, Matrix.cons_val] at this
          linear_combination this
        have hr3 : c * e 1 + (d * x₁ - x₂) * w 1 = 0 := by
          have := congrFun hcd 3
          simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Fin.isValue, Matrix.cons_val] at this
          linear_combination this
        obtain ⟨_, hx⟩ := hew_zero _ _ hr2 hr3
        have ht0 : (iR * (d * y₁ - y₂)) * k 0 = 0 := by
          have := congrFun hcd 0
          simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero] at this
          linear_combination this
        have ht1 : (iR * (d * y₁ - y₂)) * k 1 = 0 := by
          have := congrFun hcd 1
          simp only [j4PencilGen1, j4PencilGen2, j2Vec4Over, Pi.add_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at this
          linear_combination this
        have hy : d * y₁ - y₂ = 0 := by
          linear_combination (-iR) * hk_cancel _ ht0 ht1 + (d * y₁ - y₂) * hiR_sq
        exact ⟨d, (sub_eq_zero.mp hx).symm, (sub_eq_zero.mp hy).symm⟩
      obtain ⟨d, ha2, hb2⟩ := extract_ratio a₁ b₁ a₂ b₂ hmem21
      obtain ⟨d', ha1, hb1⟩ := extract_ratio a₂ b₂ a₁ b₁ hmem12
      have hdd' : d * d' = 1 := by
        rcases h1 with ⟨ua, hua⟩ | ⟨ub, hub⟩
        · have : (d' * d - 1) * (ua : R) = 0 := by rw [hua]; linear_combination -ha1 - d' * ha2
          linear_combination ua.mul_left_eq_zero.mp this
        · have : (d' * d - 1) * (ub : R) = 0 := by rw [hub]; linear_combination -hb1 - d' * hb2
          linear_combination ub.mul_left_eq_zero.mp this
      exact ⟨⟨d, d', hdd', by rw [mul_comm]; exact hdd'⟩, ha2, hb2⟩
    · rintro ⟨u, rfl, rfl⟩
      have hgen_sc : j4PencilGen2 k w ((u : R) * a₁) ((u : R) * b₁) =
          (u : R) • j4PencilGen2 k w a₁ b₁ := by
        funext r; fin_cases r <;> simp [j4PencilGen2, j2Vec4Over] <;> ring
      rw [hgen_sc]
      ext Z
      simp only [Submodule.mem_span_pair]
      constructor
      · rintro ⟨c, d, rfl⟩
        exact ⟨c, d * (↑u⁻¹ : R), by rw [smul_smul, mul_assoc, u.inv_mul, mul_one]⟩
      · rintro ⟨c, d, rfl⟩
        exact ⟨c, d * (u : R), by rw [mul_smul]⟩
  have hinter : ∀ K : Submodule R (Fin 4 → R),
      j4IsIntermediatePencilPlane k e w K ↔
        ∃ a b : R, j4IsPrimitivePair a b ∧ K = j4PencilKer μ a b := by
    intro K
    constructor
    · rintro ⟨c1, c2, hprim, rfl⟩
      have hab' : j4IsPrimitivePair c2 ((-iR) * c1) := by
        rcases hprim with h1 | h2
        · exact Or.inr (hiR_u.neg.mul h1)
        · exact Or.inl h2
      refine ⟨c2, (-iR) * c1, hab', ?_⟩
      rw [hker_prim c2 ((-iR) * c1) hab']
      have hg : j4PencilGen2 k w c2 ((-iR) * c1) = j2Vec4Over (c1 • k) (c2 • w) := by
        funext r; fin_cases r
        · change (iR * ((-iR) * c1)) * k 0 = c1 * k 0; linear_combination -(c1 * k 0) * hiR_sq
        · change (iR * ((-iR) * c1)) * k 1 = c1 * k 1; linear_combination -(c1 * k 1) * hiR_sq
        · rfl
        · rfl
      rw [hg]; rfl
    · rintro ⟨a, b, hab, rfl⟩
      refine ⟨iR * b, a, ?_, hker_prim a b hab⟩
      rcases hab with ha | hb
      · exact Or.inr ha
      · exact Or.inl (hiR_u.mul hb)
  exact ⟨hprim_all, h10, h01, hinf, hsup, hproj_eq, hinter⟩

private theorem j4_clause_4c :
    ∀ (R S : Type) [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
      (f : R →ₐ[ℂ] S) (μ : Matrix (Fin 2) (Fin 2) R) (k w e : Fin 2 → R) (a b : R),
      (j4PencilMat μ a b).map f = j4PencilMat (μ.map f) (f a) (f b) ∧
      (fun i => f (j4PencilGen1 e i)) = j4PencilGen1 (fun j => f (e j)) ∧
      (fun i => f (j4PencilGen2 k w a b i)) =
        j4PencilGen2 (fun j => f (k j)) (fun j => f (w j)) (f a) (f b) := by
  intro R S _ _ _ _ f μ k w e a b
  have hfI : f (algebraMap ℂ R Complex.I) = algebraMap ℂ S Complex.I := f.commutes Complex.I
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.map_apply, j4_pencilMat_eq, j4_pencilMat_eq]
    fin_cases i <;> fin_cases j <;> simp [hfI]
  · funext i
    fin_cases i <;> simp [j4PencilGen1, j2Vec4Over]
  · funext i
    fin_cases i <;> simp [j4PencilGen2, j2Vec4Over, hfI]

private theorem j4_clause_4d (h6hom : T_6_jet_trunc_ring_hom) (h6res : T_6_jet_trunc_residue) :
    ∀ (M : ℕ) (μ_fam : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j : Fin 2, AnalyticAt ℂ (fun ε => μ_fam ε i j) 0) →
      (∀ᶠ ε in 𝓝 (0 : ℂ), (μ_fam ε).det = 0) →
      μ_fam 0 ≠ 0 →
      j4IsNullWithUnit (j4JetMat M μ_fam) ∧
      (j4JetMat M μ_fam).map (Amplitude.residue M) = μ_fam 0 ∧
      ∀ a b : Amplitude.JetAlgebra M,
        (j4PencilMat (j4JetMat M μ_fam) a b).map (Amplitude.residue M) =
          j4PencilMat (μ_fam 0) (Amplitude.residue M a) (Amplitude.residue M b) := by
  intro M μ_fam han hdet_ev hne0
  have hdet0 : (j4JetMat M μ_fam).det = 0 := by
    have h00_11_an : AnalyticAt ℂ (fun ε => μ_fam ε 0 0 * μ_fam ε 1 1) 0 :=
      (han 0 0).fun_mul (han 1 1)
    have h01_10_an : AnalyticAt ℂ (fun ε => μ_fam ε 0 1 * μ_fam ε 1 0) 0 :=
      (han 0 1).fun_mul (han 1 0)
    have hmul00_11 := (h6hom M _ _ (han 0 0) (han 1 1)).2.1
    have hmul01_10 := (h6hom M _ _ (han 0 1) (han 1 0)).2.1
    have hneg_an : AnalyticAt ℂ (fun ε => -(μ_fam ε 0 1 * μ_fam ε 1 0)) 0 := h01_10_an.fun_neg
    have hneg_eq : jetTrunc M (fun ε => -(μ_fam ε 0 1 * μ_fam ε 1 0)) =
        -jetTrunc M (fun ε => μ_fam ε 0 1 * μ_fam ε 1 0) := by
      have h1 := (h6hom M (fun _ => (-1 : ℂ)) (fun ε => μ_fam ε 0 1 * μ_fam ε 1 0)
        analyticAt_const h01_10_an).2.1
      have hc := (h6hom M (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const analyticAt_const).2.2 (-1)
      rw [hc, map_neg, map_one, neg_one_mul] at h1
      simpa [neg_one_mul] using h1
    have hsub_eq : jetTrunc M (fun ε => μ_fam ε 0 0 * μ_fam ε 1 1) -
        jetTrunc M (fun ε => μ_fam ε 0 1 * μ_fam ε 1 0) =
        jetTrunc M (fun ε => (μ_fam ε).det) := by
      rw [sub_eq_add_neg, ← hneg_eq, ← (h6hom M _ _ h00_11_an hneg_an).1]
      refine j4_jetTrunc_congr M (Filter.Eventually.of_forall fun ε => ?_)
      simp [Matrix.det_fin_two, sub_eq_add_neg]
    have h0_eq : jetTrunc M (fun ε => (μ_fam ε).det) = 0 := by
      rw [j4_jetTrunc_congr M hdet_ev,
        (h6hom M (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const analyticAt_const).2.2 0,
        map_zero]
    simp only [Matrix.det_fin_two, j4JetMat, Matrix.of_apply]
    rw [← hmul00_11, ← hmul01_10, hsub_eq, h0_eq]
  have hunit : ∃ i j : Fin 2, IsUnit (j4JetMat M μ_fam i j) := by
    have hex : ∃ i j : Fin 2, μ_fam 0 i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hne0 (Matrix.ext fun i j => h i j)
    obtain ⟨i, j, hij⟩ := hex
    refine ⟨i, j, j4_isUnit_of_residue_ne_zero M _ ?_⟩
    change Amplitude.residue M (jetTrunc M (fun ε => μ_fam ε i j)) ≠ 0
    rw [h6res]
    exact hij
  have hmap : (j4JetMat M μ_fam).map (Amplitude.residue M) = μ_fam 0 := by
    ext i j
    change Amplitude.residue M (jetTrunc M (fun ε => μ_fam ε i j)) = μ_fam 0 i j
    exact h6res M (fun ε => μ_fam ε i j)
  refine ⟨⟨hdet0, hunit⟩, hmap, ?_⟩
  intro a b
  rw [(j4_clause_4c (Amplitude.JetAlgebra M) ℂ (Amplitude.residue M)
    (j4JetMat M μ_fam) 0 0 0 a b).1, hmap]

/-! ### Section 5: Clause (5) Admitted Affine Slice, Wronskian, Sky Gluing, and Finite Jets -/

private lemma j4_metric_compat_pair (gAux : MetricField) (x μv k : Point)
    (hsym : ∀ a b : Index, gAux x a b = gAux x b a)
    (hmf_sym : ∀ c a b : Index, metricFirst gAux x c a b = metricFirst gAux x c b a)
    (hdet : (gAux x).det ≠ 0) :
    (∑ a : Index, ∑ b : Index, μv a * ((∑ c : Index, k c * metricFirst gAux x c a b) * k b)) =
      metricPair (gAux x) (christoffelAction gAux x k μv) k +
      metricPair (gAux x) μv (christoffelAction gAux x k k) := by
  have hginv : gAux x * ordinaryMetricInverse gAux x = 1 :=
    Matrix.mul_nonsing_inv (gAux x) (isUnit_iff_ne_zero.mpr hdet)
  have hlow : ∀ c a b : Index,
      (∑ m : Index, gAux x b m * connection gAux (ordinaryMetricInverse gAux) x c a m) =
        lowerConnection (metricFirst gAux x) c a b := fun c a b =>
    CoordinateFields.lower_connection gAux (ordinaryMetricInverse gAux) x hginv c a b
  have h1 : metricPair (gAux x) (christoffelAction gAux x k μv) k =
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        μv a * k c * k b * lowerConnection (metricFirst gAux x) c a b := by
    simp only [metricPair, dotProduct, Matrix.mulVec, christoffelAction, Finset.sum_mul,
      Finset.mul_sum]
    rw [j4_sum4_reorder]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [← hlow c a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hsym m b]; ring
  have h2 : metricPair (gAux x) μv (christoffelAction gAux x k k) =
      ∑ a : Index, ∑ b : Index, ∑ c : Index,
        μv a * k c * k b * lowerConnection (metricFirst gAux x) c b a := by
    simp only [metricPair, dotProduct, Matrix.mulVec, christoffelAction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [j4_sum3_reorder]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [← hlow c b a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h1, h2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := lowerConnection_metric_compatibility (metricFirst gAux x) hmf_sym c a b
  linear_combination (μv a * k c * k b) * hc.symm

private theorem j4_clause_5a :
    ∀ (gAux : MetricField) (ω : Point → ℂ) (η : ℂ → Point) (D : Set ℂ),
      IsOpen D →
      (∀ t ∈ D,
        (∀ a b : Index, AnalyticAt ℂ (fun y => gAux y a b) (η t)) ∧
        (∀ᶠ y in 𝓝 (η t), ∀ a b : Index, gAux y a b = gAux y b a) ∧
        (gAux (η t)).det ≠ 0 ∧
        AnalyticAt ℂ ω (η t) ∧ ω (η t) ≠ 0 ∧
        DifferentiableAt ℂ η t ∧ deriv η t ≠ 0 ∧
        metricPair (gAux (η t)) (deriv η t) (deriv η t) = 0 ∧
        HasDerivAt (deriv η) (-christoffelAction gAux (η t) (deriv η t) (deriv η t)) t) →
      let I := normalProlongationI gAux ω
      let σ : ℂ → ℂ := fun t => ω (η t)
      (∀ t ∈ D,
        trFormAt (gAux (η t)) (I (η t)) trX = σ t ∧
        trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t)) = deriv σ t ∧
        j4EvalSlicePt (σ t) ∈ j4AffineSlice (gAux (η t)) (I (η t)) (deriv η t)) ∧
      ((∀ t ∈ D, ∀ v : Point, normalTractorD gAux I (η t) v = 0) →
        J4IsParallelOpticalFunctional
          (fun t => metricPair (normalSchouten gAux (η t)) (deriv η t) (deriv η t)) D
          (fun t => ![trFormAt (gAux (η t)) (I (η t)) trX,
            trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t))])) := by
  intro gAux ω η D hopen hD
  set I : Point → Fin 6 → ℂ := normalProlongationI gAux ω
  set σ : ℂ → ℂ := fun t => ω (η t)
  have hfderiv_expand : ∀ (f : Point → ℂ) (x v : Point),
      fderiv ℂ f x v = ∑ a : Index, v a * fderiv ℂ f x (Pi.single a 1) := by
    intro f x v
    have hv : v = ∑ a : Index, v a • Pi.single a (1 : ℂ) := by
      funext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, smul_eq_mul]
  have hsym_pair : ∀ (M : Matrix Index Index ℂ), (∀ a b, M a b = M b a) →
      ∀ u v : Point, metricPair M u v = metricPair M v u := by
    intro M hM u v
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hM a b]; ring
  have hpair_grad : ∀ t ∈ D,
      metricPair (gAux (η t)) (normalGradient gAux ω (η t)) (deriv η t) = deriv σ t := by
    intro t ht
    obtain ⟨_, hsym_ev, hdet, hω, _, hη, _, _, _⟩ := hD t ht
    have hginv : gAux (η t) * (gAux (η t))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (gAux (η t)) (isUnit_iff_ne_zero.mpr hdet)
    have hmp : metricPair (gAux (η t)) (normalGradient gAux ω (η t)) (deriv η t) =
        ∑ a : Index, deriv η t a * fderiv ℂ ω (η t) (Pi.single a 1) := by
      rw [hsym_pair (gAux (η t)) hsym_ev.self_of_nhds]
      unfold metricPair normalGradient
      rw [Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec]
      rfl
    have hdσ : HasDerivAt σ (fderiv ℂ ω (η t) (deriv η t)) t :=
      hω.differentiableAt.hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt
    rw [hmp, ← hfderiv_expand ω (η t) (deriv η t), hdσ.deriv]
  have hpart1 : ∀ t ∈ D,
      trFormAt (gAux (η t)) (I (η t)) trX = σ t ∧
      trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t)) = deriv σ t ∧
      j4EvalSlicePt (σ t) ∈ j4AffineSlice (gAux (η t)) (I (η t)) (deriv η t) := by
    intro t ht
    obtain ⟨_, _, _, _, hω_ne, _, _, _, _⟩ := hD t ht
    have hIX : trFormAt (gAux (η t)) (I (η t)) trX = σ t := by
      simp [trFormAt, I, normalProlongationI, trX, j4_trVec_zero_eval, j4_trVec_five_eval,
        j4_trMu_trVec, j4_metricPair_zero_right, σ]
    have hIK : trFormAt (gAux (η t)) (I (η t)) (trTheta (deriv η t)) = deriv σ t := by
      simp only [trFormAt, I, normalProlongationI, trTheta, j4_trVec_zero_eval, j4_trVec_five_eval,
        j4_trMu_trVec, mul_zero, add_zero, zero_add]
      exact hpair_grad t ht
    have hslice : j4EvalSlicePt (σ t) ∈ j4AffineSlice (gAux (η t)) (I (η t)) (deriv η t) := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      have hmu0 : trMu (j4EvalSlicePt (σ t)) = 0 := by
        unfold j4EvalSlicePt trX
        rw [j4_trMu_smul, j4_trMu_trVec, smul_zero]
      simp only [trFormAt, hmu0, j4_metricPair_zero_right, add_zero]
      simp only [j4EvalSlicePt, I, normalProlongationI, trX, Pi.smul_apply, smul_eq_mul,
        j4_trVec_zero_eval, j4_trVec_five_eval, mul_zero, add_zero, mul_one, σ]
      exact mul_inv_cancel₀ hω_ne
    exact ⟨hIX, hIK, hslice⟩
  refine ⟨hpart1, ?_⟩
  intro hpar
  refine ⟨hopen, fun t ht => ?_⟩
  obtain ⟨hg_an, hsym_ev, hdet, hω, _, hη, _, hnull, hgeod⟩ := hD t ht
  set k : Point := deriv η t
  set μ : Point → Point := fun y => normalGradient gAux ω y
  have hev0 : (fun s => trFormAt (gAux (η s)) (I (η s)) trX) =ᶠ[𝓝 t] σ :=
    Filter.eventually_of_mem (hopen.mem_nhds ht) fun s hs => (hpart1 s hs).1
  have hd0 : HasDerivAt (fun s => trFormAt (gAux (η s)) (I (η s)) trX)
      (trFormAt (gAux (η t)) (I (η t)) (trTheta k)) t := by
    rw [(hpart1 t ht).2.1]
    have hdσ : HasDerivAt σ (deriv σ t) t :=
      (hω.differentiableAt.hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt).differentiableAt.hasDerivAt
    exact hdσ.congr_of_eventuallyEq hev0
  have hμ_an : ∀ a : Index, AnalyticAt ℂ (fun y => μ y a) (η t) := by
    intro a
    have hinv_an := AnalyticMatrixInverse.analyticAt_inverse_component gAux hg_an hdet
    have hfder_an : ∀ b : Index, AnalyticAt ℂ (fun y => fderiv ℂ ω y (Pi.single b 1)) (η t) :=
      fun b =>
        (((ContinuousLinearMap.apply ℂ ℂ (Pi.single b (1 : ℂ))).analyticAt _).comp hω.fderiv).congr
          (Filter.Eventually.of_forall fun _ => rfl)
    have hsum : (fun y => μ y a) = fun y => ∑ b : Index, (gAux y)⁻¹ a b * fderiv ℂ ω y (Pi.single b 1) := by
      funext y; simp [μ, normalGradient, Matrix.mulVec, dotProduct]
    rw [hsum]
    exact Finset.analyticAt_fun_sum Finset.univ fun b _ => (hinv_an a b).mul (hfder_an b)
  have hμ_diff : DifferentiableAt ℂ μ (η t) :=
    differentiableAt_pi.mpr fun a => (hμ_an a).differentiableAt
  have hμ_comp : ∀ a : Index,
      HasDerivAt (fun s => μ (η s) a) (fderiv ℂ μ (η t) k a) t := fun a =>
    (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t
      (hμ_diff.hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt)
  have hg_comp : ∀ a b : Index,
      HasDerivAt (fun s => gAux (η s) a b) (∑ c : Index, k c * metricFirst gAux (η t) c a b) t := by
    intro a b
    have hcomp := (hg_an a b).differentiableAt.hasFDerivAt.comp_hasDerivAt t hη.hasDerivAt
    refine hcomp.congr_deriv ?_
    rw [hfderiv_expand _ (η t) k]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← coordPartial_eq_fderiv _ (η t) (hg_an a b).differentiableAt c]; rfl
  have hk_comp : ∀ b : Index,
      HasDerivAt (fun s => deriv η s b) (-christoffelAction gAux (η t) k k b) t := fun b =>
    (ContinuousLinearMap.proj b : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t hgeod
  have hlam1_eq : (fun s => trFormAt (gAux (η s)) (I (η s)) (trTheta (deriv η s))) =
      fun s => ∑ a : Index, ∑ b : Index, μ (η s) a * (gAux (η s) a b * deriv η s b) := by
    funext s
    simp only [trFormAt, I, normalProlongationI, trTheta, j4_trVec_zero_eval, j4_trVec_five_eval,
      j4_trMu_trVec, mul_zero, add_zero, zero_add, metricPair, dotProduct, Matrix.mulVec,
      Finset.mul_sum, μ]
  have hd_lam1 : HasDerivAt (fun s => trFormAt (gAux (η s)) (I (η s)) (trTheta (deriv η s)))
      (∑ a : Index, ∑ b : Index,
        (fderiv ℂ μ (η t) k a * (gAux (η t) a b * k b) +
          μ (η t) a * ((∑ c : Index, k c * metricFirst gAux (η t) c a b) * k b +
            gAux (η t) a b * (-christoffelAction gAux (η t) k k b)))) t := by
    rw [hlam1_eq]
    exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hμ_comp a).mul ((hg_comp a b).mul (hk_comp b))
  refine ⟨hd0, hd_lam1.congr_deriv ?_⟩
  have hsym := hsym_ev.self_of_nhds
  have hmf_sym : ∀ c a b : Index, metricFirst gAux (η t) c a b = metricFirst gAux (η t) c b a := by
    intro c a b
    have hev_ab : (fun y => gAux y a b) =ᶠ[𝓝 (η t)] fun y => gAux y b a :=
      hsym_ev.mono fun y hy => hy a b
    unfold metricFirst
    rw [coordPartial_eq_fderiv _ (η t) (hg_an a b).differentiableAt c,
      coordPartial_eq_fderiv _ (η t) (hg_an b a).differentiableAt c,
      hev_ab.fderiv_eq]
  have hmetric_compat := j4_metric_compat_pair gAux (η t) (μ (η t)) k hsym hmf_sym hdet
  have hd_eq_cov :
      (∑ a : Index, ∑ b : Index,
        (fderiv ℂ μ (η t) k a * (gAux (η t) a b * k b) +
          μ (η t) a * ((∑ c : Index, k c * metricFirst gAux (η t) c a b) * k b +
            gAux (η t) a b * (-christoffelAction gAux (η t) k k b)))) =
      metricPair (gAux (η t)) (normalCovariantDerivative gAux μ (η t) k) k := by
    have hsplit :
        (∑ a : Index, ∑ b : Index,
          (fderiv ℂ μ (η t) k a * (gAux (η t) a b * k b) +
            μ (η t) a * ((∑ c : Index, k c * metricFirst gAux (η t) c a b) * k b +
              gAux (η t) a b * (-christoffelAction gAux (η t) k k b)))) =
        metricPair (gAux (η t)) (fderiv ℂ μ (η t) k) k +
        (∑ a : Index, ∑ b : Index,
          μ (η t) a * ((∑ c : Index, k c * metricFirst gAux (η t) c a b) * k b)) -
        metricPair (gAux (η t)) (μ (η t)) (christoffelAction gAux (η t) k k) := by
      simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_add, mul_neg,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc]
    rw [hsplit, hmetric_compat, ← add_assoc, add_sub_cancel_right]
    simp only [normalCovariantDerivative, j4_metricPair_add_left]
  rw [hd_eq_cov]
  have hmid : normalCovariantDerivative gAux μ (η t) k +
      ω (η t) • (normalSchoutenSharp gAux (η t)).mulVec k +
      normalProlongationRho gAux ω (η t) • k = 0 := by
    have hD0 := congrArg trMu (hpar t ht k)
    simp only [normalTractorD, I, normalProlongationI, j4_trVec_zero_eval, j4_trVec_five_eval,
      j4_trMu_trVec] at hD0
    exact hD0
  have hcov_eq : normalCovariantDerivative gAux μ (η t) k =
      -(ω (η t) • (normalSchoutenSharp gAux (η t)).mulVec k) +
      -(normalProlongationRho gAux ω (η t) • k) := by
    funext a
    have := congrFun hmid a
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply, smul_eq_mul] at this ⊢
    linear_combination this
  rw [hcov_eq, j4_metricPair_add_left]
  have hterm_k : metricPair (gAux (η t)) (-(normalProlongationRho gAux ω (η t) • k)) k = 0 := by
    rw [← neg_smul, j4_metricPair_smul_left, hnull, mul_zero]
  rw [hterm_k, add_zero, ← neg_smul, j4_metricPair_smul_left]
  have hsharp : metricPair (gAux (η t)) ((normalSchoutenSharp gAux (η t)).mulVec k) k =
      metricPair (normalSchouten gAux (η t)) k k := by
    have hginv' : gAux (η t) * (gAux (η t))⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (gAux (η t)) (isUnit_iff_ne_zero.mpr hdet)
    rw [hsym_pair (gAux (η t)) hsym]
    unfold metricPair normalSchoutenSharp
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hginv', Matrix.one_mul]
  rw [hsharp]
  dsimp only [Matrix.cons_val_zero]
  rw [(hpart1 t ht).1]
  dsimp only [σ]
  ring

private theorem j4_clause_5d (h53pot : T_5_3_clocked_optical_potential_analytic)
    (h57d : T_5_7_d78_projective_jet_and_root_v1) :
    ∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
      (∀ tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ,
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau1 →
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau2 →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart C.O (C.Q x ab1 ab2 z) i → tau1 x ab1 ab2 z i = tau2 x ab1 ab2 z i) ∧
      (∃ W ∈ 𝓝 (0 : MPt),
        ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
          (e f : Fin 2 → (Fin 5 → ℂ)) (Dom : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
          IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f Dom Sgr →
          let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
          let kappa : ℂ → ℂ := opticalPotential Sgr
          ∀ u0 ∈ Dom, gamma u0 ∈ W →
            ∀ sigma0 : ℂ, sigma0 ≠ 0 → sigma0 ^ 2 * deriv tauRay u0 = 1 →
              ∃ (δ : ℝ) (sigma : ℂ → ℂ),
                0 < δ ∧ Metric.ball u0 δ ⊆ Dom ∧
                AnalyticAt ℂ sigma u0 ∧ sigma u0 = sigma0 ∧
                (∀ u ∈ Metric.ball u0 δ,
                  sigma u ≠ 0 ∧
                  DifferentiableAt ℂ tauRay u ∧
                  DifferentiableAt ℂ sigma u ∧
                  deriv tauRay u = (sigma u)⁻¹ ^ 2 ∧
                  iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
                  iteratedDeriv 2 (fun s => sigma s * tauRay s) u +
                    kappa u * (sigma u * tauRay u) = 0 ∧
                  j4Wronskian sigma (fun s => sigma s * tauRay s) u = 1) ∧
                (∀ (j : ℂ → ℂ) (u1 : ℂ), u1 ∈ Metric.ball u0 δ →
                  (∀ u ∈ Metric.ball u0 δ, HasDerivAt j ((sigma u)⁻¹ ^ 2) u) →
                  j u1 = tauRay u1 →
                  ∀ u ∈ Metric.ball u0 δ, j u = tauRay u ∧ j u = (sigma u * tauRay u) / sigma u)) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
        AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
        let y := atlasCoord C.phi (C.Q x ab1 ab2 z) i
        C.tau x ab1 ab2 z j = (C.c i j y)⁻¹ * C.tau x ab1 ab2 z i + C.a i j y ∧
        ∀ (r : ℂ) (σ_i t_i : ℂ → ℂ) (u : ℂ),
          r ≠ 0 → r ^ 2 = C.c i j y →
          DifferentiableAt ℂ σ_i u → DifferentiableAt ℂ t_i u → σ_i u ≠ 0 →
          let σ_j : ℂ → ℂ := fun s => r * σ_i s
          let t_j : ℂ → ℂ := fun s => r⁻¹ * t_i s + (r * C.a i j y) * σ_i s
          j4Wronskian σ_j t_j u = j4Wronskian σ_i t_i u ∧
          t_j u / σ_j u = (C.c i j y)⁻¹ * (t_i u / σ_i u) + C.a i j y) ∧
      (∀ (i j k : ι) (y : Fin 5 → ℂ), y ∈ C.O i j → C.phi i j y ∈ C.O j k →
        C.a i k y = C.a j k (C.phi i j y) + (C.c j k (C.phi i j y))⁻¹ * C.a i j y) := by
  intro Λ ι C hC
  obtain ⟨hSky, _, _, hTor, hLift, _, _, _, _, hExt, _⟩ := hC
  refine ⟨(h57d.2.2.1.1 ι C hSky hTor).1, ?_, ?_, hTor.2.2⟩
  · obtain ⟨W0, hW0_nhds, hW0⟩ := hExt
    refine ⟨interior W0, interior_mem_nhds.mpr hW0_nhds, ?_⟩
    intro i zc ab1 ab2 gamma z e f Dom Sgr hTSG
    dsimp only
    intro u0 hu0 hgu0 sigma0 hsig0 hsig0_sq
    set tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
    set kappa : ℂ → ℂ := opticalPotential Sgr
    have hDom_open : IsOpen Dom := hTSG.2.2.1
    have hgam_cont : ContinuousAt gamma u0 :=
      (hTSG.2.2.2.1.differentiableAt (hDom_open.mem_nhds hu0)).continuousAt
    have hSgr_an : AnalyticAt ℂ Sgr u0 :=
      (hTSG.2.2.2.2.2.1.analyticOnNhd hDom_open) u0 hu0
    have hSgr_det : (matDeriv 1 Sgr u0).det ≠ 0 := (hTSG.2.2.2.2.2.2 u0 hu0).2.2.2.1
    have hkap_an : AnalyticAt ℂ kappa u0 := by
      have hG_an : AnalyticAt ℂ (fun p : Unit × ℂ => Sgr p.2) ((), u0) :=
        hSgr_an.comp analyticAt_snd
      have hpot := h53pot (E := Unit) (fun p => Sgr p.2) ((), u0) hG_an hSgr_det
      exact (hpot.comp (analyticAt_const.prod analyticAt_id)).congr
        (Filter.Eventually.of_forall fun _ => rfl)
    have h0_ext := hW0 i zc ab1 ab2 gamma z e f Dom Sgr hTSG u0 hu0 (interior_subset hgu0)
    have hSchw_ev : ∀ᶠ u in 𝓝 u0, scalarSchwarzian tauRay u = 2 * kappa u := by
      have hmem_ev : ∀ᶠ u in 𝓝 u0, u ∈ Dom ∧ gamma u ∈ interior W0 :=
        Filter.inter_mem (hDom_open.mem_nhds hu0)
          (hgam_cont.preimage_mem_nhds (isOpen_interior.mem_nhds hgu0))
      exact hmem_ev.mono fun u hu =>
        (hW0 i zc ab1 ab2 gamma z e f Dom Sgr hTSG u hu.1 (interior_subset hu.2)).2.2.1
    obtain ⟨sigma, hsig_an, hsig_u0, hsig_ev, _⟩ :=
      h57d.2.1.1 tauRay kappa u0 sigma0 h0_ext.1 hkap_an h0_ext.2.1 hsig0 hsig0_sq hSchw_ev
    have hall_ev : ∀ᶠ u in 𝓝 u0,
        u ∈ Dom ∧
        sigma u ≠ 0 ∧
        DifferentiableAt ℂ tauRay u ∧
        DifferentiableAt ℂ sigma u ∧
        deriv tauRay u = (sigma u)⁻¹ ^ 2 ∧
        iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
        iteratedDeriv 2 (fun s => sigma s * tauRay s) u + kappa u * (sigma u * tauRay u) = 0 ∧
        j4Wronskian sigma (fun s => sigma s * tauRay s) u = 1 := by
      filter_upwards [hDom_open.mem_nhds hu0, h0_ext.1.eventually_analyticAt,
        hsig_an.eventually_analyticAt, hsig_ev] with u hu htau_u hsig_u hs
      exact ⟨hu, hs.1, htau_u.differentiableAt, hsig_u.differentiableAt, hs.2.1,
        hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp hall_ev
    refine ⟨δ, sigma, hδ_pos, fun u hu => (hball u hu).1, hsig_an, hsig_u0,
      fun u hu => (hball u hu).2, ?_⟩
    intro j u1 hu1 hj hj1 u hu
    have hdiff0 : ∀ s ∈ Metric.ball u0 δ, HasDerivAt (fun x => j x - tauRay x) 0 s := by
      intro s hs
      have hs' := (hball s hs).2
      have htau_d : HasDerivAt tauRay ((sigma s)⁻¹ ^ 2) s := by
        rw [← hs'.2.2.2.1]; exact hs'.2.1.hasDerivAt
      exact ((hj s hs).fun_sub htau_d).congr_deriv (sub_self _)
    have hconst := j4_const_on_convex (convex_ball u0 δ) hdiff0 hu1 hu
    have hj_eq : j u = tauRay u := by
      have : j u - tauRay u = 0 := by rw [hconst, hj1, sub_self]
      exact sub_eq_zero.mp this
    refine ⟨hj_eq, ?_⟩
    rw [hj_eq, mul_div_cancel_left₀ _ (hball u hu).2.1]
  · filter_upwards [hLift] with x hx
    intro ab1 ab2 z i j hi hj
    refine ⟨hx.2.2.2.1 ab1 ab2 z i j hi hj, ?_⟩
    intro r σ_i t_i u hr hr2 hσi hti hσi_ne
    set y := atlasCoord C.phi (C.Q x ab1 ab2 z) i
    set a := C.a i j y
    set σ_j : ℂ → ℂ := fun s => r * σ_i s
    set t_j : ℂ → ℂ := fun s => r⁻¹ * t_i s + (r * a) * σ_i s
    have hd_σj : deriv σ_j u = r * deriv σ_i u := (hσi.hasDerivAt.const_mul r).deriv
    have hd_tj : deriv t_j u = r⁻¹ * deriv t_i u + (r * a) * deriv σ_i u :=
      ((hti.hasDerivAt.const_mul r⁻¹).add (hσi.hasDerivAt.const_mul (r * a))).deriv
    constructor
    · unfold j4Wronskian
      rw [hd_σj, hd_tj]
      dsimp only [σ_j, t_j]
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
      linear_combination (σ_i u * deriv t_i u - deriv σ_i u * t_i u) * hrr
    · dsimp only [σ_j, t_j]
      rw [← hr2]
      field_simp [hr, hσi_ne]

private theorem j4_clause_5e (h6hom : T_6_jet_trunc_ring_hom) (h6res : T_6_jet_trunc_residue) :
    ∀ (N : ℕ) (σ_i t_i c_ij a_ij : ℂ → ℂ),
      AnalyticAt ℂ σ_i 0 → AnalyticAt ℂ t_i 0 → AnalyticAt ℂ c_ij 0 → AnalyticAt ℂ a_ij 0 →
      σ_i 0 ≠ 0 → c_ij 0 ≠ 0 →
      IsUnit (jetTrunc N σ_i) ∧
      IsUnit (jetTrunc N c_ij) ∧
      jetTrunc N (fun ε => t_i ε / σ_i ε) * jetTrunc N σ_i = jetTrunc N t_i ∧
      (∀ (uσ uc : (Amplitude.JetAlgebra N)ˣ),
        (uσ : Amplitude.JetAlgebra N) = jetTrunc N σ_i →
        (uc : Amplitude.JetAlgebra N) = jetTrunc N c_ij →
        let τ_i : ℂ → ℂ := fun ε => t_i ε / σ_i ε
        let τ_j : ℂ → ℂ := fun ε => (c_ij ε)⁻¹ * τ_i ε + a_ij ε
        jetTrunc N τ_i = jetTrunc N t_i * (↑uσ⁻¹ : Amplitude.JetAlgebra N) ∧
        jetTrunc N τ_j = (↑uc⁻¹ : Amplitude.JetAlgebra N) * jetTrunc N τ_i + jetTrunc N a_ij) := by
  intro N σ_i t_i c_ij a_ij hσ ht hc ha hσ0 hc0
  have huσ_is : IsUnit (jetTrunc N σ_i) :=
    j4_isUnit_of_residue_ne_zero N _ (by rw [h6res]; exact hσ0)
  have huc_is : IsUnit (jetTrunc N c_ij) :=
    j4_isUnit_of_residue_ne_zero N _ (by rw [h6res]; exact hc0)
  have hτi_an : AnalyticAt ℂ (fun ε => t_i ε / σ_i ε) 0 := ht.div hσ hσ0
  have hprod_ti : jetTrunc N (fun ε => t_i ε / σ_i ε) * jetTrunc N σ_i = jetTrunc N t_i := by
    rw [← (h6hom N _ _ hτi_an hσ).2.1]
    refine j4_jetTrunc_congr N ?_
    filter_upwards [hσ.continuousAt.eventually_ne hσ0] with ε hε
    exact div_mul_cancel₀ _ hε
  refine ⟨huσ_is, huc_is, hprod_ti, ?_⟩
  intro uσ uc hEqσ hEqc
  set τ_i : ℂ → ℂ := fun ε => t_i ε / σ_i ε
  set τ_j : ℂ → ℂ := fun ε => (c_ij ε)⁻¹ * τ_i ε + a_ij ε
  have hτi_eq : jetTrunc N τ_i = jetTrunc N t_i * (↑uσ⁻¹ : Amplitude.JetAlgebra N) := by
    calc jetTrunc N τ_i
        = jetTrunc N τ_i * ((uσ : Amplitude.JetAlgebra N) * (↑uσ⁻¹ : Amplitude.JetAlgebra N)) := by
          rw [uσ.mul_inv, mul_one]
      _ = (jetTrunc N τ_i * jetTrunc N σ_i) * (↑uσ⁻¹ : Amplitude.JetAlgebra N) := by
          rw [hEqσ, mul_assoc]
      _ = jetTrunc N t_i * (↑uσ⁻¹ : Amplitude.JetAlgebra N) := by rw [hprod_ti]
  have hc_inv_an : AnalyticAt ℂ (fun ε => (c_ij ε)⁻¹) 0 := hc.inv hc0
  have hc_inv_eq : jetTrunc N (fun ε => (c_ij ε)⁻¹) = (↑uc⁻¹ : Amplitude.JetAlgebra N) := by
    have hmul1 : jetTrunc N (fun ε => (c_ij ε)⁻¹) * jetTrunc N c_ij = 1 := by
      rw [← (h6hom N _ _ hc_inv_an hc).2.1]
      have h1 : (fun ε => (c_ij ε)⁻¹ * c_ij ε) =ᶠ[𝓝 (0 : ℂ)] fun _ => 1 :=
        (hc.continuousAt.eventually_ne hc0).mono fun ε hε => inv_mul_cancel₀ hε
      rw [j4_jetTrunc_congr N h1,
        (h6hom N (fun _ => (0 : ℂ)) (fun _ => (0 : ℂ)) analyticAt_const analyticAt_const).2.2 1,
        map_one]
    calc jetTrunc N (fun ε => (c_ij ε)⁻¹)
        = jetTrunc N (fun ε => (c_ij ε)⁻¹) * ((uc : Amplitude.JetAlgebra N) * (↑uc⁻¹ : Amplitude.JetAlgebra N)) := by
          rw [uc.mul_inv, mul_one]
      _ = (jetTrunc N (fun ε => (c_ij ε)⁻¹) * jetTrunc N c_ij) * (↑uc⁻¹ : Amplitude.JetAlgebra N) := by
          rw [hEqc, mul_assoc]
      _ = (↑uc⁻¹ : Amplitude.JetAlgebra N) := by rw [hmul1, one_mul]
  refine ⟨hτi_eq, ?_⟩
  have hadd := (h6hom N (fun ε => (c_ij ε)⁻¹ * τ_i ε) a_ij (hc_inv_an.fun_mul hτi_an) ha).1
  have hmul := (h6hom N (fun ε => (c_ij ε)⁻¹) τ_i hc_inv_an hτi_an).2.1
  rw [hadd, hmul, hc_inv_eq]

/-! ### Main Theorem -/

theorem S_j_4_optical_point_pencil_and_affine_slice_v1_v1
    (h53sel : T_5_3_selected_physical_jacobi_graph)
    (h53sym : T_5_3_screen_tidal_symmetric)
    (h53gr : T_5_3_normalized_jacobi_graph)
    (h53cov : T_5_3_projective_covariance)
    (h53clk : T_5_3_clocked_affine_optical_solution)
    (h53pot : T_5_3_clocked_optical_potential_analytic)
    (h57d : T_5_7_d78_projective_jet_and_root_v1)
    (hi3a : T_i_3_spin_local_twistor_algebra_and_lorentz_v1)
    (h6hom : T_6_jet_trunc_ring_hom)
    (h6res : T_6_jet_trunc_residue) :
    T_j_4_optical_point_pencil_and_affine_slice_v1 := by
  refine ⟨⟨j4_clause_1a, j4_clause_1b h53sel h53sym h53gr⟩,
    ⟨j4_clause_2a, j4_clause_2b, j4_clause_2c h53cov, h53clk⟩,
    j4_clause_3 hi3a,
    ⟨j4_clause_4a, j4_clause_4b, j4_clause_4c, j4_clause_4d h6hom h6res⟩,
    ⟨j4_clause_5a, ?_, ?_, j4_clause_5d h53pot h57d, j4_clause_5e h6hom h6res⟩⟩
  · intro ν s t_c hw
    refine ⟨?_, ?_, ?_⟩
    · unfold j4WronskianTrans opticalJetWedge; ring
    · simp [j4WronskianTrans, hw]
    · intro a b v₁ v₂
      simp [j4WronskianTrans, opticalJetWedge]
      ring
  · intro σ t_c u hσ ht hσ_ne hW
    refine ⟨?_, ?_, ?_⟩
    · simp [j4AffineEvalOnBasis, inv_mul_cancel₀ hσ_ne]
    · simp [j4AffineEvalOnBasis, div_eq_inv_mul]
    · have hd := ht.hasDerivAt.div hσ.hasDerivAt hσ_ne
      refine hd.congr_deriv ?_
      have hW' : σ u * deriv t_c u - deriv σ u * t_c u = 1 := hW
      have hnum : deriv t_c u * σ u - t_c u * deriv σ u = 1 := by linear_combination hW'
      rw [hnum, one_div, inv_pow]

end ProjectiveTwistorEinsteinGerms.Cards

end
