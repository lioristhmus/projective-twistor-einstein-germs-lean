module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_clock_readout_supply_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_core_construction_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_witness_disc_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_swap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_launch_ray_all
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_aux_single_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_optics_inputs_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_a5a6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_h7_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_regularity_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_hilbert_tube
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_density_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an39_geom_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an49_facts_uniform_optics_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_canonical_section_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_two_sided_inverses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_cocycles_affine_v1
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The §6.2 prescribed construction with the AN49 endpoint and clock data
retained before packing the same analytic witness. -/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators

/-! ### Private topological, compactness, and matrix-norm helpers -/

private theorem uo9_launchTube_isOpen (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem uo9_precompact_subcover {k : ℕ} {K N : Set (GenerationParam k)}
    (hKc : IsCompact K) (hNo : IsOpen N) (hKN : K ⊆ N) :
    ∃ (N₁ K₁ : Set (GenerationParam k)),
      IsOpen N₁ ∧ IsCompact K₁ ∧ K ⊆ N₁ ∧ N₁ ⊆ K₁ ∧ K₁ ⊆ N := by
  have hrad : ∀ p ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall p r ⊆ N := by
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hNo p (hKN hp)
    exact ⟨ε / 2, half_pos hε, (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose r hr using hrad
  have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (r p.1 p.2) := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr p hp).1⟩
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun p : K => Metric.ball p.1 (r p.1 p.2))
    (fun _ => Metric.isOpen_ball) hcov
  refine ⟨⋃ p ∈ s, Metric.ball p.1 (r p.1 p.2), ⋃ p ∈ s, Metric.closedBall p.1 (r p.1 p.2),
    isOpen_biUnion fun _ _ => Metric.isOpen_ball,
    s.isCompact_biUnion fun p _ => isCompact_closedBall p.1 (r p.1 p.2),
    hs,
    Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall,
    Set.iUnion₂_subset fun p _ => (hr p.1 p.2).2⟩

private theorem uo9_k5Tube_isBounded (δ R : ℝ) : Bornology.IsBounded (k5Tube δ R) := by
  refine (isBounded_closedBall (x := (0 : P9Pt)) (r := |δ| + |R|)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg δ) (abs_nonneg R))]
  obtain ⟨h0, h1, h3, h2, h4⟩ := hx
  have hδ : δ ≤ |δ| + |R| := (le_abs_self δ).trans (le_add_of_nonneg_right (abs_nonneg R))
  have hR : R ≤ |δ| + |R| := (le_abs_self R).trans (le_add_of_nonneg_left (abs_nonneg δ))
  intro b
  fin_cases b
  · exact h0.le.trans hδ
  · exact h1.le.trans hδ
  · exact h2.le.trans hR
  · exact h3.le.trans hδ
  · exact h4.le.trans hR

private theorem uo9_component_bound_closedBall {k : ℕ} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [ProperSpace X] {base K : Set (GenerationParam k)} {Tc m m' : ℝ}
    {core : Set X} {Yc : GenerationParam k → ℂ → X → ℂ}
    (h : componentAnalyticOn base Tc (thickening m' core) Yc) (cK : IsCompact K) (hK : K ⊆ base)
    (bdd : Bornology.IsBounded core) (hm : 0 < m) (hmm : m < m') :
    ∃ L : ℝ, ∀ p ∈ K, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ x ∈ core, ‖Yc p ε x‖ ≤ L := by
  have cL : IsCompact (cthickening m core) := by
    rw [← cthickening_closure]
    exact bdd.isCompact_closure.cthickening
  have sub : cthickening m core ⊆ thickening m' core :=
    cthickening_subset_thickening' (hm.trans hmm) hmm core
  have cS : IsCompact (K ×ˢ (Metric.closedBall (0 : ℂ) Tc ×ˢ cthickening m core)) :=
    cK.prod ((isCompact_closedBall 0 Tc).prod cL)
  have cont : ContinuousOn (fun v : GenerationParam k × ℂ × X => Yc v.1 v.2.1 v.2.2)
      (K ×ˢ (Metric.closedBall (0 : ℂ) Tc ×ˢ cthickening m core)) := fun v hv =>
    (h v ⟨hK hv.1, hv.2.1, sub hv.2.2⟩).continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := cS.exists_bound_of_continuousOn cont
  exact ⟨L, fun p hp ε hε x hx =>
    hL (p, ε, x) ⟨hp, hε, thickening_subset_cthickening m core (self_subset_thickening hm core hx)⟩⟩

private theorem uo9_moserMultiplier_upper_general {k : ℕ} {base K : Set (GenerationParam k)}
    {Tc δ Rd m₁ m₂ lam : ℝ} {Yd : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (cK : IsCompact K) (hK : K ⊆ base) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂) (hlam : 0 < lam)
    (hAn : ∀ i : K5Chart,
      componentAnalyticOn base Tc (thickening m₂ (k5Tube δ Rd))
        (fun p ε => Yd p ε (.moserMultiplier i false))) :
    ∃ Mμ : ℝ, lam ≤ Mμ ∧
      ∀ p ∈ K, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ i : K5Chart, ∀ z ∈ k5Tube δ Rd,
        ‖Yd p ε (.moserMultiplier i false) z‖ ≤ Mμ := by
  have hex : ∀ i : K5Chart, ∃ L : ℝ,
      ∀ p ∈ K, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ z ∈ k5Tube δ Rd,
        ‖Yd p ε (.moserMultiplier i false) z‖ ≤ L := fun i =>
    uo9_component_bound_closedBall (hAn i) cK hK (uo9_k5Tube_isBounded δ Rd) hm₁ hm₁₂
  choose L hL using hex
  let Mμ : ℝ := lam + ∑ i : K5Chart, max (L i) 0
  have hsum_nn : 0 ≤ ∑ i : K5Chart, max (L i) 0 :=
    Finset.sum_nonneg fun i _ => le_max_right _ _
  refine ⟨Mμ, by dsimp only [Mμ]; linarith, fun p hp ε hε i z hz => ?_⟩
  have hle : max (L i) 0 ≤ ∑ j : K5Chart, max (L j) 0 :=
    Finset.single_le_sum (fun j _ => le_max_right (L j) 0) (Finset.mem_univ i)
  have h1 : ‖Yd p ε (.moserMultiplier i false) z‖ ≤ L i := hL i p hp ε hε z hz
  have h2 : L i ≤ max (L i) 0 := le_max_left _ _
  dsimp only [Mμ]
  linarith

private theorem uo9_multiplier_upper {k : ℕ} {base K : Set (GenerationParam k)}
    {Tc δ Rd η m₁ m₂ : ℝ} {Yd : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (cK : IsCompact K) (hK : K ⊆ base) (hm₁ : 0 < m₁) (hm₁₂ : m₁ < m₂)
    (hAn : ∀ (i j : K5Chart) (inv : Bool),
      componentAnalyticOn base Tc (thickening m₂ (launchOverlapCore δ Rd η i j))
        (fun p ε => Yd p ε (.multiplier i j inv))) :
    ∃ Cc : ℝ, 1 ≤ Cc ∧
      ∀ p ∈ K, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart) (inv : Bool),
        ∀ z ∈ launchOverlapCore δ Rd η i j,
          ‖Yd p ε (.multiplier i j inv) z‖ ≤ Cc := by
  have hex : ∀ q : K5Chart × K5Chart × Bool, ∃ L : ℝ,
      ∀ p ∈ K, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ z ∈ launchOverlapCore δ Rd η q.1 q.2.1,
        ‖Yd p ε (.multiplier q.1 q.2.1 q.2.2) z‖ ≤ L := fun q =>
    uo9_component_bound_closedBall (hAn q.1 q.2.1 q.2.2) cK hK
      ((uo9_k5Tube_isBounded δ Rd).subset fun _ hx => hx.1) hm₁ hm₁₂
  choose L hL using hex
  let Cc : ℝ := 1 + ∑ q : K5Chart × K5Chart × Bool, max (L q) 0
  have hsum_nn : 0 ≤ ∑ q : K5Chart × K5Chart × Bool, max (L q) 0 :=
    Finset.sum_nonneg fun q _ => le_max_right _ _
  refine ⟨Cc, by dsimp only [Cc]; linarith, fun p hp ε hε i j inv z hz => ?_⟩
  have hle : max (L (i, j, inv)) 0 ≤ ∑ q : K5Chart × K5Chart × Bool, max (L q) 0 :=
    Finset.single_le_sum (fun q _ => le_max_right (L q) 0) (Finset.mem_univ (i, j, inv))
  have h1 : ‖Yd p ε (.multiplier i j inv) z‖ ≤ L (i, j, inv) := hL (i, j, inv) p hp ε hε z hz
  have h2 : L (i, j, inv) ≤ max (L (i, j, inv)) 0 := le_max_left _ _
  dsimp only [Cc]
  linarith

private theorem uo9_p57OpNorm_diag_mul (u : ℂ) (F : P57Matrix ℂ) {C : ℝ}
    (h1 : 1 ≤ C) (hu : ‖u‖ ≤ C) :
    p57OpNorm (!![1, 0; 0, u] * F) ≤ C * p57OpNorm F := by
  have hC0 : 0 ≤ C := by linarith
  have hF0 : 0 ≤ ‖F 0 0‖ + ‖F 0 1‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hF1 : 0 ≤ ‖F 1 0‖ + ‖F 1 1‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hM00 : (!![(1 : ℂ), 0; 0, u] * F) 0 0 = F 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM01 : (!![(1 : ℂ), 0; 0, u] * F) 0 1 = F 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM10 : (!![(1 : ℂ), 0; 0, u] * F) 1 0 = u * F 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hM11 : (!![(1 : ℂ), 0; 0, u] * F) 1 1 = u * F 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  unfold p57OpNorm
  rw [hM00, hM01, hM10, hM11, norm_mul, norm_mul]
  refine max_le ?_ ?_
  · calc ‖F 0 0‖ + ‖F 0 1‖ = 1 * (‖F 0 0‖ + ‖F 0 1‖) := (one_mul _).symm
      _ ≤ C * (‖F 0 0‖ + ‖F 0 1‖) := mul_le_mul_of_nonneg_right h1 hF0
      _ ≤ C * max (‖F 0 0‖ + ‖F 0 1‖) (‖F 1 0‖ + ‖F 1 1‖) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hC0
  · calc ‖u‖ * ‖F 1 0‖ + ‖u‖ * ‖F 1 1‖ = ‖u‖ * (‖F 1 0‖ + ‖F 1 1‖) := by ring
      _ ≤ C * (‖F 1 0‖ + ‖F 1 1‖) := mul_le_mul_of_nonneg_right hu hF1
      _ ≤ C * max (‖F 0 0‖ + ‖F 0 1‖) (‖F 1 0‖ + ‖F 1 1‖) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hC0

private theorem uo9_p57OpNorm_mul_diag (F : P57Matrix ℂ) (v : ℂ) {C : ℝ}
    (h1 : 1 ≤ C) (hv : ‖v‖ ≤ C) :
    p57OpNorm (F * !![1, 0; 0, v]) ≤ C * p57OpNorm F := by
  have hC0 : 0 ≤ C := by linarith
  have hM : ∀ r : Fin 2, (F * !![(1 : ℂ), 0; 0, v]) r 0 = F r 0 ∧
      (F * !![(1 : ℂ), 0; 0, v]) r 1 = F r 1 * v := fun r =>
    ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hrow : ∀ r : Fin 2, ‖(F * !![1, 0; 0, v]) r 0‖ + ‖(F * !![1, 0; 0, v]) r 1‖ ≤
      C * (‖F r 0‖ + ‖F r 1‖) := by
    intro r
    rw [(hM r).1, (hM r).2, norm_mul]
    have h0 : ‖F r 0‖ ≤ C * ‖F r 0‖ := by nlinarith [norm_nonneg (F r 0)]
    have h1' : ‖F r 1‖ * ‖v‖ ≤ C * ‖F r 1‖ := by
      calc ‖F r 1‖ * ‖v‖ ≤ ‖F r 1‖ * C := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
        _ = C * ‖F r 1‖ := mul_comm _ _
    linarith
  unfold p57OpNorm
  refine max_le ?_ ?_
  · exact (hrow 0).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC0)
  · exact (hrow 1).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hC0)

private theorem uo9_fundamental_det {U : Set ℂ} {κ : ℂ → ℂ} {F : ℂ → P57Matrix ℂ}
    (h : IsOpticalFundamentalOn U κ F) (hU : IsPreconnected U) {τ : ℂ} (hτ : τ ∈ U) :
    (F τ).det = 1 := by
  obtain ⟨hUo, h0, hF0, hd⟩ := h
  have e : (fun s => (F s).det) = fun s => F s 0 0 * F s 1 1 - F s 0 1 * F s 1 0 :=
    funext fun s => Matrix.det_fin_two (F s)
  have hD : ∀ t ∈ U, HasDerivAt (fun s => (F s).det) 0 t := by
    intro t ht
    have key := ((hd t ht 0).1.mul (hd t ht 1).2).sub ((hd t ht 1).1.mul (hd t ht 0).2)
    rw [e]
    convert key using 1
    ring
  have hdiff : DifferentiableOn ℂ (fun s => (F s).det) U :=
    fun t ht => (hD t ht).differentiableAt.differentiableWithinAt
  have hzero : U.EqOn (deriv fun s => (F s).det) 0 := fun t ht => (hD t ht).deriv
  have hc : (F τ).det = (F 0).det := hUo.is_const_of_deriv_eq_zero hU hdiff hzero hτ h0
  rw [hc, hF0, Matrix.det_one]

private theorem uo9_forget_uniform_optics {P : GenerationPresentation} {D : GenerationDomains}
    {ℓ ℓMax K : ℝ} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (h : IsUniformLaunchFreshStoredOptics P D ℓ ℓMax K Y S g) :
    IsLaunchFreshStoredOptics P D Y S g := by
  rcases S with ⟨U₀, O, φ, α, c, Q, G, H, I, X, T⟩
  obtain ⟨-, -, -, hpt⟩ := h
  intro i j z hz
  obtain ⟨A, B, x, w, e, f, U, G₀, F, unit, si, sj,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩ := hpt i j z hz
  exact ⟨A, B, x, w, e, f, U, G₀, F, unit, si, sj,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

private theorem uo9_uniform_det {P : GenerationPresentation} {D : GenerationDomains}
    {ℓ ℓMax K : ℝ} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (h : IsUniformLaunchFreshStoredOptics P D ℓ ℓMax K Y S g) :
    match S with
    | (_, O, _, _, c, _, _, _, _, _, _) =>
      ∀ i j, ∀ z ∈ O i j, (storedOptical Y i j false z).det = c i j z := by
  rcases S with ⟨U₀, O, φ, α, c, Q, G, H, I, X, T⟩
  obtain ⟨-, -, -, hpt⟩ := h
  intro i j z hz
  obtain ⟨_, _, _, _, _, _, U, _, F, unit, _, _,
    -, hτ, hUpre, hFund, -, -, -, hunit, -, hhit, -⟩ := hpt i j z hz
  have hFdet : (F (Y (.hitTime i j) z)).det = 1 := uo9_fundamental_det hFund hUpre hτ
  rw [hhit]
  show (!![(1 : ℂ), 0; 0, (unit : ℂ)] * F (Y (.hitTime i j) z)).det = c i j z
  rw [Matrix.det_mul, Matrix.det_fin_two_of, hFdet, hunit]
  ring

private theorem uo9_storedOptical_opNorm_bounds {P : GenerationPresentation} {D : GenerationDomains}
    {ℓ ℓMax K Cc : ℝ} {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField}
    (hCc1 : 1 ≤ Cc)
    (hUnif : IsUniformLaunchFreshStoredOptics P D ℓ ℓMax K Y S g)
    (hGeom : IsStoredRayGeometry D Y S)
    (hMult : ∀ i j inv, ∀ z ∈ S.2.1 i j, ‖Y (.multiplier i j inv) z‖ ≤ Cc) :
    ∀ i j, ∀ z ∈ S.2.1 i j,
      p57OpNorm (storedOptical Y i j false z) ≤ Cc * Real.exp (ℓMax * (1 + K)) ∧
      p57OpNorm (storedOptical Y i j true z) ≤ Cc * Real.exp (ℓMax * (1 + K)) := by
  rcases S with ⟨U₀, O, φ, α, c, Q, G, H, I, X, T⟩
  obtain ⟨-, -, -, hpt⟩ := hUnif
  obtain ⟨-, -, -, -, -, -, -, -, -, hopt⟩ := hGeom
  intro i j z hz
  obtain ⟨_, _, _, _, _, _, U, _, F, unit, _, _,
    -, hτ, hUpre, hFund, -, -, -, hunit, -, hhit, -, -, -, -, -, -, -, -, -, hFb⟩ := hpt i j z hz
  obtain ⟨-, hc_eq, hmul_inv, hopt_inv, -⟩ := hopt i j z hz
  have hu_eq : (unit : ℂ) = Y (.multiplier i j false) z := hunit.trans hc_eq
  have hCc0 : 0 ≤ Cc := by linarith
  have hFτ : p57OpNorm (F (Y (.hitTime i j) z)) ≤ Real.exp (ℓMax * (1 + K)) ∧
      p57OpNorm (F (Y (.hitTime i j) z))⁻¹ ≤ Real.exp (ℓMax * (1 + K)) := hFb _ hτ
  have hfwd_eq : storedOptical Y i j false z =
      !![(1 : ℂ), 0; 0, Y (.multiplier i j false) z] * F (Y (.hitTime i j) z) := by
    rw [hhit, ← hu_eq]; rfl
  have hFdet : (F (Y (.hitTime i j) z)).det = 1 := uo9_fundamental_det hFund hUpre hτ
  have hFinv_mul : F (Y (.hitTime i j) z) * (F (Y (.hitTime i j) z))⁻¹ = 1 := by
    refine Matrix.mul_nonsing_inv _ ?_
    rw [hFdet]
    exact isUnit_one
  have hdiag_mul : !![(1 : ℂ), 0; 0, Y (.multiplier i j false) z] *
      !![(1 : ℂ), 0; 0, Y (.multiplier i j true) z] = 1 := by
    ext r q
    fin_cases r <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hmul_inv]
  have hprod_one : storedOptical Y i j false z *
      ((F (Y (.hitTime i j) z))⁻¹ * !![(1 : ℂ), 0; 0, Y (.multiplier i j true) z]) = 1 := by
    rw [hfwd_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (F _), hFinv_mul, Matrix.one_mul, hdiag_mul]
  have hbwd_eq : storedOptical Y i j true z =
      (F (Y (.hitTime i j) z))⁻¹ * !![(1 : ℂ), 0; 0, Y (.multiplier i j true) z] := by
    rw [hopt_inv]
    exact Matrix.inv_eq_right_inv hprod_one
  refine ⟨?_, ?_⟩
  · rw [hfwd_eq]
    exact (uo9_p57OpNorm_diag_mul _ _ hCc1 (hMult i j false z hz)).trans
      (mul_le_mul_of_nonneg_left hFτ.1 hCc0)
  · rw [hbwd_eq]
    exact (uo9_p57OpNorm_mul_diag _ _ hCc1 (hMult i j true z hz)).trans
      (mul_le_mul_of_nonneg_left hFτ.2 hCc0)

/-! ### Private `an49` assembly helpers (factored for default heartbeats) -/

private theorem uo9_an17_optics_storedOpticalFalse (Y : StoredRayTuple ℂ)
    (X : K5Chart → P9Pt → ℂ → MPt) (τ : K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ) (cu : K5Chart → K5Chart → P9Pt → ℂˣ)
    (i j : K5Chart) :
    storedOptical (an17Optics Y X τ Fm cu) i j false = an17OpticalMatrix τ Fm cu i j :=
  funext fun _ => Matrix.ext fun _ _ => rfl

private theorem uo9_an17_optics_inverse (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (z : P9Pt) :
    storedOptical (an17Optics Y X τ Fm cu) i j true z =
      (storedOptical (an17Optics Y X τ Fm cu) i j false z)⁻¹ := by
  rw [uo9_an17_optics_storedOpticalFalse]
  exact Matrix.ext fun _ _ => rfl

private theorem uo9_withOptics_eq_optics (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) :
    an49WithOptics Y (an17Optics Y X τ Fm cu) = an17Optics Y X τ Fm cu := by
  funext s; cases s <;> rfl

private theorem uo9_an17Optics_withOptics (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) :
    an17Optics (an49WithOptics Y (an17Optics Y X τ Fm cu)) X τ Fm cu =
      an17Optics Y X τ Fm cu := by
  funext s
  cases s with
  | optical _ _ inv _ _ => cases inv <;> rfl
  | _ => rfl

private def uo9_closedTube (d R : ℝ) : Set P9Pt :=
  {x | ‖x 0‖ ≤ d ∧ ‖x 1‖ ≤ d ∧ ‖x 2‖ ≤ d ∧ ‖x 3‖ ≤ R ∧ ‖x 4‖ ≤ R}

private def uo9_capBound (ρE R T δ : ℝ) : ℝ :=
  min (min (ρE / 2000000) (R / 1000)) (min (T / 6000) (min (δ / 1000) (1 / 64)))

open Classical in
private def uo9_cu {k : ℕ} (c : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (p : GenerationParam k) (ε : ℂ) (i j : K5Chart) (z : P9Pt) : ℂˣ :=
  if h : c p ε i j z ≠ 0 then Units.mk0 (c p ε i j z) h else 1

private theorem uo9_cu_val {k : ℕ} (c : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (p : GenerationParam k) (ε : ℂ) (i j : K5Chart) (z : P9Pt) (h : c p ε i j z ≠ 0) :
    ((uo9_cu c p ε i j z : ℂˣ) : ℂ) = c p ε i j z := by
  simp [uo9_cu, h]

private theorem uo9_closedTube_compact (d R : ℝ) : IsCompact (uo9_closedTube d R) := by
  have hcl : IsClosed (uo9_closedTube d R) := by
    have hc : ∀ (i : Fin 5) (b : ℝ), IsClosed {x : P9Pt | ‖x i‖ ≤ b} := fun i b =>
      isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const
    exact (hc 0 d).inter ((hc 1 d).inter ((hc 2 d).inter ((hc 3 R).inter (hc 4 R))))
  have hb : Bornology.IsBounded (uo9_closedTube d R) := by
    refine (Metric.isBounded_closedBall (x := (0 : P9Pt)) (r := max d R)).subset ?_
    intro x ⟨h0, h1, h2, h3, h4⟩
    have hm : 0 ≤ max d R := le_trans (norm_nonneg _) (h0.trans (le_max_left _ _))
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hm]
    intro i; fin_cases i
    · exact h0.trans (le_max_left _ _)
    · exact h1.trans (le_max_left _ _)
    · exact h2.trans (le_max_left _ _)
    · exact h3.trans (le_max_right _ _)
    · exact h4.trans (le_max_right _ _)
  exact Metric.isCompact_of_isClosed_isBounded hcl hb

private theorem uo9_tube_sub_closed {δ₁ R₁ d R : ℝ} (h1 : δ₁ ≤ d) (h2 : R₁ ≤ R) :
    launchPhysicalTube δ₁ R₁ ⊆ uo9_closedTube d R := by
  intro x hx
  have ht : ‖x 0‖ < δ₁ ∧ ‖x 1‖ < δ₁ ∧ ‖x 2‖ < δ₁ ∧ ‖x 3‖ < R₁ ∧ ‖x 4‖ < R₁ := hx
  exact ⟨ht.1.le.trans h1, ht.2.1.le.trans h1, ht.2.2.1.le.trans h1,
    ht.2.2.2.1.le.trans h2, ht.2.2.2.2.le.trans h2⟩

private theorem uo9_closedTube_canon {d R r : ℝ} (hd : d < r) (hR : R < 2) (c : Bool × Bool) :
    uo9_closedTube d R ⊆ canonChart r c := by
  intro x ⟨h0, h1, h2, h3, h4⟩
  have hr : 0 < r := lt_of_le_of_lt ((norm_nonneg _).trans h0) hd
  refine ⟨?_, h3.trans_lt hR, h4.trans_lt hR⟩
  rw [pi_norm_lt_iff hr]
  intro q; simp only [hitBase]
  split_ifs
  · rw [norm_zero]; exact hr
  · exact h0.trans_lt hd
  · exact h1.trans_lt hd
  · exact h2.trans_lt hd

private theorem uo9_storedAnalytic_mono {k : ℕ} {N N' : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ} (hN : N' ⊆ N)
    (s : StoredRayComponent) (h : StoredRayAnalyticOn N Tc D Y s) :
    StoredRayAnalyticOn N' Tc D Y s := by
  cases s <;> exact AnalyticOnNhd.mono h (Set.prod_mono hN subset_rfl)

private theorem uo9_witnessRay {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} (wit : IsCartanGenerationWitness P a W)
    {p : GenerationParam k} (hp : p ∈ a.base) {ε : ℂ}
    (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) :
    W.ray p ε = ((W.ray p ε).1, an49Overlap P W p ε, an49Transition P W p ε,
      (W.ray p ε).2.2.2.1, an49Scale P W p ε, an49PhysSky P W p ε, (W.ray p ε).2.2.2.2.2.2.1,
      (W.ray p ε).2.2.2.2.2.2.2.1, (W.ray p ε).2.2.2.2.2.2.2.2.1,
      (W.ray p ε).2.2.2.2.2.2.2.2.2.1, (W.ray p ε).2.2.2.2.2.2.2.2.2.2) ∧
    IsRayObjectT (ε * a.label p) (W.ray p ε) := by
  obtain ⟨-, -, -, -, -, -, hgen, -, hobj, -⟩ := wit.2.2.2.2.2 p hp ε hε
  refine ⟨?_, hobj⟩
  generalize W.ray p ε = R at hgen ⊢
  subst hgen
  rfl

private theorem uo9_rayObjectRemaining (hall : AN49LaunchRayAll) {k : ℕ}
    {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k}
    (wit : IsCartanGenerationWitness P a W) (N : Set (GenerationParam k)) (Tc : ℝ)
    (D : GenerationDomains) (Yd opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
    (core : AN49LaunchCore P a W (an49RayNormalizerGen P W N Tc D Yd opt bound))
    (anal : ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc,
      AN49MoserAnalytic D (W.ray p ε).1 (Yd p ε)) :
    AN49RayObjectRemaining a W (an49RayNormalizerGen P W N Tc D Yd opt bound) := by
  intro p hp ε hε
  have hTb : Tc < W.Tb := core.2.2.2.1
  have hpa : p ∈ a.base := core.1.2.2 hp
  have hε' : ε ∈ Metric.closedBall (0 : ℂ) Tc := hε
  have hεW : ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    Metric.closedBall_subset_closedBall hTb.le hε'
  obtain ⟨hray, hobj⟩ := uo9_witnessRay wit hpa hεW
  obtain ⟨hmoser, -, -, -, hpush, -⟩ := (core.2.2.2.2.2 p hp ε hε).2
  have han : AN49MoserAnalytic D (W.ray p ε).1 (an49WithOptics (Yd p ε) (opt p ε)) :=
    anal p hp ε hε'
  rw [hray] at hobj hmoser hpush
  rw [hray]
  exact hall (ε * a.label p) P D (an49WithOptics (Yd p ε) (opt p ε)) _ _ _ _ _ _ _ _ _ _ _
    hobj hmoser hpush han

private theorem uo9_holoBundle_congr {ι : Type} {n r : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {G G' : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ} (hA : IsHoloAtlas n U O φ)
    (h : IsHoloBundle U O φ r G) (hG : ∀ i j, ∀ x ∈ O i j, G' i j x = G i j x) :
    IsHoloBundle U O φ r G' := by
  obtain ⟨hd, hid, hco⟩ := h
  refine ⟨fun i j a b => (hd i j a b).congr fun x hx => ?_, fun i x hx => ?_,
    fun i j l x hx hφ => ?_⟩
  · show G' i j x a b = G i j x a b
    rw [hG i j x hx]
  · have hxO : x ∈ O i i := by rw [(hA.2.2.1 i).1]; exact hx
    rw [hG i i x hxO]; exact hid i x hx
  · have hil := (hA.2.2.2.2.2.2.1 i j l x hx hφ).1
    rw [hG j l _ hφ, hG i j x hx, hG i l x hil]
    exact hco i j l x hx hφ

private theorem uo9_section_congr {ι : Type} {n r : ℕ} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {G G' : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ} {V : ι → Set (Fin n → ℂ)}
    {s : ι → (Fin n → ℂ) → (Fin r → ℂ)} (h : IsBundleSectionOn O φ G V s)
    (hG : ∀ i j, ∀ x ∈ O i j, G' i j x = G i j x) : IsBundleSectionOn O φ G' V s := by
  refine ⟨h.1, fun i j x hx hxi hφ => ?_⟩
  rw [hG i j x hx]
  exact h.2 i j x hx hxi hφ

private theorem uo9_geometry {δ Rd r rg a δ₁ R₁ η m : ℝ} (Y : StoredRayTuple ℂ)
    (O₀ : K5Chart → K5Chart → Set P9Pt) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) (Q₀ : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (G : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (H : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ) (I X T : K5Chart → P9Pt → (Fin 6 → ℂ))
    (hatlas : IsHoloAtlas 5 (fun _ => k5Tube δ Rd)
      (launchConjugateOverlap Y (fun _ => k5Tube δ Rd) O₀ φ₀) (launchConjugateTransition Y φ₀))
    (hcore : ∀ i j,
      launchConjugateOverlap Y (fun _ => k5Tube δ Rd) O₀ φ₀ i j ⊆ launchOverlapCore δ Rd η i j)
    (bundle : IsHoloBundle (fun _ => k5Tube δ Rd)
      (launchConjugateOverlap Y (fun _ => k5Tube δ Rd) O₀ φ₀)
      (launchConjugateTransition Y φ₀) 2 (fun i j => storedOptical Y i j false))
    (optics : ∀ i j, ∀ z ∈ launchConjugateOverlap Y (fun _ => k5Tube δ Rd) O₀ φ₀ i j,
      launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z ∧
      an49NormalizedMultiplier Y φ₀ c₀ i j z = Y (.multiplier i j false) z ∧
      Y (.multiplier i j false) z * Y (.multiplier i j true) z = 1 ∧
      storedOptical Y i j true z = (storedOptical Y i j false z)⁻¹ ∧
      storedOptical Y i j true z =
        storedOptical Y j i false (launchConjugateTransition Y φ₀ i j z) ∧
      (storedOptical Y i j false z).det = an49NormalizedMultiplier Y φ₀ c₀ i j z) :
    IsStoredRayGeometry (an11Domains δ Rd r rg a δ₁ R₁ η m) Y
      (an49NormalizedRay (an11Domains δ Rd r rg a δ₁ R₁ η m) Y O₀ φ₀ c₀ Q₀ G H I X T) := by
  unfold IsStoredRayGeometry an49NormalizedRay
  refine ⟨rfl, fun i j _ z hz => ⟨hcore i j hz, hcore i j hz⟩, fun i j => hcore i j,
    fun i j _ => hcore i j, fun i j _ _ _ => hcore i j, fun _ _ z hz => hz,
    fun i j z hz t ht _ => (Set.mk_mem_prod (hcore i j hz) ht :
      (z, t) ∈ launchOverlapCore δ Rd η i j ×ˢ Metric.ball (0 : ℂ) a), hatlas, bundle, optics⟩

private theorem uo9_bundle_launch {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k} {N : Set (GenerationParam k)}
    {Tc δ Rd r' rg aff δ₁ R₁ η m' bound ℓ ℓMax K : ℝ} {Yd : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt}
    {τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ}
    {Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ}
    {cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ}
    {B : AnalyticGenerationNormalization k}
    (hB : B = an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd
        (fun q e => an17Optics (Yd q e) (X q e) (τ q e) (Fm q e) (cu q e)) bound)
    (hswap : AN49SwapStatement)
    (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (hr' : 0 < r') (hm' : 0 < m') (hδ : 0 < δ)
    (core : AN49LaunchCore P a W B)
    (reg : (∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s) ∧
      (∀ p ∈ B.nearby, ∀ s x, x ∈ B.D.parent s →
        DifferentiableOn ℂ (fun ε => B.Y p ε s x) (Metric.ball 0 B.Tc) ∧
        ContinuousOn (fun ε => B.Y p ε s x) (Metric.closedBall 0 B.Tc)) ∧
      (∀ p ∈ a.retained, ∀ s x, x ∈ B.D.parent s →
        ∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ B.bound))
    (obj : AN49RayObjectRemaining a W B)
    (hcontact : ∀ (p : GenerationParam k) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
      storedPoint (Yd p ε) i j z =
        launchConjugateTransition (Yd p ε) (an49Transition P W p ε) i j z)
    (hmeq : ∀ (p : GenerationParam k) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
      Yd p ε (.multiplier i j false) z = an49NormalizedMultiplier (Yd p ε)
        (an49Transition P W p ε) (an49Scale P W p ε) i j z ∧
      Yd p ε (.multiplier i j true) z = (an49NormalizedMultiplier (Yd p ε)
        (an49Transition P W p ε) (an49Scale P W p ε) i j z)⁻¹)
    (hmne : ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart) (z : P9Pt),
      z ∈ B.D.parent (.multiplier i j false) →
      an49NormalizedMultiplier (Yd p ε) (an49Transition P W p ε) (an49Scale P W p ε) i j z ≠ 0)
    (hAux : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε))
    (hOvCore : ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ i j,
      launchConjugateOverlap (Yd p ε) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
        (an49Transition P W p ε) i j ⊆ launchOverlapCore δ Rd η i j)
    (c : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (Fu : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (hFm : ∀ p ε i j z, Fm p ε i j z = Fu p ε i z)
    (hcu : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ i j,
      ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε)
        (an49Transition P W p ε) i j, (cu p ε i j z : ℂ) = c p ε i j z)
    (hA5 : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      IsHoloBundle B.D.chart
        (launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε) (an49Transition P W p ε))
        (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε)) 2
        (fun i j z => !![1, 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z)) ∧
      ∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε)
        (an49Transition P W p ε) i j,
        (!![1, 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z))⁻¹ =
          !![1, 0; 0, c p ε j i (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε) i j z)] *
            Fu p ε j (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε) i j z)
              (τ p ε j i (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε) i j z)))
    (hA6 : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      IsBundleSectionOn
        (launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε) (an49Transition P W p ε))
        (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε))
        (fun i j z => !![1, 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z)) B.D.chart
        (fun i z => opticalCauchyJet (fun s => Yd p ε (.density false) (X p ε i z s)) 0))
    (hUnif : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc,
      IsUniformLaunchFreshStoredOptics P B.D ℓ ℓMax K
        (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))
        ((an49SwapSky B Qout).ray p ε) (W.metric p ε))
    (hτpt : ∀ p ∈ B.nearby, ∀ ε ∈ Metric.closedBall (0 : ℂ) B.Tc, ∀ (i j : K5Chart) (z : P9Pt),
      ModelSkyOverlap B.D i j z →
      storedMoser (Yd p ε) i false z = generationFlatToPhysical z →
      storedMoser (Yd p ε) j false (storedPoint (Yd p ε) i j z) =
        generationFlatToPhysical (k5Transition i j z) →
      τ p ε i j z = 0) :
    IsLaunchAnalyticNormalization P a W (an49SwapSky B Qout) := by
  subst hB
  have hSO : ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ i j,
      ∀ z ∈ launchConjugateOverlap (an49WithOptics (Yd p ε)
        (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) (fun _ => k5Tube δ Rd)
        (an49Overlap P W p ε) (an49Transition P W p ε) i j,
      storedOptical (an49WithOptics (Yd p ε)
        (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) i j false z =
        !![1, 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z) := by
    intro p hp ε hε i j z hz
    rw [uo9_withOptics_eq_optics, uo9_an17_optics_storedOpticalFalse]
    unfold an17OpticalMatrix
    rw [hcu p hp ε hε i j z hz, hFm]
  have hτ : ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart) (z : P9Pt),
      ModelSkyOverlap (an11Domains δ Rd r' rg aff δ₁ R₁ η m') i j z → τ p ε i j z = 0 := by
    intro p hp ε hε i j z hz
    obtain ⟨_, _, _, _, _, h6, h7⟩ := (core.2.2.2.2.2 p hp ε hε).2.2.2.1
    have hzU : z ∈ k5Tube δ Rd := by
      obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz.1
      exact ⟨by rw [h0, norm_zero]; exact hδ, by rw [h1, norm_zero]; exact hδ,
        by rw [h3, norm_zero]; exact hδ, h2, h4⟩
    have hwU : k5Transition i j z ∈ k5Tube δ Rd := by
      obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz.2.2
      exact ⟨by rw [h0, norm_zero]; exact hδ, by rw [h1, norm_zero]; exact hδ,
        by rw [h3, norm_zero]; exact hδ, h2, h4⟩
    have hM : storedMoser (Yd p ε) i false z = generationFlatToPhysical z := (h6 i z hzU hz.1).1
    have hφz : launchConjugateTransition (Yd p ε) (an49Transition P W p ε) i j z =
        k5Transition i j z := (h7 i j z hz).2
    have hM' : storedMoser (Yd p ε) j false (storedPoint (Yd p ε) i j z) =
        generationFlatToPhysical (k5Transition i j z) := by
      rw [hcontact p ε i j z, hφz]
      exact (h6 j (k5Transition i j z) hwU hz.2.2).1
    exact hτpt p hp ε hε i j z hz hM hM'
  refine hswap P a W _ Qout hr' core reg (fun p hp ε hε => ?_) (fun p hp ε hε => ?_)
  · obtain ⟨ro, rc, rb⟩ := obj p hp ε hε
    have hatlas : IsHoloAtlas 5 (fun _ => k5Tube δ Rd)
        (launchConjugateOverlap (an49WithOptics (Yd p ε)
          (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) (fun _ => k5Tube δ Rd)
          (an49Overlap P W p ε) (an49Transition P W p ε))
        (launchConjugateTransition (an49WithOptics (Yd p ε)
          (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) (an49Transition P W p ε)) :=
      ro.1.1.1
    have hO := hOvCore p hp ε hε
    have hA := hA5 p hp ε hε
    have hBu : IsHoloBundle (fun _ => k5Tube δ Rd)
        (launchConjugateOverlap (an49WithOptics (Yd p ε)
          (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) (fun _ => k5Tube δ Rd)
          (an49Overlap P W p ε) (an49Transition P W p ε))
        (launchConjugateTransition (an49WithOptics (Yd p ε)
          (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) (an49Transition P W p ε)) 2
        (fun i j => storedOptical (an49WithOptics (Yd p ε)
          (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) i j false) :=
      uo9_holoBundle_congr hatlas hA.1 (hSO p hp ε hε)
    have hCa : IsStoredCauchySection
        (an49WithOptics (Yd p ε) (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)))
        ((an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') Yd
          (fun q e => an17Optics (Yd q e) (X q e) (τ q e) (Fm q e) (cu q e)) bound).ray p ε) :=
      uo9_section_congr (hA6 p hp ε hε) (hSO p hp ε hε)
    have hdet_all := uo9_uniform_det (hUnif p hp ε hε)
    refine ⟨hAux p hp ε hε, ?_, hCa, ro, rc, rb, fun i j z h => hτ p hp ε hε i j z h⟩
    refine uo9_geometry (δ := δ) (Rd := Rd) (r := r') (rg := rg) (a := aff) (δ₁ := δ₁)
      (R₁ := R₁) (η := η) (m := m')
      (an49WithOptics (Yd p ε) (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)))
      (an49Overlap P W p ε) (an49Transition P W p ε) (an49Scale P W p ε) (an49PhysSky P W p ε)
      _ _ _ _ _ hatlas hO hBu ?_
    intro i j z hz
    have hφz := hatlas.2.2.2.2.1 i j hz
    have hrev : storedOptical (an49WithOptics (Yd p ε)
        (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) i j true z =
        storedOptical (an49WithOptics (Yd p ε)
          (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) j i false
          (launchConjugateTransition (an49WithOptics (Yd p ε)
            (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) (an49Transition P W p ε)
            i j z) := by
      rw [uo9_withOptics_eq_optics, uo9_an17_optics_inverse, ← uo9_withOptics_eq_optics,
        hSO p hp ε hε i j z hz, hSO p hp ε hε j i _ hφz]
      exact hA.2 i j z hz
    have hdet_z : (storedOptical (an49WithOptics (Yd p ε)
        (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) i j false z).det =
        an49NormalizedMultiplier (an49WithOptics (Yd p ε)
          (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)))
          (an49Transition P W p ε) (an49Scale P W p ε) i j z := by
      rw [uo9_withOptics_eq_optics]
      exact hdet_all i j z hz
    refine ⟨(hcontact p ε i j z).symm, (hmeq p ε i j z).1.symm, ?_,
      uo9_an17_optics_inverse (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε) i j z, hrev, hdet_z⟩
    show Yd p ε (.multiplier i j false) z * Yd p ε (.multiplier i j true) z = 1
    rw [(hmeq p ε i j z).1, (hmeq p ε i j z).2]
    exact mul_inv_cancel₀ (hmne p hp ε hε i j z
      (Metric.self_subset_thickening hm' _ (hO i j hz)))
  · show IsLaunchFreshStoredOptics P _
      (an49WithOptics (Yd p ε) (an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))) _ _
    rw [uo9_withOptics_eq_optics]
    exact uo9_forget_uniform_optics (hUnif p hp ε hε)

private theorem uo9_k5Transition_two (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨a, b⟩; rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [k5Transition, k5FlipPi, k5FlipKappa]

private theorem uo9_k5Transition_four (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨a, b⟩; rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [k5Transition, k5FlipPi, k5FlipKappa]

private theorem uo9_dir_lower_model {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T)
    (i j : K5Chart) {w : P9Pt} (hx : ‖hitBase (P.physicalChart i) w‖ < R)
    (h3u : ‖w 3‖ ≤ 5 / 4) (h4u : ‖w 4‖ ≤ 5 / 4)
    (h3l : i.2 ≠ j.2 → 1 / 2 < ‖w 3‖) (h4l : i.1 ≠ j.1 → 1 / 2 < ‖w 4‖) :
    1 / 50 < ‖canonDir F (P.physicalChart i) w
      (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)‖ := by
  let ν : Index := (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
  let d : Point := nullDir (P.physicalChart i) (hitDir w)
  have he := hP.2.2.2.1
  have hf1 : 1 / 2 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1)‖ := by
    by_cases hij : i.2 = j.2
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).1 ≠ p1Hat (P.physicalChart i).1 := by
        rw [he i, he j]; cases h1 : i.2 <;> cases h2 : j.2 <;> simp_all [p1Hat]
      have h := h3l hij
      simp [p1Spinor, hne]; linarith
  have hf2 : 1 / 2 < ‖p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖ := by
    by_cases hij : i.1 = j.1
    · rw [he i, he j, hij]; simp [p1Spinor]; norm_num
    · have hne : p1Hat (P.physicalChart j).2 ≠ p1Hat (P.physicalChart i).2 := by
        rw [he i, he j]; cases h1 : i.1 <;> cases h2 : j.1 <;> simp_all [p1Hat]
      have h := h4l hij
      simp [p1Spinor, hne]; linarith
  have hdν : 1 / 4 < ‖d ν‖ := by
    show 1 / 4 < ‖p1Spinor (P.physicalChart i).1 (w 3) (p1Hat (P.physicalChart j).1) *
      p1Spinor (P.physicalChart i).2 (w 4) (p1Hat (P.physicalChart j).2)‖
    rw [norm_mul]; nlinarith
  have hd_le : ∀ b : Index, ‖d b‖ ≤ 2 := by
    intro b
    have hs1 : ‖p1Spinor (P.physicalChart i).1 (w 3) b.1‖ ≤ 5 / 4 := by
      unfold p1Spinor; split_ifs
      · rw [norm_one]; norm_num
      · exact h3u
    have hs2 : ‖p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 5 / 4 := by
      unfold p1Spinor; split_ifs
      · rw [norm_one]; norm_num
      · exact h4u
    show ‖p1Spinor (P.physicalChart i).1 (w 3) b.1 *
      p1Spinor (P.physicalChart i).2 (w 4) b.2‖ ≤ 2
    rw [norm_mul]
    calc ‖p1Spinor (P.physicalChart i).1 (w 3) b.1‖ *
          ‖p1Spinor (P.physicalChart i).2 (w 4) b.2‖
        ≤ (5 / 4) * (5 / 4) := mul_le_mul hs1 hs2 (norm_nonneg _) (by norm_num)
      _ ≤ 2 := by norm_num
  have hF := hflow.2.2.2.2.2.2.2.2.2.2.1 (hitBase (P.physicalChart i) w) hx
  have hdiff : ‖canonDir F (P.physicalChart i) w ν - d ν‖ ≤ 2 / 25 := by
    have hmul : canonDir F (P.physicalChart i) w ν - d ν =
        ∑ b : Index, (F (hitBase (P.physicalChart i) w) ν b -
          (1 : Matrix Index Index ℂ) ν b) * d b := by
      have h1 : d ν = ∑ b : Index, (1 : Matrix Index Index ℂ) ν b * d b :=
        (congrFun (Matrix.one_mulVec d) ν).symm
      show ∑ b : Index, F (hitBase (P.physicalChart i) w) ν b * d b - d ν = _
      rw [h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hmul]
    calc ‖∑ b : Index, (F (hitBase (P.physicalChart i) w) ν b -
            (1 : Matrix Index Index ℂ) ν b) * d b‖
        ≤ ∑ b : Index, ‖(F (hitBase (P.physicalChart i) w) ν b -
            (1 : Matrix Index Index ℂ) ν b) * d b‖ := norm_sum_le _ _
      _ ≤ ∑ _b : Index, ((1 / 100 : ℝ) * 2) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hF ν b).1 (hd_le b) (norm_nonneg _) (by norm_num)
      _ = (Fintype.card Index : ℝ) * ((1 / 100 : ℝ) * 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 2 / 25 := by
          have hcard : Fintype.card Index = 4 := by decide
          rw [hcard]; norm_num
  have hsub := norm_sub_norm_le (d ν) (canonDir F (P.physicalChart i) w ν)
  rw [norm_sub_rev] at hsub
  linarith

private theorem uo9_hypHitTime_modelSky {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ} (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρT : ρ ≤ T) (Y : StoredRayTuple ℂ) (D : GenerationDomains)
    (hRd : D.directionRadius ≤ 5 / 4) (i j : K5Chart) (z : P9Pt) (hz : ModelSkyOverlap D i j z)
    (hM : storedMoser Y i false z = generationFlatToPhysical z) :
    an49HypHitTime P.physicalChart F γ ρ Y i j z = 0 := by
  obtain ⟨⟨⟨h0, h1, h3⟩, h2, h4⟩, ⟨hov4, hov2⟩, ⟨_, h2', h4'⟩⟩ := hz
  have hbase0 : hitBase (P.physicalChart i) (storedMoser Y i false z) = 0 := by
    rw [hM]; funext t; simp [hitBase, generationFlatToPhysical, h0, h1, h3]
  have hw3 : ‖storedMoser Y i false z 3‖ = ‖z 2‖ := by rw [hM]; simp [generationFlatToPhysical]
  have hw4 : ‖storedMoser Y i false z 4‖ = ‖z 4‖ := by rw [hM]; simp [generationFlatToPhysical]
  have hR0 : 0 < R := hflow.1
  have hxR : ‖hitBase (P.physicalChart i) (storedMoser Y i false z)‖ < R := by
    rw [hbase0, norm_zero]; exact hR0
  have h3u : ‖storedMoser Y i false z 3‖ ≤ 5 / 4 := by rw [hw3]; linarith
  have h4u : ‖storedMoser Y i false z 4‖ ≤ 5 / 4 := by rw [hw4]; linarith
  have h3l : i.2 ≠ j.2 → 1 / 2 < ‖storedMoser Y i false z 3‖ := by
    intro hij
    rw [uo9_k5Transition_two] at h2'
    split_ifs at h2' with h
    · exact absurd h hij
    rw [norm_inv] at h2'
    have hz2 : 0 < ‖z 2‖ := norm_pos_iff.mpr (hov2 hij)
    have hlt : 1 < ‖z 2‖ * (5 / 4) := by
      have h1' : ‖z 2‖⁻¹ < 5 / 4 := lt_of_lt_of_le h2' hRd
      have h2'' := (inv_lt_comm₀ hz2 (by norm_num : (0 : ℝ) < 5 / 4)).mp h1'
      linarith
    rw [hw3]; linarith
  have h4l : i.1 ≠ j.1 → 1 / 2 < ‖storedMoser Y i false z 4‖ := by
    intro hij
    rw [uo9_k5Transition_four] at h4'
    split_ifs at h4' with h
    · exact absurd h hij
    rw [norm_inv] at h4'
    have hz4 : 0 < ‖z 4‖ := norm_pos_iff.mpr (hov4 hij)
    have hlt : 1 < ‖z 4‖ * (5 / 4) := by
      have h1' : ‖z 4‖⁻¹ < 5 / 4 := lt_of_lt_of_le h4' hRd
      have h2'' := (inv_lt_comm₀ hz4 (by norm_num : (0 : ℝ) < 5 / 4)).mp h1'
      linarith
    rw [hw4]; linarith
  have hkν := uo9_dir_lower_model hP hflow i j hxR h3u h4u h3l h4l
  have hkK : ‖canonDir F (P.physicalChart i) (storedMoser Y i false z)‖ < K :=
    hflow.2.2.2.2.2.2.2.1 (P.physicalChart i) _ (hitDir (storedMoser Y i false z))
      hxR (by dsimp only [hitDir]; linarith) (by dsimp only [hitDir]; linarith)
  have hinit := (hflow.2.2.2.2.2.2.1.2 _ _ hxR hkK).1
  let ν : Index := (p1Hat (P.physicalChart j).1, p1Hat (P.physicalChart j).2)
  have hγ0 : an20PhysRay P.physicalChart F γ Y i z 0 ν = 0 := by
    show γ (hitBase (P.physicalChart i) (storedMoser Y i false z))
      (canonDir F (P.physicalChart i) (storedMoser Y i false z)) 0 ν = 0
    rw [hinit, hbase0, Pi.zero_apply]
  have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧ an20PhysRay P.physicalChart F γ Y i z s ν = 0 :=
    ⟨0, mem_ball_self hρ0, hγ0⟩
  obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
  have hinj := hflow.2.2.2.2.2.2.2.2.2.2.2.2 ν _ _ hxR hkK hkν
  have heq : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      an20PhysRay P.physicalChart F γ Y i z s ν = 0) = 0 :=
    hinj _ 0 (lt_of_lt_of_le (mem_ball_zero_iff.mp he1) hρT)
      (by rw [norm_zero]; linarith) (he2.trans hγ0.symm)
  unfold an49HypHitTime
  change an20ChartUnit Y i z * an20Clock1 _ (Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
    an20PhysRay P.physicalChart F γ Y i z s ν = 0)) = 0
  rw [heq]
  simp [an20Clock1]

private theorem uo9_sq_le {s ρ ϑ : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) (h : s ≤ ϑ * ρ) :
    s ^ 2 / ρ ≤ ϑ * s := by
  have h1 : s / ρ ≤ ϑ := (div_le_iff₀ hρ).mpr h
  calc s ^ 2 / ρ = s * (s / ρ) := by ring
    _ ≤ s * ϑ := mul_le_mul_of_nonneg_left h1 hs
    _ = ϑ * s := mul_comm _ _

private theorem uo9_partialD {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) (q : Q) (y : MPt) (h : AnalyticAt ℂ F (q, y)) :
    DifferentiableAt ℂ (fun x => F (q, x)) y :=
  (HasFDerivAt.comp (f := fun x : MPt => ((q, x) : Q × MPt)) y
    h.differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_right q y)).differentiableAt

private theorem uo9_moserMaps_slice {k : ℕ} {P : GenerationPresentation}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)} {base : Set (GenerationParam k)} {Tc : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (buf : HasCommonSkyBuffer D)
    (hmo : ∀ i inv q, StoredRayAnalyticOn base Tc D Y (.moser i inv q))
    (hmu : ∀ i, StoredRayAnalyticOn base Tc D Y (.moserMultiplier i false))
    {p : GenerationParam k} (hp : p ∈ base) {ε : ℂ} (hε : ε ∈ closedBall (0 : ℂ) Tc)
    (hM : IsPrescribedMoser P α D (Y p ε)) :
    (∀ i, ∀ z ∈ D.chart i, AnalyticAt ℂ (storedMoser (Y p ε) i false) z) ∧
    (∀ i, ∀ z ∈ D.chart i, AnalyticAt ℂ (storedMoser (Y p ε) i true) (storedMoser (Y p ε) i false z)) ∧
    (∀ i, DifferentiableOn ℂ (fun z : P9Pt => Y p ε (.moserMultiplier i false) z) (D.chart i)) := by
  obtain ⟨-, -, -, -, -, hcm, hcμ, -, _, -, hpar⟩ := buf
  obtain ⟨_, _, hf⟩ := hM
  have hsl : ∀ z : P9Pt, AnalyticAt ℂ (fun z : P9Pt => (p, ε, z)) z := fun _ =>
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have comp : ∀ i inv q, ∀ z ∈ D.parent (.moser i inv q),
      AnalyticAt ℂ (fun z : P9Pt => Y p ε (.moser i inv q) z) z := by
    intro i inv q z hz
    have h : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt => Y v.1 v.2.1 (.moser i inv q) v.2.2)
        (base ×ˢ (closedBall (0 : ℂ) Tc ×ˢ D.parent (.moser i inv q))) := hmo i inv q
    exact (h (p, ε, z) ⟨hp, hε, hz⟩).comp (f := fun z : P9Pt => (p, ε, z)) (hsl z)
  refine ⟨fun i z hz => ?_, fun i z hz => ?_, fun i z hz => ?_⟩
  · exact AnalyticAt.pi fun q => comp i false q z ((hpar _).2.2.1 (hcm i q hz))
  · exact AnalyticAt.pi fun q => comp i true q (storedMoser (Y p ε) i false z)
      ((hpar _).2.2.1 ((hf i z hz).2.2.2.2.2.1 q))
  · have h : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        Y v.1 v.2.1 (.moserMultiplier i false) v.2.2)
        (base ×ˢ (closedBall (0 : ℂ) Tc ×ˢ D.parent (.moserMultiplier i false))) := hmu i
    exact ((h (p, ε, z) ⟨hp, hε, (hpar _).2.2.1 (hcμ i false hz)⟩).comp
      (f := fun z : P9Pt => (p, ε, z)) (hsl z)).differentiableAt.differentiableWithinAt

private theorem uo9_eval_analytic_on_thick {k : ℕ} {N : Set (GenerationParam k)}
    {Tc r r' m₂ : ℝ} {Yd0 : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (hrm₂ : r' + m₂ ≤ r)
    (hEv : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y ∈ ball (0 : MPt) r,
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Yd0 w.1.1 w.1.2) true w.2)
        ((p, ε), y) ∧
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (Yd0 w.1.1 w.1.2) false w.2)
        ((p, ε), y) ∧
      storedEval (Yd0 p ε) false (storedEval (Yd0 p ε) true y) = y) :
    ∀ inv s, componentAnalyticOn N Tc (thickening m₂ (ball (0 : MPt) r'))
      (fun p ε => Yd0 p ε (.evaluation inv s)) := by
  intro inv s v ⟨hp, hε, hv⟩
  have hv_r : v.2.2 ∈ ball (0 : MPt) r := by
    obtain ⟨y, hy, hvy⟩ := mem_thickening_iff.mp hv
    rw [mem_ball_zero_iff] at hy ⊢
    have h1 : ‖v.2.2‖ ≤ dist v.2.2 y + ‖y‖ := by
      simpa [dist_eq_norm] using norm_le_norm_sub_add v.2.2 y
    linarith
  have hcomp : AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × MPt =>
      storedEval (Yd0 u.1.1 u.1.2) inv u.2) ((v.1, v.2.1), v.2.2) := by
    cases inv
    · exact (hEv v.1 hp v.2.1 hε v.2.2 hv_r).2.1
    · exact (hEv v.1 hp v.2.1 hε v.2.2 hv_r).1
  have hproj : AnalyticAt ℂ (fun u : (GenerationParam k × ℂ) × MPt =>
      storedEval (Yd0 u.1.1 u.1.2) inv u.2 s) ((v.1, v.2.1), v.2.2) :=
    AnalyticAt.comp (g := fun x : MPt => x s)
      (f := fun u : (GenerationParam k × ℂ) × MPt => storedEval (Yd0 u.1.1 u.1.2) inv u.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) s).analyticAt _) hcomp
  exact AnalyticAt.comp
    (g := fun u : (GenerationParam k × ℂ) × MPt => storedEval (Yd0 u.1.1 u.1.2) inv u.2 s)
    (f := fun u : GenerationParam k × ℂ × MPt => ((u.1, u.2.1), u.2.2))
    hproj
    ((analyticAt_fst.prod (AnalyticAt.comp (g := Prod.fst) (f := Prod.snd)
        analyticAt_fst analyticAt_snd)).prod
      (AnalyticAt.comp (g := Prod.snd) (f := Prod.snd) analyticAt_snd analyticAt_snd))

private theorem uo9_dens_analytic_on_thick {k : ℕ} {N : Set (GenerationParam k)}
    {Tc r r' m₂ ρE : ℝ} {Yd0 : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ} {S : Set ((GenerationParam k × ℂ) × MPt)}
    (hrm₂ : r' + m₂ ≤ r) (hrρE : r ≤ ρE)
    (hda : AnalyticOnNhd ℂ dens S) (hdne : ∀ q x, dens (q, x) ≠ 0)
    (hSN : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ x ∈ ball (0 : MPt) ρE, ((p, ε), x) ∈ S)
    (hYdens : ∀ p ε x,
      Yd0 p ε (.density false) x = dens ((p, ε), x) ∧
      Yd0 p ε (.density true) x = (dens ((p, ε), x))⁻¹) :
    ∀ inv, componentAnalyticOn N Tc (thickening m₂ (ball (0 : MPt) r'))
      (fun p ε => Yd0 p ε (.density inv)) := by
  intro inv v ⟨hp, hε, hv⟩
  have hv_r : v.2.2 ∈ ball (0 : MPt) r := by
    obtain ⟨y, hy, hvy⟩ := mem_thickening_iff.mp hv
    rw [mem_ball_zero_iff] at hy ⊢
    have h1 : ‖v.2.2‖ ≤ dist v.2.2 y + ‖y‖ := by
      simpa [dist_eq_norm] using norm_le_norm_sub_add v.2.2 y
    linarith
  have hda_v : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt =>
      dens ((u.1, u.2.1), u.2.2)) v :=
    AnalyticAt.comp (g := dens)
      (f := fun u : GenerationParam k × ℂ × MPt => ((u.1, u.2.1), u.2.2))
      (hda ((v.1, v.2.1), v.2.2) (hSN v.1 hp v.2.1 hε v.2.2 (ball_subset_ball hrρE hv_r)))
      ((analyticAt_fst.prod (AnalyticAt.comp (g := Prod.fst) (f := Prod.snd)
          analyticAt_fst analyticAt_snd)).prod
        (AnalyticAt.comp (g := Prod.snd) (f := Prod.snd) analyticAt_snd analyticAt_snd))
  cases inv
  · refine hda_v.congr (Filter.Eventually.of_forall fun u => (hYdens u.1 u.2.1 u.2.2).1.symm)
  · refine (hda_v.inv (hdne (v.1, v.2.1) v.2.2)).congr
      (Filter.Eventually.of_forall fun u => (hYdens u.1 u.2.1 u.2.2).2.symm)

private theorem uo9_step_a5a6
    (hA5A6 : T_6_2_an49_a5a6) (hG2 : T_6_2_an49_density_group)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k}
    {N : Set (GenerationParam k)} {Tc Tb δ Rd r' rg aff δ₁ R₁ η m m₁ m₂ ρE L : ℝ}
    {Yd0 : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt} {dens tr : (GenerationParam k × ℂ) × MPt → ℂ}
    {S : Set ((GenerationParam k × ℂ) × MPt)}
    {opt : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (hTcTb : Tc < Tb) (hW : IsCartanGenerationWitness P a W) (hTb : W.Tb = Tb) (hNbase : N ⊆ a.base)
    (hδ₁_pos : 0 < δ₁) (hδ₁R : δ₁ ≤ W.chartRadius) (hR₁_65 : R₁ ≤ 65 / 64)
    (h150R : 150 * δ₁ ≤ W.chartRadius) (h600T : 600 * δ₁ < W.timeRadius)
    (h5084E : 5084 * δ₁ < ρE) (hm_pos : 0 < m) (hm₂_pos : 0 < m₂)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hev : ∀ p ε x, storedEval (Yd0 p ε) false x = E4 ((p, ε), x))
    (hYdens : ∀ p ε x, Yd0 p ε (.density false) x = dens ((p, ε), x))
    (hcontact : ∀ p ε i j z, storedPoint (Yd0 p ε) i j z =
      launchConjugateTransition (Yd0 p ε) (an49Transition P W p ε) i j z)
    (hYd0_mul : ∀ p ε i j (z : P9Pt), Yd0 p ε (.multiplier i j false) z =
      an49NormalizedMultiplier (Yd0 p ε) (an49Transition P W p ε) (an49Scale P W p ε) i j z)
    (hda : AnalyticOnNhd ℂ dens S) (hσS : ∀ w ∈ S, 4 * dens w ^ 2 = tr w)
    (hSb : ∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2)
    (hSN : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ x ∈ ball (0 : MPt) ρE, ((p, ε), x) ∈ S)
    (hE4a : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y ∈ ball (0 : MPt) ρE,
      AnalyticAt ℂ E4 ((p, ε), y))
    (hE4bd : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y : MPt, ‖y‖ < ρE →
      ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖)
    (hphys : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Yd0 p ε) i false z ∈ launchPhysicalTube δ₁ R₁)
    (hOvCore : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ i j,
      launchConjugateOverlap (Yd0 p ε) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
        (an49Transition P W p ε) i j ⊆ launchOverlapCore δ Rd η i j)
    (hdiff_all : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ i,
      DifferentiableOn ℂ (fun z : P9Pt => opticalCauchyJet
        (fun s => Yd0 p ε (.density false)
          (an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd0 p ε) (600 * δ₁) i z s)) 0)
        ((an11Domains δ Rd r' rg aff δ₁ R₁ η m₂).chart i))
    (hdMat_all : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ i j a' b',
      DifferentiableOn ℂ
        (fun z : P9Pt => (!![(1 : ℂ), 0; 0, Yd0 p ε (.multiplier i j false) z] *
          an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd0 p ε) i z
            (an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁) (Yd0 p ε) i j z)) a' b')
        (((an11Domains δ Rd r' rg aff δ₁ R₁ η m₂).parent (.optical i j false 0 1) : Set P9Pt)))
    (hobjB : AN49RayObjectRemaining a W
      (an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L))
    (hInputsB : AN49NormalizerInputs P W
      (an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L)) :
    let B := an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L
    let X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt :=
      fun p ε i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd0 p ε) (600 * δ₁) i z
    let τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
      fun p ε i j z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁) (Yd0 p ε) i j z
    let Fu : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
      fun p ε i z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd0 p ε) i z
    let c : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
      fun p ε => an49NormalizedMultiplier (Yd0 p ε) (an49Transition P W p ε) (an49Scale P W p ε)
    ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
      (IsHoloBundle B.D.chart
        (launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε) (an49Transition P W p ε))
        (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε)) 2
        (fun i j z => !![1, 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z)) ∧
      ∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε)
        (an49Transition P W p ε) i j,
        (!![1, 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z))⁻¹ =
          !![1, 0; 0, c p ε j i (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε) i j z)] *
            Fu p ε j (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε) i j z)
              (τ p ε j i (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε) i j z))) ∧
      IsBundleSectionOn
        (launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε) (an49Transition P W p ε))
        (launchConjugateTransition (B.Y p ε) (an49Transition P W p ε))
        (fun i j z => !![1, 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z)) B.D.chart
        (fun i z => opticalCauchyJet (fun s => Yd0 p ε (.density false) (X p ε i z s)) 0) := by
  intro B X τ Fu c p hp ε hε
  have hpN : p ∈ N := hp
  have hε' : ε ∈ closedBall (0 : ℂ) Tc := hε
  have hpa : p ∈ a.base := hNbase hpN
  have hεW : ε ∈ closedBall (0 : ℂ) W.Tb := by
    rw [hTb]; exact closedBall_subset_closedBall hTcTb.le hε'
  have hflow := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.1
  have hchoice := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.1
  have hatlas : IsHoloAtlas 5 B.D.chart
      (launchConjugateOverlap (Yd0 p ε) B.D.chart (an49Overlap P W p ε) (an49Transition P W p ε))
      (launchConjugateTransition (Yd0 p ε) (an49Transition P W p ε)) :=
    (hobjB p hp ε hε).1.1.1.1
  obtain ⟨⟨_, _, hmos⟩, -, -⟩ := (hInputsB p hp ε hε).2.1
  have hd_pt : ∀ i, ∀ z ∈ B.D.chart i, ∀ t ∈ ball (0 : ℂ) (600 * δ₁),
      AnalyticAt ℂ (fun s => Yd0 p ε (.density false) (storedEval (Yd0 p ε) false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd0 p ε) i z s))) t ∧
      ‖Yd0 p ε (.density false) (storedEval (Yd0 p ε) false
        (an20PhysRay P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd0 p ε) i z t)) ^ 2 - 1‖ ≤
        1 / 2 := fun i z hz =>
    hG2 hW hpa hεW (Yd0 p ε) hcanon hδ₁R hR₁_65 h600T.le (by linarith) (p, ε) E4 dens tr
      (fun x => hev p ε x) (fun x => hYdens p ε x) hda hσS hSb (hSN p hpN ε hε')
      (fun y hy => hE4a p hpN ε hε' y hy) (hE4bd p hpN ε hε') i
      (hphys p hpN ε hε' i z (self_subset_thickening hm_pos _ hz))
  have hOv_sub : ∀ i j, launchConjugateOverlap (Yd0 p ε) B.D.chart (an49Overlap P W p ε)
      (an49Transition P W p ε) i j ⊆
      (an11Domains δ Rd r' rg aff δ₁ R₁ η m₂).parent (.optical i j false 0 1) :=
    fun i j z hz => self_subset_thickening hm₂_pos _ (hOvCore p hpN ε hε' i j hz)
  have hdMat_pt : ∀ i j a' b', DifferentiableOn ℂ
      (fun z => (!![(1 : ℂ), 0; 0, c p ε i j z] * Fu p ε i z (τ p ε i j z)) a' b')
      (launchConjugateOverlap (Yd0 p ε) B.D.chart (an49Overlap P W p ε) (an49Transition P W p ε) i j) := by
    intro i j a' b'
    refine ((hdMat_all p hpN ε hε' i j a' b').mono (hOv_sub i j)).congr fun z _ => ?_
    exact congrArg (fun x => (!![(1 : ℂ), 0; 0, x] * Fu p ε i z (τ p ε i j z)) a' b')
      (hYd0_mul p ε i j z).symm
  exact hA5A6 hflow
    (by linarith : 0 < 150 * δ₁) (by linarith : 150 * δ₁ ≤ W.chartRadius)
    (by linarith : 3 * (150 * δ₁) ≤ W.timeRadius) le_rfl
    (by linarith : 4 * (150 * δ₁) ≤ W.timeRadius) (by linarith : 0 < 200 * δ₁)
    (by linarith : 200 * δ₁ ≤ W.timeRadius) (by linarith : 5 / 4 * (150 * δ₁) ≤ 200 * δ₁)
    (by linarith : 3 * (200 * δ₁) ≤ 600 * δ₁) (by ring : 600 * δ₁ = 4 * (150 * δ₁))
    P.physicalChart (an49Transition P W p ε) hchoice (Yd0 p ε) hatlas
    (fun _ _ _ hz => hz) (fun i j z _ => (hcontact p ε i j z).symm)
    (fun i j z _ => hcontact p ε i j z) (fun j v hv => (hmos j v hv).2.2.1)
    (fun i z hz =>
      have hcc := hcanon (P.physicalChart i) (hphys p hpN ε hε' i z (self_subset_thickening hm_pos _ hz))
      ⟨by linarith [hcc.1, hδ₁_pos], hcc.2.1, hcc.2.2⟩)
    (fun j v hv => (hmos j v hv).2.2.2.2.1) (c p ε)
    (fun i j z _ =>
      congrArg (fun w : P9Pt =>
        (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          hitContactScale (W.frame p ε) (W.geodesic p ε) W.timeRadius P.physicalChart
            (an49Transition P W p ε) i j (storedMoser (Yd0 p ε) i false z) *
          Yd0 p ε (.moserMultiplier i false) z * Yd0 p ε (.moserMultiplier j true) w)
        (hcontact p ε i j z).symm)
    hd_pt (hdiff_all p hpN ε hε') hdMat_pt

private theorem uo9_step_uniform_optics
    (hH7 : T_6_2_an49_h7_core) (hH : T_6_2_an49_hilbert_tube)
    (hUnifFacts : T_6_2_an49_facts_uniform_optics_v1)
    (hG1 : T_6_2_an39_geom_group) (hG2 : T_6_2_an49_density_group)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k}
    {N : Set (GenerationParam k)} {Tc Tb δ Rd r' rg aff δ₁ R₁ η m m₁ ρE δ_w lam Mμ L : ℝ}
    {Yd0 : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {I E4 : (GenerationParam k × ℂ) × MPt → MPt} {dens tr : (GenerationParam k × ℂ) × MPt → ℂ}
    {S : Set ((GenerationParam k × ℂ) × MPt)}
    {cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ}
    (hTcTb : Tc < Tb) (hW : IsCartanGenerationWitness P a W) (hTb : W.Tb = Tb) (hNbase : N ⊆ a.base)
    (hρE : 0 < ρE) (hr'_le_ρE : r' ≤ ρE / 100) (hm_pos : 0 < m) (hm₁_pos : 0 < m₁)
    (hδ₁_pos : 0 < δ₁) (hδ₁R : δ₁ ≤ W.chartRadius) (hR₁_65 : R₁ ≤ 65 / 64)
    (hδ₁_ρE : δ₁ ≤ ρE / 2000000) (hδ₁_R : δ₁ ≤ W.chartRadius / 1000)
    (hδ₁_T : δ₁ ≤ W.timeRadius / 6000) (hδ₁_w : δ₁ ≤ δ_w / 1000)
    (hlam_pos : 0 < lam) (hlamM : lam ≤ Mμ)
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hev : ∀ p ε x, storedEval (Yd0 p ε) true x = I ((p, ε), x) ∧
      storedEval (Yd0 p ε) false x = E4 ((p, ε), x))
    (hYdens : ∀ p ε x, Yd0 p ε (.density false) x = dens ((p, ε), x))
    (hdne : ∀ q x, dens (q, x) ≠ 0)
    (hball : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y ∈ ball (0 : MPt) ρE,
      AnalyticAt ℂ I ((p, ε), y) ∧ AnalyticAt ℂ E4 ((p, ε), y) ∧
      AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧ AnalyticAt ℂ E4 ((p, ε), I ((p, ε), y)) ∧
      I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y)
    (hda : AnalyticOnNhd ℂ dens S) (hσS : ∀ w ∈ S, 4 * dens w ^ 2 = tr w)
    (hSb : ∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2)
    (hSN : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ x ∈ ball (0 : MPt) ρE, ((p, ε), x) ∈ S)
    (hE4bd : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y : MPt, ‖y‖ < ρE →
      ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖)
    (hquad : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y : MPt, ‖y‖ < ρE →
      ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
      ‖tr ((p, ε), y) / 4 - 1‖ ≤ ‖y‖ / ρE)
    (hcontact : ∀ p ε i j z, storedPoint (Yd0 p ε) i j z =
      launchConjugateTransition (Yd0 p ε) (an49Transition P W p ε) i j z)
    (hphys : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Yd0 p ε) i false z ∈ launchPhysicalTube δ₁ R₁)
    (hμbd : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ l, ∀ y ∈ k5Tube δ Rd,
      lam < ‖Yd0 p ε (.moserMultiplier l false) y‖ ∧
      ‖Yd0 p ε (.moserMultiplier l false) y‖ ≤ Mμ)
    (hcu : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ i j,
      ∀ z ∈ launchConjugateOverlap (Yd0 p ε) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
        (an49Transition P W p ε) i j,
        (cu p ε i j z : ℂ) = an49NormalizedMultiplier (Yd0 p ε) (an49Transition P W p ε)
          (an49Scale P W p ε) i j z)
    (hwit : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ (l : K5Chart) (w : P9Pt),
      w ∈ launchPhysicalTube δ₁ R₁ →
      ∃ Yg Zg : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ t : ℂ, ‖t‖ < δ_w →
          (Yg t).det ≠ 0 ∧ opticalPotential (fun s => (Yg s)⁻¹ * Zg s) t = 0) ∧
        (4 * δ₁ ≤ δ_w → 18 * δ₁ < W.chartRadius / 5 →
          ‖hitBase (P.physicalChart l) w‖ < δ₁ → ‖w 3‖ ≤ 65 / 64 → ‖w 4‖ ≤ 65 / 64 →
          ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
            IsTangentSkyGraph
              (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
                W.chartRadius (P.physicalChart i) (P.physicalChart j))
              (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                P.physicalChart)
              (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart)
              (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                P.physicalChart)
              l w (P.physicalChart l).1 (P.physicalChart l).2
              (W.geodesic p ε (hitBase (P.physicalChart l) w)
                (canonDir (W.frame p ε) (P.physicalChart l) w))
              (an49Lab (W.frame p ε) (W.geodesic p ε) (P.physicalChart l) w)
              ef fr (Metric.ball 0 (4 * δ₁)) (fun u => (Yg u)⁻¹ * Zg u)))
    (hB_data :
      let X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt :=
        fun p ε i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd0 p ε) (600 * δ₁) i z
      let τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
        fun p ε i j z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁) (Yd0 p ε) i j z
      let Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
        fun p ε i _ z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd0 p ε) i z
      let opt : GenerationParam k → ℂ → StoredRayTuple ℂ :=
        fun p ε => an17Optics (Yd0 p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)
      let B := an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L
      AN49OuterClause a W B ∧ AN49NormalizerInputs P W B ∧ AN49LaunchCore P a W B ∧
      (∀ s, StoredRayAnalyticOn B.nearby B.Tc B.D B.Y s)) :
    let X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt :=
      fun p ε i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd0 p ε) (600 * δ₁) i z
    let τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
      fun p ε i j z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁) (Yd0 p ε) i j z
    let Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
      fun p ε i _ z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd0 p ε) i z
    let opt : GenerationParam k → ℂ → StoredRayTuple ℂ :=
      fun p ε => an17Optics (Yd0 p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)
    let B := an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L
    let Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
      fun p ε => an49PulledSkyRep (B.Y p ε) B.D.chart (an49Overlap P W p ε)
        (an49Transition P W p ε) (an49PhysSky P W p ε)
    ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
      (∀ D : GenerationDomains, 0 < D.pointRadius → D.pointRadius ≤ B.D.pointRadius →
        IsUniformLaunchFreshStoredOptics P D
          (min (lam * δ₁ / 2) (lam * D.pointRadius / 50))
          (2 * Mμ * δ₁) (16 / (lam * δ₁) ^ 2)
          (opt p ε) ((an49SwapSky B Qout).ray p ε) (W.metric p ε)) ∧
      HasAN49ClockReadout P.physicalChart (W.frame p ε) (W.geodesic p ε) (B.Y p ε)
        ((an49SwapSky B Qout).ray p ε) W.timeRadius (600 * δ₁) (200 * δ₁) (cu p ε) := by
  intro X τ Fm opt B Qout p hp ε hε
  obtain ⟨hOuterB, hInputsB, hCoreB, hRegAn⟩ := hB_data
  have hpN : p ∈ N := hp
  have hε' : ε ∈ closedBall (0 : ℂ) Tc := hε
  have hpa : p ∈ a.base := hNbase hpN
  have hεW : ε ∈ closedBall (0 : ℂ) W.Tb := by
    rw [hTb]; exact closedBall_subset_closedBall hTcTb.le hε'
  have hV_pt : ∀ l, ∀ y ∈ B.D.chart l,
      storedMoser (B.Y p ε) l false y ∈ launchPhysicalTube δ₁ R₁ :=
    fun l y hy => hphys p hpN ε hε' l y (self_subset_thickening hm_pos _ hy)
  have hIE_pt : ∀ y ∈ ball (0 : MPt) ρE,
      storedEval (B.Y p ε) true (storedEval (B.Y p ε) false y) = y := by
    intro y hy
    show storedEval (Yd0 p ε) true (storedEval (Yd0 p ε) false y) = y
    rw [(hev p ε y).2, (hev p ε (E4 ((p, ε), y))).1]
    exact (hball p hpN ε hε' y hy).2.2.2.2.1
  have hEd_pt : ∀ x : MPt, ‖x‖ < ρE → DifferentiableAt ℂ (storedEval (B.Y p ε) false) x := by
    intro x hx
    show DifferentiableAt ℂ (storedEval (Yd0 p ε) false) x
    have e : storedEval (Yd0 p ε) false = fun y => E4 ((p, ε), y) := funext fun y => (hev p ε y).2
    rw [e]
    exact uo9_partialD E4 (p, ε) x (hball p hpN ε hε' x (mem_ball_zero_iff.mpr hx)).2.1
  have hconf_pt : ∀ (Γ : ℂ → MPt) (ρc : ℝ),
      (∀ t ∈ ball (0 : ℂ) ρc, ‖Γ t‖ < ρE / 600) →
      ∀ t ∈ ball (0 : ℂ) ρc,
        ‖(B.Y p ε) (.density false) (storedEval (B.Y p ε) false (Γ t)) ^ 2 - 1‖ ≤ 1 / 300 := by
    intro Γ ρc hΓ t ht
    have hΓt : ‖Γ t‖ < ρE / 600 := hΓ t ht
    have hEΓ : ‖E4 ((p, ε), Γ t)‖ ≤ 2 * ‖Γ t‖ := hE4bd p hpN ε hε' (Γ t) (by linarith)
    have hyE : ‖E4 ((p, ε), Γ t)‖ < ρE := by linarith
    have hw : (((p, ε), E4 ((p, ε), Γ t)) : (GenerationParam k × ℂ) × MPt) ∈ S :=
      hSN p hpN ε hε' _ (mem_ball_zero_iff.mpr hyE)
    have htr : ‖tr ((p, ε), E4 ((p, ε), Γ t)) / 4 - 1‖ ≤ ‖E4 ((p, ε), Γ t)‖ / ρE :=
      (hquad p hpN ε hε' _ hyE).2.2
    have hsmall : ‖E4 ((p, ε), Γ t)‖ / ρE ≤ 1 / 300 := (div_le_iff₀ hρE).mpr (by linarith)
    have e1 : (B.Y p ε) (.density false) (storedEval (B.Y p ε) false (Γ t)) =
        dens ((p, ε), E4 ((p, ε), Γ t)) :=
      (congrArg (fun x : MPt => Yd0 p ε (.density false) x) (hev p ε (Γ t)).2).trans
        (hYdens p ε (E4 ((p, ε), Γ t)))
    have e2 : dens ((p, ε), E4 ((p, ε), Γ t)) ^ 2 - 1 =
        tr ((p, ε), E4 ((p, ε), Γ t)) / 4 - 1 := by
      have h4 := hσS _ hw
      rw [← h4]; ring
    rw [e1, e2]
    exact htr.trans hsmall
  have hkey_r' : ∀ y : MPt, ‖y‖ < r' → ‖y‖ < ρE ∧ ‖y‖ ^ 2 / ρE ≤ ‖y‖ / 100 := by
    intro y hy
    have hy1 : ‖y‖ ≤ 1 / 100 * ρE := by linarith
    exact ⟨by linarith, by linarith [uo9_sq_le hρE (norm_nonneg y) hy1]⟩
  have hEv_pt : ∀ y : MPt, ‖y‖ < B.D.pointRadius →
      ‖storedEval (B.Y p ε) false y - y‖ ≤ ‖y‖ / 100 := by
    intro y hy
    show ‖storedEval (Yd0 p ε) false y - y‖ ≤ ‖y‖ / 100
    rw [(hev p ε y).2]
    exact ((hquad p hpN ε hε' y (hkey_r' y hy).1).1).trans (hkey_r' y hy).2
  have hIv_pt : ∀ y : MPt, ‖y‖ < B.D.pointRadius →
      ‖storedEval (B.Y p ε) true y - y‖ ≤ ‖y‖ / 100 := by
    intro y hy
    show ‖storedEval (Yd0 p ε) true y - y‖ ≤ ‖y‖ / 100
    rw [(hev p ε y).1]
    exact ((hquad p hpN ε hε' y (hkey_r' y hy).1).2.1).trans (hkey_r' y hy).2
  have hms := uo9_moserMaps_slice (Y := B.Y) hOuterB.2.1
    (fun i inv q => hRegAn (.moser i inv q)) (fun i => hRegAn (.moserMultiplier i false))
    hp hε (hInputsB p hp ε hε).2.1.1
  have hMA_pt : ∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε)
      (an49Transition P W p ε) i j,
      AnalyticAt ℂ (storedMoser (B.Y p ε) i false) z ∧
        AnalyticAt ℂ (storedMoser (B.Y p ε) i true) (storedMoser (B.Y p ε) i false z) :=
    fun i j z hz => ⟨hms.1 i z hz.1, hms.2.1 i z hz.1⟩
  have h7_pt :=
    hH7 hW hCoreB hp hε rfl rfl rfl rfl (ρX := 600 * δ₁)
      I E4 dens tr (p, ε) ρE
      (fun x => hev p ε x) (fun x => hYdens p ε x) (fun x => hdne (p, ε) x)
      (hball p hpN ε hε') hda hσS hSb (hSN p hpN ε hε')
      (hE4bd p hpN ε hε') hV_pt hcanon hδ₁_pos (by linarith) hδ₁R hR₁_65 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hMA_pt
  have hpar_pt : ∀ i j, ∀ z ∈ launchConjugateOverlap (B.Y p ε) B.D.chart (an49Overlap P W p ε)
      (an49Transition P W p ε) i j,
      (∀ q, z ∈ B.D.parent (.moser i false q)) ∧
      (∀ q, storedMoser (B.Y p ε) i false z ∈ B.D.parent (.moser i true q)) ∧
      z ∈ B.D.parent (.moserMultiplier i false) := fun i j z hz =>
    ⟨fun _ => self_subset_thickening hm₁_pos _ hz.1,
     fun _ => self_subset_thickening hm₁_pos _ (hV_pt i z hz.1),
     self_subset_thickening hm₁_pos _ hz.1⟩
  obtain ⟨⟨_, _, hmos⟩, -, -⟩ := (hInputsB p hp ε hε).2.1
  have hcap_pt : 0 < δ₁ ∧ R₁ ≤ 65 / 64 ∧ δ₁ ≤ W.chartRadius ∧ 6 * δ₁ ≤ 600 * δ₁ ∧
      4 * δ₁ ≤ δ_w ∧ 18 * δ₁ < W.chartRadius / 5 ∧ 18 * δ₁ ≤ ρE ∧ 5 / 4 * δ₁ ≤ 200 * δ₁ ∧
      200 * δ₁ ≤ W.timeRadius ∧ 600 * δ₁ ≤ W.timeRadius ∧
      2 * (δ₁ + 417 / 100 * (600 * δ₁)) < ρE ∧
      δ₁ + 417 / 100 * (600 * δ₁) < ρE / 600 :=
    ⟨hδ₁_pos, hR₁_65, hδ₁R, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hDens_pt : ∃ (E4' : (GenerationParam k × ℂ) × MPt → MPt)
      (dens' tr' : (GenerationParam k × ℂ) × MPt → ℂ) (Sd : Set ((GenerationParam k × ℂ) × MPt)),
      (∀ x, storedEval (B.Y p ε) false x = E4' ((p, ε), x)) ∧
      (∀ x, (B.Y p ε) (.density false) x = dens' ((p, ε), x)) ∧ AnalyticOnNhd ℂ dens' Sd ∧
      (∀ w ∈ Sd, 4 * dens' w ^ 2 = tr' w) ∧ (∀ w ∈ Sd, ‖tr' w / 4 - 1‖ < 1 / 2) ∧
      (∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ Sd) ∧
      (∀ y ∈ Metric.ball (0 : MPt) ρE, AnalyticAt ℂ E4' ((p, ε), y)) ∧
      (∀ y : MPt, ‖y‖ < ρE → ‖E4' ((p, ε), y)‖ ≤ 2 * ‖y‖) :=
    ⟨E4, dens, tr, S, fun x => (hev p ε x).2, fun x => hYdens p ε x, hda, hσS, hSb,
      hSN p hpN ε hε', fun y hy => (hball p hpN ε hε' y hy).2.1, hE4bd p hpN ε hε'⟩
  have hYeq : an17Optics (B.Y p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε) = opt p ε :=
    uo9_an17Optics_withOptics (Yd0 p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)
  refine ⟨?_, ?_⟩
  · intro D hDpos hDle
    have hres := hUnifFacts hW hCoreB hp hε hpa hεW rfl rfl rfl rfl Qout rfl
      (ρX := 600 * δ₁) (ρ := 200 * δ₁) (g := W.metric p ε)
      (fun i j z => hcontact p ε i j z) (hcu p hpN ε hε') hV_pt hcanon hlam_pos hlamM
      (hμbd p hpN ε hε') hIE_pt hDens_pt hEd_pt hconf_pt hEv_pt hIv_pt hcap_pt
      (fun l v hv => (hmos l v hv).2.2.1) (hwit p hpN ε hε')
      (fun _ => uo9_launchTube_isOpen δ Rd) hRegAn hpar_pt (hH hW hpa hεW hδ₁R) h7_pt
      D hDpos hDle
    exact hYeq ▸ hres
  · have hStored : B.Y p ε = opt p ε := uo9_withOptics_eq_optics (Yd0 p ε) _ _ _ _
    refine ⟨by positivity, hStored.trans hYeq.symm, ?_⟩
    intro i j z hz
    have hμ (l : K5Chart) (y : P9Pt) (hy : y ∈ B.D.chart l) := norm_pos_iff.mp (hlam_pos.trans (hμbd p hpN ε hε' l y hy).1)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hTube, _, _, _, ht₀, hΓ1, hz'V, _, hΓ0j, _⟩ :=
      hG1 hW hpa hεW (B.Y p ε) B.D.chart hV_pt hcanon hδ₁R hR₁_65
        (fun l v hv => (hmos l v hv).2.2.1) hμ (hwit p hpN ε hε')
        hcap_pt.2.2.2.2.1 hcap_pt.2.2.2.2.2.1 hIE_pt
        hcap_pt.2.2.2.2.2.2.1 hcap_pt.2.2.2.2.2.2.2.1 hcap_pt.2.2.2.2.2.2.2.2.1 i j hz
    have hd := hG2 hW hpa hεW (B.Y p ε) hcanon hδ₁R hR₁_65 hcap_pt.2.2.2.2.2.2.2.2.2.1
      hcap_pt.2.2.2.2.2.2.2.2.2.2.1 (p, ε) E4 dens tr (fun x => (hev p ε x).2) (fun x => hYdens p ε x)
      hda hσS hSb (hSN p hpN ε hε') (fun y hy => (hball p hpN ε hε' y hy).2.1)
      (hE4bd p hpN ε hε')
    have hN : ‖an35HypRoot P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁)
        (B.Y p ε) i j z‖ < 5 / 4 * δ₁ := mem_ball_zero_iff.mp ht₀
    refine ⟨hcu p hpN ε hε' i j z hz, mem_ball_zero_iff.mpr (by linarith),
      by linarith [hδ₁_T], hΓ1, hΓ0j, ?_, ?_, ?_, ?_⟩
    · exact fun t ht => (((hd i hTube t ht).1).differentiableAt.pow 2).differentiableWithinAt
    · exact fun t ht => (hd i hTube t ht).2
    · exact fun t ht => (((hd j (hV_pt j _ hz'V) t ht).1).differentiableAt.pow 2).differentiableWithinAt
    · exact fun t ht => (hd j (hV_pt j _ hz'V) t ht).2

private theorem uo9_step_finalize
    (hCSP : T_6_2_canonical_section_preservation_v1)
    (hH1 : T_6_3_two_sided_inverses_v1) (hH2 : T_6_3_stored_cocycles_affine_v1)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {W : CartanGenerationWitness k}
    {N : Set (GenerationParam k)} {Tc Tb δ Rd r' rg aff δ₁ R₁ η m₁ ρE lam Mμ Cc L : ℝ}
    {Yd0 opt : GenerationParam k → ℂ → StoredRayTuple ℂ}
    {dens tr : (GenerationParam k × ℂ) × MPt → ℂ} {S : Set ((GenerationParam k × ℂ) × MPt)}
    (ha : IsGenerationInput a) (hTcTb : Tc < Tb) (hW : IsCartanGenerationWitness P a W)
    (hTb : W.Tb = Tb) (hNsub_base : N ⊆ a.base) (hretN : a.retained ⊆ N)
    (hr'_pos : 0 < r') (hr'_le_ρE : r' ≤ ρE) (hδ₁_pos : 0 < δ₁)
    (hlam_pos : 0 < lam) (hlamM : lam ≤ Mμ) (hCc1 : 1 ≤ Cc)
    (hYdens : ∀ p ε (x : MPt), Yd0 p ε (.density false) x = dens ((p, ε), x))
    (hσS : ∀ w ∈ S, 4 * dens w ^ 2 = tr w) (hSb : ∀ w ∈ S, ‖tr w / 4 - 1‖ < 1 / 2)
    (hSN : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ x ∈ ball (0 : MPt) ρE, ((p, ε), x) ∈ S)
    (hOvCore : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ i j,
      launchConjugateOverlap (Yd0 p ε) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
        (an49Transition P W p ε) i j ⊆ launchOverlapCore δ Rd η i j)
    (hCc_bd : ∀ p ∈ a.retained, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ (i j : K5Chart) (inv : Bool),
      ∀ z ∈ launchOverlapCore δ Rd η i j, ‖Yd0 p ε (.multiplier i j inv) z‖ ≤ Cc)
    (hOptEq : ∀ p ε, an49WithOptics (Yd0 p ε) (opt p ε) = opt p ε)
    (hLaunch :
      let B := an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L
      let Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
        fun p ε => an49PulledSkyRep (B.Y p ε) B.D.chart (an49Overlap P W p ε)
          (an49Transition P W p ε) (an49PhysSky P W p ε)
      IsLaunchAnalyticNormalization P a W (an49SwapSky B Qout))
    (hUnifAll :
      let B := an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L
      let Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
        fun p ε => an49PulledSkyRep (B.Y p ε) B.D.chart (an49Overlap P W p ε)
          (an49Transition P W p ε) (an49PhysSky P W p ε)
      ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
        ∀ D : GenerationDomains, 0 < D.pointRadius → D.pointRadius ≤ B.D.pointRadius →
          IsUniformLaunchFreshStoredOptics P D
            (min (lam * δ₁ / 2) (lam * D.pointRadius / 50))
            (2 * Mμ * δ₁) (16 / (lam * δ₁) ^ 2)
            (opt p ε) ((an49SwapSky B Qout).ray p ε) (W.metric p ε)) :
    let B := an49RayNormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m₁) Yd0 opt L
    let Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
      fun p ε => an49PulledSkyRep (B.Y p ε) B.D.chart (an49Overlap P W p ε)
        (an49Transition P W p ε) (an49PhysSky P W p ε)
    let Bfinal : AnalyticGenerationNormalization k := an49SwapSky B Qout
    ∃ (ℓ ℓMax K : ℝ),
      Bfinal.Tc = Tc ∧
      IsUniformAnalyticNormalization P a W Bfinal ℓ ℓMax K Cc ∧
      FNCUniformFreshOpticsShrinkable P W Bfinal ℓMax K := by
  intro B Qout Bfinal
  let ℓ : ℝ := min (lam * δ₁ / 2) (lam * r' / 50)
  let ℓMax : ℝ := 2 * Mμ * δ₁
  let K : ℝ := 16 / (lam * δ₁) ^ 2
  have hUnif_Bfinal : ∀ p ∈ Bfinal.nearby, ∀ ε ∈ closedBall (0 : ℂ) Bfinal.Tc,
      IsUniformLaunchFreshStoredOptics P Bfinal.D ℓ ℓMax K
        (Bfinal.Y p ε) (Bfinal.ray p ε) (W.metric p ε) := by
    intro p hp ε hε
    show IsUniformLaunchFreshStoredOptics P B.D ℓ ℓMax K
      (an49WithOptics (Yd0 p ε) (opt p ε)) ((an49SwapSky B Qout).ray p ε) (W.metric p ε)
    rw [hOptEq]
    exact hUnifAll p hp ε hε B.D hr'_pos le_rfl
  have hOptNorm : ∀ p ∈ a.retained, ∀ ε ∈ closedBall (0 : ℂ) Bfinal.Tc, ∀ i j,
      ∀ z ∈ (Bfinal.ray p ε).2.1 i j,
        p57OpNorm (storedOptical (Bfinal.Y p ε) i j false z) ≤ Cc * Real.exp (ℓMax * (1 + K)) ∧
        p57OpNorm (storedOptical (Bfinal.Y p ε) i j true z) ≤ Cc * Real.exp (ℓMax * (1 + K)) := by
    intro p hp ε hε
    have hpB : p ∈ Bfinal.nearby := hretN hp
    have hGeom := (hLaunch.2.2.2.2.2.2.2.2 p hpB ε hε).2.2.2.2.1
    refine uo9_storedOptical_opNorm_bounds hCc1 (hUnif_Bfinal p hpB ε hε) hGeom ?_
    intro i j inv z hz
    have hcore : z ∈ launchOverlapCore δ Rd η i j := hOvCore p hpB ε hε i j hz
    exact hCc_bd p hp ε hε i j inv z hcore
  have hCSP_Bfinal : HasCanonicalSectionPreservation a W Bfinal := by
    refine hCSP hW hLaunch ?_ ?_
    · intro p hp ε hε x hx
      have hxρE : x ∈ ball (0 : MPt) ρE :=
        ball_subset_ball (show Bfinal.D.pointRadius ≤ ρE from by change r' ≤ ρE; exact hr'_le_ρE) hx
      have hw : ((p, ε), x) ∈ S := hSN p hp ε hε x hxρE
      have h4 := hσS _ hw
      have hbd := hSb _ hw
      have heq : Bfinal.Y p ε (.density false) x ^ 2 - 1 = tr ((p, ε), x) / 4 - 1 := by
        have h1 : Bfinal.Y p ε (.density false) x = dens ((p, ε), x) := hYdens p ε x
        rw [h1]
        linear_combination h4 / 4
      rw [heq]
      exact lt_trans hbd (by norm_num)
    · intro p hp ε hε
      have hpa : p ∈ a.base := hNsub_base hp
      have hεW : ε ∈ closedBall (0 : ℂ) W.Tb := by
        rw [hTb]; exact closedBall_subset_closedBall (show Bfinal.Tc ≤ Tb by change Tc ≤ Tb; exact hTcTb.le) hε
      have hWray := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.2.1
      intro i z _
      show an49Ht W Yd0 opt p ε i z = _ ∧ an49It W Yd0 opt p ε i z = _ ∧ an49Xt W Yd0 opt p ε i z = _
      unfold an49Ht an49It an49Xt
      rw [hWray]
      exact ⟨rfl, rfl, rfl⟩
  have hInvCoc : HasStoredTwoSidedInversesAndCocycles a Bfinal := by
    obtain ⟨hM1, hM2, hE1, hE2⟩ := hH1 k P a W Bfinal ha hLaunch
    obtain ⟨hCoc, hAff⟩ := hH2 k P a W Bfinal ha hLaunch
    exact ⟨hM1, hM2, hE1, hE2, hCoc, hAff⟩
  have hShrink : FNCUniformFreshOpticsShrinkable P W Bfinal ℓMax K := by
    intro rPt hrPt hrPt_le
    refine ⟨min (lam * δ₁ / 2) (lam * rPt / 50), lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans (by dsimp only [ℓMax]; nlinarith), ?_⟩
    intro p hp ε hε D _ hDrPt
    show IsUniformLaunchFreshStoredOptics P D _ ℓMax K
      (an49WithOptics (Yd0 p ε) (opt p ε)) ((an49SwapSky B Qout).ray p ε) (W.metric p ε)
    rw [hOptEq, ← hDrPt]
    exact hUnifAll p hp ε hε D (hDrPt.symm ▸ hrPt) (hDrPt.symm ▸ hrPt_le)
  have hℓ_pos : 0 < ℓ := lt_min (by positivity) (by positivity)
  have hℓ_le : ℓ ≤ ℓMax := (min_le_left _ _).trans (by dsimp only [ℓMax]; nlinarith)
  have hK_nn : 0 ≤ K := by positivity
  have hCc_nn : 0 ≤ Cc := by linarith
  exact ⟨ℓ, ℓMax, K, rfl,
    ⟨hLaunch, hℓ_pos, hℓ_le, hK_nn, hCc_nn, hUnif_Bfinal, hOptNorm, hCSP_Bfinal, hInvCoc⟩,
    hShrink⟩

/-! ### Main Milestone Solution (`T_6_2_prescribed_stored_representative_v1`) -/

theorem S_h_5_an49_clock_readout_supply_v1_v1
    (hCore : T_6_2_an49_core_construction_gen_v1)
    (hdisc : T_6_2_an49_witness_disc_gen_v1)
    (hswap : T_6_2_an49_swap)
    (hall : T_6_2_an49_launch_ray_all)
    (hAuxS : T_6_2_an49_aux_single_gen_v1)
    (hOptIn : T_6_2_an49_optics_inputs_gen_v1)
    (hA5A6 : T_6_2_an49_a5a6)
    (hH7 : T_6_2_an49_h7_core)
    (hReg : T_6_2_an49_regularity_gen_v1)
    (hH : T_6_2_an49_hilbert_tube)
    (hG2 : T_6_2_an49_density_group)
    (hG1 : T_6_2_an39_geom_group)
    (hUnifFacts : T_6_2_an49_facts_uniform_optics_v1)
    (hCSP : T_6_2_canonical_section_preservation_v1)
    (hH1 : T_6_3_two_sided_inverses_v1)
    (hH2 : T_6_3_stored_cocycles_affine_v1) :
    T_h_5_an49_clock_readout_supply_v1 := by
  intro Tc Tb Tin h1Tc hTcTb hTbTin P hP k a ha W hProp61
  -- Step 1: Core witness and evaluation ball
  have ⟨_, _, hTb, hTin, hW, _, hgeo, _⟩ := hProp61
  obtain ⟨I, E4, ρE, hρE, hcap⟩ := hCore Tc Tb Tin h1Tc hTcTb hTbTin P hP k a ha W hProp61
  have hbase_ne : a.base.Nonempty := ha.2.2.1.mono ha.2.2.2.1
  have hTb_nn : (0 : ℝ) ≤ Tb := by linarith
  have hR_pos : 0 < W.chartRadius := by
    obtain ⟨p₀, hp₀⟩ := hbase_ne
    have h0Tb : (0 : ℂ) ∈ closedBall (0 : ℂ) W.Tb := by rw [hTb]; exact mem_closedBall_self hTb_nn
    exact (hW.2.2.2.2.2 p₀ hp₀ 0 h0Tb).2.2.2.1.1
  have hT_pos : 0 < W.timeRadius := by
    obtain ⟨p₀, hp₀⟩ := hbase_ne
    have h0Tb : (0 : ℂ) ∈ closedBall (0 : ℂ) W.Tb := by rw [hTb]; exact mem_closedBall_self hTb_nn
    have h3R := (hW.2.2.2.2.2 p₀ hp₀ 0 h0Tb).2.2.2.1.2.1
    linarith
  let dTube : ℝ := W.chartRadius / 2
  have hdTube_pos : 0 < dTube := half_pos hR_pos
  have hdTube_lt : dTube < W.chartRadius := half_lt_self hR_pos
  obtain ⟨N', V, δ_w, hN'o, hretN', hVprop, hδw_pos, _, hdiscW⟩ :=
    hdisc h1Tc hTcTb hTbTin ha.1 hbase_ne hW hTb hTin hgeo ha.2.1 ha.2.2.2.1
      (fun _ => uo9_closedTube_compact dTube (65 / 64))
      (fun c => uo9_closedTube_canon hdTube_lt (by norm_num) c)
      P.physicalChart (an49Transition P W)
      (fun p hp ε hε =>
        (hW.2.2.2.2.2 p hp ε (by rw [hTb]; exact ball_subset_closedBall hε)).2.2.2.2.2.1)
  choose Yw Zw hYW using hdiscW
  -- Step 2: Single cap choice and precompact shrinking `a.retained ⊆ N ⊆ K_N ⊆ N₀ ∩ N'`
  let cap : ℝ := min (uo9_capBound ρE W.chartRadius W.timeRadius δ_w) dTube
  have hcap_pos : 0 < cap := by dsimp [cap, uo9_capBound]; positivity
  obtain ⟨N₀, δ, Rd, r, rg, aff, δ₁, R₁, η, m, Yd,
    hδ₁cap, _, hδ₁R, hcanon, hball₀, hev, hδ_pos, hRd_gt, hRd_le, hr_pos, hrg, haff_pos,
    hm_pos, hδ₁_pos, _, hη_lt, hηm, hYdens, hEv₀, hsup₀, hmeq, hcm₀, hcontact, hOvCore₀,
    hcore25₀, hR₁cap, hphys₀, hdir₀, ⟨lam, hlam_pos, hlam₀⟩,
    ⟨_, _, _, _, hmar₀, hMbig₀, hμbig₀, hμbigNe₀⟩,
    _, hE4bd₀, hrρE, ⟨S, hSo, hSN₀, hSan, hSb, hSdet, hSmark⟩, hI5₀, hquad₀⟩ :=
    hcap cap hcap_pos
  obtain ⟨⟨⟨hN₀o, hretN₀, _⟩, _⟩, -, -⟩ :=
    hcore25₀ (r / 2) (half_pos hr_pos) (by linarith) (m / 2) (half_pos hm_pos) (by linarith)
      (fun _ => 1) (fun _ _ => one_ne_zero) (fun _ => rfl) (fun _ _ => 0) 0
      (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0)
      (an49Cmp (an11Domains δ Rd (r / 2) rg aff δ₁ R₁ η (m / 2)) W (Yd fun _ => 1) (fun _ _ => 0))
  obtain ⟨N, K_N, hNo, hKNc, hretN, hNKN, hKNsub⟩ :=
    uo9_precompact_subcover ha.2.1 (hN₀o.inter hN'o) (Set.subset_inter hretN₀ hretN')
  have hNsub₀ : N ⊆ N₀ := hNKN.trans (hKNsub.trans Set.inter_subset_left)
  have hNsub' : N ⊆ N' := hNKN.trans (hKNsub.trans Set.inter_subset_right)
  have hKNsub₀ : K_N ⊆ N₀ := hKNsub.trans Set.inter_subset_left
  have hball : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ y ∈ ball (0 : MPt) ρE,
      AnalyticAt ℂ I ((p, ε), y) ∧ AnalyticAt ℂ E4 ((p, ε), y) ∧
      AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧ AnalyticAt ℂ E4 ((p, ε), I ((p, ε), y)) ∧
      I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y :=
    fun p hp => hball₀ p (hNsub₀ hp)
  have hsup : ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
      m' ≤ rg → ∀ s, AN49SuppliedComponent s →
      StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens) s :=
    fun dens r' m' h1 h2 h3 s hs =>
      uo9_storedAnalytic_mono hNsub₀ s (hsup₀ dens r' m' h1 h2 h3 s hs)
  have hcm : ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
      m' ≤ rg → ∀ i j,
      (∀ q, StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
        (.contact i j q)) ∧
      (∀ inv, StoredRayAnalyticOn N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
        (.multiplier i j inv)) ∧
      ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ z : P9Pt,
        z ∈ (an11Domains δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) →
        an49NormalizedMultiplier (Yd dens p ε) (an49Transition P W p ε)
          (an49Scale P W p ε) i j z ≠ 0 :=
    fun dens r' m' h1 h2 h3 i j =>
      ⟨fun q => uo9_storedAnalytic_mono hNsub₀ _ ((hcm₀ dens r' m' h1 h2 h3 i j).1 q),
       fun inv => uo9_storedAnalytic_mono hNsub₀ _ ((hcm₀ dens r' m' h1 h2 h3 i j).2.1 inv),
       fun p hp => (hcm₀ dens r' m' h1 h2 h3 i j).2.2 p (hNsub₀ hp)⟩
  have hcore25 : ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
      ∀ dens : (GenerationParam k × ℂ) × MPt → ℂ, (∀ q x, dens (q, x) ≠ 0) →
        (∀ q, dens (q, 0) = 1) →
      ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
        (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
        (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
        (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
        (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart),
        AN49OuterClause a W (an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
          opt bound Gt Ht It Xt Tt comparison) ∧
        AN49NormalizerInputs P W (an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
          (Yd dens) opt bound Gt Ht It Xt Tt comparison) ∧
        AN49LaunchCore P a W (an49NormalizerGen P W N Tc (an11Domains δ Rd r' rg aff δ₁ R₁ η m') (Yd dens)
          opt bound Gt Ht It Xt Tt comparison) := by
    intro r' hr' hrr m' hm' hmm dens hd hd1 opt bound Gt Ht It Xt Tt comparison
    obtain ⟨hO, hI, hC⟩ :=
      hcore25₀ r' hr' hrr m' hm' hmm dens hd hd1 opt bound Gt Ht It Xt Tt comparison
    obtain ⟨⟨_, _, hOb⟩, hO2⟩ := hO
    obtain ⟨⟨_, _, _⟩, hC2, hC3, hC4, hC5, hC6⟩ := hC
    exact ⟨⟨⟨hNo, hretN, hNsub₀.trans hOb⟩, hO2⟩,
      fun p hp => hI p (hNsub₀ hp),
      ⟨⟨hNo, hretN, hNsub₀.trans hOb⟩, hC2, hC3, hC4, hC5,
        fun p hp => hC6 p (hNsub₀ hp)⟩⟩
  -- Cap inequalities
  have hcap_bd : cap ≤ uo9_capBound ρE W.chartRadius W.timeRadius δ_w := min_le_left _ _
  have hcap_d : cap ≤ dTube := min_le_right _ _
  have hδ₁_ρE : δ₁ ≤ ρE / 2000000 :=
    hδ₁cap.trans (hcap_bd.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ₁_R : δ₁ ≤ W.chartRadius / 1000 :=
    hδ₁cap.trans (hcap_bd.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ₁_T : δ₁ ≤ W.timeRadius / 6000 :=
    hδ₁cap.trans (hcap_bd.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₁_w : δ₁ ≤ δ_w / 1000 :=
    hδ₁cap.trans (hcap_bd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hcap_64 : cap ≤ 1 / 64 :=
    hcap_bd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hR₁_65 : R₁ ≤ 65 / 64 := by linarith
  have h40R : 40 * δ₁ < W.chartRadius := by linarith
  have h600T : 600 * δ₁ < W.timeRadius := by linarith
  have h5084E : 5084 * δ₁ < ρE := by linarith
  have hη_pos : 0 < η := by linarith
  -- Step 3: Global density `dens` and auxiliary metric
  let tr : (GenerationParam k × ℂ) × MPt → ℂ := fun w =>
    ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
      ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
        (W.metric w.1.1 w.1.2) w.2)⁻¹) i j
  obtain ⟨dens, hda, hdne, hd0, hσS, hAuxAll⟩ :=
    hAuxS h1Tc hTcTb hP hW hTb (fun p hp ε hε y hy => (hball p hp ε hε y hy).1)
      (fun d p ε x => (hev d p ε x).1) hRd_gt (fun d p ε x => (hYdens d p ε x).1)
      hsup hcore25 hrρE hSo (fun p hp => hSN₀ p (hNsub₀ hp)) hSan hSb hSdet hSmark
      (fun p hp => hI5₀ p (hNsub₀ hp))
  -- Step 4: Common radii `r'`, `m₂`, `m₁`
  let r' : ℝ := min (r / 2) (ρE / 100)
  let m₂ : ℝ := min m (r / 2)
  let m₁ : ℝ := m₂ / 2
  have hr'_pos : 0 < r' := lt_min (half_pos hr_pos) (by positivity)
  have hr'_le_half : r' ≤ r / 2 := min_le_left _ _
  have hr'_le_ρE : r' ≤ ρE / 100 := min_le_right _ _
  have hr'_le_r : r' ≤ r := by linarith
  have hm₂_pos : 0 < m₂ := lt_min hm_pos (half_pos hr_pos)
  have hm₂_le_m : m₂ ≤ m := min_le_left _ _
  have hm₂_le_half : m₂ ≤ r / 2 := min_le_right _ _
  have hm₂_le_rg : m₂ ≤ rg := by linarith
  have hrm₂ : r' + m₂ ≤ r := by linarith
  have hm₁_pos : 0 < m₁ := half_pos hm₂_pos
  have hm₁_lt_m₂ : m₁ < m₂ := half_lt_self hm₂_pos
  have hm₁_le_m : m₁ ≤ m := by linarith
  have hm₁_le_rg : m₁ ≤ rg := by linarith
  have hrm₁ : r' + m₁ ≤ r := by linarith
  obtain ⟨hOuterDummy, hInputsDummy, -⟩ :=
    hcore25 r' hr'_pos hr'_le_r m₂ hm₂_pos hm₂_le_m dens hdne hd0 (fun _ _ => 0) 0
      (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0)
      (an49Cmp (an11Domains δ Rd r' rg aff δ₁ R₁ η m₂) W (Yd dens) (fun _ _ => 0))
  have hNsub_base : N ⊆ a.base := hOuterDummy.1.2.2
  -- Step 5: Concrete optical fields and uniform upper bounds `Mμ` and `Cc`
  let Yd0 : GenerationParam k → ℂ → StoredRayTuple ℂ := Yd dens
  obtain ⟨Mμ, hlamM, hMμ_bd⟩ :=
    uo9_moserMultiplier_upper_general hKNc hKNsub₀ hm₁_pos hm₁_lt_m₂ hlam_pos
      (fun i => hsup₀ dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg (.moserMultiplier i false) trivial)
  obtain ⟨Cc, hCc1, hCc_bd⟩ :=
    uo9_multiplier_upper ha.2.1 hretN hm₁_pos hm₁_lt_m₂
      (fun i j inv => (hcm dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg i j).2.1 inv)
  let X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt :=
    fun p ε i z => an20Ray P.physicalChart (W.frame p ε) (W.geodesic p ε) (Yd0 p ε) (600 * δ₁) i z
  let τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
    fun p ε i j z => an49HypHitTime P.physicalChart (W.frame p ε) (W.geodesic p ε) (200 * δ₁) (Yd0 p ε) i j z
  let Fu : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
    fun p ε i z => an49Fu P.physicalChart (W.frame p ε) (W.geodesic p ε) (600 * δ₁) (Yd0 p ε) i z
  let Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ :=
    fun p ε i _ z => Fu p ε i z
  let c : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
    fun p ε => an49NormalizedMultiplier (Yd0 p ε) (an49Transition P W p ε) (an49Scale P W p ε)
  let cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ := uo9_cu c
  let opt : GenerationParam k → ℂ → StoredRayTuple ℂ :=
    fun p ε => an17Optics (Yd0 p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)
  have hYd0_mul : ∀ p ε i j (z : P9Pt), Yd0 p ε (.multiplier i j false) z = c p ε i j z :=
    fun p ε i j z => (hmeq dens p ε i j z).1
  -- Step 6: Optics inputs at `m₂` and regularity at `m₁`
  obtain ⟨hO_m₂, hdiff_all, hdMat_all⟩ :=
    hOptIn h1Tc hTcTb hTbTin hP ha hW hTb hTin hgeo E4 ρE hSo dens tr hda hσS hSb hNsub_base
      (r' := r') (rg := rg) (aff := aff) (m' := m₂)
      hδ_pos hRd_gt hη_pos hη_lt hm₂_pos hm₂_le_m hδ₁_pos hR₁_65 h40R h600T h5084E Yd0
      (fun p ε x => (hev dens p ε x).2) (fun p ε x => (hYdens dens p ε x).1)
      (fun p hp ε hε y hy => (hball p hp ε hε y hy).2.1)
      (fun p hp => hE4bd₀ p (hNsub₀ hp)) (fun p hp => hSN₀ p (hNsub₀ hp))
      hcanon (fun p hp => hphys₀ dens p (hNsub₀ hp)) (fun p hp => hdir₀ dens p (hNsub₀ hp))
      (fun p hp ε hε i z hz => norm_pos_iff.mp (lt_trans hlam_pos (hlam₀ dens p (hNsub₀ hp) ε hε i z hz)))
      (fun p hp => hmar₀ dens p (hNsub₀ hp))
      (fun i q => AnalyticOnNhd.mono (hMbig₀ dens i q) (Set.prod_mono hNsub₀ subset_rfl))
      (fun i => AnalyticOnNhd.mono (hμbig₀ dens i) (Set.prod_mono hNsub₀ subset_rfl))
      (fun p hp => hμbigNe₀ dens p (hNsub₀ hp))
      (fun p hp ε hε i z hz hms => ((hInputsDummy p hp ε hε).2.1.2.1 i z hz hms).1)
      (fun p hp ε hε i j z hms => (hInputsDummy p hp ε hε).2.2.2.2.1 i j z hms)
      (fun i inv s => hsup dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg (.moser i inv s) trivial)
      (fun i inv => hsup dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg (.moserMultiplier i inv) trivial)
      (fun i j s => (hcm dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg i j).1 s)
      (fun i j inv => (hcm dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg i j).2.1 inv)
      (fun i => hsup dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg (.graph i) trivial)
      (fun i => hsup dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg (.graphBeforeEvaluation i) trivial)
      (fun i s => hsup dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg (.graphDirectionInverse i s) trivial)
      (uo9_eval_analytic_on_thick hrm₂ (fun p hp => hEv₀ dens p (hNsub₀ hp)))
      (uo9_dens_analytic_on_thick hrm₂ hrρE hda hdne (fun p hp => hSN₀ p (hNsub₀ hp)) (hYdens dens))
      cu
      (fun p ε i j z hne =>
        (uo9_cu_val c p ε i j z (hYd0_mul p ε i j z ▸ hne)).trans (hYd0_mul p ε i j z).symm)
      (fun p hp ε hε i j z hz =>
        (hYd0_mul p ε i j z).symm ▸ (hcm dens r' m₂ hrm₂ hm₂_le_m hm₂_le_rg i j).2.2 p hp ε hε z hz)
  have hda_ball : AnalyticOnNhd ℂ dens ((N ×ˢ closedBall (0 : ℂ) Tc) ×ˢ ball (0 : MPt) r) :=
    fun w ⟨⟨hp, hε⟩, hx⟩ => hda w (hSN₀ w.1.1 (hNsub₀ hp) w.1.2 hε w.2 (ball_subset_ball hrρE hx))
  obtain ⟨L, hL⟩ :=
    hReg P a W N Tc hm₁_pos.le hm₁_lt_m₂ hrm₂ hm₂_le_m hm₂_le_rg ha.2.1 hretN Yd dens opt
      hYdens (fun d p hp => hEv₀ d p (hNsub₀ hp)) hsup hda_ball hdne hcm (fun s _ => hO_m₂ s)
  let D₁ : GenerationDomains := an11Domains δ Rd r' rg aff δ₁ R₁ η m₁
  let B : AnalyticGenerationNormalization k := an49RayNormalizerGen P W N Tc D₁ Yd0 opt L
  have hreg := hL L le_rfl (an49Gt W Yd0 opt) (an49Ht W Yd0 opt) (an49It W Yd0 opt)
    (an49Xt W Yd0 opt) (an49Tt W Yd0 opt) (an49Cmp D₁ W Yd0 opt)
  obtain ⟨hOuterB, hInputsB, hCoreB⟩ :=
    hcore25 r' hr'_pos hr'_le_r m₁ hm₁_pos hm₁_le_m dens hdne hd0 opt L
      (an49Gt W Yd0 opt) (an49Ht W Yd0 opt) (an49It W Yd0 opt) (an49Xt W Yd0 opt)
      (an49Tt W Yd0 opt) (an49Cmp D₁ W Yd0 opt)
  have hAuxB : ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
      IsPrescribedAuxiliaryMetric B.D (B.Y p ε) (W.metric p ε) :=
    hAuxAll r' m₁ hr'_pos hm₁_pos hrm₁ hm₁_le_m hm₁_le_rg opt L
      (an49Gt W Yd0 opt) (an49Ht W Yd0 opt) (an49It W Yd0 opt) (an49Xt W Yd0 opt)
      (an49Tt W Yd0 opt) (an49Cmp D₁ W Yd0 opt) B rfl
  have hobjB : AN49RayObjectRemaining a W B := by
    refine uo9_rayObjectRemaining hall hW N Tc D₁ Yd0 opt L hCoreB fun p hp ε hε => ?_
    have hpa : p ∈ a.base := hNsub_base hp
    have hεW : ε ∈ closedBall (0 : ℂ) W.Tb := by
      rw [hTb]; exact closedBall_subset_closedBall hTcTb.le hε
    have hWray := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.2.1
    obtain ⟨hmosB, hEvB, -, -, -⟩ := (hInputsB p hp ε hε).2
    have hms := uo9_moserMaps_slice (Y := Yd0) hOuterB.2.1
      (fun i inv q => hsup dens r' m₁ hrm₁ hm₁_le_m hm₁_le_rg (.moser i inv q) trivial)
      (fun i => hsup dens r' m₁ hrm₁ hm₁_le_m hm₁_le_rg (.moserMultiplier i false) trivial)
      hp hε hmosB.1
    refine ⟨hr'_pos, fun _ => uo9_launchTube_isOpen δ Rd, ?_, hms.1, hms.2.1, hms.2.2, ?_,
      hEvB.2.1.2.1, hEvB.2.1.2.2.2⟩
    · intro i z hz
      have h1 : storedMoser (Yd0 p ε) i false z ∈ an49Charts P W p ε i := hmosB.2.2 i z hz
      rw [hWray]; exact h1
    · have hIa : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
          storedEval (Yd0 w.1.1 w.1.2) true w.2) ((p, ε), 0) :=
        (hEv₀ dens p (hNsub₀ hp) ε hε 0 (mem_ball_self hr_pos)).1
      exact hIa.comp (f := fun y : MPt => ((p, ε), y)) (analyticAt_const.prod analyticAt_id)
  -- Step 7: Replaced skies, A5/A6, and N3 uniform optics
  let Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt :=
    fun p ε => an49PulledSkyRep (B.Y p ε) B.D.chart (an49Overlap P W p ε)
      (an49Transition P W p ε) (an49PhysSky P W p ε)
  have hA5A6_B := uo9_step_a5a6 hA5A6 hG2 hTcTb hW hTb hNsub_base hδ₁_pos hδ₁R hR₁_65 (by linarith) h600T h5084E
    hm_pos hm₂_pos hcanon (fun p ε x => (hev dens p ε x).2) (fun p ε x => (hYdens dens p ε x).1)
    (hcontact dens) hYd0_mul hda hσS hSb (fun p hp => hSN₀ p (hNsub₀ hp))
    (fun p hp ε hε y hy => (hball p hp ε hε y hy).2.1) (fun p hp => hE4bd₀ p (hNsub₀ hp))
    (fun p hp => hphys₀ dens p (hNsub₀ hp)) (fun p hp => hOvCore₀ dens p (hNsub₀ hp))
    hdiff_all hdMat_all hobjB hInputsB
  have htube_V : ∀ c', launchPhysicalTube δ₁ R₁ ⊆ V c' := fun c' =>
    (uo9_tube_sub_closed (hδ₁cap.trans hcap_d) hR₁_65).trans (hVprop c').2
  have hwit_all : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) Tc, ∀ (l : K5Chart) (w : P9Pt),
      w ∈ launchPhysicalTube δ₁ R₁ →
      ∃ Yg Zg : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ t : ℂ, ‖t‖ < δ_w →
          (Yg t).det ≠ 0 ∧ opticalPotential (fun s => (Yg s)⁻¹ * Zg s) t = 0) ∧
        (4 * δ₁ ≤ δ_w → 18 * δ₁ < W.chartRadius / 5 →
          ‖hitBase (P.physicalChart l) w‖ < δ₁ → ‖w 3‖ ≤ 65 / 64 → ‖w 4‖ ≤ 65 / 64 →
          ∃ ef fr : Fin 2 → (Fin 5 → ℂ),
            IsTangentSkyGraph
              (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius
                W.chartRadius (P.physicalChart i) (P.physicalChart j))
              (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                P.physicalChart)
              (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart)
              (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                P.physicalChart)
              l w (P.physicalChart l).1 (P.physicalChart l).2
              (W.geodesic p ε (hitBase (P.physicalChart l) w)
                (canonDir (W.frame p ε) (P.physicalChart l) w))
              (an49Lab (W.frame p ε) (W.geodesic p ε) (P.physicalChart l) w)
              ef fr (Metric.ball 0 (4 * δ₁)) (fun u => (Yg u)⁻¹ * Zg u)) := by
    intro p hp ε hε l w hw
    obtain ⟨-, -, hpot, hT⟩ := hYW l p (hNsub' hp) ε hε w (htube_V _ hw)
    exact ⟨fun s => Yw l (((p, ε), w), s), fun s => Zw l (((p, ε), w), s), hpot,
      fun h4 h18 hb h3 h4' => hT δ₁ h4 h18 hb h3 h4'⟩
  have hBoth := uo9_step_uniform_optics hH7 hH hUnifFacts hG1 hG2 hTcTb hW hTb hNsub_base hρE hr'_le_ρE
    hm_pos hm₁_pos hδ₁_pos hδ₁R hR₁_65 hδ₁_ρE hδ₁_R hδ₁_T hδ₁_w hlam_pos hlamM hcanon
    (hev dens) (fun p ε x => (hYdens dens p ε x).1) hdne hball hda hσS hSb
    (fun p hp => hSN₀ p (hNsub₀ hp)) (fun p hp => hE4bd₀ p (hNsub₀ hp))
    (fun p hp => hquad₀ p (hNsub₀ hp)) (hcontact dens) (fun p hp => hphys₀ dens p (hNsub₀ hp))
    (fun p hp ε hε l y hy =>
      ⟨hlam₀ dens p (hNsub₀ hp) ε hε l y (self_subset_thickening hm_pos _ hy),
       hMμ_bd p (hNKN hp) ε hε l y hy⟩)
    (fun p hp ε hε i j z hz => uo9_cu_val c p ε i j z
      ((hcm dens r' m₁ hrm₁ hm₁_le_m hm₁_le_rg i j).2.2 p hp ε hε z
        (self_subset_thickening hm₁_pos _ (hOvCore₀ dens p (hNsub₀ hp) ε hε i j hz))))
    hwit_all ⟨hOuterB, hInputsB, hCoreB, hreg.1⟩
  have hUnifAll := fun p hp ε hε => (hBoth p hp ε hε).1
  -- Step 8: Assemble `IsLaunchAnalyticNormalization`
  let Bfinal : AnalyticGenerationNormalization k := an49SwapSky B Qout
  let ℓ : ℝ := min (lam * δ₁ / 2) (lam * r' / 50)
  let ℓMax : ℝ := 2 * Mμ * δ₁
  let K : ℝ := 16 / (lam * δ₁) ^ 2
  have hLaunch : IsLaunchAnalyticNormalization P a W Bfinal :=
    uo9_bundle_launch (B := B) (ℓ := ℓ) (ℓMax := ℓMax) (K := K) rfl hswap Qout
      hr'_pos hm₁_pos hδ_pos hCoreB hreg hobjB (hcontact dens) (hmeq dens)
      (fun p hp ε hε i j z hz => (hcm dens r' m₁ hrm₁ hm₁_le_m hm₁_le_rg i j).2.2 p hp ε hε z hz)
      hAuxB (fun p hp => hOvCore₀ dens p (hNsub₀ hp)) c Fu (fun _ _ _ _ _ => rfl)
      (fun p hp ε hε i j z hz => uo9_cu_val c p ε i j z
        ((hcm dens r' m₁ hrm₁ hm₁_le_m hm₁_le_rg i j).2.2 p hp ε hε z
          (self_subset_thickening hm₁_pos _ (hOvCore₀ dens p (hNsub₀ hp) ε hε i j hz))))
      (fun p hp ε hε => (hA5A6_B p hp ε hε).1)
      (fun p hp ε hε => (hA5A6_B p hp ε hε).2)
      (fun p hp ε hε => hUnifAll p hp ε hε B.D hr'_pos le_rfl)
      (fun p hp ε hε i j z hz hM _ => by
        have hpa : p ∈ a.base := hNsub_base hp
        have hε' : ε ∈ closedBall (0 : ℂ) Tc := hε
        have hεW : ε ∈ closedBall (0 : ℂ) W.Tb := by
          rw [hTb]; exact closedBall_subset_closedBall hTcTb.le hε'
        have hflow := (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.1
        exact uo9_hypHitTime_modelSky hP hflow (by linarith) (by linarith) (Yd0 p ε) B.D hRd_le
          i j z hz hM)
  -- Step 9: Assemble `IsUniformAnalyticNormalization` and `FNCUniformFreshOpticsShrinkable`
  obtain ⟨ℓ', ℓMax', K', hTcEq, hNorm, hShrink⟩ :=
    uo9_step_finalize hCSP hH1 hH2 ha hTcTb hW hTb hNsub_base hretN hr'_pos (by linarith)
      hδ₁_pos hlam_pos hlamM hCc1 (fun p ε x => (hYdens dens p ε x).1) hσS hSb
      (fun p hp => hSN₀ p (hNsub₀ hp)) (fun p hp => hOvCore₀ dens p (hNsub₀ hp))
      hCc_bd (fun p ε => uo9_withOptics_eq_optics (Yd0 p ε) _ _ _ _) hLaunch hUnifAll
  refine ⟨Bfinal, ℓ', ℓMax', K', Cc, 600 * δ₁, 200 * δ₁, cu, hTcEq, hNorm, hShrink, ?_⟩
  intro p hp ε hε
  exact ⟨rfl, rfl, (hBoth p hp ε hε).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
