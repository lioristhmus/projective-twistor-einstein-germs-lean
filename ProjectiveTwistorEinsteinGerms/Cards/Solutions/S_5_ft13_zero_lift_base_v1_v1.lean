module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_base_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

private class FT13ZeroLiftBaseHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_flat_charts_cocycle [FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13ZeroLiftBaseHyp.out
private abbrev C_5_flat_charts_contact [FT13ZeroLiftBaseHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := FT13ZeroLiftBaseHyp.out
private abbrev C_5_ideal_calculus [FT13ZeroLiftBaseHyp T_5_ideal_calculus] : T_5_ideal_calculus := FT13ZeroLiftBaseHyp.out
private abbrev C_5_jet_coeff_basic [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := FT13ZeroLiftBaseHyp.out
private abbrev C_5_jet_coeff_truncate [FT13ZeroLiftBaseHyp T_5_jet_coeff_truncate] : T_5_jet_coeff_truncate := FT13ZeroLiftBaseHyp.out
private abbrev C_5_jet_lift [FT13ZeroLiftBaseHyp T_5_jet_lift] : T_5_jet_lift := FT13ZeroLiftBaseHyp.out
private abbrev C_6_amp_coeff_spatial_deriv [FT13ZeroLiftBaseHyp T_6_amp_coeff_spatial_deriv] : T_6_amp_coeff_spatial_deriv := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_coeff_trunc_formula [FT13ZeroLiftBaseHyp T_6_jet_coeff_trunc_formula] : T_6_jet_coeff_trunc_formula := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_multivariate_comp_inner [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_inner] : T_6_jet_multivariate_comp_inner := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_multivariate_comp_vec [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_vec] : T_6_jet_multivariate_comp_vec := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_trunc_eq_iff_congruent [FT13ZeroLiftBaseHyp T_6_jet_trunc_eq_iff_congruent] : T_6_jet_trunc_eq_iff_congruent := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_trunc_lift [FT13ZeroLiftBaseHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_trunc_residue [FT13ZeroLiftBaseHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_trunc_ring_hom [FT13ZeroLiftBaseHyp T_6_jet_trunc_ring_hom] : T_6_jet_trunc_ring_hom := FT13ZeroLiftBaseHyp.out
private abbrev C_6_jet_trunc_truncate [FT13ZeroLiftBaseHyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := FT13ZeroLiftBaseHyp.out
private abbrev C_holo_osgood [FT13ZeroLiftBaseHyp T_holo_osgood] : T_holo_osgood := FT13ZeroLiftBaseHyp.out
private theorem hamiltonianLogSlice_coeff [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (N r : ℕ), r ≤ N → ∀ (c : ℕ → ℕ → ℂ),
    jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (c i j) * parameter N ^ (i + 1 + j)) r =
        hamiltonianLogSlice N r c :=
  fun _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).1
private theorem generationPointFromLog_restriction [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (_ : T_5_jet_coeff_truncate)
    (n : ℕ) (h h' : ℕ → P9Pt → ℂ) {U : Set P9Pt}, IsOpen U →
    (∀ w ∈ U, ∀ k ≤ n, h k w = h' k w) →
    ∀ (i j : K5Chart) (z : P9Pt), k5Transition i j z ∈ U → ∀ (d : Fin 5),
    restriction n (generationPointFromLog (n + 1) h i j z d) =
      generationPointFromLog n h' i j z d :=
  fun _ _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.1
private theorem sec5TubeOverlap_open [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_flat_charts_contact) (δ R : ℝ) (i j : K5Chart),
    IsOpen (sec5TubeOverlap δ R i j) :=
  fun _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.1
private theorem jetLift_zero_is_residue [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (N : ℕ) (a : JetAlgebra N), jetLift N a 0 = residue N a :=
  (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.1
private theorem finiteProjectionPolynomial_analyticAt [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [Fintype κ]
    (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (N : ℕ) (D : X → κ → JetAlgebra N) {U : Set X}, IsOpen U →
    (∀ j, JetHolomorphicOn N (fun x => D x j) U) → ∀ (x : X), x ∈ U → ∀ (ε : ℂ),
    AnalyticAt ℂ (finiteProjectionPolynomial N D) (ε, x) :=
  fun _ _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.1
private theorem contactJetLift_constant [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (N : ℕ) (c t : ℂ),
    jetLift N (algebraMap ℂ (JetAlgebra N) c) t = c :=
  fun _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.1
private theorem contactPointEval_constant [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_5_jet_coeff_basic) (_ : T_6_jet_trunc_lift)
    (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N) (z : P9Pt),
    stagePointJetEval N f (fun d => algebraMap ℂ (JetAlgebra N) (z d)) = f z :=
  fun _ _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.1
private theorem contactPointCurve_analytic [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (N : ℕ) (Z : Fin 5 → JetAlgebra N),
    AnalyticAt ℂ (fun ε : ℂ => fun d => jetLift N (Z d) ε) 0 :=
  (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointInputLaw_proof [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_multivariate_comp_inner) (_ : T_6_jet_trunc_lift)
    (_ : T_6_jet_trunc_residue) (_ : T_6_jet_trunc_truncate)
    (_ : T_6_jet_trunc_ring_hom) (_ : T_6_jet_trunc_eq_iff_congruent)
    (n : ℕ), Sec5HighestPointInputLaw n :=
  fun _ _ _ _ _ _ _ _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointOuterLaw_proof [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] :
    ∀ (_ : T_holo_osgood) (_ : T_5_jet_coeff_basic)
    (_ : T_6_jet_trunc_lift) (_ : T_6_jet_trunc_residue)
    (_ : T_6_jet_trunc_ring_hom) (n : ℕ), Sec5HighestPointOuterLaw n :=
  fun _ _ _ _ _ => (FT13ZeroLiftBaseHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem k5Transition_angle2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  unfold k5Transition
  by_cases h2 : i.2 = j.2 <;> by_cases h1 : i.1 = j.1 <;>
    simp [h1, h2, k5FlipKappa, k5FlipPi]

private theorem k5Transition_angle4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  unfold k5Transition
  by_cases h2 : i.2 = j.2 <;> by_cases h1 : i.1 = j.1 <;>
    simp [h1, h2, k5FlipKappa, k5FlipPi]

private theorem sky_proj_mem_compact_annulus {δ R : ℝ} (hR : 1 < R) {i j : K5Chart}
    {x : P9Pt} (hx : x ∈ sec5TubeOverlap δ R i j) :
    let z : P9Pt := ![0, 0, x 2, 0, x 4]
    z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 ∧ ‖z 2‖ ≤ R ∧ ‖z 4‖ ≤ R ∧
      (i.2 ≠ j.2 → R⁻¹ ≤ ‖z 2‖) ∧ (i.1 ≠ j.1 → R⁻¹ ≤ ‖z 4‖) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  refine ⟨rfl, rfl, rfl, hx.1.2.2.2.1.le, hx.1.2.2.2.2.le, ?_, ?_⟩
  · intro h2
    have hinv : ‖(x 2)⁻¹‖ < R := by
      have h := hx.2.2.2.2.2.1
      rw [k5Transition_angle2] at h
      simpa [h2] using h
    have hx2 : 0 < ‖x 2‖ := norm_pos_iff.mpr (hx.2.1.2 h2)
    rw [norm_inv] at hinv
    have hmul : 1 < R * ‖x 2‖ := by
      have := mul_lt_mul_of_pos_right hinv hx2
      rwa [inv_mul_cancel₀ hx2.ne'] at this
    change R⁻¹ ≤ ‖x 2‖
    rw [inv_eq_one_div, div_le_iff₀ hR0]
    linarith
  · intro h1
    have hinv : ‖(x 4)⁻¹‖ < R := by
      have h := hx.2.2.2.2.2.2
      rw [k5Transition_angle4] at h
      simpa [h1] using h
    have hx4 : 0 < ‖x 4‖ := norm_pos_iff.mpr (hx.2.1.1 h1)
    rw [norm_inv] at hinv
    have hmul : 1 < R * ‖x 4‖ := by
      have := mul_lt_mul_of_pos_right hinv hx4
      rwa [inv_mul_cancel₀ hx4.ne'] at this
    change R⁻¹ ≤ ‖x 4‖
    rw [inv_eq_one_div, div_le_iff₀ hR0]
    linarith

private theorem ft13_tube_of_finiteContactStage [FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle] {N : ℕ} {C : GenerationStage N}
    (hC : IsFiniteContactStage C) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      (∀ i, k5Tube δ R ⊆ C.chart i) ∧
      (∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j) := by
  obtain ⟨⟨δ₀, R₀, hδ₀, hR₀, hchart⟩, hov_open, _, hsky_ov, _, _, _⟩ := hC
  let R : ℝ := (1 + R₀) / 2
  have hR1 : 1 < R := by dsimp [R]; linarith
  have hRR₀ : R < R₀ := by dsimp [R]; linarith
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hpair_eps : ∀ i j : K5Chart, ∃ ε : ℝ, 0 < ε ∧
      sec5TubeOverlap ε R i j ⊆ C.overlap i j := by
    intro i j
    let K : Set P9Pt := {z : P9Pt | z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 ∧
      ‖z 2‖ ≤ R ∧ ‖z 4‖ ≤ R ∧ (i.2 ≠ j.2 → R⁻¹ ≤ ‖z 2‖) ∧ (i.1 ≠ j.1 → R⁻¹ ≤ ‖z 4‖)}
    have hK_closed : IsClosed K := by
      have h0 : IsClosed {z : P9Pt | z 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
      have h1 : IsClosed {z : P9Pt | z 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
      have h3 : IsClosed {z : P9Pt | z 3 = 0} := isClosed_eq (continuous_apply 3) continuous_const
      have h2 : IsClosed {z : P9Pt | ‖z 2‖ ≤ R} :=
        isClosed_le (continuous_apply 2).norm continuous_const
      have h4 : IsClosed {z : P9Pt | ‖z 4‖ ≤ R} :=
        isClosed_le (continuous_apply 4).norm continuous_const
      have hc2 : IsClosed {z : P9Pt | i.2 ≠ j.2 → R⁻¹ ≤ ‖z 2‖} := by
        by_cases h : i.2 ≠ j.2
        · simpa [h] using isClosed_le continuous_const (continuous_apply 2).norm
        · simp [h]
      have hc4 : IsClosed {z : P9Pt | i.1 ≠ j.1 → R⁻¹ ≤ ‖z 4‖} := by
        by_cases h : i.1 ≠ j.1
        · simpa [h] using isClosed_le continuous_const (continuous_apply 4).norm
        · simp [h]
      exact h0.inter (h1.inter (h3.inter (h2.inter (h4.inter (hc2.inter hc4)))))
    have hK_sub_ball : K ⊆ Metric.closedBall (0 : P9Pt) R := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hR0.le).mpr fun d => ?_
      fin_cases d
      · simp [hz.1, hR0.le]
      · simp [hz.2.1, hR0.le]
      · exact hz.2.2.2.1
      · simp [hz.2.2.1, hR0.le]
      · exact hz.2.2.2.2.1
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : P9Pt) R).of_isClosed_subset
      hK_closed hK_sub_ball
    have hK_sub_ov : K ⊆ C.overlap i j := by
      intro z hz
      have hz_sky : z ∈ k5Sky := ⟨hz.1, hz.2.1, hz.2.2.1⟩
      have hz_tube : z ∈ k5Tube δ₀ R₀ :=
        ⟨by simp [hz.1, hδ₀], by simp [hz.2.1, hδ₀], by simp [hz.2.2.1, hδ₀],
         hz.2.2.2.1.trans_lt hRR₀, hz.2.2.2.2.1.trans_lt hRR₀⟩
      have hz_ov : z ∈ k5Overlap i j := by
        have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
        exact ⟨fun h => norm_pos_iff.mp (hpos.trans_le (hz.2.2.2.2.2.2 h)),
               fun h => norm_pos_iff.mp (hpos.trans_le (hz.2.2.2.2.2.1 h))⟩
      have htz_sky : k5Transition i j z ∈ k5Sky :=
        C_5_flat_charts_cocycle.2.2.2.1 i j z hz_ov hz_sky
      have htz2 : ‖k5Transition i j z 2‖ < R₀ := by
        rw [k5Transition_angle2]
        by_cases h : i.2 = j.2
        · simp only [h, ↓reduceIte]; exact hz.2.2.2.1.trans_lt hRR₀
        · simp only [h, ↓reduceIte, norm_inv]
          have hle : R⁻¹ ≤ ‖z 2‖ := hz.2.2.2.2.2.1 h
          have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
          have hinv : ‖z 2‖⁻¹ ≤ R := by
            simpa [inv_inv] using inv_anti₀ hpos hle
          exact hinv.trans_lt hRR₀
      have htz4 : ‖k5Transition i j z 4‖ < R₀ := by
        rw [k5Transition_angle4]
        by_cases h : i.1 = j.1
        · simp only [h, ↓reduceIte]; exact hz.2.2.2.2.1.trans_lt hRR₀
        · simp only [h, ↓reduceIte, norm_inv]
          have hle : R⁻¹ ≤ ‖z 4‖ := hz.2.2.2.2.2.2 h
          have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
          have hinv : ‖z 4‖⁻¹ ≤ R := by
            simpa [inv_inv] using inv_anti₀ hpos hle
          exact hinv.trans_lt hRR₀
      have htz_tube : k5Transition i j z ∈ k5Tube δ₀ R₀ :=
        ⟨by simp [htz_sky.1, hδ₀], by simp [htz_sky.2.1, hδ₀], by simp [htz_sky.2.2, hδ₀],
         htz2, htz4⟩
      exact hsky_ov i j z (hchart i hz_tube) hz_sky hz_ov (hchart j htz_tube)
    have hball_exists : ∀ z : K, ∃ r : ℝ, 0 < r ∧ Metric.ball z.1 (2 * r) ⊆ C.overlap i j := by
      intro z
      obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp (hov_open i j).1 z.1 (hK_sub_ov z.2)
      refine ⟨ρ / 2, half_pos hρ, ?_⟩
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hsub
    choose rad hrad_pos hrad_sub using hball_exists
    obtain ⟨t, ht_cov⟩ := hK_compact.elim_finite_subcover
      (fun z : K => Metric.ball z.1 (rad z)) (fun _ => Metric.isOpen_ball)
      (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hrad_pos ⟨z, hz⟩)⟩)
    have hK_ne : K.Nonempty := by
      refine ⟨![0, 0, 1, 0, 1], rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp [hR1.le]
      · simp [hR1.le]
      · intro _; simp [(inv_le_one_of_one_le₀ hR1.le)]
      · intro _; simp [(inv_le_one_of_one_le₀ hR1.le)]
    have ht_ne : t.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hK_ne
      have hcov := ht_cov hz₀
      simp only [Set.mem_iUnion] at hcov
      obtain ⟨w, hwt, _⟩ := hcov
      exact ⟨w, hwt⟩
    let ε : ℝ := t.inf' ht_ne rad
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun w _ => hrad_pos w
    refine ⟨ε, hε_pos, fun x hx => ?_⟩
    let z : P9Pt := ![0, 0, x 2, 0, x 4]
    have hzK : z ∈ K := sky_proj_mem_compact_annulus hR1 hx
    have hcov_z := ht_cov hzK
    simp only [Set.mem_iUnion] at hcov_z
    obtain ⟨w, hwt, hzw⟩ := hcov_z
    have hdist_xz : dist x z < ε := by
      rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε_pos).mpr fun d => ?_
      fin_cases d
      · simpa [z] using hx.1.1
      · simpa [z] using hx.1.2.1
      · simp [z, hε_pos]
      · simpa [z] using hx.1.2.2.1
      · simp [z, hε_pos]
    have hε_le : ε ≤ rad w := Finset.inf'_le rad hwt
    have hxw : dist x w.1 < 2 * rad w := by
      have htri := dist_triangle x z w.1
      have hzw_lt : dist z w.1 < rad w := Metric.mem_ball.mp hzw
      linarith
    exact hrad_sub w (Metric.mem_ball.mpr hxw)
  choose ε hε_pos hε_sub using hpair_eps
  let δ : ℝ := min δ₀ (Finset.univ.inf' Finset.univ_nonempty (fun p : K5Chart × K5Chart => ε p.1 p.2))
  have hδ_pos : 0 < δ := lt_min hδ₀
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ => hε_pos p.1 p.2)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_ε : ∀ i j, δ ≤ ε i j := fun i j =>
    (min_le_right _ _).trans (Finset.inf'_le (fun p : K5Chart × K5Chart => ε p.1 p.2)
      (Finset.mem_univ (i, j)))
  refine ⟨δ, R, hδ_pos, hR1, ?_, ?_⟩
  · intro i z hz
    exact hchart i ⟨hz.1.trans_le hδ_le_δ₀, hz.2.1.trans_le hδ_le_δ₀,
      hz.2.2.1.trans_le hδ_le_δ₀, hz.2.2.2.1.trans hRR₀, hz.2.2.2.2.trans hRR₀⟩
  · intro i j z hz
    have hsub : k5Tube δ R ⊆ k5Tube (ε i j) R := fun w hw =>
      ⟨hw.1.trans_le (hδ_le_ε i j), hw.2.1.trans_le (hδ_le_ε i j),
       hw.2.2.1.trans_le (hδ_le_ε i j), hw.2.2.2⟩
    exact hε_sub i j ⟨hsub hz.1, hz.2.1, hsub hz.2.2⟩

private theorem jetCoeff_sum {ι : Type*} (M k : ℕ) (s : Finset ι) (f : ι → JetAlgebra M) :
    jetCoeff M (∑ i ∈ s, f i) k = ∑ i ∈ s, jetCoeff M (f i) k := by
  simp only [jetCoeff, map_sum, Polynomial.finsetSum_coeff]

private theorem jetCoeff_sub (M : ℕ) (a b : JetAlgebra M) (k : ℕ) :
    jetCoeff M (a - b) k = jetCoeff M a k - jetCoeff M b k := by
  simp only [jetCoeff, map_sub, Polynomial.coeff_sub]

private theorem residue_restriction [FT13ZeroLiftBaseHyp T_5_jet_coeff_truncate] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (n : ℕ) (a : JetAlgebra (n + 1)) :
    residue n (restriction n a) = residue (n + 1) a := by
  rw [← jetLift_zero_is_residue n, ← jetLift_zero_is_residue (n + 1), jetLift, jetLift,
    ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
  change jetCoeff n (restriction n a) 0 = jetCoeff (n + 1) a 0
  rw [C_5_jet_coeff_truncate n (n + 1) (Nat.le_succ n) a 0]
  simp

private theorem ft13_generationPointComp_body [FT13ZeroLiftBaseHyp T_6_jet_trunc_residue] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra M) (z : P9Pt) :
    stagePointJetBody M (generationPointComp M f g z) =
      stagePointJetBody M (f (stagePointJetBody M (g z))) := by
  funext q
  change residue M (jetTrunc M (fun ε => jetLift M (f (fun s => jetLift M (g z s) ε) q) ε)) = _
  rw [C_6_jet_trunc_residue M, jetLift_zero_is_residue]
  congr 2
  funext s
  exact jetLift_zero_is_residue M (g z s)

private theorem ft13_generationPointComp_id_left [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_6_jet_trunc_lift] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (g : P9Pt → Fin 5 → JetAlgebra M)
    (z : P9Pt) (q : Fin 5) :
    generationPointComp M (fun w d => algebraMap ℂ (JetAlgebra M) (w d)) g z q = g z q := by
  change jetTrunc M (fun ε => jetLift M (algebraMap ℂ (JetAlgebra M) (jetLift M (g z q) ε)) ε) = _
  simp_rw [contactJetLift_constant C_5_jet_coeff_basic]
  exact C_6_jet_trunc_lift M (g z q)

private theorem ft13_generationPointComp_id_right [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_6_jet_trunc_lift] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (f : P9Pt → Fin 5 → JetAlgebra M)
    (z : P9Pt) (q : Fin 5) :
    generationPointComp M f (fun w d => algebraMap ℂ (JetAlgebra M) (w d)) z q = f z q :=
  congrFun (contactPointEval_constant C_5_jet_coeff_basic C_6_jet_trunc_lift M f z) q

private theorem ft13_generationPointFromLog_body (M : ℕ) (h : ℕ → P9Pt → ℂ)
    (i j : K5Chart) (z : P9Pt) :
    stagePointJetBody M (generationPointFromLog M h i j z) = k5Transition i j z := by
  have hact : ∀ (f : P9Pt → JetAlgebra M) (w : P9Pt),
      residue M (generationLogAction M h f w) = 0 := by
    intro f w
    unfold generationLogAction
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [map_mul, map_pow, residue_parameter, zero_pow (by omega), mul_zero]
  funext q
  change residue M (generationPointFromLog M h i j z q) = k5Transition i j z q
  unfold generationPointFromLog
  rw [map_sum, Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Function.iterate_zero_apply, map_mul]
    rw [(residue M).commutes, (residue M).commutes]
    simp
  · intro m _ hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [map_mul, Function.iterate_succ_apply', hact, mul_zero]
  · simp

private theorem ft13_stagePointJetBody_eq [FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle] [FT13ZeroLiftBaseHyp T_6_jet_trunc_residue] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {C : GenerationStage N}
    (hC : IsFiniteContactStage C)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q)
    {δ R : ℝ} (hsub : ∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j)
    (i j : K5Chart) {z : P9Pt} (hz : z ∈ sec5TubeOverlap δ R i j) :
    stagePointJetBody N (C.point i j z) = k5Transition i j z := by
  by_cases hij : i = j
  · subst hij
    have hdiag := (hC.2.2.1 i).2 z ((hC.2.1 i i).2 (hsub i i hz))
    funext q
    change residue N (C.point i i z q) = k5Transition i i z q
    rw [hdiag q, (C_5_flat_charts_cocycle.1 i z).2.1]
    exact (residue N).commutes (z q)
  · by_cases hpi : P.independent i j
    · have hpt : C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z :=
        funext fun q => hInd i j hpi z (hsub i j hz) q
      rw [hpt]
      exact ft13_generationPointFromLog_body N (C.logCoeff i j) i j z
    · have hpj : P.independent j i := (hP.2.2.1 i j hij).not.mp hpi |> not_not.mp
      obtain ⟨hov_ji, hback⟩ := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
      let w := k5Transition i j z
      have hw : w ∈ sec5TubeOverlap δ R j i := ⟨hz.2.2, hov_ji, hback.symm ▸ hz.1⟩
      have hpt_ji : C.point j i w = generationPointFromLog N (C.logCoeff j i) j i w :=
        funext fun q => hInd j i hpj w (hsub j i hw) q
      have hbody_ji : stagePointJetBody N (C.point j i w) = z := by
        rw [hpt_ji, ft13_generationPointFromLog_body]
        exact hback
      have hinv := (hC.2.2.2.2.2.1 j i w (hsub j i hw)).2
      funext q
      have hres := congrArg (residue N) (hinv q)
      have hcomp := congrFun (ft13_generationPointComp_body N (C.point i j) (C.point j i) w) q
      rw [hbody_ji] at hcomp
      change residue N (generationPointComp N (C.point i j) (C.point j i) w q) =
        residue N (C.point i j z q) at hcomp
      change residue N (C.point i j z q) = k5Transition i j z q
      rw [← hcomp, hres]
      exact (residue N).commutes (w q)

private theorem p9D_differentiableOn [FT13ZeroLiftBaseHyp T_holo_osgood] {U : Set P9Pt} (hU : IsOpen U) {f : P9Pt → ℂ}
    (hf : DifferentiableOn ℂ f U) (d : Fin 5) :
    DifferentiableOn ℂ (p9D d f) U := by
  have hana : AnalyticOnNhd ℂ f U := C_holo_osgood P9Pt U f hU hf
  intro x hx
  have hpd : AnalyticAt ℂ (p9D d f) x :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single d (1 : ℂ) : P9Pt)).analyticAt _).comp
      (hana x hx).fderiv
  exact hpd.differentiableAt.differentiableWithinAt

private theorem p9ContactField_differentiableOn [FT13ZeroLiftBaseHyp T_holo_osgood] {U : Set P9Pt} (hU : IsOpen U) {h f : P9Pt → ℂ}
    (hh : DifferentiableOn ℂ h U) (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (p9ContactField h f) U := by
  have hcoord : ∀ d : Fin 5, DifferentiableOn ℂ (fun x : P9Pt => x d) U := fun d =>
    (differentiable_apply d).differentiableOn
  have hd_h : ∀ d : Fin 5, DifferentiableOn ℂ (p9D d h) U := fun d => p9D_differentiableOn hU hh d
  have hd_f : ∀ d : Fin 5, DifferentiableOn ℂ (p9D d f) U := fun d => p9D_differentiableOn hU hf d
  unfold p9ContactField
  exact ((((hh.sub ((hcoord 2).mul (hd_h 2))).sub ((hcoord 3).mul (hd_h 3))).mul (hd_f 0)).add
    ((hd_h 2).mul (hd_f 1))).add
    (((hd_h 3).mul (hd_f 4)).add
      ((((hcoord 2).mul (hd_h 0)).sub (hd_h 1)).mul (hd_f 2)) |>.add
      ((((hcoord 3).mul (hd_h 0)).sub (hd_h 4)).mul (hd_f 3))) |>.congr fun x _ => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring

private theorem generationLogAction_hol [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) {V : Set P9Pt} (hV : IsOpen V)
    (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V)
    {f : P9Pt → JetAlgebra M} (hf : JetHolomorphicOn M f V) :
    JetHolomorphicOn M (generationLogAction M h f) V := by
  intro r
  by_cases hr : r ≤ M
  · have hrew : (fun z => jetCoeff M (generationLogAction M h f z) r) =
        fun z => ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range (M + 1),
          if r = a + 1 + b then p9ContactField (h (a + 1)) (fun w => jetCoeff M (f w) b) z else 0 :=
      funext fun z => hamiltonianLogSlice_coeff C_5_jet_coeff_basic M r hr _
    rw [hrew]
    refine DifferentiableOn.fun_sum fun a ha => DifferentiableOn.fun_sum fun b _ => ?_
    by_cases heq : r = a + 1 + b
    · simp only [heq, ↓reduceIte]
      have ha_lt : a < M := Finset.mem_range.mp ha
      exact p9ContactField_differentiableOn hV (hh (a + 1) (by omega) (by omega)) (hf b)
    · simp only [heq, ↓reduceIte]
      exact differentiableOn_const 0
  · have hzero : (fun z => jetCoeff M (generationLogAction M h f z) r) = fun _ => 0 :=
      funext fun z => (C_5_jet_coeff_basic M).2.2.1 _ r (Nat.lt_of_not_ge hr)
    rw [hzero]
    exact differentiableOn_const 0

private theorem ft13_generationPointFromLog_hol [FT13ZeroLiftBaseHyp T_5_flat_charts_contact] [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (h : ℕ → P9Pt → ℂ) {U V : Set P9Pt}
    (hV : IsOpen V) (hov : U ⊆ k5Overlap i j) (hmaps : MapsTo (k5Transition i j) U V)
    (hh : ∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V) (q : Fin 5) :
    JetHolomorphicOn M (fun z => generationPointFromLog M h i j z q) U := by
  have hbase : JetHolomorphicOn M (fun w : P9Pt => algebraMap ℂ (JetAlgebra M) (w q)) V := by
    intro r
    have hrew : (fun w : P9Pt => jetCoeff M (algebraMap ℂ (JetAlgebra M) (w q)) r) =
        fun w => if r = 0 then w q else 0 :=
      funext fun w => (C_5_jet_coeff_basic M).2.2.2.1 (w q) r
    rw [hrew]
    by_cases hr : r = 0
    · simp only [hr, ↓reduceIte]; exact (differentiable_apply q).differentiableOn
    · simp only [hr, ↓reduceIte]; exact differentiableOn_const 0
  have hiter : ∀ m : ℕ, JetHolomorphicOn M
      (((generationLogAction M h)^[m]) (fun w => algebraMap ℂ (JetAlgebra M) (w q))) V := by
    intro m
    induction m with
    | zero => exact hbase
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      exact generationLogAction_hol M h hV hh ih
  have htarget : JetHolomorphicOn M
      (fun y => ∑ m ∈ Finset.range (M + 1),
        algebraMap ℂ (JetAlgebra M) (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
          ((generationLogAction M h)^[m]) (fun w => algebraMap ℂ (JetAlgebra M) (w q)) y) V := by
    intro r
    have hrew : (fun y => jetCoeff M (∑ m ∈ Finset.range (M + 1),
        algebraMap ℂ (JetAlgebra M) (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
          ((generationLogAction M h)^[m]) (fun w => algebraMap ℂ (JetAlgebra M) (w q)) y) r) =
        fun y => ∑ m ∈ Finset.range (M + 1), (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
          jetCoeff M (((generationLogAction M h)^[m]) (fun w => algebraMap ℂ (JetAlgebra M) (w q)) y) r := by
      funext y
      rw [jetCoeff_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Algebra.smul_def, (C_5_jet_coeff_basic M).2.1]
    rw [hrew]
    exact DifferentiableOn.fun_sum fun m _ => (differentiableOn_const _).mul (hiter m r)
  have htr_diff : DifferentiableOn ℂ (k5Transition i j) U := fun z hz =>
    (C_5_flat_charts_contact.1 i j z (hov hz)).1.differentiableWithinAt
  intro r
  exact (htarget r).comp htr_diff hmaps

private theorem ft13_generationPointComp_hol [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftBaseHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra M)
    {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    (hg : ∀ d, JetHolomorphicOn M (fun z => g z d) U)
    (hf : ∀ d, JetHolomorphicOn M (fun w => f w d) V)
    (hmaps : ∀ z ∈ U, stagePointJetBody M (g z) ∈ V) (q : Fin 5) :
    JetHolomorphicOn M (fun z => generationPointComp M f g z q) U := by
  intro k
  by_cases hk : k ≤ M
  · intro z₀ hz₀
    let G : ℂ × P9Pt → ℂ × P9Pt := fun p => (p.1, finiteProjectionPolynomial M g p)
    let F : ℂ × P9Pt → ℂ := fun p => finiteProjectionPolynomial M f (G p) q
    have hG_ana : AnalyticAt ℂ G (0, z₀) :=
      analyticAt_fst.prod (finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic
        M g hU hg z₀ hz₀ 0)
    have hG0 : G (0, z₀) = (0, stagePointJetBody M (g z₀)) :=
      Prod.ext rfl (funext fun s => jetLift_zero_is_residue M (g z₀ s))
    have hF_outer : AnalyticAt ℂ (fun p => finiteProjectionPolynomial M f p q)
        (0, stagePointJetBody M (g z₀)) :=
      (analyticAt_pi_iff.mp (finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic
        M f hV hf (stagePointJetBody M (g z₀)) (hmaps z₀ hz₀) 0)) q
    have hF_ana : AnalyticAt ℂ F (0, z₀) := hF_outer.comp_of_eq hG_ana hG0
    have hev : ∀ᶠ p : ℂ × P9Pt in 𝓝 (0, z₀), AnalyticAt ℂ F p := hF_ana.eventually_analyticAt
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
    obtain ⟨p1, hp1, p2, hp2, hprod⟩ := hev
    obtain ⟨r, hr, hball_r⟩ := Metric.eventually_nhds_iff_ball.mp hp1
    obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.eventually_nhds_iff_ball.mp hp2
    have hF_on : AnalyticOnNhd ℂ F (Metric.ball 0 r ×ˢ Metric.ball z₀ ρ) := fun p hp =>
      hprod (hball_r p.1 hp.1) (hball_ρ p.2 hp.2)
    have hcoeff_ana := (C_6_amp_coeff_spatial_deriv P9Pt (Metric.ball z₀ ρ) r F
      Metric.isOpen_ball hr hF_on).1 k z₀ (Metric.mem_ball_self hρ)
    have hrew : (fun z => jetCoeff M (generationPointComp M f g z q) k) =
        fun z => ampTaylorCoeff (fun ε => F (ε, z)) k := by
      funext z
      change jetCoeff M (jetTrunc M (fun ε => F (ε, z))) k = _
      rw [C_6_jet_coeff_trunc_formula M _ k]
      simp only [hk, ↓reduceIte]
    rw [hrew]
    exact hcoeff_ana.differentiableAt.differentiableWithinAt
  · have hzero : (fun z => jetCoeff M (generationPointComp M f g z q) k) = fun _ => 0 :=
      funext fun z => (C_5_jet_coeff_basic M).2.2.1 _ k (Nat.lt_of_not_ge hk)
    rw [hzero]
    exact differentiableOn_const 0

private theorem ft13_generationPointComp_assoc [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftBaseHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftBaseHyp T_6_jet_trunc_lift] [FT13ZeroLiftBaseHyp T_6_jet_trunc_residue] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (h f g : P9Pt → Fin 5 → JetAlgebra M)
    {U V W : Set P9Pt} (_hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (_hg : ∀ d, JetHolomorphicOn M (fun z => g z d) U)
    (hf : ∀ d, JetHolomorphicOn M (fun w => f w d) V)
    (hh : ∀ d, JetHolomorphicOn M (fun y => h y d) W)
    {z : P9Pt} (_hz : z ∈ U) (hzV : stagePointJetBody M (g z) ∈ V)
    (hzW : stagePointJetBody M (f (stagePointJetBody M (g z))) ∈ W) (q : Fin 5) :
    generationPointComp M h (generationPointComp M f g) z q =
      generationPointComp M (generationPointComp M h f) g z q := by
  let x₀ := stagePointJetBody M (g z)
  have hbody_cont : ContinuousOn (fun x => stagePointJetBody M (f x)) V := by
    refine continuousOn_pi.mpr fun d => ?_
    have hrew : (fun x => residue M (f x d)) = fun x => jetCoeff M (f x d) 0 := by
      funext x
      rw [← jetLift_zero_is_residue M (f x d), jetLift, ← Polynomial.coeff_zero_eq_eval_zero]
      rfl
    change ContinuousOn (fun x => residue M (f x d)) V
    rw [hrew]
    exact (hf d 0).continuousOn
  let V' : Set P9Pt := V ∩ (fun x => stagePointJetBody M (f x)) ⁻¹' W
  have hV'_open : IsOpen V' := hbody_cont.isOpen_inter_preimage hV hW
  have hx₀V' : x₀ ∈ V' := ⟨hzV, hzW⟩
  have hhf_hol : ∀ d, JetHolomorphicOn M (fun x => generationPointComp M h f x d) V' :=
    fun d => ft13_generationPointComp_hol M h f hV'_open hW
      (fun s k => (hf s k).mono Set.inter_subset_left) hh (fun _ hx => hx.2) d
  let X : ℂ → P9Pt := fun ε s => jetLift M (g z s) ε
  have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic M (g z)
  have hX0 : X 0 = x₀ := funext fun s => jetLift_zero_is_residue M (g z s)
  let F_f : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial M f
  let F_h : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial M h
  let F_hf : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial M (generationPointComp M h f)
  let G_hf : ℂ × P9Pt → P9Pt := fun p => F_h (p.1, F_f p)
  have hFf_ana : AnalyticAt ℂ F_f (0, x₀) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M f hV hf x₀ hzV 0
  have hFh_ana : AnalyticAt ℂ F_h (0, stagePointJetBody M (f x₀)) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M h hW hh _ hzW 0
  have hFhf_ana : AnalyticAt ℂ F_hf (0, x₀) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M _ hV'_open hhf_hol x₀ hx₀V' 0
  have hGhf_ana : AnalyticAt ℂ G_hf (0, x₀) :=
    hFh_ana.comp_of_eq (analyticAt_fst.prod hFf_ana)
      (Prod.ext rfl (funext fun s => jetLift_zero_is_residue M (f x₀ s)))
  have hvec_eq : ∀ᶠ x in 𝓝 (X 0),
      jetTruncVec M (fun ε => F_hf (ε, x)) = jetTruncVec M (fun ε => G_hf (ε, x)) := by
    filter_upwards [hV'_open.mem_nhds (hX0.symm ▸ hx₀V')] with x _
    funext d
    change jetTrunc M (jetLift M (generationPointComp M h f x d)) = generationPointComp M h f x d
    exact C_6_jet_trunc_lift M _
  have hcomp_vec := congrFun (C_6_jet_multivariate_comp_vec (Fin 5) (Fin 5) M F_hf G_hf X X
    hX_ana hX_ana (hX0.symm ▸ hFhf_ana) (hX0.symm ▸ hGhf_ana) hvec_eq rfl) q
  let Y : ℂ → P9Pt := fun ε => F_f (ε, X ε)
  let Y' : ℂ → P9Pt := fun ε s => jetLift M (generationPointComp M f g z s) ε
  have hY_ana : AnalyticAt ℂ Y 0 :=
    hFf_ana.comp_of_eq (analyticAt_id.prod hX_ana) (Prod.ext rfl hX0)
  have hY'_ana : AnalyticAt ℂ Y' 0 := contactPointCurve_analytic M (generationPointComp M f g z)
  have hY'0 : Y' 0 = stagePointJetBody M (f x₀) := by
    funext s
    change jetLift M (generationPointComp M f g z s) 0 = _
    rw [jetLift_zero_is_residue M]
    exact congrFun (ft13_generationPointComp_body M f g z) s
  have htrunc_Y : jetTruncVec M Y' = jetTruncVec M Y := by
    funext s
    change jetTrunc M (jetLift M (generationPointComp M f g z s)) = generationPointComp M f g z s
    exact C_6_jet_trunc_lift M _
  have hFh_q_ana : AnalyticAt ℂ (fun p : ℂ × P9Pt => F_h p q) (0, Y' 0) :=
    hY'0.symm ▸ (analyticAt_pi_iff.mp hFh_ana q)
  have hinner := C_6_jet_multivariate_comp_inner (Fin 5) M (fun p : ℂ × P9Pt => F_h p q)
    Y' Y hY'_ana hY_ana hFh_q_ana htrunc_Y
  exact hinner.trans hcomp_vec.symm

private theorem ft13_generationPointComp_restriction [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_5_jet_coeff_truncate] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftBaseHyp T_6_jet_trunc_lift] [FT13ZeroLiftBaseHyp T_6_jet_trunc_truncate] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (n : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra (n + 1))
    {V : Set P9Pt} (hV : IsOpen V)
    (hf : ∀ d, JetHolomorphicOn (n + 1) (fun w => f w d) V)
    {z : P9Pt} (hzV : stagePointJetBody (n + 1) (g z) ∈ V) (q : Fin 5) :
    restriction n (generationPointComp (n + 1) f g z q) =
      generationPointComp n (fun w d => restriction n (f w d))
        (fun w d => restriction n (g w d)) z q := by
  let f' : P9Pt → Fin 5 → JetAlgebra n := fun w d => restriction n (f w d)
  let g' : P9Pt → Fin 5 → JetAlgebra n := fun w d => restriction n (g w d)
  have hf'_hol : ∀ d, JetHolomorphicOn n (fun w => f' w d) V := by
    intro d k
    have hrew : (fun w => jetCoeff n (f' w d) k) =
        fun w => if k ≤ n then jetCoeff (n + 1) (f w d) k else 0 :=
      funext fun w => C_5_jet_coeff_truncate n (n + 1) (Nat.le_succ n) (f w d) k
    rw [hrew]
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceIte]; exact hf d k
    · simp only [hk, ↓reduceIte]; exact differentiableOn_const 0
  let X : ℂ → P9Pt := fun ε s => jetLift (n + 1) (g z s) ε
  let X' : ℂ → P9Pt := fun ε s => jetLift n (g' z s) ε
  let F : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial (n + 1) f
  let F' : ℂ × P9Pt → P9Pt := finiteProjectionPolynomial n f'
  have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic (n + 1) (g z)
  have hX'_ana : AnalyticAt ℂ X' 0 := contactPointCurve_analytic n (g' z)
  have hX0 : X 0 = stagePointJetBody (n + 1) (g z) :=
    funext fun s => jetLift_zero_is_residue (n + 1) (g z s)
  have hF_ana : AnalyticAt ℂ F (0, X 0) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic (n + 1) f hV hf
      (X 0) (hX0.symm ▸ hzV) 0
  have hF'_ana : AnalyticAt ℂ F' (0, X 0) :=
    finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic n f' hV hf'_hol
      (X 0) (hX0.symm ▸ hzV) 0
  have htrunc_lift : ∀ a : JetAlgebra (n + 1),
      jetTrunc n (jetLift (n + 1) a) = jetTrunc n (jetLift n (restriction n a)) := fun a => by
    rw [← C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n) (jetLift (n + 1) a),
      C_6_jet_trunc_lift (n + 1) a, C_6_jet_trunc_lift n (restriction n a)]
  have hF_eq : ∀ᶠ x in 𝓝 (X 0),
      jetTruncVec n (fun ε => F (ε, x)) = jetTruncVec n (fun ε => F' (ε, x)) :=
    Filter.Eventually.of_forall fun x => funext fun d => htrunc_lift (f x d)
  have hX_eq : jetTruncVec n X = jetTruncVec n X' :=
    funext fun s => htrunc_lift (g z s)
  have hvec := congrFun (C_6_jet_multivariate_comp_vec (Fin 5) (Fin 5) n F F' X X'
    hX_ana hX'_ana hF_ana hF'_ana hF_eq hX_eq) q
  change truncate (Nat.le_succ n) (jetTrunc (n + 1) (fun ε => F (ε, X ε) q)) =
    jetTrunc n (fun ε => F' (ε, X' ε) q)
  rw [C_6_jet_trunc_truncate n (n + 1) (Nat.le_succ n)]
  exact hvec

private theorem ft13_generationPointComp_congr_outer [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] (M : ℕ) (f₁ f₂ g : P9Pt → Fin 5 → JetAlgebra M)
    {V : Set P9Pt} (hV : IsOpen V)
    (hf₁ : ∀ d, JetHolomorphicOn M (fun w => f₁ w d) V)
    (hf₂ : ∀ d, JetHolomorphicOn M (fun w => f₂ w d) V)
    {z : P9Pt} (hzV : stagePointJetBody M (g z) ∈ V)
    (heq : ∀ w ∈ V, ∀ d, f₁ w d = f₂ w d) (q : Fin 5) :
    generationPointComp M f₁ g z q = generationPointComp M f₂ g z q := by
  let X : ℂ → P9Pt := fun ε s => jetLift M (g z s) ε
  have hX_ana : AnalyticAt ℂ X 0 := contactPointCurve_analytic M (g z)
  have hX0 : X 0 = stagePointJetBody M (g z) := funext fun s => jetLift_zero_is_residue M (g z s)
  have hF₁ := finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M f₁ hV hf₁
    (X 0) (hX0.symm ▸ hzV) 0
  have hF₂ := finiteProjectionPolynomial_analyticAt C_holo_osgood C_5_jet_coeff_basic M f₂ hV hf₂
    (X 0) (hX0.symm ▸ hzV) 0
  have hnear : ∀ᶠ x in 𝓝 (X 0),
      jetTruncVec M (fun ε => finiteProjectionPolynomial M f₁ (ε, x)) =
      jetTruncVec M (fun ε => finiteProjectionPolynomial M f₂ (ε, x)) := by
    filter_upwards [hV.mem_nhds (hX0.symm ▸ hzV)] with x hx
    funext d
    change jetTrunc M (jetLift M (f₁ x d)) = jetTrunc M (jetLift M (f₂ x d))
    rw [heq x hx d]
  exact congrFun (C_6_jet_multivariate_comp_vec (Fin 5) (Fin 5) M _ _ X X
    hX_ana hX_ana hF₁ hF₂ hnear rfl) q

private theorem sec5TubeOverlap_swap [FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle] {δ R : ℝ} {i j : K5Chart} {z : P9Pt}
    (hz : z ∈ sec5TubeOverlap δ R i j) : k5Transition i j z ∈ sec5TubeOverlap δ R j i := by
  obtain ⟨hov, back⟩ := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
  exact ⟨hz.2.2, hov, back.symm ▸ hz.1⟩

private theorem jet_eq_top_smul_of_restriction_eq [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] {n : ℕ} {a b : JetAlgebra (n + 1)}
    (h : restriction n a = restriction n b) :
    a - b = jetCoeff (n + 1) (a - b) (n + 1) • highestGenerator n := by
  have hmem : a - b ∈ highestIdeal n := by
    rw [← restriction_kernel]
    change restriction n (a - b) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨c, hc⟩ := (mem_highestIdeal_iff n (a - b)).mp hmem
  have h1 : jetCoeff (n + 1) (highestGenerator n) (n + 1) = 1 := by
    simpa [highestGenerator] using (C_5_jet_coeff_basic (n + 1)).2.2.2.2.1 (n + 1) (n + 1) le_rfl
  have htop : jetCoeff (n + 1) (a - b) (n + 1) = c := by
    rw [hc, (C_5_jet_coeff_basic (n + 1)).2.1, h1, mul_one]
  rw [htop]
  exact hc

private theorem k5CubicGauge_diffOn [FT13ZeroLiftBaseHyp T_5_ideal_calculus] {U : Set P9Pt} (hU : IsOpen U) {f : P9Pt → ℂ}
    (hf : f ∈ k5CubicGauge U) : DifferentiableOn ℂ f U := by
  obtain ⟨zero, down, _⟩ := C_5_ideal_calculus 5 k5NormalIdx U hU
  exact ((zero f).1 (down 0 f (down 1 f (down 2 f hf)))).differentiableOn

private theorem diagonal_logCoeff_zero [FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle] [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] {N : ℕ} {U : Set P9Pt} (hU : IsOpen U)
    {h : ℕ → P9Pt → ℂ} {i : K5Chart}
    (hid : ∀ z ∈ U, ∀ q, generationPointFromLog N h i i z q = algebraMap ℂ (JetAlgebra N) (z q)) :
    ∀ t, 1 ≤ t → t ≤ N → ∀ z ∈ U, h t z = 0 := by
  have hzero_field : ∀ (g : P9Pt → ℂ) (x : P9Pt),
      (∀ w ∈ U, g w = 0) → x ∈ U → ∀ f, p9ContactField g f x = 0 := by
    intro g x hg hx f
    have hgerm : g =ᶠ[𝓝 x] 0 := by
      filter_upwards [hU.mem_nhds hx] with w hw
      exact hg w hw
    have hdf : fderiv ℂ g x = 0 := by
      rw [hgerm.fderiv_eq (𝕜 := ℂ)]
      exact fderiv_const_apply (0 : ℂ)
    simp [p9ContactField, p9D, hgerm.self_of_nhds, hdf]
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht1 htN z hz
    have hshift : ∀ (m : ℕ) (f : P9Pt → JetAlgebra N),
        ∀ r, r < m * t → r ≤ N → ∀ x ∈ U,
          jetCoeff N (((generationLogAction N h)^[m]) f x) r = 0 := by
      intro m
      induction m with
      | zero => intro f r hr; omega
      | succ m ihm =>
        intro f r hr hrN x hx
        have hact_coeff : ∀ (g : P9Pt → JetAlgebra N),
            jetCoeff N (generationLogAction N h g x) r =
              ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (N + 1),
                if r = k + 1 + l then p9ContactField (h (k + 1)) (fun w => jetCoeff N (g w) l) x else 0 :=
          fun g => hamiltonianLogSlice_coeff C_5_jet_coeff_basic N r hrN _
        rw [Function.iterate_succ_apply', hact_coeff]
        apply Finset.sum_eq_zero
        intro k hk
        apply Finset.sum_eq_zero
        intro l _
        by_cases hdeg : r = k + 1 + l
        · simp only [hdeg, ↓reduceIte]
          by_cases hklt : k + 1 < t
          · exact hzero_field (h (k + 1)) x (ih (k + 1) hklt (by omega) (by omega)) hx _
          · have hlt : l < m * t := by
              have : (m + 1) * t = m * t + t := by ring
              omega
            have hgerm : (fun w => jetCoeff N (((generationLogAction N h)^[m]) f w) l) =ᶠ[𝓝 x] 0 := by
              filter_upwards [hU.mem_nhds hx] with w hw
              exact ihm f l hlt (by omega) w hw
            have hdf : fderiv ℂ (fun w => jetCoeff N (((generationLogAction N h)^[m]) f w) l) x = 0 := by
              rw [hgerm.fderiv_eq (𝕜 := ℂ)]
              exact fderiv_const_apply (0 : ℂ)
            simp [p9ContactField, p9D, hdf]
        · simp only [hdeg, ↓reduceIte]
    have hvec_zero : ∀ q : Fin 5, p81ContactVector (h t) z q = 0 := by
      intro q
      have heq := congrArg (fun a => jetCoeff N a t) (hid z hz q)
      rw [(C_5_jet_coeff_basic N).2.2.2.1 (z q) t] at heq
      simp only [show t ≠ 0 by omega, ↓reduceIte] at heq
      unfold generationPointFromLog at heq
      rw [(C_5_flat_charts_cocycle.1 i z).2.1] at heq
      have hsum_coeff : jetCoeff N (∑ m ∈ Finset.range (N + 1),
          algebraMap ℂ (JetAlgebra N) (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
            ((generationLogAction N h)^[m]) (fun w => algebraMap ℂ (JetAlgebra N) (w q)) z) t =
          ∑ m ∈ Finset.range (N + 1), (((-1 : ℂ) ^ m) / (m.factorial : ℂ)) *
            jetCoeff N (((generationLogAction N h)^[m]) (fun w => algebraMap ℂ (JetAlgebra N) (w q)) z) t := by
        rw [jetCoeff_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Algebra.smul_def, (C_5_jet_coeff_basic N).2.1]
      rw [hsum_coeff, Finset.sum_eq_single 1] at heq
      · have h1 : jetCoeff N (generationLogAction N h (fun w => algebraMap ℂ _ (w q)) z) t =
            p81ContactVector (h t) z q := by
          have hact_coeff : jetCoeff N (generationLogAction N h (fun w => algebraMap ℂ _ (w q)) z) t =
              ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (N + 1),
                if t = k + 1 + l then
                  p9ContactField (h (k + 1)) (fun w => jetCoeff N (algebraMap ℂ _ (w q)) l) z
                else 0 :=
            hamiltonianLogSlice_coeff C_5_jet_coeff_basic N t htN _
          rw [hact_coeff, Finset.sum_eq_single (t - 1)]
          · rw [Finset.sum_eq_single 0]
            · have ht_sub : t - 1 + 1 = t := by omega
              simp only [ht_sub, add_zero, ↓reduceIte]
              have h0 : (fun w : P9Pt => jetCoeff N (algebraMap ℂ (JetAlgebra N) (w q)) 0) =
                  fun w => w q := funext fun w => by
                rw [(C_5_jet_coeff_basic N).2.2.2.1]; simp
              rw [h0]
              have coordD : ∀ d s : Fin 5, p9D d (fun w : P9Pt => w s) z =
                  (Pi.single d (1 : ℂ) : P9Pt) s := fun d s => by
                unfold p9D
                have hclm : (fun w : P9Pt => w s) = (ContinuousLinearMap.proj s : P9Pt →L[ℂ] ℂ) := rfl
                rw [hclm, ContinuousLinearMap.fderiv]
                rfl
              fin_cases q <;> simp [p9ContactField, p81ContactVector, coordD]
            · intro l _ hl
              have hne : t ≠ t - 1 + 1 + l := by omega
              simp only [hne, ↓reduceIte]
            · simp
          · intro k hk hkne
            apply Finset.sum_eq_zero
            intro l _
            by_cases hdeg : t = k + 1 + l
            · simp only [hdeg, ↓reduceIte]
              have hl0 : l ≠ 0 := by omega
              have h0 : (fun w : P9Pt => jetCoeff N (algebraMap ℂ (JetAlgebra N) (w q)) l) =
                  fun _ => 0 := funext fun w => by
                rw [(C_5_jet_coeff_basic N).2.2.2.1]
                simp only [hl0, ↓reduceIte]
              rw [h0]; simp [p9ContactField, p9D]
            · simp only [hdeg, ↓reduceIte]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        simp only [Function.iterate_one, h1, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
          neg_one_mul] at heq
        exact neg_eq_zero.mp heq
      · intro m _ hm
        by_cases hm0 : m = 0
        · subst hm0
          simp only [Function.iterate_zero_apply, (C_5_jet_coeff_basic N).2.2.2.1]
          simp [show t ≠ 0 by omega]
        · have hge2 : 2 ≤ m := by omega
          have hlt : t < m * t := by nlinarith
          rw [hshift m _ t hlt htN z hz, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have halpha : k5Alpha z (p81ContactVector (h t) z) = h t z := by
      simp [k5Alpha, p81ContactVector]
      ring
    rw [← halpha]
    simp [k5Alpha, hvec_zero]

private theorem ft13_zeroLift_props [FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle] [FT13ZeroLiftBaseHyp T_5_flat_charts_contact] [FT13ZeroLiftBaseHyp T_5_ideal_calculus] [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_5_jet_coeff_truncate] [FT13ZeroLiftBaseHyp T_5_jet_lift] [FT13ZeroLiftBaseHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftBaseHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftBaseHyp T_6_jet_trunc_eq_iff_congruent] [FT13ZeroLiftBaseHyp T_6_jet_trunc_lift] [FT13ZeroLiftBaseHyp T_6_jet_trunc_residue] [FT13ZeroLiftBaseHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftBaseHyp T_6_jet_trunc_truncate] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {previous : GenerationStage N}
    (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i))
    {δ R : ℝ} (hsub : ∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j) :
    let U := ft13ZeroLift P previous
    let S := sec5TubeOverlap δ R
    (∀ i j q, JetHolomorphicOn (N + 1) (fun z => U.point i j z q) (S i j)) ∧
    (∀ i j, ∀ z ∈ S i j, ∀ q, restriction N (U.point i j z q) = previous.point i j z q) ∧
    (∀ i j, ∀ z ∈ S i j, stagePointJetBody (N + 1) (U.point i j z) = k5Transition i j z) ∧
    (∀ i j, ∀ z ∈ S i j, ∀ q,
      generationPointComp (N + 1) (U.point j i) (U.point i j) z q = algebraMap ℂ _ (z q)) ∧
    (∀ i j, P.independent i j → ∀ z ∈ S i j, ∀ q,
      U.point i j z q = generationPointFromLog (N + 1) (U.logCoeff i j) i j z q) ∧
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k → ∀ q,
      generationPointComp (N + 1) (U.point j k) (U.point i j) x q - U.point i k x q =
        sec5TrialTripleDisplacement N U i j k x q • highestGenerator N) := by
  intro U S
  have hS_open : ∀ i j, IsOpen (S i j) := fun i j =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ R i j
  have hPrev_body : ∀ i j, ∀ z ∈ S i j, stagePointJetBody N (previous.point i j z) = k5Transition i j z :=
    fun i j z hz => ft13_stagePointJetBody_eq hP hPrev hInd hsub i j hz
  have hlog_diff : ∀ i j k, 1 ≤ k → k ≤ N + 1 →
      DifferentiableOn ℂ (ft13ZeroLog previous i j k) (S j i) := by
    intro i j k _ _
    unfold ft13ZeroLog
    by_cases hk : k ≤ N
    · simp only [hk, ↓reduceIte]
      exact (k5CubicGauge_diffOn (hPrev.2.1 j i).1 (hGauge i j k)).mono (hsub j i)
    · simp only [hk, ↓reduceIte]
      exact differentiableOn_const 0
  have hF_hol : ∀ i j q, JetHolomorphicOn (N + 1)
      (fun z => generationPointFromLog (N + 1) (ft13ZeroLog previous i j) i j z q) (S i j) :=
    fun i j q => ft13_generationPointFromLog_hol (N + 1) (ft13ZeroLog previous i j) (hS_open j i)
      (fun _ hz => hz.2.1) (fun _ hz => sec5TubeOverlap_swap hz) (hlog_diff i j) q
  have hG0_hol : ∀ i j q, JetHolomorphicOn (N + 1)
      (fun w => jetCoeffLift N (previous.point i j w q)) (S i j) := fun i j q =>
    (C_5_jet_lift N).2.2.2.2.2.2 P9Pt (S i j) (fun w => previous.point i j w q)
      (fun k => (hPrev.2.2.2.2.1 i j q k).mono (hsub i j))
  have hG0F_hol : ∀ i j q, JetHolomorphicOn (N + 1)
      (fun z => generationPointComp (N + 1)
        (fun y d => jetCoeffLift N (previous.point i j y d))
        (generationPointFromLog (N + 1) (ft13ZeroLog previous j i) j i) z q) (S j i) :=
    fun i j q => ft13_generationPointComp_hol (N + 1) _ _ (hS_open j i) (hS_open i j)
      (hF_hol j i) (hG0_hol i j)
      (fun z hz => by
        rw [ft13_generationPointFromLog_body]
        exact sec5TubeOverlap_swap hz) q
  have hinv_hol : ∀ i j q, JetHolomorphicOn (N + 1) (fun w => ft13ZeroInvPoint previous i j w q) (S i j) := by
    intro i j q k
    unfold ft13ZeroInvPoint
    have hr_diff : DifferentiableOn ℂ (fun z => jetCoeff (N + 1)
        (generationPointComp (N + 1)
          (fun y d => jetCoeffLift N (previous.point i j y d))
          (generationPointFromLog (N + 1) (ft13ZeroLog previous j i) j i) z q -
          algebraMap ℂ _ (z q)) (N + 1)) (S j i) := by
      have hrew : (fun z => jetCoeff (N + 1)
          (generationPointComp (N + 1)
            (fun y d => jetCoeffLift N (previous.point i j y d))
            (generationPointFromLog (N + 1) (ft13ZeroLog previous j i) j i) z q -
            algebraMap ℂ _ (z q)) (N + 1)) =
          fun z => jetCoeff (N + 1)
            (generationPointComp (N + 1)
              (fun y d => jetCoeffLift N (previous.point i j y d))
              (generationPointFromLog (N + 1) (ft13ZeroLog previous j i) j i) z q) (N + 1) -
            jetCoeff (N + 1) (algebraMap ℂ _ (z q)) (N + 1) :=
        funext fun z => jetCoeff_sub (N + 1) _ _ (N + 1)
      rw [hrew]
      refine (hG0F_hol i j q (N + 1)).sub ?_
      have h0 : (fun z : P9Pt => jetCoeff (N + 1) (algebraMap ℂ _ (z q)) (N + 1)) = fun _ => 0 :=
        funext fun z => by rw [(C_5_jet_coeff_basic (N + 1)).2.2.2.1]; simp
      rw [h0]; exact differentiableOn_const 0
    have htr_diff : DifferentiableOn ℂ (k5Transition i j) (S i j) := fun w hw =>
      (C_5_flat_charts_contact.1 i j w hw.2.1).1.differentiableWithinAt
    have hrew : (fun w => jetCoeff (N + 1)
        (jetCoeffLift N (previous.point i j w q) -
          jetCoeff (N + 1) (generationPointComp (N + 1)
            (fun y d => jetCoeffLift N (previous.point i j y d))
            (generationPointFromLog (N + 1) (ft13ZeroLog previous j i) j i) (k5Transition i j w) q -
            algebraMap ℂ _ (k5Transition i j w q)) (N + 1) • highestGenerator N) k) =
        fun w => jetCoeff (N + 1) (jetCoeffLift N (previous.point i j w q)) k -
          jetCoeff (N + 1) (generationPointComp (N + 1)
            (fun y d => jetCoeffLift N (previous.point i j y d))
            (generationPointFromLog (N + 1) (ft13ZeroLog previous j i) j i) (k5Transition i j w) q -
            algebraMap ℂ _ (k5Transition i j w q)) (N + 1) *
            jetCoeff (N + 1) (highestGenerator N) k :=
      funext fun w => by
        rw [jetCoeff_sub, (C_5_jet_coeff_basic (N + 1)).2.1]
    rw [hrew]
    exact (hG0_hol i j q k).sub
      ((hr_diff.comp htr_diff (fun _ hw => sec5TubeOverlap_swap hw)).mul (differentiableOn_const _))
  have hU_hol : ∀ i j q, JetHolomorphicOn (N + 1) (fun z => U.point i j z q) (S i j) := by
    intro i j q
    dsimp only [U, ft13ZeroLift]
    split_ifs
    · intro k
      have hrew : (fun z : P9Pt => jetCoeff (N + 1) (algebraMap ℂ _ (z q)) k) =
          fun z => if k = 0 then z q else 0 := funext fun z => (C_5_jet_coeff_basic (N + 1)).2.2.2.1 _ k
      rw [hrew]
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact (differentiable_apply q).differentiableOn
      · simp only [hk, ↓reduceIte]; exact differentiableOn_const 0
    · exact hF_hol i j q
    · exact hinv_hol i j q
  have hU_rest : ∀ i j, ∀ z ∈ S i j, ∀ q,
      restriction N (U.point i j z q) = previous.point i j z q := by
    intro i j z hz q
    dsimp only [U, ft13ZeroLift]
    split_ifs with hij hpi
    · subst hij
      rw [(restriction N).commutes, (hPrev.2.2.1 i).2 z ((hPrev.2.1 i i).2 (hsub i i hz)) q]
    · rw [generationPointFromLog_restriction C_5_jet_coeff_basic C_5_jet_coeff_truncate N
        (ft13ZeroLog previous i j) (previous.logCoeff i j) (hS_open j i)
        (fun w _ k hk => by simp [ft13ZeroLog, hk]) i j z (sec5TubeOverlap_swap hz) q]
      exact (hInd i j hpi z (hsub i j hz) q).symm
    · unfold ft13ZeroInvPoint
      rw [map_sub, (C_5_jet_lift N).1, map_smul, restriction_highestGenerator, smul_zero, sub_zero]
  have hU_body : ∀ i j, ∀ z ∈ S i j, stagePointJetBody (N + 1) (U.point i j z) = k5Transition i j z := by
    intro i j z hz
    funext q
    change residue (N + 1) (U.point i j z q) = k5Transition i j z q
    have hres_rest : residue (N + 1) (U.point i j z q) = residue N (restriction N (U.point i j z q)) :=
      (residue_restriction N (U.point i j z q)).symm
    rw [hres_rest, hU_rest i j z hz q]
    exact congrFun (hPrev_body i j z hz) q
  have hinv_ind : ∀ i j, i ≠ j → P.independent i j → ∀ z ∈ S i j, ∀ q,
      generationPointComp (N + 1) (U.point j i) (U.point i j) z q = algebraMap ℂ _ (z q) := by
    intro i j hij hpi z hz q
    have hnji : ¬ P.independent j i := fun h => ((hP.2.2.1 i j hij).mp hpi) h
    have hji_ne : j ≠ i := Ne.symm hij
    have hF_eq : U.point i j = generationPointFromLog (N + 1) (ft13ZeroLog previous i j) i j := by
      funext x d; simp [U, ft13ZeroLift, hij, hpi]
    have hG_eq : U.point j i = ft13ZeroInvPoint previous j i := by
      funext x d; simp [U, ft13ZeroLift, hji_ne, hnji]
    let F := generationPointFromLog (N + 1) (ft13ZeroLog previous i j) i j
    let G₀ : P9Pt → Fin 5 → JetAlgebra (N + 1) := fun y d => jetCoeffLift N (previous.point j i y d)
    let r : P9Pt → Fin 5 → ℂ := fun x d =>
      jetCoeff (N + 1) (generationPointComp (N + 1) G₀ F x d - algebraMap ℂ _ (x d)) (N + 1)
    have hG0F_rest : restriction N (generationPointComp (N + 1) G₀ F z q) =
        restriction N (algebraMap ℂ (JetAlgebra (N + 1)) (z q)) := by
      rw [ft13_generationPointComp_restriction N G₀ F (hS_open j i) (hG0_hol j i)
        (by rw [ft13_generationPointFromLog_body]; exact sec5TubeOverlap_swap hz) q,
        (restriction N).commutes]
      have hG0_r : (fun w d => restriction N (G₀ w d)) = previous.point j i :=
        funext fun w => funext fun d => (C_5_jet_lift N).1 _
      have hF_r : ∀ w ∈ S i j, ∀ d, restriction N (F w d) = previous.point i j w d := fun w hw d => by
        dsimp only [F]; rw [← hF_eq]; exact hU_rest i j w hw d
      rw [hG0_r]
      have heq_in : generationPointComp N (previous.point j i) (fun w d => restriction N (F w d)) z q =
          generationPointComp N (previous.point j i) (previous.point i j) z q := by
        unfold generationPointComp
        congr 1; funext ε; congr 2; funext s; dsimp only; rw [hF_r z hz s]
      rw [heq_in]
      exact (hPrev.2.2.2.2.2.1 i j z (hsub i j hz)).2 q
    have hG0F_top : generationPointComp (N + 1) G₀ F z q - algebraMap ℂ _ (z q) =
        r z q • highestGenerator N := jet_eq_top_smul_of_restriction_eq hG0F_rest
    have houter_law := sec5HighestPointOuterLaw_proof C_holo_osgood C_5_jet_coeff_basic
      C_6_jet_trunc_lift C_6_jet_trunc_residue C_6_jet_trunc_ring_hom N
    have hv_ana : AnalyticAt ℂ (fun y => -r (k5Transition j i y) q) (k5Transition i j z) := by
      have hr_diff : DifferentiableOn ℂ (fun x => r x q) (S i j) := by
        have hrew : (fun x => r x q) = fun x =>
            jetCoeff (N + 1) (generationPointComp (N + 1) G₀ F x q) (N + 1) -
            jetCoeff (N + 1) (algebraMap ℂ _ (x q)) (N + 1) :=
          funext fun x => jetCoeff_sub (N + 1) _ _ (N + 1)
        rw [hrew]
        refine (hG0F_hol j i q (N + 1)).sub ?_
        have h0 : (fun x : P9Pt => jetCoeff (N + 1) (algebraMap ℂ _ (x q)) (N + 1)) = fun _ => 0 :=
          funext fun x => by rw [(C_5_jet_coeff_basic (N + 1)).2.2.2.1]; simp
        rw [h0]; exact differentiableOn_const 0
      have htr_diff : DifferentiableOn ℂ (k5Transition j i) (S j i) := fun y hy =>
        (C_5_flat_charts_contact.1 j i y hy.2.1).1.differentiableWithinAt
      have hcomp_diff : DifferentiableOn ℂ (fun y => -r (k5Transition j i y) q) (S j i) :=
        (hr_diff.comp htr_diff (fun _ hy => sec5TubeOverlap_swap hy)).neg
      exact C_holo_osgood P9Pt (S j i) _ (hS_open j i) hcomp_diff _ (sec5TubeOverlap_swap hz)
    have hbody_F : stagePointJetBody (N + 1) (F z) = k5Transition i j z :=
      ft13_generationPointFromLog_body (N + 1) _ i j z
    have houter := houter_law (ft13ZeroInvPoint previous j i) G₀
      (fun y d => -r (k5Transition j i y) d) (S j i) (hS_open j i) (hinv_hol j i) (hG0_hol j i)
      (F z) (hbody_F.symm ▸ sec5TubeOverlap_swap hz)
      (fun y _ d => by
        change (G₀ y d - r (k5Transition j i y) d • highestGenerator N) - G₀ y d =
          (-r (k5Transition j i y) d) • highestGenerator N
        rw [neg_smul]; abel) q (hbody_F.symm ▸ hv_ana)
    rw [hbody_F, (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).2] at houter
    rw [hG_eq, hF_eq]
    change stagePointJetEval (N + 1) (ft13ZeroInvPoint previous j i) (F z) q = algebraMap ℂ _ (z q)
    apply sub_eq_zero.mp
    have hcalc : stagePointJetEval (N + 1) (ft13ZeroInvPoint previous j i) (F z) q -
        algebraMap ℂ _ (z q) =
        (stagePointJetEval (N + 1) (ft13ZeroInvPoint previous j i) (F z) q -
          stagePointJetEval (N + 1) G₀ (F z) q) +
        (generationPointComp (N + 1) G₀ F z q - algebraMap ℂ _ (z q)) := by
      change _ = _ + (stagePointJetEval (N + 1) G₀ (F z) q - algebraMap ℂ _ (z q))
      abel
    rw [hcalc, houter, hG0F_top, neg_smul, neg_add_cancel]
  have hinv_all : ∀ i j, ∀ z ∈ S i j, ∀ q,
      generationPointComp (N + 1) (U.point j i) (U.point i j) z q = algebraMap ℂ _ (z q) := by
    intro i j z hz q
    by_cases hij : i = j
    · subst hij
      have hdiag : U.point i i = fun x d => algebraMap ℂ (JetAlgebra (N + 1)) (x d) := by
        funext x d; simp [U, ft13ZeroLift]
      rw [hdiag, ft13_generationPointComp_id_left]
    · by_cases hpi : P.independent i j
      · exact hinv_ind i j hij hpi z hz q
      · have hpj : P.independent j i := (hP.2.2.1 i j hij).not.mp hpi |> not_not.mp
        have hji_ne : j ≠ i := Ne.symm hij
        have hFG_rest : ∀ d, restriction N (generationPointComp (N + 1) (U.point j i) (U.point i j) z d) =
            restriction N (algebraMap ℂ (JetAlgebra (N + 1)) (z d)) := by
          intro d
          rw [ft13_generationPointComp_restriction N (U.point j i) (U.point i j) (hS_open j i)
            (hU_hol j i) (hU_body i j z hz ▸ sec5TubeOverlap_swap hz) d, (restriction N).commutes]
          have h1 : generationPointComp N (fun w s => restriction N (U.point j i w s))
              (fun w s => restriction N (U.point i j w s)) z d =
              generationPointComp N (previous.point j i) (fun w s => restriction N (U.point i j w s)) z d := by
            refine ft13_generationPointComp_congr_outer N _ _ _ (hS_open j i) ?_ ?_ ?_ ?_ d
            · intro s k
              have hrew : (fun w => jetCoeff N (restriction N (U.point j i w s)) k) =
                  fun w => if k ≤ N then jetCoeff (N + 1) (U.point j i w s) k else 0 :=
                funext fun w => C_5_jet_coeff_truncate N (N + 1) (Nat.le_succ N) _ k
              rw [hrew]; by_cases hk : k ≤ N
              · simp only [hk, ↓reduceIte]; exact hU_hol j i s k
              · simp only [hk, ↓reduceIte]; exact differentiableOn_const 0
            · intro s k; exact (hPrev.2.2.2.2.1 j i s k).mono (hsub j i)
            · have hbd : stagePointJetBody N (fun s => restriction N (U.point i j z s)) =
                  k5Transition i j z := by
                funext s; change residue N (restriction N (U.point i j z s)) = _
                rw [residue_restriction N]; exact congrFun (hU_body i j z hz) s
              rw [hbd]; exact sec5TubeOverlap_swap hz
            · intro w hw s; exact hU_rest j i w hw s
          rw [h1]
          have h2 : generationPointComp N (previous.point j i)
              (fun w s => restriction N (U.point i j w s)) z d =
              generationPointComp N (previous.point j i) (previous.point i j) z d := by
            unfold generationPointComp; congr 1; funext ε; congr 2; funext s
            dsimp only; rw [hU_rest i j z hz s]
          rw [h2]
          exact (hPrev.2.2.2.2.2.1 i j z (hsub i j hz)).2 d
        let e : P9Pt := fun d =>
          jetCoeff (N + 1) (generationPointComp (N + 1) (U.point j i) (U.point i j) z d -
            algebraMap ℂ _ (z d)) (N + 1)
        have hFG_diff : ∀ d, generationPointComp (N + 1) (U.point j i) (U.point i j) z d -
            algebraMap ℂ _ (z d) = e d • highestGenerator N :=
          fun d => jet_eq_top_smul_of_restriction_eq (hFG_rest d)
        have hinput := sec5HighestPointInputLaw_proof C_holo_osgood C_5_jet_coeff_basic
          C_6_jet_multivariate_comp_inner C_6_jet_trunc_lift C_6_jet_trunc_residue
          C_6_jet_trunc_truncate C_6_jet_trunc_ring_hom C_6_jet_trunc_eq_iff_congruent N
        have hbody_FG : stagePointJetBody (N + 1) (generationPointComp (N + 1) (U.point j i) (U.point i j) z) = z := by
          rw [ft13_generationPointComp_body, hU_body i j z hz,
            hU_body j i _ (sec5TubeOverlap_swap hz), (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).2]
        have hleft_eq : ∀ d, generationPointComp (N + 1) (U.point i j)
            (generationPointComp (N + 1) (U.point j i) (U.point i j)) z d = U.point i j z d := by
          intro d
          rw [ft13_generationPointComp_assoc (N + 1) (U.point i j) (U.point j i) (U.point i j)
            (hS_open i j) (hS_open j i) (hS_open i j) (hU_hol i j) (hU_hol j i) (hU_hol i j)
            hz (hU_body i j z hz ▸ sec5TubeOverlap_swap hz)
            (by rw [hU_body i j z hz, hU_body j i _ (sec5TubeOverlap_swap hz),
              (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).2]; exact hz) d]
          have hcongr := ft13_generationPointComp_congr_outer (N + 1)
            (generationPointComp (N + 1) (U.point i j) (U.point j i))
            (fun y s => algebraMap ℂ _ (y s)) (U.point i j) (hS_open j i)
            (fun s => ft13_generationPointComp_hol (N + 1) (U.point i j) (U.point j i)
              (hS_open j i) (hS_open i j) (hU_hol j i) (hU_hol i j)
              (fun y hy => hU_body j i y hy ▸ sec5TubeOverlap_swap hy) s)
            (fun s k => by
              have hrew : (fun y : P9Pt => jetCoeff (N + 1) (algebraMap ℂ _ (y s)) k) =
                  fun y => if k = 0 then y s else 0 :=
                funext fun y => (C_5_jet_coeff_basic (N + 1)).2.2.2.1 _ k
              rw [hrew]; by_cases hk : k = 0
              · simp only [hk, ↓reduceIte]; exact (differentiable_apply s).differentiableOn
              · simp only [hk, ↓reduceIte]; exact differentiableOn_const 0)
            (hU_body i j z hz ▸ sec5TubeOverlap_swap hz)
            (fun y hy s => hinv_ind j i hji_ne hpj y hy s) d
          rw [hcongr, ft13_generationPointComp_id_left]
        have hderiv_zero : fderiv ℂ (k5Transition i j) z e = 0 := by
          funext d
          have hin := hinput (U.point i j) (S i j) (hS_open i j) (hU_hol i j)
            (generationPointComp (N + 1) (U.point j i) (U.point i j) z)
            (fun s => algebraMap ℂ _ (z s)) e (hbody_FG.symm ▸ hz) hFG_diff d
          have hright : stagePointJetEval (N + 1) (U.point i j) (fun s => algebraMap ℂ _ (z s)) d =
              U.point i j z d :=
            congrFun (contactPointEval_constant C_5_jet_coeff_basic C_6_jet_trunc_lift (N + 1)
              (U.point i j) z) d
          change generationPointComp (N + 1) (U.point i j)
            (generationPointComp (N + 1) (U.point j i) (U.point i j)) z d -
            stagePointJetEval (N + 1) (U.point i j) (fun s => algebraMap ℂ _ (z s)) d = _ at hin
          rw [hleft_eq d, hright, sub_self, hbody_FG] at hin
          have hrow : (fun y => residue (N + 1) (U.point i j y d)) =ᶠ[𝓝 z]
              fun y => k5Transition i j y d := by
            filter_upwards [(hS_open i j).mem_nhds hz] with y hy
            exact congrFun (hU_body i j y hy) d
          rw [hrow.fderiv_eq (𝕜 := ℂ),
            fderiv_apply (C_5_flat_charts_contact.1 i j z hz.2.1).1] at hin
          have htop := congrArg (fun a => jetCoeff (N + 1) a (N + 1)) hin
          have h1 : jetCoeff (N + 1) (highestGenerator N) (N + 1) = 1 := by
            simpa [highestGenerator] using (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) (N + 1) le_rfl
          rw [(C_5_jet_coeff_basic (N + 1)).2.1, h1, mul_one] at htop
          simpa [jetCoeff] using htop.symm
        have he_zero : e = 0 := by
          have hcomp_id : (k5Transition j i ∘ k5Transition i j) =ᶠ[𝓝 z] fun x => x := by
            filter_upwards [(hS_open i j).mem_nhds hz] with y hy
            exact (C_5_flat_charts_cocycle.2.1 i j y hy.2.1).2
          have hd1 := (C_5_flat_charts_contact.1 i j z hz.2.1).1.hasFDerivAt
          have hd2 := (C_5_flat_charts_contact.1 j i (k5Transition i j z)
            (C_5_flat_charts_cocycle.2.1 i j z hz.2.1).1).1.hasFDerivAt
          have hchain := (hd2.comp z hd1).fderiv
          rw [hcomp_id.fderiv_eq (𝕜 := ℂ), fderiv_fun_id] at hchain
          have hact := congrArg (fun L : P9Pt →L[ℂ] P9Pt => L e) hchain.symm
          simpa [hderiv_zero] using hact.symm
        have h0 := hFG_diff q
        rw [he_zero, Pi.zero_apply, zero_smul] at h0
        exact sub_eq_zero.mp h0
  have hU_ind : ∀ i j, P.independent i j → ∀ z ∈ S i j, ∀ q,
      U.point i j z q = generationPointFromLog (N + 1) (U.logCoeff i j) i j z q := by
    intro i j hpi z hz q
    by_cases hij : i = j
    · subst hij
      have hdiag : ∀ w ∈ S i i, ∀ d,
          generationPointFromLog N (previous.logCoeff i i) i i w d = algebraMap ℂ _ (w d) :=
        fun w hw d => (hInd i i hpi w (hsub i i hw) d).symm.trans
          ((hPrev.2.2.1 i).2 w ((hPrev.2.1 i i).2 (hsub i i hw)) d)
      have hlog0 : ∀ t, 1 ≤ t → t ≤ N → ∀ w ∈ S i i, previous.logCoeff i i t w = 0 :=
        diagonal_logCoeff_zero (hS_open i i) hdiag
      have hUlog0 : ∀ k, 1 ≤ k → k ≤ N + 1 → ∀ w ∈ S i i, U.logCoeff i i k w = 0 := by
        intro k hk1 _ w hw
        dsimp only [U, ft13ZeroLift, ft13ZeroLog]
        by_cases hkN : k ≤ N
        · simp only [hkN, ↓reduceIte]; exact hlog0 k hk1 hkN w hw
        · simp only [hkN, ↓reduceIte]; rfl
      have hact0 : ∀ f w, w ∈ S i i → generationLogAction (N + 1) (U.logCoeff i i) f w = 0 := by
        intro f w hw
        unfold generationLogAction
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : 1 ≤ k + 1 := by omega
        have hkN : k + 1 ≤ N + 1 := Finset.mem_range.mp hk
        have hgerm : U.logCoeff i i (k + 1) =ᶠ[𝓝 w] 0 := by
          filter_upwards [(hS_open i i).mem_nhds hw] with y hy
          exact hUlog0 (k + 1) hk1 hkN y hy
        have hdf : fderiv ℂ (U.logCoeff i i (k + 1)) w = 0 := by
          rw [hgerm.fderiv_eq (𝕜 := ℂ)]; exact fderiv_const_apply (0 : ℂ)
        apply Finset.sum_eq_zero
        intro l _
        simp [p9ContactField, p9D, hgerm.self_of_nhds, hdf]
      have hUpt : U.point i i z q = algebraMap ℂ (JetAlgebra (N + 1)) (z q) := by
        simp [U, ft13ZeroLift]
      rw [hUpt]
      symm
      unfold generationPointFromLog
      rw [(C_5_flat_charts_cocycle.1 i z).2.1, Finset.sum_eq_single 0]
      · simp
      · intro m _ hm
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        rw [Function.iterate_succ_apply', hact0 _ z hz, mul_zero]
      · simp
    · simp [U, ft13ZeroLift, hij, hpi]
  have htriple_hi : ∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k → ∀ q,
      generationPointComp (N + 1) (U.point j k) (U.point i j) x q - U.point i k x q =
        sec5TrialTripleDisplacement N U i j k x q • highestGenerator N := by
    intro i j k x hx_ij hx_ik hx_jk q
    apply jet_eq_top_smul_of_restriction_eq
    rw [ft13_generationPointComp_restriction N (U.point j k) (U.point i j) (hS_open j k)
      (hU_hol j k) (hU_body i j x hx_ij ▸ hx_jk) q, hU_rest i k x hx_ik q]
    have h1 : generationPointComp N (fun w s => restriction N (U.point j k w s))
        (fun w s => restriction N (U.point i j w s)) x q =
        generationPointComp N (previous.point j k)
          (fun w s => restriction N (U.point i j w s)) x q := by
      refine ft13_generationPointComp_congr_outer N _ _ _ (hS_open j k) ?_ ?_ ?_ ?_ q
      · intro s m
        have hrew : (fun w => jetCoeff N (restriction N (U.point j k w s)) m) =
            fun w => if m ≤ N then jetCoeff (N + 1) (U.point j k w s) m else 0 :=
          funext fun w => C_5_jet_coeff_truncate N (N + 1) (Nat.le_succ N) _ m
        rw [hrew]; by_cases hm : m ≤ N
        · simp only [hm, ↓reduceIte]; exact hU_hol j k s m
        · simp only [hm, ↓reduceIte]; exact differentiableOn_const 0
      · intro s m; exact (hPrev.2.2.2.2.1 j k s m).mono (hsub j k)
      · have hbd : stagePointJetBody N (fun s => restriction N (U.point i j x s)) =
            k5Transition i j x := by
          funext s; change residue N (restriction N (U.point i j x s)) = _
          rw [residue_restriction N]; exact congrFun (hU_body i j x hx_ij) s
        rw [hbd]; exact hx_jk
      · intro w hw s; exact hU_rest j k w hw s
    rw [h1]
    have h2 : generationPointComp N (previous.point j k)
        (fun w s => restriction N (U.point i j w s)) x q =
        generationPointComp N (previous.point j k) (previous.point i j) x q := by
      unfold generationPointComp; congr 1; funext ε; congr 2; funext s
      dsimp only; rw [hU_rest i j x hx_ij s]
    rw [h2]
    exact (hPrev.2.2.2.2.2.2 i j k x (hsub i j hx_ij)
      (show stagePointJetBody N (previous.point i j x) ∈ previous.overlap j k from
        hPrev_body i j x hx_ij ▸ hsub j k hx_jk)).2 q
  exact ⟨hU_hol, hU_rest, hU_body, hinv_all, hU_ind, htriple_hi⟩

private theorem ft13_zeroLift_cocycle [FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle] [FT13ZeroLiftBaseHyp T_5_flat_charts_contact] [FT13ZeroLiftBaseHyp T_5_ideal_calculus] [FT13ZeroLiftBaseHyp T_5_jet_coeff_basic] [FT13ZeroLiftBaseHyp T_5_jet_coeff_truncate] [FT13ZeroLiftBaseHyp T_5_jet_lift] [FT13ZeroLiftBaseHyp T_6_amp_coeff_spatial_deriv] [FT13ZeroLiftBaseHyp T_6_jet_coeff_trunc_formula] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_inner] [FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_vec] [FT13ZeroLiftBaseHyp T_6_jet_trunc_eq_iff_congruent] [FT13ZeroLiftBaseHyp T_6_jet_trunc_lift] [FT13ZeroLiftBaseHyp T_6_jet_trunc_residue] [FT13ZeroLiftBaseHyp T_6_jet_trunc_ring_hom] [FT13ZeroLiftBaseHyp T_6_jet_trunc_truncate] [FT13ZeroLiftBaseHyp T_holo_osgood] [FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1] {N : ℕ} {P : GenerationPresentation}
    (hP : IsGenerationPresentation P) {previous : GenerationStage N}
    (hPrev : IsFiniteContactStage previous)
    (hInd : ∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q)
    (hGauge : ∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i))
    {δ R : ℝ} (hsub : ∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j)
    (i j k l : K5Chart) {x : P9Pt}
    (hx_ij : x ∈ sec5TubeOverlap δ R i j) (hx_ik : x ∈ sec5TubeOverlap δ R i k)
    (hx_il : x ∈ sec5TubeOverlap δ R i l)
    (hy_jk : k5Transition i j x ∈ sec5TubeOverlap δ R j k)
    (hy_jl : k5Transition i j x ∈ sec5TubeOverlap δ R j l)
    (hw_kl : k5Transition i k x ∈ sec5TubeOverlap δ R k l) :
    let U := ft13ZeroLift P previous
    let D := sec5TrialTripleHamiltonian N U
    D j k l (k5Transition i l x) - D i k l (k5Transition i l x) +
      D i j l (k5Transition i l x) -
      k5Multiplier k l (k5Transition i k x) * D i j k (k5Transition i k x) = 0 := by
  intro U D
  obtain ⟨hU_hol, _, hU_body, _, _, htriple_hi⟩ :=
    ft13_zeroLift_props hP hPrev hInd hGauge hsub
  let S := sec5TubeOverlap δ R
  have hS_open : ∀ a b, IsOpen (S a b) := fun a b =>
    sec5TubeOverlap_open C_5_flat_charts_contact δ R a b
  let y := k5Transition i j x
  let w := k5Transition i k x
  let z := k5Transition i l x
  have hyk : k5Transition j k y = w :=
    (C_5_flat_charts_cocycle.2.2.1 i j k x hx_ij.2.1 hy_jk.2.1).2.1
  have hyl : k5Transition j l y = z :=
    (C_5_flat_charts_cocycle.2.2.1 i j l x hx_ij.2.1 hy_jl.2.1).2.1
  have hwl : k5Transition k l w = z :=
    (C_5_flat_charts_cocycle.2.2.1 i k l x hx_ik.2.1 hw_kl.2.1).2.1
  have hassoc : ∀ q, generationPointComp (N + 1) (U.point k l)
      (generationPointComp (N + 1) (U.point j k) (U.point i j)) x q =
      generationPointComp (N + 1) (generationPointComp (N + 1) (U.point k l) (U.point j k))
        (U.point i j) x q := fun q =>
    ft13_generationPointComp_assoc (N + 1) (U.point k l) (U.point j k) (U.point i j)
      (hS_open i j) (hS_open j k) (hS_open k l) (hU_hol i j) (hU_hol j k) (hU_hol k l)
      hx_ij (hU_body i j x hx_ij ▸ hy_jk)
      (by rw [hU_body i j x hx_ij, hU_body j k y hy_jk, hyk]; exact hw_kl) q
  let V_jkl := sec5TrialTripleDisplacement N U j k l y
  let V_ijl := sec5TrialTripleDisplacement N U i j l x
  let V_ikl := sec5TrialTripleDisplacement N U i k l x
  let V_ijk := sec5TrialTripleDisplacement N U i j k x
  have hinput := sec5HighestPointInputLaw_proof C_holo_osgood C_5_jet_coeff_basic
    C_6_jet_multivariate_comp_inner C_6_jet_trunc_lift C_6_jet_trunc_residue
    C_6_jet_trunc_truncate C_6_jet_trunc_ring_hom C_6_jet_trunc_eq_iff_congruent N
  have houter := sec5HighestPointOuterLaw_proof C_holo_osgood C_5_jet_coeff_basic
    C_6_jet_trunc_lift C_6_jet_trunc_residue C_6_jet_trunc_ring_hom N
  have hbody_comp : stagePointJetBody (N + 1) (generationPointComp (N + 1) (U.point j k) (U.point i j) x) = w := by
    rw [ft13_generationPointComp_body, hU_body i j x hx_ij, hU_body j k y hy_jk, hyk]
  let W_jkl : Set P9Pt := S j k ∩ S j l ∩ (k5Transition j k) ⁻¹' (S k l)
  have hW_open : IsOpen W_jkl := by
    have hcont : ContinuousOn (k5Transition j k) (S j k) := fun p hp =>
      (C_5_flat_charts_contact.1 j k p hp.2.1).1.continuousAt.continuousWithinAt
    have h1 : IsOpen (S j k ∩ (k5Transition j k) ⁻¹' (S k l)) :=
      hcont.isOpen_inter_preimage (hS_open j k) (hS_open k l)
    have heq : W_jkl = (S j k ∩ (k5Transition j k) ⁻¹' (S k l)) ∩ S j l := by
      ext p; simp only [W_jkl, Set.mem_inter_iff, Set.mem_preimage]; tauto
    rw [heq]
    exact h1.inter (hS_open j l)
  have hyW : y ∈ W_jkl := ⟨⟨hy_jk, hy_jl⟩, by change k5Transition j k y ∈ S k l; rw [hyk]; exact hw_kl⟩
  have hUkl_jk_hol : ∀ q, JetHolomorphicOn (N + 1)
      (fun p => generationPointComp (N + 1) (U.point k l) (U.point j k) p q) W_jkl :=
    fun q => ft13_generationPointComp_hol (N + 1) (U.point k l) (U.point j k) hW_open (hS_open k l)
      (fun d m => (hU_hol j k d m).mono (Set.inter_subset_left.trans Set.inter_subset_left))
      (hU_hol k l)
      (fun p hp => by rw [hU_body j k p hp.1.1]; exact hp.2) q
  have hvec_eq : ∀ q,
      V_jkl q + V_ijl q = fderiv ℂ (k5Transition k l) w V_ijk q + V_ikl q := by
    intro q
    have hLHS_outer : stagePointJetEval (N + 1)
        (generationPointComp (N + 1) (U.point k l) (U.point j k)) (U.point i j x) q -
        stagePointJetEval (N + 1) (U.point j l) (U.point i j x) q =
        V_jkl q • highestGenerator N := by
      have hv_diff : DifferentiableOn ℂ (fun p => sec5TrialTripleDisplacement N U j k l p q) W_jkl := by
        have hrew : (fun p => sec5TrialTripleDisplacement N U j k l p q) = fun p =>
            jetCoeff (N + 1) (generationPointComp (N + 1) (U.point k l) (U.point j k) p q) (N + 1) -
            jetCoeff (N + 1) (U.point j l p q) (N + 1) :=
          funext fun p => jetCoeff_sub (N + 1) _ _ (N + 1)
        rw [hrew]
        exact (hUkl_jk_hol q (N + 1)).sub
          ((hU_hol j l q (N + 1)).mono (Set.inter_subset_left.trans Set.inter_subset_right))
      have hv_ana : AnalyticAt ℂ (fun p => sec5TrialTripleDisplacement N U j k l p q) y :=
        C_holo_osgood P9Pt W_jkl _ hW_open hv_diff y hyW
      have ho := houter (generationPointComp (N + 1) (U.point k l) (U.point j k)) (U.point j l)
        (fun p => sec5TrialTripleDisplacement N U j k l p) W_jkl hW_open hUkl_jk_hol
        (fun d m => (hU_hol j l d m).mono (Set.inter_subset_left.trans Set.inter_subset_right))
        (U.point i j x) (hU_body i j x hx_ij ▸ hyW)
        (fun p hp d => htriple_hi j k l p hp.1.1 hp.1.2 hp.2 d) q
        (hU_body i j x hx_ij ▸ hv_ana)
      rw [hU_body i j x hx_ij] at ho
      exact ho
    have hRHS_inner : stagePointJetEval (N + 1) (U.point k l)
        (generationPointComp (N + 1) (U.point j k) (U.point i j) x) q -
        stagePointJetEval (N + 1) (U.point k l) (U.point i k x) q =
        fderiv ℂ (k5Transition k l) w V_ijk q • highestGenerator N := by
      have hin := hinput (U.point k l) (S k l) (hS_open k l) (hU_hol k l)
        (generationPointComp (N + 1) (U.point j k) (U.point i j) x) (U.point i k x) V_ijk
        (hbody_comp.symm ▸ hw_kl) (htriple_hi i j k x hx_ij hx_ik hy_jk) q
      have hrow : (fun p => residue (N + 1) (U.point k l p q)) =ᶠ[𝓝 w]
          fun p => k5Transition k l p q := by
        filter_upwards [(hS_open k l).mem_nhds hw_kl] with p hp
        exact congrFun (hU_body k l p hp) q
      rw [hbody_comp, hrow.fderiv_eq (𝕜 := ℂ),
        fderiv_apply (C_5_flat_charts_contact.1 k l w hw_kl.2.1).1] at hin
      exact hin
    have hLHS : generationPointComp (N + 1) (generationPointComp (N + 1) (U.point k l) (U.point j k))
        (U.point i j) x q - U.point i l x q = (V_jkl q + V_ijl q) • highestGenerator N := by
      have hsplit : generationPointComp (N + 1) (generationPointComp (N + 1) (U.point k l) (U.point j k))
          (U.point i j) x q - U.point i l x q =
          (stagePointJetEval (N + 1) (generationPointComp (N + 1) (U.point k l) (U.point j k))
            (U.point i j x) q - stagePointJetEval (N + 1) (U.point j l) (U.point i j x) q) +
          (generationPointComp (N + 1) (U.point j l) (U.point i j) x q - U.point i l x q) := by
        change generationPointComp (N + 1) (generationPointComp (N + 1) (U.point k l) (U.point j k))
            (U.point i j) x q - U.point i l x q =
          (generationPointComp (N + 1) (generationPointComp (N + 1) (U.point k l) (U.point j k))
            (U.point i j) x q - generationPointComp (N + 1) (U.point j l) (U.point i j) x q) +
          (generationPointComp (N + 1) (U.point j l) (U.point i j) x q - U.point i l x q)
        abel
      rw [hsplit, hLHS_outer, htriple_hi i j l x hx_ij hx_il hy_jl q, add_smul]
    have hRHS : generationPointComp (N + 1) (U.point k l)
        (generationPointComp (N + 1) (U.point j k) (U.point i j)) x q - U.point i l x q =
        (fderiv ℂ (k5Transition k l) w V_ijk q + V_ikl q) • highestGenerator N := by
      have hsplit : generationPointComp (N + 1) (U.point k l)
          (generationPointComp (N + 1) (U.point j k) (U.point i j)) x q - U.point i l x q =
          (stagePointJetEval (N + 1) (U.point k l)
            (generationPointComp (N + 1) (U.point j k) (U.point i j) x) q -
            stagePointJetEval (N + 1) (U.point k l) (U.point i k x) q) +
          (generationPointComp (N + 1) (U.point k l) (U.point i k) x q - U.point i l x q) := by
        change generationPointComp (N + 1) (U.point k l)
            (generationPointComp (N + 1) (U.point j k) (U.point i j)) x q - U.point i l x q =
          (generationPointComp (N + 1) (U.point k l)
            (generationPointComp (N + 1) (U.point j k) (U.point i j)) x q -
            generationPointComp (N + 1) (U.point k l) (U.point i k) x q) +
          (generationPointComp (N + 1) (U.point k l) (U.point i k) x q - U.point i l x q)
        abel
      rw [hsplit, hRHS_inner, htriple_hi i k l x hx_ik hx_il hw_kl q, add_smul]
    have hEq : (V_jkl q + V_ijl q) • highestGenerator N =
        (fderiv ℂ (k5Transition k l) w V_ijk q + V_ikl q) • highestGenerator N := by
      rw [← hLHS, ← hRHS, hassoc q]
    have h1 : jetCoeff (N + 1) (highestGenerator N) (N + 1) = 1 := by
      simpa [highestGenerator] using (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) (N + 1) le_rfl
    have htop := congrArg (fun a => jetCoeff (N + 1) a (N + 1)) hEq
    simpa only [(C_5_jet_coeff_basic (N + 1)).2.1, h1, mul_one] using htop
  have hD_jkl : D j k l z = -k5Alpha z V_jkl := by
    simp only [D, sec5TrialTripleHamiltonian, V_jkl, ← hyl,
      (C_5_flat_charts_cocycle.2.1 j l y hy_jl.2.1).2]
  have hD_ikl : D i k l z = -k5Alpha z V_ikl := by
    simp only [D, sec5TrialTripleHamiltonian, V_ikl, z,
      (C_5_flat_charts_cocycle.2.1 i l x hx_il.2.1).2]
  have hD_ijl : D i j l z = -k5Alpha z V_ijl := by
    simp only [D, sec5TrialTripleHamiltonian, V_ijl, z,
      (C_5_flat_charts_cocycle.2.1 i l x hx_il.2.1).2]
  have hD_ijk : D i j k w = -k5Alpha w V_ijk := by
    simp only [D, sec5TrialTripleHamiltonian, V_ijk, w,
      (C_5_flat_charts_cocycle.2.1 i k x hx_ik.2.1).2]
  have hcontact : k5Alpha z (fderiv ℂ (k5Transition k l) w V_ijk) =
      k5Multiplier k l w * k5Alpha w V_ijk := by
    rw [← hwl]
    exact (C_5_flat_charts_contact.1 k l w hw_kl.2.1).2 V_ijk
  have hsum : k5Alpha z V_jkl + k5Alpha z V_ijl =
      k5Alpha z (fderiv ℂ (k5Transition k l) w V_ijk) + k5Alpha z V_ikl := by
    have h0 := hvec_eq 0
    have h1 := hvec_eq 1
    have h4 := hvec_eq 4
    unfold k5Alpha
    linear_combination h0 + z 2 * h1 + z 3 * h4
  change D j k l z - D i k l z + D i j l z - k5Multiplier k l w * D i j k w = 0
  rw [hD_jkl, hD_ikl, hD_ijl, hD_ijk]
  linear_combination -hsum - hcontact

@[expose] public section

theorem S_5_ft13_zero_lift_base_v1_v1
    (h_2 : T_5_flat_charts_cocycle)
    (h_3 : T_5_flat_charts_contact)
    (h_4 : T_5_ideal_calculus)
    (h_5 : T_5_jet_coeff_basic)
    (h_6 : T_5_jet_coeff_truncate)
    (h_7 : T_5_jet_lift)
    (h_8 : T_6_amp_coeff_spatial_deriv)
    (h_9 : T_6_jet_coeff_trunc_formula)
    (h_10 : T_6_jet_multivariate_comp_inner)
    (h_11 : T_6_jet_multivariate_comp_vec)
    (h_12 : T_6_jet_trunc_eq_iff_congruent)
    (h_13 : T_6_jet_trunc_lift)
    (h_14 : T_6_jet_trunc_residue)
    (h_15 : T_6_jet_trunc_ring_hom)
    (h_16 : T_6_jet_trunc_truncate)
    (h_17 : T_holo_osgood)
    (h_18 : T_5_ft13_repair_gluing_v1) :
    T_5_ft13_zero_lift_base_v1 := by
  have : FT13ZeroLiftBaseHyp T_5_flat_charts_cocycle := ⟨h_2⟩
  have : FT13ZeroLiftBaseHyp T_5_flat_charts_contact := ⟨h_3⟩
  have : FT13ZeroLiftBaseHyp T_5_ideal_calculus := ⟨h_4⟩
  have : FT13ZeroLiftBaseHyp T_5_jet_coeff_basic := ⟨h_5⟩
  have : FT13ZeroLiftBaseHyp T_5_jet_coeff_truncate := ⟨h_6⟩
  have : FT13ZeroLiftBaseHyp T_5_jet_lift := ⟨h_7⟩
  have : FT13ZeroLiftBaseHyp T_6_amp_coeff_spatial_deriv := ⟨h_8⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_coeff_trunc_formula := ⟨h_9⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_inner := ⟨h_10⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_multivariate_comp_vec := ⟨h_11⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_trunc_eq_iff_congruent := ⟨h_12⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_trunc_lift := ⟨h_13⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_trunc_residue := ⟨h_14⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_trunc_ring_hom := ⟨h_15⟩
  have : FT13ZeroLiftBaseHyp T_6_jet_trunc_truncate := ⟨h_16⟩
  have : FT13ZeroLiftBaseHyp T_holo_osgood := ⟨h_17⟩
  have : FT13ZeroLiftBaseHyp T_5_ft13_repair_gluing_v1 := ⟨h_18⟩
  exact ⟨
    ft13_tube_of_finiteContactStage,
    ft13_generationPointComp_body,
    ft13_generationPointFromLog_body,
    ft13_stagePointJetBody_eq,
    ft13_generationPointFromLog_hol,
    ft13_generationPointComp_hol,
    ft13_zeroLift_props,
    ft13_zeroLift_cocycle⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
