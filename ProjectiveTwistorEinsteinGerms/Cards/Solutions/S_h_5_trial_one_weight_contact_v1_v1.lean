module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_one_weight_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_repair_coboundary_target_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_actual_fixed_lift_scalar_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set FixedTangent MvPolynomial Metric
open scoped Topology NNReal BigOperators

private class FT13CACHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_flat_charts_cocycle [FT13CACHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13CACHyp.out (P := T_5_flat_charts_cocycle)
private abbrev C_5_flat_charts_contact [FT13CACHyp T_5_flat_charts_contact] : T_5_flat_charts_contact := FT13CACHyp.out (P := T_5_flat_charts_contact)
private abbrev C_5_ideal_calculus [FT13CACHyp T_5_ideal_calculus] : T_5_ideal_calculus := FT13CACHyp.out (P := T_5_ideal_calculus)

private theorem mg_k5Transition_2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl


private theorem mg_k5Transition_4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl


private theorem mg_tube_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂) :
    k5Tube δ₁ r₁ ⊆ k5Tube δ₂ r₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hr, hz.2.2.2.2.trans_le hr⟩


private theorem mg_overlap_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ r₁ i j ⊆ supplementTubeOverlap δ₂ r₂ i j := fun _ hz =>
  ⟨mg_tube_sub hδ hr hz.1, hz.2.1, mg_tube_sub hδ hr hz.2.2⟩


private theorem mg_annulus_of_overlap {δ r : ℝ} (hr : 1 < r) (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ supplementTubeOverlap δ r i j) :
    (i.2 ≠ j.2 → r⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → r⁻¹ < ‖z 4‖) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ⟨fun h2 => ?_, fun h1 => ?_⟩
  · have hinv : ‖(z 2)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.1
      rw [mg_k5Transition_2] at h
      simpa [h2] using h
    have hz2 : 0 < ‖z 2‖ := norm_pos_iff.mpr (hz.2.1.2 h2)
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz2] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]
    linarith
  · have hinv : ‖(z 4)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.2
      rw [mg_k5Transition_4] at h
      simpa [h1] using h
    have hz4 : 0 < ‖z 4‖ := norm_pos_iff.mpr (hz.2.1.1 h1)
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz4] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]
    linarith


private theorem mg_tube_of_finiteContactStage [FT13CACHyp T_5_flat_charts_cocycle] {N : ℕ} {C : GenerationStage N}
    (hC : IsFiniteContactStage C) :
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      (∀ i, k5Tube δ R ⊆ C.chart i) ∧
      (∀ i j, supplementTubeOverlap δ R i j ⊆ C.overlap i j) := by
  obtain ⟨⟨δ₀, R₀, hδ₀, hR₀, hchart⟩, hov_open, _, hsky_ov, _, _, _⟩ := hC
  let R : ℝ := (1 + R₀) / 2
  have hR1 : 1 < R := by dsimp [R]; linarith
  have hRR₀ : R < R₀ := by dsimp [R]; linarith
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hpair_eps : ∀ i j : K5Chart, ∃ ε : ℝ, 0 < ε ∧
      supplementTubeOverlap ε R i j ⊆ C.overlap i j := by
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
    have hK_sub_ball : K ⊆ closedBall (0 : P9Pt) R := by
      intro z hz
      rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hR0.le).mpr fun d => ?_
      fin_cases d
      · simp [hz.1, hR0.le]
      · simp [hz.2.1, hR0.le]
      · exact hz.2.2.2.1
      · simp [hz.2.2.1, hR0.le]
      · exact hz.2.2.2.2.1
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : P9Pt) R).of_isClosed_subset hK_closed hK_sub_ball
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
        rw [mg_k5Transition_2]
        by_cases h : i.2 = j.2
        · simp only [h, ↓reduceIte]; exact hz.2.2.2.1.trans_lt hRR₀
        · simp only [h, ↓reduceIte, norm_inv]
          have hinv : ‖z 2‖⁻¹ ≤ R := by
            simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hR0) (hz.2.2.2.2.2.1 h)
          exact hinv.trans_lt hRR₀
      have htz4 : ‖k5Transition i j z 4‖ < R₀ := by
        rw [mg_k5Transition_4]
        by_cases h : i.1 = j.1
        · simp only [h, ↓reduceIte]; exact hz.2.2.2.2.1.trans_lt hRR₀
        · simp only [h, ↓reduceIte, norm_inv]
          have hinv : ‖z 4‖⁻¹ ≤ R := by
            simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hR0) (hz.2.2.2.2.2.2 h)
          exact hinv.trans_lt hRR₀
      exact hsky_ov i j z (hchart i hz_tube) hz_sky hz_ov
        (hchart j ⟨by simp [htz_sky.1, hδ₀], by simp [htz_sky.2.1, hδ₀], by simp [htz_sky.2.2, hδ₀],
          htz2, htz4⟩)
    obtain ⟨ρ, hρ, hthick⟩ := hK_compact.exists_thickening_subset_open (hov_open i j).1 hK_sub_ov
    refine ⟨ρ, hρ, fun x hx => hthick ?_⟩
    let z : P9Pt := ![0, 0, x 2, 0, x 4]
    have hzK : z ∈ K := by
      have hann := mg_annulus_of_overlap hR1 i j hx
      exact ⟨rfl, rfl, rfl, hx.1.2.2.2.1.le, hx.1.2.2.2.2.le,
        fun h => (hann.1 h).le, fun h => (hann.2 h).le⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨z, hzK, ?_⟩
    rw [dist_eq_norm]
    refine (pi_norm_lt_iff hρ).2 fun d => ?_
    fin_cases d
    · simpa [z] using hx.1.1
    · simpa [z] using hx.1.2.1
    · simp [z, hρ]
    · simpa [z] using hx.1.2.2.1
    · simp [z, hρ]
  choose ε_fn hε_pos hε_sub using hpair_eps
  let S_vals : Finset ℝ := Finset.univ.image (fun p : K5Chart × K5Chart => ε_fn p.1 p.2)
  have hS_ne : S_vals.Nonempty := ⟨ε_fn (false, false) (false, false),
    Finset.mem_image.mpr ⟨((false, false), (false, false)), Finset.mem_univ _, rfl⟩⟩
  let δ := min δ₀ (S_vals.min' hS_ne)
  have hmin_pos : 0 < S_vals.min' hS_ne := by
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    exact hε_pos p.1 p.2
  have hδ_pos : 0 < δ := lt_min hδ₀ hmin_pos
  refine ⟨δ, R, hδ_pos, hR1, fun i => (mg_tube_sub (min_le_left _ _) hRR₀.le).trans (hchart i),
    fun i j => ?_⟩
  have hle : δ ≤ ε_fn i j := (min_le_right _ _).trans
    (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  exact (mg_overlap_sub hle le_rfl i j).trans (hε_sub i j)


private abbrev C_5_1_repair_coboundary_target_germ [FT13CACHyp T_5_1_repair_coboundary_target_germ] : T_5_1_repair_coboundary_target_germ := FT13CACHyp.out (P := T_5_1_repair_coboundary_target_germ)
private theorem sec5Repair_coboundary_target_germ [FT13CACHyp T_5_1_repair_coboundary_target_germ]
    (_flat : T_5_flat_charts_contact) (_atlas : T_5_flat_charts_cocycle)
    (S : K5Chart → K5Chart → Set P9Pt) (op : ∀ i j, IsOpen (S i j))
    (regular : ∀ i j, S i j ⊆ k5Overlap i j)
    (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (pointLaw : ∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let w := k5Transition i k x
      let y := k5Transition i j x
      b j k w + k5Multiplier j k y * b i j y - b i k w = h i j k w)
    (i j k : K5Chart) (x : P9Pt) (ij : x ∈ S i j) (ik : x ∈ S i k)
    (jk : k5Transition i j x ∈ S j k) (ki : k5Transition i k x ∈ S k i) :
    (fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 (k5Transition i k x)]
      h i j k :=
  C_5_1_repair_coboundary_target_germ S op regular h b pointLaw i j k x ij ik jk ki
private theorem sec5RepairFromCochain_point_shift
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (d : Fin 5) :
    (sec5RepairFromCochain n P C b).point i j x d - C.point i j x d =
      p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n := by
  change C.point i j x d + _ - C.point i j x d = _
  abel
private theorem sec5RepairFromCochain_point_restriction
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (d : Fin 5) :
    restriction n ((sec5RepairFromCochain n P C b).point i j x d) =
      restriction n (C.point i j x d) := by
  change restriction n (C.point i j x d +
    p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n) = _
  rw [map_add, map_smul, highestGenerator, map_pow, restriction_parameter, parameter_pow_succ,
    smul_zero, add_zero]
private theorem contactVector_zero (x : P9Pt) : p81ContactVector (fun _ => 0) x = 0 := by
  funext d
  match d with
  | 0 => simp [p81ContactVector, p9D]
  | 1 => simp [p81ContactVector, p9D]
  | 2 => simp [p81ContactVector, p9D]
  | 3 => simp [p81ContactVector, p9D]
  | 4 => simp [p81ContactVector, p9D]
private theorem contactVector_congr_germ {x : P9Pt} {f g : P9Pt → ℂ} (same : f =ᶠ[𝓝 x] g) :
    p81ContactVector f x = p81ContactVector g x := by
  have value : f x = g x := same.self_of_nhds
  have derivative : fderiv ℂ f x = fderiv ℂ g x := same.fderiv_eq
  simp only [p81ContactVector, p9D, value, derivative]
private theorem sec5RepairFromCochain_log_restriction [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (r : ℕ), r ≤ n →
    (sec5RepairFromCochain n P C b).logCoeff i j r x = C.logCoeff i j r x :=
  (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.1
private theorem sec5RepairFromCochain_independent_point [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (i j : K5Chart), P.independent i j → ∀ (x : P9Pt) {U : Set P9Pt},
    IsOpen U → k5Transition i j x ∈ U →
    DifferentiableAt ℂ (C.logCoeff i j (n + 1)) (k5Transition i j x) →
    DifferentiableAt ℂ (b i j) (k5Transition i j x) →
    C.point i j x = generationPointFromLog (n + 1) (C.logCoeff i j) i j x →
    let D := sec5RepairFromCochain n P C b
    D.point i j x = generationPointFromLog (n + 1) (D.logCoeff i j) i j x :=
  (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.1
private theorem sec5TubeOverlap_open [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (δ R : ℝ) (i j : K5Chart),
    IsOpen (sec5TubeOverlap δ R i j) :=
  (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.1
private theorem sec5RepairFromCochain_glues [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (n : ℕ), Sec5HighestPointInputLaw n → Sec5HighestPointOuterLaw n →
    ∀ (P : GenerationPresentation) (C : GenerationStage (n + 1))
      (b : K5Chart → K5Chart → P9Pt → ℂ) (δ R : ℝ), 0 < δ → 1 < R →
    let S := sec5TubeOverlap δ R
    let D := sec5RepairFromCochain n P C b
    (∀ i j d, JetHolomorphicOn (n + 1) (fun x => C.point i j x d) (S i j)) →
    (∀ i, ∀ x ∈ k5Tube δ R, ∀ d, C.point i i x d = algebraMap ℂ _ (x d)) →
    (∀ i j, ∀ x ∈ S i j, stagePointJetBody (n + 1) (C.point i j x) = k5Transition i j x) →
    (∀ i j, ∀ x ∈ S i j, AnalyticAt ℂ (b i j) (k5Transition i j x)) →
    (∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let y := k5Transition i j x
      let z := k5Transition i k x
      b j k z + k5Multiplier j k y * b i j y - b i k z = sec5TrialTripleHamiltonian n C i j k z) →
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k →
      let z := k5Transition i k x
      let V := sec5TrialTripleDisplacement n C i j k x
      (∀ q, generationPointComp (n + 1) (C.point j k) (C.point i j) x q - C.point i k x q =
        V q • highestGenerator n) ∧
      V = -p81ContactVector (sec5TrialTripleHamiltonian n C i j k) z) →
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := S } :=
  (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointInputLaw_proof [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (n : ℕ), Sec5HighestPointInputLaw n :=
  (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem sec5HighestPointOuterLaw_proof [FT13CACHyp T_5_ft13_repair_gluing_v1] :
    ∀ (n : ℕ), Sec5HighestPointOuterLaw n :=
  (FT13CACHyp.out (P := T_5_ft13_repair_gluing_v1)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem exact_trial_defect [FT13CACHyp T_5_1_repair_coboundary_target_germ] [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ft13_repair_gluing_v1] {n : ℕ} (C : GenerationStage (n+1)) (good : IsFiniteContactStage C)
    (δ R : ℝ) (within : ∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ R i j → stagePointJetBody (n+1) (C.point i j w) = k5Transition i j w)
    (i j k : K5Chart) (x : P9Pt) (ij : x ∈ sec5TubeOverlap δ R i j)
    (ik : x ∈ sec5TubeOverlap δ R i k) (jk : k5Transition i j x ∈ sec5TubeOverlap δ R j k) :
    (sec5TrialTripleDisplacement n C i j k x = 0) ∧
      sec5TrialTripleHamiltonian n C i j k =ᶠ[𝓝 (k5Transition i k x)] 0 := by
  let S := sec5TubeOverlap δ R
  have exactTriple (u v w : K5Chart) (z : P9Pt) (uv : z ∈ S u v) (vw : k5Transition u v z ∈ S v w) :
      ∀ d, generationPointComp (n+1) (C.point v w) (C.point u v) z d = C.point u w z d :=
    (good.2.2.2.2.2.2 u v w z (within _ _ uv) (show stagePointJetBody (n+1) (C.point u v z) ∈ C.overlap v w from (flat u v z uv).symm ▸ within _ _ vw)).2
  have zeroV (u v w : K5Chart) (z : P9Pt) (uv : z ∈ S u v) (vw : k5Transition u v z ∈ S v w) :
      sec5TrialTripleDisplacement n C u v w z = 0 := by
    funext d
    simp [sec5TrialTripleDisplacement,exactTriple u v w z uv vw d,jetCoeff]
  have zeroHam (u v w : K5Chart) (z : P9Pt) (uv : z ∈ S u v) (uw : z ∈ S u w)
      (vw : k5Transition u v z ∈ S v w) :
      sec5TrialTripleHamiltonian n C u v w (k5Transition u w z) = 0 := by
    simp [sec5TrialTripleHamiltonian,(C_5_flat_charts_cocycle.2.1 u w z uw.2.1).2,
      zeroV u v w z uv vw,k5Alpha]
  obtain ⟨ki,back⟩ := C_5_flat_charts_cocycle.2.1 i k x ik.2.1
  have germ := sec5Repair_coboundary_target_germ C_5_flat_charts_contact C_5_flat_charts_cocycle S
    (sec5TubeOverlap_open δ R) (fun _ _ _ h => h.2.1)
    (sec5TrialTripleHamiltonian n C) (fun _ _ _ => 0)
    (fun u v w z uv uw vw => by simp [zeroHam u v w z uv uw vw]) i j k x ij ik jk
    (show k5Transition i k x ∈ S k i from ⟨ik.2.2,ki,back.symm ▸ ik.1⟩)
  exact ⟨zeroV i j k x ij jk,by
    filter_upwards [germ] with w hw
    simpa [contactSectionPush,Pi.zero_apply] using hw.symm⟩

private theorem analytic_optical_contact_update [FT13CACHyp T_5_1_repair_coboundary_target_germ] [FT13CACHyp T_5_flat_charts_cocycle] [FT13CACHyp T_5_flat_charts_contact] [FT13CACHyp T_5_ideal_calculus] [FT13CACHyp T_5_ft13_repair_gluing_v1] {n : ℕ} (P : GenerationPresentation) (C : GenerationStage (n+1))
    (H : K5Chart → K5Chart → P9Pt → ℂ) (δ R : ℝ) (positive : 0 < δ) (wide : 1 < R)
    (good : IsFiniteContactStage C) (within : ∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j)
    (flat : ∀ i j w, w ∈ sec5TubeOverlap δ R i j → stagePointJetBody (n+1) (C.point i j w) = k5Transition i j w)
    (points : ∀ i j, P.independent i j → ∀ z ∈ sec5TubeOverlap δ R i j,
      C.point i j z = generationPointFromLog (n+1) (C.logCoeff i j) i j z)
    (oldGauge : ∀ i j, P.independent i j → ∀ m, m ≤ n+1 →
      C.logCoeff i j m ∈ k5CubicGauge (sec5TubeOverlap δ R j i))
    (regular : ∀ i j, AnalyticOnNhd ℂ (H i j) (sec5TubeOverlap δ R j i))
    (closed : IsC1ScalarLiftCocycleOnTube δ R H) :
    OpticalContactUpdateLawsIndependent n P C (addOpticalContactClass n P C H δ R) H := by
  let S := sec5TubeOverlap δ R
  let b := fun i j w => -H i j w
  let D := addOpticalContactClass n P C H δ R
  have op := sec5TubeOverlap_open δ R
  have back {i j : K5Chart} {z : P9Pt} (hz : z ∈ S i j) : k5Transition i j z ∈ S j i := by
    obtain ⟨ji,inv⟩ := C_5_flat_charts_cocycle.2.1 i j z hz.2.1
    exact ⟨hz.2.2,ji,inv.symm ▸ hz.1⟩
  have hol {f : P9Pt → ℂ} {i j : K5Chart} (hf : f ∈ k5CubicGauge (S i j)) : AnalyticOnNhd ℂ f (S i j) := by
    obtain ⟨zero,down,_⟩ := C_5_ideal_calculus 5 k5NormalIdx (S i j) (op i j)
    exact (zero f).1 (down 0 f (down 1 f (down 2 f hf)))
  have holB (i j : K5Chart) (x : P9Pt) (hx : x ∈ S i j) : AnalyticAt ℂ (b i j) (k5Transition i j x) :=
    (regular i j _ (back hx)).neg
  have defect := exact_trial_defect C good δ R within flat
  refine ⟨?_,?_,?_,sec5RepairFromCochain_point_restriction n P C b,
    sec5RepairFromCochain_log_restriction n P C b,?_,?_⟩
  · apply sec5RepairFromCochain_glues n
      (sec5HighestPointInputLaw_proof n) (sec5HighestPointOuterLaw_proof n)
      P C b δ R positive wide
    · exact fun i j d m => (good.2.2.2.2.1 i j d m).mono (within i j)
    · intro i x hx d
      obtain ⟨pair,idX,_⟩ := C_5_flat_charts_cocycle.1 i x
      exact (good.2.2.1 i).2 x ((good.2.1 i i).2 (within i i ⟨hx,pair,idX.symm ▸ hx⟩)) d
    · exact flat
    · exact holB
    · intro i j k x ij ik jk y z
      have e := closed.2.2 i j k x ij.1 ij.2.1 ij.2.2 jk.2.1 jk.2.2
      have comp := (C_5_flat_charts_cocycle.2.2.1 i j k x ij.2.1 jk.2.1).2.1
      change H i k (k5Transition j k y) = k5Multiplier j k y * H i j y + H j k (k5Transition j k y) at e
      change k5Transition j k y = z at comp
      rw [comp] at e
      have eqzero := (defect i j k x ij ik jk).2.self_of_nhds
      change sec5TrialTripleHamiltonian n C i j k z = (0:ℂ) at eqzero
      change -H j k z + k5Multiplier j k y * (-H i j y) - (-H i k z) = _
      rw [eqzero,e]
      ring
    · intro i j k x ij ik jk z V
      obtain ⟨v,h⟩ := defect i j k x ij ik jk
      have comp := (good.2.2.2.2.2.2 i j k x (within _ _ ij) (show stagePointJetBody (n+1) (C.point i j x) ∈ C.overlap j k from (flat i j x ij).symm ▸ within _ _ jk)).2
      have hvec : p81ContactVector (sec5TrialTripleHamiltonian n C i j k) z = 0 := (contactVector_congr_germ h).trans (contactVector_zero z)
      exact ⟨fun d => by simp [comp d,show V = 0 from v],by rw [hvec,neg_zero]; exact v⟩
  · intro i j ind x hx
    exact sec5RepairFromCochain_independent_point n P C b i j ind x
      (op j i) (back hx) (hol (oldGauge i j ind (n+1) le_rfl) _ (back hx)).differentiableAt
      (holB i j x hx).differentiableAt (points i j ind x hx)
  · intro i j z _ d
    have negV : p81ContactVector (b i j) (k5Transition i j z) = -p81ContactVector (H i j) (k5Transition i j z) := by
      funext s
      fin_cases s <;> simp [b,p81ContactVector,p9D,fderiv_fun_neg] <;> ring
    exact (sec5RepairFromCochain_point_shift n P C b i j z d).trans
      (congrArg (fun v : P9Pt => v d • highestGenerator n) negV)
  · intro i j ind z
    simp [addOpticalContactClass,sec5RepairFromCochain,ind]
  · intro gauge i j ind m hm
    obtain ⟨_,_,add,_,_,_,_,_,_,congr,_,_⟩ := C_5_ideal_calculus 5 k5NormalIdx (S j i) (op j i)
    by_cases changed : P.independent i j ∧ m = n+1
    · refine congr 3 _ _ (add 3 _ _ (oldGauge i j ind m hm) (gauge i j)).1 ?_
      intro w _
      simp [addOpticalContactClass,sec5RepairFromCochain,changed]
    · refine congr 3 _ _ (oldGauge i j ind m hm) ?_
      intro w _
      simp [addOpticalContactClass,sec5RepairFromCochain,changed]

private theorem skyNormalScale_apply (t : ℂ) (z : P9Pt) (j : Fin 5) :
    skyNormalScale t z j = if j ∈ k5NormalIdx then t * z j else z j := by
  by_cases mem : j ∈ k5NormalIdx <;> simp [skyNormalScale,skyNormalProjection,mem]
  all_goals ring

private theorem normalProjection_expansion (z : P9Pt) :
    skyNormalProjection z = ∑ i ∈ k5NormalIdx, z i • Pi.single i (1 : ℂ) := by
  funext j
  classical
  by_cases h : j ∈ k5NormalIdx <;> simp [skyNormalProjection,Finset.sum_apply,Pi.single_apply,h]

private theorem normal_euler_on_open {U : Set P9Pt} (op : IsOpen U) (d : ℕ) (f : P9Pt → ℂ)
    (hol : AnalyticOnNhd ℂ f U) (degree : IsSkyNormalHomogeneousOn U d f) (z : P9Pt) (hz : z ∈ U) :
    ∑ i ∈ k5NormalIdx, z i * p9D i f z = (d : ℂ) * f z := by
  have line : HasDerivAt (fun t : ℂ => skyNormalScale t z) (skyNormalProjection z) 1 := by
    have hcoord : ∀ j : Fin 5, HasFDerivAt (fun t : ℂ => skyNormalScale t z j)
        (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (skyNormalProjection z j)) 1 := fun j => by
      by_cases hj : j ∈ k5NormalIdx
      · have hd : HasDerivAt (fun t : ℂ => skyNormalScale t z j) (skyNormalProjection z j) 1 := by
          simpa [skyNormalScale_apply, skyNormalProjection, hj] using (hasDerivAt_id (1 : ℂ)).mul_const (z j)
        exact hd.hasFDerivAt
      · have hd : HasDerivAt (fun t : ℂ => skyNormalScale t z j) (skyNormalProjection z j) 1 := by
          simpa [skyNormalScale_apply, skyNormalProjection, hj] using hasDerivAt_const (1 : ℂ) (z j)
        exact hd.hasFDerivAt
    have hd := (hasFDerivAt_pi.mpr hcoord).hasDerivAt
    convert hd using 1
    ext j
    simp
  have one : skyNormalScale 1 z = z := by simp [skyNormalScale]
  have near := line.continuousAt.tendsto.eventually (op.mem_nhds (one.symm ▸ hz))
  have eq : (fun t : ℂ => f (skyNormalScale t z)) =ᶠ[𝓝 1] (fun t => t^d * f z) := by
    filter_upwards [near,eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)] with t ht nt
    exact degree t nt z hz ht
  have left := (hol z hz).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 1 line one.symm
  have eqD := left.deriv.symm.trans (eq.deriv_eq.trans ((hasDerivAt_pow d (1:ℂ)).mul_const (f z)).deriv)
  simpa [normalProjection_expansion,map_sum,map_smul,p9D] using eqD

private theorem normal_homogeneous_partial {U : Set P9Pt} (op : IsOpen U) (d : ℕ) (f : P9Pt → ℂ)
    (hol : AnalyticOnNhd ℂ f U) (degree : IsSkyNormalHomogeneousOn U (d+1) f)
    (i : Fin 5) (hi : i ∈ k5NormalIdx) : IsSkyNormalHomogeneousOn U d (p9D i f) := by
  intro t ht z hz hz'
  let A := skyNormalScale t
  have eq : (fun w => f (A w)) =ᶠ[𝓝 z] (fun w => t^(d+1) • f w) := by
    filter_upwards [op.mem_nhds hz,A.continuous.continuousAt.tendsto.eventually (op.mem_nhds hz')] with w hw hw'
    exact degree t ht w hw hw'
  have left := (hol _ hz').differentiableAt.hasFDerivAt.comp z A.hasFDerivAt
  have right := (hol _ hz).differentiableAt.hasFDerivAt.const_smul (t^(d+1))
  have acted := congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single i 1))
    (left.fderiv.symm.trans ((eq.fderiv_eq (𝕜 := ℂ)).trans right.fderiv))
  have eigen : A (Pi.single i 1) = t • Pi.single i (1 : ℂ) := by
    funext j
    rw [show A (Pi.single i 1) j = _ from skyNormalScale_apply t _ j]
    by_cases ij : i = j
    · subst j; simp [hi]
    · simp [ij]
  change fderiv ℂ f (A z) (A (Pi.single i 1)) = t^(d+1) * p9D i f z at acted
  rw [eigen,map_smul,smul_eq_mul,pow_succ] at acted
  apply mul_left_cancel₀ ht
  change t * (fderiv ℂ f (A z) (Pi.single i 1)) = _
  rw [acted]
  ring

private theorem appendixCEvalHomogeneousAtScaledPoint (d : ℕ) (f : D5Poly) (h : f ∈ d5Hom d)
    (t : ℂ) (x : Index → ℂ) : eval (t • x) f = t ^ d * eval x f := by
  classical
  have expand (y : Index → ℂ) : eval y f =
      ∑ e ∈ f.support, eval y (monomial e (f.coeff e)) := by
    rw [← map_sum, ← f.as_sum]
  rw [expand (t • x), expand x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have powDeg : e.prod (fun _ j => t ^ j) = t ^ d := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum,
      ← (show f.IsHomogeneous d from h).degree_eq_sum_deg_support he]
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul, powDeg]
  ring

private theorem normal_scale_transition (t : ℂ) (i j : K5Chart) (z : P9Pt) :
    k5Transition i j (skyNormalScale t z) = skyNormalScale t (k5Transition i j z) := by
  have kap (w : P9Pt) : k5FlipKappa (skyNormalScale t w) = skyNormalScale t (k5FlipKappa w) := by
    funext d
    fin_cases d <;> simp [k5FlipKappa,skyNormalScale_apply,k5NormalIdx]
    all_goals ring
  have pi (w : P9Pt) : k5FlipPi (skyNormalScale t w) = skyNormalScale t (k5FlipPi w) := by
    funext d
    fin_cases d <;> simp [k5FlipPi,skyNormalScale_apply,k5NormalIdx]
    all_goals ring
  unfold k5Transition
  by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [a,b,pi,kap]

private theorem normal_scale_cut (P : GenerationPresentation) (i : K5Chart) (t : ℂ) (z : P9Pt) :
    appendixCCechCut P i (skyNormalScale t z) = t • appendixCCechCut P i z := by
  funext b
  simp only [appendixCCechCut,hitBase,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp [generationFlatToPhysical,skyNormalScale_apply,k5NormalIdx]
  all_goals ring

/-- A single analytic homogeneous term lies in its indicated normal ideal on the very same open set. -/
private theorem oneWeight_genIdeal {U : Set P9Pt} (op : IsOpen U) (k d : ℕ)
    (hk : k ≤ d) (f : P9Pt → ℂ) (hol : AnalyticOnNhd ℂ f U)
    (degree : IsSkyNormalHomogeneousOn U d f) :
    f ∈ k5GenIdeal k5NormalIdx U k := by
  induction k generalizing d f with
  | zero => exact hol
  | succ k ih =>
    rcases d with _ | d
    · omega
    have hkd : k ≤ d := by omega
    let c : ℂ := ((d+1 : ℕ) : ℂ)⁻¹
    let g := fun i z => c * p9D i f z
    have ghol (i : Fin 5) : AnalyticOnNhd ℂ (g i) U := fun z hz => by
      have ha : AnalyticAt ℂ (p9D i f) z :=
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ) : P9Pt)).analyticAt _).comp
          (hol z hz).fderiv
      exact analyticAt_const.fun_mul ha
    have gdegree (i : Fin 5) (hi : i ∈ k5NormalIdx) : IsSkyNormalHomogeneousOn U d (g i) := by
      intro t ht z hz htz
      have e := normal_homogeneous_partial op d f hol degree i hi t ht z hz htz
      dsimp only [g]
      rw [e]
      ring
    refine ⟨g,fun i hi => ih d hkd (g i) (ghol i) (gdegree i hi),?_⟩
    intro z hz
    have e := normal_euler_on_open op (d+1) f hol degree z hz
    have hn : ((d+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
    calc
      f z = c * (((d+1 : ℕ) : ℂ) * f z) := by
        rw [← mul_assoc,show c * ((d+1 : ℕ) : ℂ) = 1 from inv_mul_cancel₀ hn,one_mul]
      _ = _ := by
        rw [← e,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [g]
        ring

private theorem oneWeight_lift_degree
    (cocycle : T_5_flat_charts_cocycle)
    (P : GenerationPresentation) (δ r δ₀ R₀ : ℝ) (hd : δ ≤ δ₀) (hr : r ≤ R₀)
    (m : ℕ) (h : d5SymTF (m+2)) (u : WChart0)
    (graded : WScalar0 R₀ (m+3) u)
    (read : ∀ i j, ∀ z ∈ k5Tube δ₀ R₀, z ∈ k5Overlap i j →
      let w := k5Transition i j z
      let cut := hitBase (P.physicalChart i) (generationFlatToPhysical z)
      w ∈ k5Tube δ₀ R₀ →
        P.liftCorrection (m+2) (Submodule.Quotient.mk h) i j w =
          k5Multiplier i j z * eval cut (u i.swap (z 2,z 4)) - eval cut (u j.swap (w 2,w 4)))
    (i j : K5Chart) :
    IsSkyNormalHomogeneousOn (sec5TubeOverlap δ r j i) (m+3)
      (P.liftCorrection (m+2) (Submodule.Quotient.mk h) i j) := by
  have angle {z : P9Pt} (hz : z ∈ k5Tube δ r) : (z 2,z 4) ∈ p1p1ChartDomain R₀ :=
    ⟨⟨hz.2.2.2.1.trans_le hr,False.elim⟩,⟨hz.2.2.2.2.trans_le hr,False.elim⟩⟩
  have formula (w : P9Pt) (hw : w ∈ sec5TubeOverlap δ r j i) :
      P.liftCorrection (m+2) (Submodule.Quotient.mk h) i j w =
        k5Multiplier i j (k5Transition j i w) *
          eval (appendixCCechCut P i (k5Transition j i w))
            (u i.swap ((k5Transition j i w) 2,(k5Transition j i w) 4)) -
          eval (appendixCCechCut P i (k5Transition j i w)) (u j.swap (w 2,w 4)) := by
    let z := k5Transition j i w
    obtain ⟨hz,back⟩ := cocycle.2.1 j i w hw.2.1
    have back' : k5Transition i j z = w := back
    have atTarget : k5Transition i j z ∈ k5Tube δ₀ R₀ := by
      rw [back']
      exact mg_tube_sub hd hr hw.1
    have e := read i j z (mg_tube_sub hd hr hw.2.2) hz atTarget
    change P.liftCorrection (m+2) (Submodule.Quotient.mk h) i j (k5Transition i j z) =
      k5Multiplier i j z * eval (appendixCCechCut P i z) (u i.swap (z 2,z 4)) -
        eval (appendixCCechCut P i z) (u j.swap ((k5Transition i j z) 2,(k5Transition i j z) 4)) at e
    rw [back'] at e
    exact e
  intro t _ w hw htw
  let z := k5Transition j i w
  let cut := appendixCCechCut P i z
  have first := appendixCEvalHomogeneousAtScaledPoint (m+3) _
    (graded.2 i.swap (z 2,z 4) (angle hw.2.2)) t cut
  have last := appendixCEvalHomogeneousAtScaledPoint (m+3) _
    (graded.2 j.swap (w 2,w 4) (angle hw.1)) t cut
  rw [formula _ htw,formula _ hw,normal_scale_transition,normal_scale_cut]
  change k5Multiplier i j (skyNormalScale t z) * _ - _ =
    t^(m+3) * (k5Multiplier i j z * _ - _)
  have hmul : k5Multiplier i j (skyNormalScale t z) = k5Multiplier i j z := by
    simp [k5Multiplier,skyNormalScale_apply,k5NormalIdx]
  have h2 : (2 : Fin 5) ∉ k5NormalIdx := by decide
  have h4 : (4 : Fin 5) ∉ k5NormalIdx := by decide
  rw [hmul]
  simp only [skyNormalScale_apply,h2,h4,↓reduceIte]
  rw [first,last]
  ring

private theorem oneWeight_vector_scale (t : ℂ) (h : P9Pt → ℂ) (z : P9Pt) :
    p81ContactVector (t • h) z = t • p81ContactVector h z := by
  funext d
  fin_cases d <;>
    simp only [p81ContactVector,p9D,fderiv_const_smul_field,_root_.smul_apply,Pi.smul_apply,smul_eq_mul] <;>
    simp <;> ring

private theorem oneWeight_analytic_vector (h : P9Pt → ℂ) (z : P9Pt)
    (ha : AnalyticAt ℂ h z) (d : Fin 5) :
    AnalyticAt ℂ (fun x => p81ContactVector h x d) z := by
  have dh (q : Fin 5) : AnalyticAt ℂ (p9D q h) z :=
    ((ContinuousLinearMap.apply ℂ ℂ (Pi.single q (1 : ℂ) : P9Pt)).analyticAt _).comp ha.fderiv
  have pr (q : Fin 5) : AnalyticAt ℂ (fun x : P9Pt => x q) z :=
    (ContinuousLinearMap.proj q : P9Pt →L[ℂ] ℂ).analyticAt z
  fin_cases d
  · exact (ha.fun_sub ((pr 2).fun_mul (dh 2))).fun_sub ((pr 3).fun_mul (dh 3))
  · exact dh 2
  · exact ((pr 2).fun_mul (dh 0)).fun_sub (dh 1)
  · exact ((pr 3).fun_mul (dh 0)).fun_sub (dh 4)
  · exact dh 3

set_option maxHeartbeats 600000 in
theorem S_h_5_trial_one_weight_contact_v1_v1
    (targetGerm : T_5_1_repair_coboundary_target_germ)
    (flat : T_5_flat_charts_cocycle) (flatContact : T_5_flat_charts_contact)
    (ideal : T_5_ideal_calculus) (glue : T_5_ft13_repair_gluing_v1)
    (cal : T_5_ft14_step_jet_calculus_v1) (coeff : T_5_jet_coeff_basic)
    (deriv : T_5_poly_pderiv_hom)
    (closedLift : T_c_1_actual_fixed_lift_scalar_cocycle)
    (fixedLift : T_c_1_fixed_lift) :
    T_h_5_trial_one_weight_contact_v1 := by
  classical
  have : FT13CACHyp T_5_1_repair_coboundary_target_germ := ⟨targetGerm⟩
  have : FT13CACHyp T_5_flat_charts_cocycle := ⟨flat⟩
  have : FT13CACHyp T_5_flat_charts_contact := ⟨flatContact⟩
  have : FT13CACHyp T_5_ideal_calculus := ⟨ideal⟩
  have : FT13CACHyp T_5_ft13_repair_gluing_v1 := ⟨glue⟩
  intro k P a E N p hP hExec hp hn δcap rcap hdCap hrCap C prev
  let next := E.stage (N+1) p
  let Q := appendixCGuardedC1Presentation P deriv 3
  have hLift : P.liftCorrection = Q.liftCorrection := hP.2.2.2.1 deriv
  obtain ⟨δ₀,R₀,hδ₀,hR₀,hprim⟩ :=
    (fixedLift deriv).2.1 P hP.1 3 2 1 (by norm_num) (by norm_num) (by norm_num)
  have hSrc := hExec.1.2.2.2 p hp
  have hNextStep := hSrc.2.2.2.2.2.2.2 N
  obtain ⟨_,_,_,hFin,_,hNextOv,_,_,hOldLower,hPoints,hNextCh,_⟩ := hExec.2 p hp N
  obtain ⟨dNext,RNext,hdNext,hRNext,hCh,hOv⟩ :=
    mg_tube_of_finiteContactStage (C := next) (hSrc.1 (N+1))
  let δ := min (min δ₀ dNext) δcap
  let r := min (min R₀ RNext) (min (2 : ℝ) rcap)
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hdNext) hdCap
  have hr : 1 < r := lt_min (lt_min hR₀ hRNext) (lt_min (by norm_num) hrCap)
  have hr3 : r < 3 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hd0 : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hdn : δ ≤ dNext := (min_le_left _ _).trans (min_le_right _ _)
  have hr0 : r ≤ R₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hrn : r ≤ RNext := (min_le_left _ _).trans (min_le_right _ _)
  have hnch (i : K5Chart) : k5Tube δ r ⊆ next.chart i :=
    (mg_tube_sub hdn hrn).trans (hCh i)
  have hnov (i j : K5Chart) : sec5TubeOverlap δ r i j ⊆ next.overlap i j :=
    (mg_overlap_sub hdn hrn i j).trans (hOv i j)
  have inC (i j : K5Chart) : sec5TubeOverlap δ r i j ⊆ C.overlap i j :=
    (hnov i j).trans (hNextOv i j)
  have inPrev (i j : K5Chart) : sec5TubeOverlap δ r i j ⊆ prev.overlap i j :=
    (hnov i j).trans (hNextStep.1 i j)
  obtain ⟨rpt,rdir,ρ,Ropt,d,h55,_⟩ := hn
  obtain ⟨_,hGraph,hCG,_⟩ := h55
  let S := sec5TubeOverlap δ r
  have op (i j : K5Chart) : IsOpen (S i j) := sec5TubeOverlap_open δ r i j
  have hFlat := (cal.2.2.2.1 C hP.1 hFin hPoints hGraph.2.2.2.1 hGraph.2.2.2.2.2.1).2
  have body (i j : K5Chart) (z : P9Pt) (hz : z ∈ S i j) :
      stagePointJetBody (N+1) (C.point i j z) = k5Transition i j z := by
    funext a
    have e := congrFun (hFlat i j z (inC i j hz)) a
    change jetLift (N+1) (C.point i j z a) 0 = k5Transition i j z a at e
    rw [cal.1.1] at e
    exact e
  have oldCube (i j : K5Chart) (m : ℕ) : C.logCoeff i j m ∈ k5CubicGauge (S j i) :=
    (ideal 5 k5NormalIdx _ (hFin.2.1 j i).1).2.2.2.2.2.2.2.2.2.2.1 3 _
      (S j i) (op j i) (inC j i) (hCG i j m)
  have cubeHol {U : Set P9Pt} (ho : IsOpen U) {f : P9Pt → ℂ} (h : f ∈ k5CubicGauge U) :
      AnalyticOnNhd ℂ f U := by
    obtain ⟨zero,down,_⟩ := ideal 5 k5NormalIdx U ho
    exact (zero f).1 (down 0 f (down 1 f (down 2 f h)))
  refine ⟨δ,r,hδ,hr,hr3,min_le_right _ _,(min_le_right _ _).trans (min_le_right _ _),
    fun i => ⟨(hnch i).trans (hNextStep.2.1 i),
    (hnch i).trans (hNextCh i).1⟩,fun i j => ⟨inPrev i j,inC i j⟩,?_⟩
  intro m v H Cvar
  let G := P.liftCorrection (m+2) v
  have hs2 : 2 ≤ m+2 := by omega
  have hzero := (hP.2.1.1 (m+2) hs2).1
  have linear (t : ℂ) : H t = t • G := by
    change P.liftCorrection (m+2) (t • v) = t • P.liftCorrection (m+2) v
    have e := (hP.2.1.1 (m+2) hs2).2 0 v t
    simpa only [zero_add,hzero] using e
  have hep : H 0 = 0 := by rw [linear,zero_smul]
  have regular (t : ℂ) (i j : K5Chart) : AnalyticOnNhd ℂ (H t i j) (S j i) := by
    have big := (fixedLift deriv).2.2.2.2.1 P 3 (by norm_num) (m+2) (t • v) i j
    change AnalyticOnNhd ℂ (Q.liftCorrection (m+2) (t • v) i j)
      (appendixCAngularLiftOverlap 3 i j) at big
    rw [← hLift] at big
    apply big.mono
    intro w hw
    have angle {z : P9Pt} (hz : z ∈ k5Tube δ r) : (z 2,z 4) ∈ p1p1ChartDomain 3 :=
      ⟨⟨hz.2.2.2.1.trans hr3,False.elim⟩,⟨hz.2.2.2.2.trans hr3,False.elim⟩⟩
    exact ⟨hw.2.1,angle hw.1,angle hw.2.2⟩
  have regG (i j : K5Chart) : AnalyticOnNhd ℂ (G i j) (S j i) := by
    have e := regular 1 i j
    rw [linear,one_smul] at e
    exact e
  have cube (t : ℂ) (i j : K5Chart) : H t i j ∈ k5CubicGauge (S j i) := by
    obtain ⟨h,hclass⟩ := Submodule.Quotient.mk_surjective _ (t • v : D5C (m+2))
    obtain ⟨u,graded,_ray,read⟩ := hprim (m+2) hs2 h
    have readP (i j : K5Chart) (z : P9Pt) (hz : z ∈ k5Tube δ₀ R₀)
        (hov : z ∈ k5Overlap i j) (ht : k5Transition i j z ∈ k5Tube δ₀ R₀) :
        P.liftCorrection (m+2) (Submodule.Quotient.mk h) i j (k5Transition i j z) =
          k5Multiplier i j z * eval (appendixCCechCut P i z) (u i.swap (z 2,z 4)) -
          eval (appendixCCechCut P i z) (u j.swap ((k5Transition i j z) 2,(k5Transition i j z) 4)) := by
      rw [hLift]
      exact read i j z hz hov ht
    have degree : IsSkyNormalHomogeneousOn (S j i) (m+3) (H t i j) := by
      change IsSkyNormalHomogeneousOn (S j i) (m+3) (P.liftCorrection (m+2) (t • v) i j)
      rw [← hclass]
      apply oneWeight_lift_degree flat P δ r δ₀ R₀ hd0 hr0 m h u graded
      exact fun a b z hz hov => readP a b z hz hov
    have gen := oneWeight_genIdeal (op j i) 3 (m+3) (by omega) _ (regular t i j) degree
    exact fun x hx => ⟨S j i,op j i,hx,Subset.rfl,gen⟩
  have hUpdates (t : ℂ) : OpticalContactUpdateLawsIndependent N P C (Cvar t) (H t) := by
    have c := (closedLift P hP.1 deriv 3 (by norm_num) δ r hr3.le (m+2) (t • v)).2
    change IsC1ScalarLiftCocycleOnTube δ r (Q.liftCorrection (m+2) (t • v)) at c
    rw [← hLift] at c
    exact analytic_optical_contact_update P C (H t) δ r hδ hr hFin inC body
      (fun i j hi z hz => _root_.funext (hPoints i j hi z (inC i j hz)))
      (fun i j _ m _ => oldCube i j m) (regular t) c
  have fields (t : ℂ) (i j : K5Chart) (m : ℕ) :
      (Cvar t).logCoeff i j m ∈ k5CubicGauge (S j i) := by
    by_cases changed : P.independent i j ∧ m = N+1
    · exact (hUpdates t).2.2.2.2.2.2 (cube t) i j changed.1 m changed.2.le
    · have e : (Cvar t).logCoeff i j m = C.logCoeff i j m := by
        funext z
        simp [Cvar,addOpticalContactClass,sec5RepairFromCochain,changed]
      rw [e]
      exact oldCube i j m
  refine ⟨fun t => ⟨hUpdates t,cube t,?_⟩,?_ ,?_ ,?_⟩
  · intro i j hi z hz m hm
    exact ((hUpdates t).2.2.2.2.1 i j z m hm).trans
      ((hOldLower i j hi z (hnov j i hz)).2 m hm)
  · intro i j z
    funext d
    change C.point i j z d + p81ContactVector (fun w => -H 0 i j w)
      (k5Transition i j z) d • highestGenerator N = _
    have e : (fun w => -H 0 i j w) = (fun _ => 0) := by
      rw [hep]
      funext w
      simp
    rw [e,contactVector_zero]
    simp
  · funext i j l z
    simp [Cvar,addOpticalContactClass,sec5RepairFromCochain,hep]
  have hPoint (t : ℂ) (i j : K5Chart) (z : P9Pt) (d : Fin 5) :
      (Cvar t).point i j z d = C.point i j z d +
        ((-t) * p81ContactVector (G i j) (k5Transition i j z) d) • highestGenerator N := by
    change C.point i j z d + p81ContactVector (fun w => -H t i j w)
      (k5Transition i j z) d • highestGenerator N = _
    have e : (fun w => -H t i j w) = (-t) • G i j := by
      rw [linear]
      funext w
      simp [Pi.smul_apply,smul_eq_mul]
    rw [e,oneWeight_vector_scale]
    rfl
  let ParamPt := GenerationParam 1 × P9Pt
  have param (w : ParamPt) : AnalyticAt ℂ (fun u : ParamPt => u.1 0) w :=
    AnalyticAt.comp (g := (ContinuousLinearMap.proj 0 : GenerationParam 1 →L[ℂ] ℂ))
      (f := Prod.fst) (x := w)
      ((ContinuousLinearMap.proj 0 : GenerationParam 1 →L[ℂ] ℂ).analyticAt w.1) analyticAt_fst
  refine ⟨hδ,hr,fun _ _ => ⟨rfl,rfl⟩,fun u _ => (hUpdates (u 0)).1,
    fun u _ i j hi z hz d => congrFun ((hUpdates (u 0)).2.1 i j hi z hz) d,
    fun u _ => fields (u 0),?_ ,?_ ,?_⟩
  · intro u _ i j z hz
    have hres : residue (N+1) (highestGenerator N) = 0 := by
      rw [highestGenerator,map_pow,residue_parameter,zero_pow (Nat.succ_ne_zero N)]
    funext d
    rw [hPoint,map_add,map_smul,hres,smul_zero,add_zero]
    exact congrFun (body i j z hz) d
  · intro i j l _
    by_cases changed : P.independent i j ∧ l = N+1
    · have eq : (fun u : ParamPt => (Cvar (u.1 0)).logCoeff i j l u.2) =
          fun u => C.logCoeff i j l u.2 + u.1 0 * G i j u.2 := by
        funext u
        simp [Cvar,addOpticalContactClass,sec5RepairFromCochain,changed,linear,Pi.smul_apply,smul_eq_mul]
      rw [eq]
      intro w hw
      have old : AnalyticAt ℂ (fun u : ParamPt => C.logCoeff i j l u.2) w :=
        AnalyticAt.comp (g := C.logCoeff i j l) (f := Prod.snd) (x := w)
          (cubeHol (op j i) (oldCube i j l) w.2 hw.2) analyticAt_snd
      have shift : AnalyticAt ℂ (fun u : ParamPt => G i j u.2) w :=
        AnalyticAt.comp (g := G i j) (f := Prod.snd) (x := w) (regG i j w.2 hw.2) analyticAt_snd
      exact (old.fun_add ((param w).fun_mul shift)).differentiableAt.differentiableWithinAt
    · have eq : (fun u : ParamPt => (Cvar (u.1 0)).logCoeff i j l u.2) =
          fun u => C.logCoeff i j l u.2 := by
        funext u
        simp [Cvar,addOpticalContactClass,sec5RepairFromCochain,changed]
      rw [eq]
      intro w hw
      exact (AnalyticAt.comp (g := C.logCoeff i j l) (f := Prod.snd) (x := w)
        (cubeHol (op j i) (oldCube i j l) w.2 hw.2) analyticAt_snd).differentiableAt.differentiableWithinAt
  · intro i j d l _
    let J := fun z => p81ContactVector (G i j) (k5Transition i j z) d
    let K := fun z => jetCoeff (N+1) (C.point i j z d) l
    let c := jetCoeff (N+1) (highestGenerator N) l
    have eq : (fun u : ParamPt => jetCoeff (N+1) ((Cvar (u.1 0)).point i j u.2 d) l) =
        fun u => K u.2 + ((-(u.1 0)) * J u.2) * c := by
      funext u
      rw [hPoint,(coeff (N+1)).1,(coeff (N+1)).2.1]
    rw [eq]
    intro w hw
    have hv : k5Transition i j w.2 ∈ S j i := by
      obtain ⟨ov,inv⟩ := flat.2.1 i j w.2 hw.2.2.1
      exact ⟨hw.2.2.2,ov,inv.symm ▸ hw.2.1⟩
    have da : DifferentiableAt ℂ J w.2 :=
      (oneWeight_analytic_vector (G i j) _ (regG i j _ hv) d).differentiableAt.comp w.2
        (flatContact.1 i j w.2 hw.2.2.1).1
    have dk : DifferentiableAt ℂ K w.2 :=
      ((hFin.2.2.2.2.1 i j d l) w.2 (inC i j hw.2)).differentiableAt
        ((hFin.2.1 i j).1.mem_nhds (inC i j hw.2))
    have dJ : DifferentiableAt ℂ (fun w : ParamPt => J w.2) w :=
      da.comp w differentiableAt_snd
    have dK : DifferentiableAt ℂ (fun w : ParamPt => K w.2) w :=
      dk.comp w differentiableAt_snd
    exact (dK.fun_add ((((param w).differentiableAt.neg).fun_mul dJ).mul_const c)).differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards

end
