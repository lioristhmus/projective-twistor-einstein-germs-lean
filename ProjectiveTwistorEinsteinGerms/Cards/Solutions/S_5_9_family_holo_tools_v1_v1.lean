module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_transition_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_2_nine_grid_right_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_degree_bounds_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_series_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_base_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric MvPolynomial Set Filter
open scoped Topology BigOperators Classical

private class P59HoloHyp (P : Prop) : Prop where
  out : P

private abbrev hTr [h : P59HoloHyp T_5_1_flat_transition_analytic_at] :
    T_5_1_flat_transition_analytic_at := h.out
private abbrev hGrid [h : P59HoloHyp T_5_2_nine_grid_right_inverse] :
    T_5_2_nine_grid_right_inverse := h.out
private abbrev hCoc [h : P59HoloHyp T_5_flat_charts_cocycle] :
    T_5_flat_charts_cocycle := h.out
private abbrev hFN [h : P59HoloHyp T_5_ft13_flat_normal_v1] :
    T_5_ft13_flat_normal_v1 := h.out
private abbrev hDeg [h : P59HoloHyp T_5_ft13_repair_degree_bounds_v1] :
    T_5_ft13_repair_degree_bounds_v1 := h.out
private abbrev hSer [h : P59HoloHyp T_5_ft13_repair_series_v1] :
    T_5_ft13_repair_series_v1 := h.out
private abbrev hGlue [h : P59HoloHyp T_5_ft13_repair_gluing_v1] :
    T_5_ft13_repair_gluing_v1 := h.out
private abbrev hZBase [h : P59HoloHyp T_5_ft13_zero_lift_base_v1] :
    T_5_ft13_zero_lift_base_v1 := h.out
private abbrev hJBasic [h : P59HoloHyp T_5_jet_coeff_basic] :
    T_5_jet_coeff_basic := h.out
private abbrev hJLift [h : P59HoloHyp T_5_jet_lift] :
    T_5_jet_lift := h.out
private abbrev hAmp [h : P59HoloHyp T_6_amp_coeff_spatial_deriv] :
    T_6_amp_coeff_spatial_deriv := h.out
private abbrev hJTrunc [h : P59HoloHyp T_6_jet_coeff_trunc_formula] :
    T_6_jet_coeff_trunc_formula := h.out
private abbrev hCI [h : P59HoloHyp T_holo_circle_integral_differentiable] :
    T_holo_circle_integral_differentiable := h.out
private abbrev hOsgood [h : P59HoloHyp T_holo_osgood] :
    T_holo_osgood := h.out
private abbrev hSeries [h : P59HoloHyp T_holo_series_differentiable] :
    T_holo_series_differentiable := h.out

/-! ## Part 1–3: Precompact neighborhood, compact product bound, fiberwise fderiv -/

private theorem p59_exists_precompact_open {k : ℕ} {K U : Set (GenerationParam k)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V : Set (GenerationParam k),
      IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U ∧ IsCompact (closure V) := by
  have hrad : ∀ x : GenerationParam k, x ∈ K →
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨ρ / 2, half_pos hρ,
      (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  let rad : GenerationParam k → ℝ := fun x =>
    if hx : x ∈ K then Classical.choose (hrad x hx) else 1
  have hrad_pos : ∀ x ∈ K, 0 < rad x := fun x hx => by
    dsimp [rad]; rw [dite_eq_left hx]; exact (Classical.choose_spec (hrad x hx)).1
  have hrad_sub : ∀ x ∈ K, Metric.closedBall x (rad x) ⊆ U := fun x hx => by
    dsimp [rad]; rw [dite_eq_left hx]; exact (Classical.choose_spec (hrad x hx)).2
  obtain ⟨s, hsK, hs_fin, hcov⟩ := hK.elim_finite_subcover_image
    (c := fun x => Metric.ball x (rad x))
    (fun _ _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_biUnion hx (Metric.mem_ball_self (hrad_pos x hx)))
  let V : Set (GenerationParam k) := ⋃ x ∈ s, Metric.ball x (rad x)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let B : Set (GenerationParam k) := ⋃ x ∈ s, Metric.closedBall x (rad x)
  have hB_closed : IsClosed B := hs_fin.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
  have hB_compact : IsCompact B := hs_fin.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hVB : V ⊆ B := Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
  have hclB : closure V ⊆ B := closure_minimal hVB hB_closed
  have hBU : B ⊆ U := Set.iUnion₂_subset fun x hx => hrad_sub x (hsK hx)
  exact ⟨V, hV_open, hcov, hclB.trans hBU, hB_compact.of_isClosed_subset isClosed_closure hclB⟩

private theorem p59_compact_prod_bound {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K_p : Set (GenerationParam k)} {K_x : Set E} {W : Set (GenerationParam k × E)}
    {f : GenerationParam k × E → ℂ}
    (hKp : IsCompact K_p) (hKx : IsCompact K_x) (hsub : K_p ×ˢ K_x ⊆ W) (hf : ContinuousOn f W) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K_p, ∀ x ∈ K_x, ‖f (p, x)‖ ≤ M := by
  by_cases hne : (K_p ×ˢ K_x).Nonempty
  · obtain ⟨q₀, _, hmax⟩ := (hKp.prod hKx).exists_isMaxOn hne ((hf.mono hsub).norm)
    exact ⟨‖f q₀‖, norm_nonneg _, fun p hp x hx => hmax ⟨hp, hx⟩⟩
  · refine ⟨0, le_rfl, fun p hp x hx => False.elim (hne ⟨(p, x), hp, hx⟩)⟩

private theorem p59_family_fderiv_diff [P59HoloHyp T_holo_osgood]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} {W : Set F} {f : E × F → ℂ}
    (hU : IsOpen U) (hW : IsOpen W) (hf : DifferentiableOn ℂ f (U ×ˢ W)) (v : F) :
    DifferentiableOn ℂ (fun q : E × F => fderiv ℂ (fun w => f (q.1, w)) q.2 v) (U ×ˢ W) := by
  have hUW : IsOpen (U ×ˢ W) := hU.prod hW
  have hana : AnalyticOnNhd ℂ f (U ×ˢ W) := hOsgood (E × F) (U ×ˢ W) f hUW hf
  have hev_diff : DifferentiableOn ℂ (fun q : E × F => fderiv ℂ f q (0, v)) (U ×ˢ W) := by
    intro q hq
    have hfa : AnalyticAt ℂ (fun q' : E × F => fderiv ℂ f q' (0, v)) q :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), v)).analyticAt (fderiv ℂ f q)).comp ((hana q hq).fderiv (𝕜 := ℂ))
    exact hfa.differentiableAt.differentiableWithinAt
  refine hev_diff.congr fun q hq => ?_
  have hd : HasFDerivAt f (fderiv ℂ f q) q :=
    (hf.differentiableAt (hUW.mem_nhds hq)).hasFDerivAt
  have hι : HasFDerivAt (fun w : F => (q.1, w)) (ContinuousLinearMap.inr ℂ E F) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have hcomp : HasFDerivAt (fun w : F => f (q.1, w))
      ((fderiv ℂ f q).comp (ContinuousLinearMap.inr ℂ E F)) q.2 :=
    hd.comp q.2 hι
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-! ## Part 4: Joint `(p, w)`-holomorphicity of `P.repair (h p)` -/

private theorem p59_isOpen_p1p1Overlap3 (R : ℝ) (σ τ υ : P1P1Chart) :
    IsOpen (p1p1Overlap3 R σ τ υ) := by
  have factor : ∀ (proj : ℂ × ℂ → ℂ), Continuous proj → ∀ (cut : Prop),
      IsOpen {p : ℂ × ℂ | ‖proj p‖ < R ∧ (cut → R⁻¹ < ‖proj p‖)} := fun proj hproj cut => by
    by_cases h : cut
    · have heq : {p : ℂ × ℂ | ‖proj p‖ < R ∧ (cut → R⁻¹ < ‖proj p‖)} =
          {p : ℂ × ℂ | ‖proj p‖ < R} ∩ {p : ℂ × ℂ | R⁻¹ < ‖proj p‖} := by ext p; simp [h]
      rw [heq]; exact (isOpen_lt hproj.norm continuous_const).inter (isOpen_lt continuous_const hproj.norm)
    · have heq : {p : ℂ × ℂ | ‖proj p‖ < R ∧ (cut → R⁻¹ < ‖proj p‖)} =
          {p : ℂ × ℂ | ‖proj p‖ < R} := by ext p; simp [h]
      rw [heq]; exact isOpen_lt hproj.norm continuous_const
  exact (factor Prod.fst continuous_fst _).inter (factor Prod.snd continuous_snd _)

private theorem p59_isOpen_p1p1Overlap (r : ℝ) (σ τ : P1P1Chart) :
    IsOpen (p1p1Overlap r σ τ) := by
  have factor : ∀ (proj : ℂ × ℂ → ℂ), Continuous proj → ∀ (cut : Prop),
      IsOpen {p : ℂ × ℂ | ‖proj p‖ < r ∧ (cut → r⁻¹ < ‖proj p‖)} := fun proj hproj cut => by
    by_cases h : cut
    · have heq : {p : ℂ × ℂ | ‖proj p‖ < r ∧ (cut → r⁻¹ < ‖proj p‖)} =
          {p : ℂ × ℂ | ‖proj p‖ < r} ∩ {p : ℂ × ℂ | r⁻¹ < ‖proj p‖} := by ext p; simp [h]
      rw [heq]; exact (isOpen_lt hproj.norm continuous_const).inter (isOpen_lt continuous_const hproj.norm)
    · have heq : {p : ℂ × ℂ | ‖proj p‖ < r ∧ (cut → r⁻¹ < ‖proj p‖)} =
          {p : ℂ × ℂ | ‖proj p‖ < r} := by ext p; simp [h]
      rw [heq]; exact isOpen_lt hproj.norm continuous_const
  exact (factor Prod.fst continuous_fst _).inter (factor Prod.snd continuous_snd _)

private theorem p59_isOpen_p1p1ChartDomain (r : ℝ) : IsOpen (p1p1ChartDomain r) := by
  have h1 : IsOpen {p : ℂ × ℂ | ‖p.1‖ < r ∧ (False → r⁻¹ < ‖p.1‖)} := by
    simpa using isOpen_lt continuous_fst.norm continuous_const
  have h2 : IsOpen {p : ℂ × ℂ | ‖p.2‖ < r ∧ (False → r⁻¹ < ‖p.2‖)} := by
    simpa using isOpen_lt continuous_snd.norm continuous_const
  exact h1.inter h2

private theorem p59_snd_apply_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] (m : ι) :
    Differentiable ℂ (fun v : E × (ι → ℂ) => v.2 m) :=
  (differentiable_apply m : Differentiable ℂ (fun f : ι → ℂ => f m)).comp
    (f := fun v : E × (ι → ℂ) => v.2) differentiable_snd

private theorem p59_k5Transition_diff [P59HoloHyp T_5_1_flat_transition_analytic_at]
    (i j : K5Chart) : DifferentiableOn ℂ (k5Transition i j) (k5Overlap i j) := by
  have hop : IsOpen (k5Overlap i j) := by
    have part : ∀ (P : Prop) (d : Fin 5), IsOpen {z : P9Pt | P → z d ≠ 0} := fun P d => by
      by_cases h : P
      · simpa only [h, true_implies] using
          (isOpen_ne_fun (continuous_apply d) continuous_const : IsOpen {z : P9Pt | z d ≠ 0})
      · simp [h]
    exact (part (i.1 ≠ j.1) 4).inter (part (i.2 ≠ j.2) 2)
  exact fun z hz => (hTr i j hop Subset.rfl z hz).differentiableAt.differentiableWithinAt

private theorem p59_ft13FlatPt_diff (σ : P1P1Chart) :
    Differentiable ℂ (fun v : (ℂ × ℂ) × (Index → ℂ) => ft13FlatPt σ v.1 v.2) := by
  have hflip : ∀ α : Index, Differentiable ℂ (fun v : (ℂ × ℂ) × (Index → ℂ) => ft13SympFlip v.2 α) :=
    fun α => (differentiable_const _).mul (p59_snd_apply_diff (E := ℂ × ℂ) (α.1 + 1, α.2 + 1))
  have hq0 : Differentiable ℂ (fun v : (ℂ × ℂ) × (Index → ℂ) => v.1.1) :=
    differentiable_fst.comp (f := fun v : (ℂ × ℂ) × (Index → ℂ) => v.1) differentiable_fst
  have hq1 : Differentiable ℂ (fun v : (ℂ × ℂ) × (Index → ℂ) => v.1.2) :=
    differentiable_snd.comp (f := fun v : (ℂ × ℂ) × (Index → ℂ) => v.1) differentiable_fst
  refine differentiable_pi.mpr fun m => ?_
  fin_cases m
  · exact (hflip _).add (hq1.mul (hflip _))
  · exact (hflip _).add (hq1.mul (hflip _))
  · exact hq0
  · exact ((hflip _).add (hq0.mul (hflip _))).neg
  · exact hq1

private theorem p59_ft13Vec4_diff :
    Differentiable ℂ (fun v : ((ℂ × ℂ) × ℂ) × ℂ => ft13Vec4 v.1.1.1 v.1.1.2 v.1.2 v.2) := by
  have h1 : Differentiable ℂ (fun v : ((ℂ × ℂ) × ℂ) × ℂ => v.1) := differentiable_fst
  have h11 : Differentiable ℂ (fun v : ((ℂ × ℂ) × ℂ) × ℂ => v.1.1) := differentiable_fst.comp h1
  have h111 : Differentiable ℂ (fun v : ((ℂ × ℂ) × ℂ) × ℂ => v.1.1.1) := differentiable_fst.comp h11
  have h112 : Differentiable ℂ (fun v : ((ℂ × ℂ) × ℂ) × ℂ => v.1.1.2) := differentiable_snd.comp h11
  have h12 : Differentiable ℂ (fun v : ((ℂ × ℂ) × ℂ) × ℂ => v.1.2) := differentiable_snd.comp h1
  refine differentiable_pi.mpr fun α => ?_
  rcases α with ⟨a, b⟩; fin_cases a <;> fin_cases b
  · exact h111
  · exact h112
  · exact h12
  · exact differentiable_snd

private theorem p59_p1p1Mult_one_diff (σ τ : P1P1Chart) :
    Differentiable ℂ (p1p1Mult 1 1 σ τ) := by
  have fac : ∀ (a b : Bool) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => p1FactorMult 1 a b (f p)) := fun a b f hf => by
    by_cases h : a = b
    · simp [p1FactorMult, h]
    · simp [p1FactorMult, h]; exact hf
  exact (fac σ.1 τ.1 Prod.fst differentiable_fst).mul (fac σ.2 τ.2 Prod.snd differentiable_snd)

private theorem p59_p1p1Coord_diff {r : ℝ} (hr : 1 < r) (σ τ : P1P1Chart) :
    DifferentiableOn ℂ (p1p1Coord σ τ) (p1p1Overlap r σ τ) := by
  have hpos : 0 < r⁻¹ := inv_pos.mpr (zero_lt_one.trans hr)
  refine DifferentiableOn.prodMk ?_ ?_
  · by_cases h : σ.1 = τ.1
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableOn_fst
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableOn_fst.inv fun p hp => norm_pos_iff.mp (hpos.trans (hp.1.2 h))
  · by_cases h : σ.2 = τ.2
    · simp only [p1FactorCoord, h, ↓reduceIte]; exact differentiableOn_snd
    · simp only [p1FactorCoord, h, ↓reduceIte]
      exact differentiableOn_snd.inv fun p hp => norm_pos_iff.mp (hpos.trans (hp.2.2 h))

private theorem p59_sourceDefect_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_ft13_flat_normal_v1]
    {k : ℕ} {V : Set (GenerationParam k)}
    {δ R₀ ρ₁ : ℝ} (hR₀ : 1 < R₀) (hρ₁δ : (1 + R₀) * ρ₁ ≤ δ)
    {h : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 i j l v.2)
      (V ×ˢ ft13TripleTube δ R₀ i j l))
    (σ τ υ : P1P1Chart) :
    DifferentiableOn ℂ
      (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) =>
        ft13SourceDefect (h u.1.1) σ τ υ u.1.2 u.2)
      ((V ×ˢ p1p1Overlap3 R₀ σ τ υ) ×ˢ Metric.ball (0 : Index → ℂ) ρ₁) := by
  have hR₀0 : 0 < R₀ := zero_lt_one.trans hR₀
  have hR₀_inv : 0 < R₀⁻¹ := inv_pos.mpr hR₀0
  let W0 := V ×ˢ p1p1Overlap3 R₀ σ τ υ
  have hflat_in : ∀ (q : ℂ × ℂ), q ∈ p1p1Overlap3 R₀ σ τ υ → ∀ (y : Index → ℂ), ‖y‖ < ρ₁ →
      ft13FlatPt σ q y ∈ k5Overlap σ.swap υ.swap ∧
      k5Transition σ.swap υ.swap (ft13FlatPt σ q y) ∈ ft13TripleTube δ R₀ σ.swap τ.swap υ.swap := by
    intro q hq y hy
    have hne1 : σ.1 ≠ υ.1 → q.1 ≠ 0 := fun h => norm_pos_iff.mp (hR₀_inv.trans (hq.1.2 (Or.inr h)))
    have hne2 : σ.2 ≠ υ.2 → q.2 ≠ 0 := fun h => norm_pos_iff.mp (hR₀_inv.trans (hq.2.2 (Or.inr h)))
    have hov : ft13FlatPt σ q y ∈ k5Overlap σ.swap υ.swap := ⟨fun h => hne2 h, fun h => hne1 h⟩
    have htr_eq : k5Transition σ.swap υ.swap (ft13FlatPt σ q y) = ft13FlatPt υ (p1p1Coord σ υ q) y :=
      hFN.2.2.2.1 σ υ q y hne1 hne2
    have hq_υ : p1p1Coord σ υ q ∈ p1p1Overlap3 R₀ υ τ σ := by
      refine ⟨?_, ?_⟩
      · by_cases h1 : σ.1 = υ.1
        · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte]
          exact ⟨hq.1.1, fun hc => hq.1.2 (hc.elim (fun h => Or.inl (h1.symm ▸ h))
            (fun h => absurd rfl h))⟩
        · simp only [p1p1Coord, p1FactorCoord, h1, ↓reduceIte]
          have hpos : 0 < ‖q.1‖ := hR₀_inv.trans (hq.1.2 (Or.inr h1))
          refine ⟨by rw [norm_inv]; exact (inv_lt_comm₀ hR₀0 hpos).mp (hq.1.2 (Or.inr h1)),
            fun _ => by rw [norm_inv]; exact inv_strictAnti₀ hpos hq.1.1⟩
      · by_cases h2 : σ.2 = υ.2
        · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte]
          exact ⟨hq.2.1, fun hc => hq.2.2 (hc.elim (fun h => Or.inl (h2.symm ▸ h))
            (fun h => absurd rfl h))⟩
        · simp only [p1p1Coord, p1FactorCoord, h2, ↓reduceIte]
          have hpos : 0 < ‖q.2‖ := hR₀_inv.trans (hq.2.2 (Or.inr h2))
          refine ⟨by rw [norm_inv]; exact (inv_lt_comm₀ hR₀0 hpos).mp (hq.2.2 (Or.inr h2)),
            fun _ => by rw [norm_inv]; exact inv_strictAnti₀ hpos hq.2.1⟩
    have htube : ft13FlatPt υ (p1p1Coord σ υ q) y ∈ k5Tube δ R₀ :=
      hFN.2.2.2.2.2.2.2.2.1 hρ₁δ υ (p1p1Coord σ υ q) hq_υ.1.1 hq_υ.2.1 y hy
    have hcoords : ((ft13FlatPt υ (p1p1Coord σ υ q) y) 2, (ft13FlatPt υ (p1p1Coord σ υ q) y) 4) =
        p1p1Coord σ υ q := rfl
    refine ⟨hov, ?_⟩
    rw [htr_eq]
    refine ⟨htube, ?_⟩
    rw [hcoords]
    simpa only [Prod.swap_swap] using hq_υ
  have hfst_fst : Differentiable ℂ
      (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) => u.1.1) :=
    differentiable_fst.comp (f := fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) => u.1)
      differentiable_fst
  have hfst_snd : Differentiable ℂ
      (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) => u.1.2) :=
    differentiable_snd.comp (f := fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) => u.1)
      differentiable_fst
  have hmult : DifferentiableOn ℂ (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) =>
      (k5Multiplier σ.swap υ.swap (ft13FlatPt σ u.1.2 u.2))⁻¹) (W0 ×ˢ Metric.ball 0 ρ₁) := by
    have heq : (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) =>
        (k5Multiplier σ.swap υ.swap (ft13FlatPt σ u.1.2 u.2))⁻¹) =
        fun u => p1p1Mult 1 1 σ υ u.1.2 := funext fun u => by
      rw [hFN.2.2.2.2.2.2.1 σ.swap υ.swap]; simp [ft13FlatPt]
    rw [heq]
    exact ((p59_p1p1Mult_one_diff σ υ).comp hfst_snd).differentiableOn
  have hflat_d : Differentiable ℂ (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) =>
      ft13FlatPt σ u.1.2 u.2) :=
    (p59_ft13FlatPt_diff σ).comp (hfst_snd.prodMk differentiable_snd)
  have htr_d : DifferentiableOn ℂ (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) =>
      k5Transition σ.swap υ.swap (ft13FlatPt σ u.1.2 u.2)) (W0 ×ˢ Metric.ball 0 ρ₁) :=
    (p59_k5Transition_diff σ.swap υ.swap).comp hflat_d.differentiableOn
      fun u hu => (hflat_in u.1.2 hu.1.2 u.2 (mem_ball_zero_iff.mp hu.2)).1
  have hcomp : DifferentiableOn ℂ (fun u : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) =>
      h u.1.1 σ.swap τ.swap υ.swap (k5Transition σ.swap υ.swap (ft13FlatPt σ u.1.2 u.2)))
      (W0 ×ˢ Metric.ball 0 ρ₁) :=
    (hh σ.swap τ.swap υ.swap).comp (hfst_fst.differentiableOn.prodMk htr_d)
      fun u hu => ⟨hu.1.1, (hflat_in u.1.2 hu.1.2 u.2 (mem_ball_zero_iff.mp hu.2)).2⟩
  exact hmult.mul hcomp

private theorem p59_normalPart_coeff_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_ft13_flat_normal_v1]
    [P59HoloHyp T_holo_circle_integral_differentiable]
    {k : ℕ} {V : Set (GenerationParam k)} (hV : IsOpen V)
    {δ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : 1 < R₀)
    {h : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 i j l v.2)
      (V ×ˢ ft13TripleTube δ R₀ i j l))
    (m : ℕ) (e : Index →₀ ℕ) (σ τ υ : P1P1Chart) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => (ft13NormalPart m (h v.1) σ τ υ v.2).coeff e)
      (V ×ˢ p1p1Overlap3 R₀ σ τ υ) := by
  let ρ : ℝ := δ / (3 * (1 + R₀))
  let ρ₁ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < ρ₁ := by
    dsimp [ρ, ρ₁]
    have hden : 0 < 1 + R₀ := by positivity
    have h1 : (2 : ℝ) * (1 + R₀) < 3 * (1 + R₀) := by linarith
    exact div_lt_div_of_pos_left hδ (by positivity) h1
  have hρ₁δ : (1 + R₀) * ρ₁ ≤ δ := by
    dsimp [ρ₁]
    have hne : (1 + R₀) ≠ 0 := by positivity
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [hne]
    linarith
  let W0 := V ×ˢ p1p1Overlap3 R₀ σ τ υ
  have hW0_open : IsOpen W0 := hV.prod (p59_isOpen_p1p1Overlap3 R₀ σ τ υ)
  let G : (GenerationParam k × (ℂ × ℂ)) × (Index → ℂ) → ℂ :=
    fun u => ft13SourceDefect (h u.1.1) σ τ υ u.1.2 u.2
  have hG_diff : DifferentiableOn ℂ G (W0 ×ˢ Metric.ball (0 : Index → ℂ) ρ₁) :=
    p59_sourceDefect_joint_diff hR₀ hρ₁δ hh σ τ υ
  let K : ℕ → ℂ → ℂ := fun d w => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (d + 1))⁻¹
  have hK_cont : ∀ d, ContinuousOn (K d) (Metric.sphere (0 : ℂ) |ρ|) := fun d =>
    continuousOn_const.mul ((continuousOn_id.pow (d + 1)).inv₀ fun w hw => by
      have hwn : ‖w‖ = ρ := by simpa [abs_of_pos hρ] using mem_sphere_zero_iff_norm.mp hw
      exact pow_ne_zero _ (norm_pos_iff.mp (hwn.symm ▸ hρ)))
  let Bρ₁ : Set ℂ := Metric.ball (0 : ℂ) ρ₁
  have hS_sub : Metric.sphere (0 : ℂ) |ρ| ⊆ Bρ₁ := fun w hw => by
    rw [mem_ball_zero_iff]
    have hwn : ‖w‖ = ρ := by simpa [abs_of_pos hρ] using mem_sphere_zero_iff_norm.mp hw
    exact hwn.symm ▸ hρ_lt
  have hci_step : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      {U : Set E} (hU : IsOpen U) {F : E × ℂ → ℂ} (hF : DifferentiableOn ℂ F (U ×ˢ Bρ₁)) (d : ℕ),
      DifferentiableOn ℂ (fun x => circleIntegral (fun w => K d w * F (x, w)) 0 ρ) U := by
    intro E _ _ _ U hU F hF d
    have hcont : ContinuousOn (fun p : E × ℂ => K d p.2 * F (p.1, p.2)) (U ×ˢ Metric.sphere 0 |ρ|) :=
      ((hK_cont d).comp continuousOn_snd fun _ hp => hp.2).mul
        (hF.continuousOn.mono fun _ hp => ⟨hp.1, hS_sub hp.2⟩)
    have hslice : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|,
        DifferentiableOn ℂ (fun x : E => K d w * F (x, w)) U := fun w hw =>
      (differentiableOn_const (K d w)).mul
        (hF.comp (differentiableOn_id.prodMk (differentiableOn_const w)) fun _ hx => ⟨hx, hS_sub hw⟩)
    exact hCI E U (fun x w => K d w * F (x, w)) 0 ρ hU hcont hslice
  have hstep4 : DifferentiableOn ℂ
      (fun u : ((((GenerationParam k × (ℂ × ℂ)) × ℂ) × ℂ) × ℂ) × ℂ =>
        G (u.1.1.1.1, ft13Vec4 u.1.1.1.2 u.1.1.2 u.1.2 u.2))
      ((((W0 ×ˢ Bρ₁) ×ˢ Bρ₁) ×ˢ Bρ₁) ×ˢ Bρ₁) := by
    let T4 := ((((GenerationParam k × (ℂ × ℂ)) × ℂ) × ℂ) × ℂ) × ℂ
    have hu1 : Differentiable ℂ (fun u : T4 => u.1) := differentiable_fst
    have hu11 : Differentiable ℂ (fun u : T4 => u.1.1) := differentiable_fst.comp hu1
    have hu111 : Differentiable ℂ (fun u : T4 => u.1.1.1) := differentiable_fst.comp hu11
    have hmap : Differentiable ℂ (fun u : T4 =>
        (u.1.1.1.1, ft13Vec4 u.1.1.1.2 u.1.1.2 u.1.2 u.2)) :=
      (differentiable_fst.comp hu111).prodMk
        (p59_ft13Vec4_diff.comp
          ((((differentiable_snd.comp hu111).prodMk
              (differentiable_snd.comp hu11)).prodMk
            (differentiable_snd.comp hu1)).prodMk differentiable_snd))
    refine hG_diff.comp hmap.differentiableOn fun u hu => ?_
    refine ⟨hu.1.1.1.1, mem_ball_zero_iff.mpr ((pi_norm_lt_iff (hρ.trans hρ_lt)).mpr fun α => ?_)⟩
    rcases α with ⟨a, b⟩; fin_cases a <;> fin_cases b
    · exact mem_ball_zero_iff.mp hu.1.1.1.2
    · exact mem_ball_zero_iff.mp hu.1.1.2
    · exact mem_ball_zero_iff.mp hu.1.2
    · exact mem_ball_zero_iff.mp hu.2
  have hstep3 := hci_step (((hW0_open.prod isOpen_ball).prod isOpen_ball).prod isOpen_ball) hstep4 (e (1, 1))
  have hstep2 := hci_step ((hW0_open.prod isOpen_ball).prod isOpen_ball) hstep3 (e (1, 0))
  have hstep1 := hci_step (hW0_open.prod isOpen_ball) hstep2 (e (0, 1))
  have hstep0 := hci_step hW0_open hstep1 (e (0, 0))
  by_cases hdeg : e.degree = m
  · refine hstep0.congr fun v hv => ?_
    have hcoeff : (ft13NormalPart m (h v.1) σ τ υ v.2).coeff e =
        ft13TaylorCoeff4 (ft13SourceDefect (h v.1) σ τ υ v.2) e := by
      unfold ft13NormalPart ft13TaylorPoly4
      rw [coeff_sum, Finset.sum_eq_single e]
      · simp
      · intro d _ hde; simp [coeff_monomial, hde]
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hdeg) hnot
    have hslice_y : DifferentiableOn ℂ (ft13SourceDefect (h v.1) σ τ υ v.2) (Metric.ball 0 ρ₁) :=
      hG_diff.comp (f := fun y : Index → ℂ => (v, y))
        ((differentiableOn_const v).prodMk differentiableOn_id) fun y hy => ⟨hv, hy⟩
    rw [hcoeff, hFN.2.2.2.2.2.2.2.2.2.2.2.2.1 hρ hρ_lt hslice_y e]
    rfl
  · have hzero : EqOn (fun v : GenerationParam k × (ℂ × ℂ) =>
        (ft13NormalPart m (h v.1) σ τ υ v.2).coeff e) (fun _ => 0) W0 := fun v _ =>
      (hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (h v.1) σ τ υ v.2).coeff_eq_zero hdeg
    exact (differentiableOn_const (0 : ℂ)).congr hzero

private theorem p59_laurentNorth_param_diff [P59HoloHyp T_holo_circle_integral_differentiable]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {s R : ℝ} (hs1 : 1 < s) (hsR : s < R)
    {F : E × ℂ → ℂ} {ζ : E → ℂ}
    (hF : DifferentiableOn ℂ F (U ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}))
    (hζ_d : DifferentiableOn ℂ ζ U) (hζ_lt : ∀ x ∈ U, ‖ζ x‖ < s) :
    DifferentiableOn ℂ (fun x => p1LaurentNorth s (fun w => F (x, w)) (ζ x)) U := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hRinv_s : R⁻¹ < s := (inv_lt_one_of_one_lt₀ (hs1.trans hsR)).trans hs1
  have hmaps : MapsTo id (U ×ˢ Metric.sphere (0 : ℂ) |s|)
      (U ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := fun p hp => by
    have hwn : ‖p.2‖ = s := by simpa [abs_of_pos hs0] using mem_sphere_zero_iff_norm.mp hp.2
    exact ⟨hp.1, hwn.symm ▸ hRinv_s, hwn.symm ▸ hsR⟩
  have hcont : ContinuousOn (fun p : E × ℂ => (p.2 - ζ p.1)⁻¹ * F (p.1, p.2))
      (U ×ˢ Metric.sphere (0 : ℂ) |s|) := by
    refine ((continuousOn_snd.sub (hζ_d.continuousOn.comp continuousOn_fst fun _ hp => hp.1)).inv₀
      fun p hp heq => ?_).mul (hF.continuousOn.mono hmaps)
    have hwn : ‖p.2‖ = s := by simpa [abs_of_pos hs0] using mem_sphere_zero_iff_norm.mp hp.2
    have : p.2 = ζ p.1 := sub_eq_zero.mp heq
    linarith [this ▸ hwn, hζ_lt p.1 hp.1]
  have hslice : ∀ w ∈ Metric.sphere (0 : ℂ) |s|,
      DifferentiableOn ℂ (fun x : E => (w - ζ x)⁻¹ * F (x, w)) U := by
    intro w hw
    have hwn : ‖w‖ = s := by simpa [abs_of_pos hs0] using mem_sphere_zero_iff_norm.mp hw
    refine (((differentiableOn_const w).sub hζ_d).inv fun x hx heq => ?_).mul
      (hF.comp (differentiableOn_id.prodMk (differentiableOn_const w))
        fun x hx => ⟨hx, hwn.symm ▸ hRinv_s, hwn.symm ▸ hsR⟩)
    have : w = ζ x := sub_eq_zero.mp heq
    linarith [this ▸ hwn, hζ_lt x hx]
  have hci := hCI E U (fun x w => (w - ζ x)⁻¹ * F (x, w)) 0 s hU hcont hslice
  exact (hci.const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)).neg

private theorem p59_laurentSouth_param_diff [P59HoloHyp T_holo_circle_integral_differentiable]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {s R : ℝ} (hs1 : 1 < s) (hsR : s < R)
    {F : E × ℂ → ℂ} {ξ : E → ℂ}
    (hF : DifferentiableOn ℂ F (U ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}))
    (hξ_d : DifferentiableOn ℂ ξ U) (hξ_lt : ∀ x ∈ U, ‖ξ x‖ < s) :
    DifferentiableOn ℂ (fun x => p1LaurentSouth s (fun w => F (x, w)) (ξ x)) U := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hRinv_sinv : R⁻¹ < s⁻¹ := inv_strictAnti₀ hs0 hsR
  have hsinv_R : s⁻¹ < R := (inv_lt_one_of_one_lt₀ hs1).trans (hs1.trans hsR)
  have hmaps : MapsTo id (U ×ˢ Metric.sphere (0 : ℂ) |s⁻¹|)
      (U ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := fun p hp => by
    have hwn : ‖p.2‖ = s⁻¹ := by
      simpa [abs_of_pos (inv_pos.mpr hs0)] using mem_sphere_zero_iff_norm.mp hp.2
    exact ⟨hp.1, hwn.symm ▸ hRinv_sinv, hwn.symm ▸ hsinv_R⟩
  have hcont : ContinuousOn (fun p : E × ℂ => (1 - p.2 * ξ p.1)⁻¹ * F (p.1, p.2))
      (U ×ˢ Metric.sphere (0 : ℂ) |s⁻¹|) := by
    refine ((continuousOn_const.sub (continuousOn_snd.mul
      (hξ_d.continuousOn.comp continuousOn_fst fun _ hp => hp.1))).inv₀ fun p hp heq => ?_).mul
      (hF.continuousOn.mono hmaps)
    have hwn : ‖p.2‖ = s⁻¹ := by
      simpa [abs_of_pos (inv_pos.mpr hs0)] using mem_sphere_zero_iff_norm.mp hp.2
    have hlt : ‖p.2 * ξ p.1‖ < 1 := by
      rw [norm_mul, hwn]
      have := mul_lt_mul_of_pos_left (hξ_lt p.1 hp.1) (inv_pos.mpr hs0)
      rwa [inv_mul_cancel₀ hs0.ne'] at this
    have h1 : p.2 * ξ p.1 = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at hlt; linarith
  have hslice : ∀ w ∈ Metric.sphere (0 : ℂ) |s⁻¹|,
      DifferentiableOn ℂ (fun x : E => (1 - w * ξ x)⁻¹ * F (x, w)) U := by
    intro w hw
    have hwn : ‖w‖ = s⁻¹ := by
      simpa [abs_of_pos (inv_pos.mpr hs0)] using mem_sphere_zero_iff_norm.mp hw
    refine (((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const w).mul hξ_d)).inv
      fun x hx heq => ?_).mul
      (hF.comp (differentiableOn_id.prodMk (differentiableOn_const w))
        fun x hx => ⟨hx, hwn.symm ▸ hRinv_sinv, hwn.symm ▸ hsinv_R⟩)
    have hlt : ‖w * ξ x‖ < 1 := by
      rw [norm_mul, hwn]
      have := mul_lt_mul_of_pos_left (hξ_lt x hx) (inv_pos.mpr hs0)
      rwa [inv_mul_cancel₀ hs0.ne'] at this
    have h1 : w * ξ x = 1 := (sub_eq_zero.mp heq).symm
    rw [h1, norm_one] at hlt; linarith
  have hci := hCI E U (fun x w => (1 - w * ξ x)⁻¹ * F (x, w)) 0 s⁻¹ hU hcont hslice
  exact hci.const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)

private theorem p59_nativeEdges_param_diff
    [P59HoloHyp T_holo_circle_integral_differentiable]
    {k : ℕ} {V : Set (GenerationParam k)} (hV : IsOpen V)
    {s R₀ : ℝ} (hs1 : 1 < s) (hsR : s < R₀)
    {e : GenerationParam k → P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ}
    (he : ∀ σ τ υ, DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => e v.1 σ τ υ v.2) (V ×ˢ p1p1Overlap3 R₀ σ τ υ))
    (a b : P1P1Chart) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => contactRepairNativeEdges s (e v.1) a b v.2)
      (V ×ˢ p1p1Overlap s a b) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hR₀0 : 0 < R₀ := hs0.trans hsR
  let U := V ×ˢ p1p1Overlap s a b
  have hU_open : IsOpen U := hV.prod (p59_isOpen_p1p1Overlap s a b)
  have hq1_diff : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => v.2.1) U :=
    (differentiable_fst.comp (f := fun v : GenerationParam k × (ℂ × ℂ) => v.2)
      differentiable_snd).differentiableOn
  have hq2_diff : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => v.2.2) U :=
    (differentiable_snd.comp (f := fun v : GenerationParam k × (ℂ × ℂ) => v.2)
      differentiable_snd).differentiableOn
  have hF_diff : ∀ {f1 : GenerationParam k × (ℂ × ℂ) → ℂ},
      DifferentiableOn ℂ f1 U →
      (∀ v ∈ U, R₀⁻¹ < ‖f1 v‖ ∧ ‖f1 v‖ < R₀) →
      DifferentiableOn ℂ (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ =>
        e p.1.1 contactRepairNN contactRepairNS contactRepairSS (f1 p.1, p.2) -
        e p.1.1 contactRepairNN contactRepairSN contactRepairSS (f1 p.1, p.2))
        (U ×ˢ {w : ℂ | R₀⁻¹ < ‖w‖ ∧ ‖w‖ < R₀}) := by
    intro f1 hf1 hf1_bd
    have hp11 : Differentiable ℂ (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1.1) :=
      differentiable_fst.comp (f := fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1)
        differentiable_fst
    have harg : DifferentiableOn ℂ (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ =>
        (p.1.1, (f1 p.1, p.2))) (U ×ˢ {w : ℂ | R₀⁻¹ < ‖w‖ ∧ ‖w‖ < R₀}) :=
      hp11.differentiableOn.prodMk
        ((hf1.comp differentiableOn_fst fun _ hp => hp.1).prodMk differentiableOn_snd)
    exact ((he _ _ _).comp harg fun p hp =>
      ⟨hp.1.1, ⟨(hf1_bd p.1 hp.1).2, fun _ => (hf1_bd p.1 hp.1).1⟩, ⟨hp.2.2, fun _ => hp.2.1⟩⟩).sub
      ((he _ _ _).comp harg fun p hp =>
      ⟨hp.1.1, ⟨(hf1_bd p.1 hp.1).2, fun _ => (hf1_bd p.1 hp.1).1⟩, ⟨hp.2.2, fun _ => hp.2.1⟩⟩)
  rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · exact p59_laurentNorth_param_diff hU_open hs1 hsR
      (hF_diff hq1_diff fun v hv =>
        ⟨(inv_strictAnti₀ hs0 hsR).trans (hv.2.1.2 (by decide)), hv.2.1.1.trans hsR⟩)
      hq2_diff fun v hv => hv.2.2.1
  · have hN := p59_laurentNorth_param_diff hU_open hs1 hsR
      (hF_diff hq1_diff fun v hv =>
        ⟨(inv_strictAnti₀ hs0 hsR).trans (hv.2.1.2 (by decide)), hv.2.1.1.trans hsR⟩)
      hq2_diff fun v hv => hv.2.2.1
    have he2 : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) =>
        e v.1 contactRepairNN contactRepairSN contactRepairSS v.2) U :=
      (he _ _ _).mono fun v hv =>
        ⟨hv.1, ⟨hv.2.1.1.trans hsR, fun _ => (inv_strictAnti₀ hs0 hsR).trans (hv.2.1.2 (by decide))⟩,
         ⟨hv.2.2.1.trans hsR, fun _ => (inv_strictAnti₀ hs0 hsR).trans (hv.2.2.2 (by decide))⟩⟩
    exact hN.sub he2
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · have hS := p59_laurentSouth_param_diff hU_open hs1 hsR
      (hF_diff hq1_diff fun v hv =>
        ⟨(inv_strictAnti₀ hs0 hsR).trans (hv.2.1.2 (by decide)), hv.2.1.1.trans hsR⟩)
      hq2_diff fun v hv => hv.2.2.1
    exact (hq2_diff.pow 2).mul hS
  · exact differentiableOn_const 0
  · have hinv_d : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => (v.2.1)⁻¹) U :=
      hq1_diff.inv fun v hv =>
        norm_pos_iff.mp ((inv_pos.mpr hs0).trans (hv.2.1.2 (by decide)))
    have hinv_bd : ∀ v ∈ U, R₀⁻¹ < ‖(v.2.1)⁻¹‖ ∧ ‖(v.2.1)⁻¹‖ < R₀ := fun v hv => by
      have hpos : 0 < ‖v.2.1‖ := (inv_pos.mpr hs0).trans (hv.2.1.2 (by decide))
      rw [norm_inv]
      exact ⟨inv_strictAnti₀ hpos (hv.2.1.1.trans hsR),
        (inv_lt_comm₀ hR₀0 hpos).mp ((inv_strictAnti₀ hs0 hsR).trans (hv.2.1.2 (by decide)))⟩
    have hN := p59_laurentNorth_param_diff hU_open hs1 hsR (hF_diff hinv_d hinv_bd)
      hq2_diff fun v hv => hv.2.2.1
    have he3 : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) =>
        e v.1 contactRepairNN contactRepairSN contactRepairNS ((v.2.1)⁻¹, v.2.2)) U :=
      (he _ _ _).comp (differentiableOn_fst.prodMk (hinv_d.prodMk hq2_diff)) fun v hv =>
        ⟨hv.1, ⟨(hinv_bd v hv).2, fun _ => (hinv_bd v hv).1⟩,
         ⟨hv.2.2.1.trans hsR, fun _ => (inv_strictAnti₀ hs0 hsR).trans (hv.2.2.2 (by decide))⟩⟩
    exact hq1_diff.mul (he3.sub hN)
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0

private theorem p59_contourCochain_param_diff
    [P59HoloHyp T_5_ft13_repair_series_v1]
    [P59HoloHyp T_holo_circle_integral_differentiable]
    {k : ℕ} {V : Set (GenerationParam k)} (hV : IsOpen V)
    {s R₀ : ℝ} (hs1 : 1 < s) (hsR : s < R₀)
    {e : GenerationParam k → P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ}
    (he : ∀ σ τ υ, DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => e v.1 σ τ υ v.2) (V ×ˢ p1p1Overlap3 R₀ σ τ υ))
    (i j : P1P1Chart) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => contactRepairContourCochain s (e v.1) i j v.2)
      (V ×ˢ p1p1Overlap s i j) := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  unfold contactRepairContourCochain
  split_ifs with heq hlt
  · subst heq
    exact (he i i i).mono fun v hv =>
      ⟨hv.1, ⟨hv.2.1.1.trans hsR, fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩,
       ⟨hv.2.2.1.trans hsR, fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩⟩
  · exact p59_nativeEdges_param_diff hV hs1 hsR he i j
  · have h1 : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => e v.1 i j i v.2)
        (V ×ˢ p1p1Overlap s i j) :=
      (he i j i).mono fun v hv =>
        ⟨hv.1, ⟨hv.2.1.1.trans hsR, fun hc => (inv_strictAnti₀ hs0 hsR).trans
            (hv.2.1.2 (hc.elim id (fun h => absurd rfl h)))⟩,
         ⟨hv.2.2.1.trans hsR, fun hc => (inv_strictAnti₀ hs0 hsR).trans
            (hv.2.2.2 (hc.elim id (fun h => absurd rfl h)))⟩⟩
    have h2 : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => e v.1 i i i v.2)
        (V ×ˢ p1p1Overlap s i j) :=
      (he i i i).mono fun v hv =>
        ⟨hv.1, ⟨hv.2.1.1.trans hsR, fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩,
         ⟨hv.2.2.1.trans hsR, fun hc => hc.elim (fun h => absurd rfl h) (fun h => absurd rfl h)⟩⟩
    have h3 : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) =>
        p1p1Read 1 1 i j (contactRepairNativeEdges s (e v.1) j i) v.2)
        (V ×ˢ p1p1Overlap s i j) := by
      unfold p1p1Read
      have hmap : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => (v.1, p1p1Coord i j v.2))
          (V ×ˢ p1p1Overlap s i j) :=
        differentiableOn_fst.prodMk
          ((p59_p1p1Coord_diff hs1 i j).comp differentiableOn_snd fun _ hv => hv.2)
      have hm1 : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => p1p1Mult 1 1 i j v.2)
          (V ×ˢ p1p1Overlap s i j) :=
        ((p59_p1p1Mult_one_diff i j).comp (f := fun v : GenerationParam k × (ℂ × ℂ) => v.2)
          differentiable_snd).differentiableOn
      have hnat_ji := p59_nativeEdges_param_diff hV hs1 hsR he j i
      have hnat_comp : DifferentiableOn ℂ
          (fun v : GenerationParam k × (ℂ × ℂ) =>
            contactRepairNativeEdges s (e v.1) j i (p1p1Coord i j v.2))
          (V ×ˢ p1p1Overlap s i j) :=
        fun v hv =>
          DifferentiableWithinAt.comp
            (g := fun u : GenerationParam k × (ℂ × ℂ) => contactRepairNativeEdges s (e u.1) j i u.2)
            (f := fun u : GenerationParam k × (ℂ × ℂ) => (u.1, p1p1Coord i j u.2))
            v (hnat_ji (v.1, p1p1Coord i j v.2) ⟨hv.1, hSer.2.2.1 hs0 hv.2⟩) (hmap v hv)
            (show MapsTo (fun u : GenerationParam k × (ℂ × ℂ) => (u.1, p1p1Coord i j u.2))
              (V ×ˢ p1p1Overlap s i j) (V ×ˢ p1p1Overlap s j i) from
              fun u hu => ⟨hu.1, hSer.2.2.1 hs0 hu.2⟩)
      exact fun v hv => (hm1 v hv).mul (hnat_comp v hv)
    exact (h1.add h2).sub h3

private theorem p59_linePrimitive_param_diff
    [P59HoloHyp T_holo_circle_integral_differentiable]
    {k : ℕ} {V : Set (GenerationParam k)} (hV : IsOpen V)
    {r s : ℝ} (hr1 : 1 < r) (hrs : r < s)
    {c : GenerationParam k → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ}
    (hc : ∀ i j, DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => c v.1 i j v.2) (V ×ˢ p1p1Overlap s i j))
    (σ : P1P1Chart) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) =>
        contactRepairLinePrimitive (E := ℂ) 2 2 s r (fun a b _ q => c v.1 a b q) σ 0 v.2)
      (V ×ˢ p1p1ChartDomain r) := by
  let r₁ := (r + s) / 2
  let r₂ := (r + r₁) / 2
  have hr_r₁ : r < r₁ := by dsimp [r₁]; linarith
  have hr₁_s : r₁ < s := by dsimp [r₁]; linarith
  have h1_r₁ : 1 < r₁ := hr1.trans hr_r₁
  have hr_r₂ : r < r₂ := by dsimp [r₂]; linarith
  have hr₂_r₁ : r₂ < r₁ := by dsimp [r₂]; linarith
  have h1_r₂ : 1 < r₂ := hr1.trans hr_r₂
  have hr₂_s : r₂ < s := hr₂_r₁.trans hr₁_s
  have hs0 : 0 < s := (zero_lt_one.trans h1_r₁).trans hr₁_s
  have hs_inv : 0 < s⁻¹ := inv_pos.mpr hs0
  let U1 : Set (GenerationParam k × (ℂ × ℂ)) :=
    V ×ˢ {q : ℂ × ℂ | ‖q.1‖ < r₁ ∧ ‖q.2‖ < s}
  have hU1_open : IsOpen U1 :=
    hV.prod ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  have hf1_diff : ∀ τ : P1P1Chart, DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) =>
        contactRepairFactor1 (E := ℂ) 2 r₁ (fun a b _ q => c v.1 a b q) τ 0 v.2) U1 := by
    intro τ
    have hF_map : DifferentiableOn ℂ
        (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => (p.1.1, (p.2, p.1.2.2)))
        (U1 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) :=
      ((differentiable_fst.comp (f := fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1)
          differentiable_fst).differentiableOn).prodMk
        (differentiableOn_snd.prodMk
          ((differentiable_snd.comp (differentiable_snd.comp
            (f := fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1)
            differentiable_fst)).differentiableOn))
    have hF : DifferentiableOn ℂ (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ =>
        c p.1.1 (false, τ.2) (true, τ.2) (p.2, p.1.2.2))
        (U1 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) :=
      (hc (false, τ.2) (true, τ.2)).comp hF_map
        fun p hp => ⟨hp.1.1, ⟨hp.2.2, fun _ => hp.2.1⟩, ⟨hp.1.2.2, fun h => absurd rfl h⟩⟩
    have hq1_d : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => v.2.1) U1 :=
      (differentiable_fst.comp differentiable_snd).differentiableOn
    unfold contactRepairFactor1
    split_ifs
    · exact (hq1_d.pow ((2 : ℤ) + 1).toNat).mul
        (p59_laurentSouth_param_diff hU1_open h1_r₁ hr₁_s hF hq1_d fun _ hv => hv.2.1)
    · exact p59_laurentNorth_param_diff hU1_open h1_r₁ hr₁_s hF hq1_d fun _ hv => hv.2.1
  let U2 : Set (GenerationParam k × (ℂ × ℂ)) := V ×ˢ p1p1ChartDomain r
  have hU2_open : IsOpen U2 := hV.prod (p59_isOpen_p1p1ChartDomain r)
  have hU2_sub : U2 ⊆ U1 := fun _ hv => ⟨hv.1, hv.2.1.1.trans hr_r₁, hv.2.2.1.trans hrs⟩
  have hv_diff : DifferentiableOn ℂ
      (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ =>
        c p.1.1 (σ.1, false) (σ.1, true) (p.1.2.1, p.2) -
          p1p1CechDelta0 2 2
            (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ (fun a b _ q => c p.1.1 a b q) l 0)
            (σ.1, false) (σ.1, true) (p.1.2.1, p.2))
      (U2 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) := by
    have hdelta : ∀ p : (GenerationParam k × (ℂ × ℂ)) × ℂ,
        p1p1CechDelta0 2 2
          (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ (fun a b _ q => c p.1.1 a b q) l 0)
          (σ.1, false) (σ.1, true) (p.1.2.1, p.2) =
        p.2 ^ 2 * contactRepairFactor1 (E := ℂ) 2 r₁ (fun a b _ q => c p.1.1 a b q)
          (σ.1, true) 0 (p.1.2.1, p.2⁻¹) -
        contactRepairFactor1 (E := ℂ) 2 r₁ (fun a b _ q => c p.1.1 a b q)
          (σ.1, false) 0 (p.1.2.1, p.2) := fun p => by
      simp [p1p1CechDelta0, p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord]
    simp_rw [hdelta]
    have hc_map : DifferentiableOn ℂ
        (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => (p.1.1, (p.1.2.1, p.2)))
        (U2 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) :=
      ((differentiable_fst.comp (f := fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1)
          differentiable_fst).differentiableOn).prodMk
        (((differentiable_fst.comp (differentiable_snd.comp
            (f := fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1)
            differentiable_fst)).differentiableOn).prodMk
          differentiableOn_snd)
    have hc_d : DifferentiableOn ℂ (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ =>
        c p.1.1 (σ.1, false) (σ.1, true) (p.1.2.1, p.2)) (U2 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) :=
      (hc (σ.1, false) (σ.1, true)).comp hc_map
        fun p hp => ⟨hp.1.1, ⟨hp.1.2.1.1.trans hrs, fun h => absurd rfl h⟩, ⟨hp.2.2, fun _ => hp.2.1⟩⟩
    have hf_t_map : DifferentiableOn ℂ
        (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => (p.1.1, (p.1.2.1, p.2⁻¹)))
        (U2 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) :=
      ((differentiable_fst.comp (f := fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1)
          differentiable_fst).differentiableOn).prodMk
        (((differentiable_fst.comp (differentiable_snd.comp
            (f := fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ => p.1)
            differentiable_fst)).differentiableOn).prodMk
          (differentiableOn_snd.inv fun p hp => norm_pos_iff.mp (hs_inv.trans hp.2.1)))
    have hf_t : DifferentiableOn ℂ (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ =>
        contactRepairFactor1 (E := ℂ) 2 r₁ (fun a b _ q => c p.1.1 a b q)
          (σ.1, true) 0 (p.1.2.1, p.2⁻¹)) (U2 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) := by
      refine (hf1_diff (σ.1, true)).comp hf_t_map
        fun p hp => ⟨hp.1.1, hp.1.2.1.1.trans hr_r₁, ?_⟩
      have hw0 : 0 < ‖p.2‖ := hs_inv.trans hp.2.1
      rw [norm_inv]
      exact (inv_lt_comm₀ hs0 hw0).mp hp.2.1
    have hf_f : DifferentiableOn ℂ (fun p : (GenerationParam k × (ℂ × ℂ)) × ℂ =>
        contactRepairFactor1 (E := ℂ) 2 r₁ (fun a b _ q => c p.1.1 a b q)
          (σ.1, false) 0 (p.1.2.1, p.2)) (U2 ×ˢ {w : ℂ | s⁻¹ < ‖w‖ ∧ ‖w‖ < s}) :=
      (hf1_diff (σ.1, false)).comp hc_map
        fun p hp => ⟨hp.1.1, hp.1.2.1.1.trans hr_r₁, hp.2.2⟩
    exact hc_d.sub (((differentiableOn_snd.pow 2).mul hf_t).sub hf_f)
  have hq2_d : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) => v.2.2) U2 :=
    (differentiable_snd.comp differentiable_snd).differentiableOn
  have hf2_diff : DifferentiableOn ℂ (fun v : GenerationParam k × (ℂ × ℂ) =>
      contactRepairFactor2 (E := ℂ) 2 r₂
        (fun a b t q => c v.1 a b q - p1p1CechDelta0 2 2
          (fun l => contactRepairFactor1 (E := ℂ) 2 r₁ (fun u w _ z => c v.1 u w z) l t) a b q)
        σ 0 v.2) U2 := by
    unfold contactRepairFactor2
    split_ifs
    · exact (hq2_d.pow ((2 : ℤ) + 1).toNat).mul
        (p59_laurentSouth_param_diff hU2_open h1_r₂ hr₂_s hv_diff hq2_d
          fun _ hv => hv.2.2.1.trans hr_r₂)
    · exact p59_laurentNorth_param_diff hU2_open h1_r₂ hr₂_s hv_diff hq2_d
        fun _ hv => hv.2.2.1.trans hr_r₂
  exact ((hf1_diff σ).mono hU2_sub).add hf2_diff

/-! ## Polynomial coefficient differentiability over any normed space `E` -/

private theorem p59_finsupp_deg_sum (d : Index →₀ ℕ) : d.degree = ∑ α : Index, d α := by
  change ∑ α ∈ d.support, d α = ∑ α : Index, d α
  exact Finset.sum_subset (Finset.subset_univ _) fun α _ hα => Finsupp.notMem_support_iff.mp hα

private theorem p59_finsupp_wt_deg (d : Index →₀ ℕ) :
    (Finsupp.weight 1) d = d.degree := by
  change (Finsupp.weight (fun _ : Index => (1 : ℕ))) d = Finsupp.degree d
  rw [← Finsupp.degree_eq_weight_one]

private theorem p59_d5_coeff_add (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P + Q).coeff e = P.coeff e + Q.coeff e := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem p59_d5_coeff_sub (P Q : D5Poly) (e : Index →₀ ℕ) :
    (P - Q).coeff e = P.coeff e - Q.coeff e := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

private theorem p59_diffOn_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [DecidableEq ι] {U : Set E} (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ a ∈ s, DifferentiableOn ℂ (f a) U) :
    DifferentiableOn ℂ (fun x => ∏ a ∈ s, f a x) U := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableOn_const (1 : ℂ)
  | @insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    exact hmul.congr fun x _ => Finset.prod_insert ha

private theorem p59_poly_coeff_diff_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x + Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x + Q x).coeff e) = fun x => (P x).coeff e + (Q x).coeff e :=
    funext fun x => p59_d5_coeff_add (P x) (Q x) e
  rw [heq]; exact (hP e).add (hQ e)

private theorem p59_poly_coeff_diff_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x - Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x - Q x).coeff e) = fun x => (P x).coeff e - (Q x).coeff e :=
    funext fun x => p59_d5_coeff_sub (P x) (Q x) e
  rw [heq]; exact (hP e).sub (hQ e)

private theorem p59_poly_coeff_diff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {c : E → ℂ} {P : E → D5Poly}
    (hc : DifferentiableOn ℂ c U)
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (c x • P x).coeff e) U := fun e => by
  have heq : (fun x => (c x • P x).coeff e) = fun x => c x * (P x).coeff e :=
    funext fun x => by rw [coeff_smul, smul_eq_mul]
  rw [heq]; exact hc.mul (hP e)

private theorem p59_poly_coeff_diff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P Q : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hQ : ∀ e, DifferentiableOn ℂ (fun x => (Q x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (P x * Q x).coeff e) U := fun e => by
  have heq : (fun x => (P x * Q x).coeff e) =
      fun x => ∑ p ∈ Finset.antidiagonal e, (P x).coeff p.1 * (Q x).coeff p.2 :=
    funext fun x => MvPolynomial.coeff_mul (P x) (Q x) e
  rw [heq]; exact DifferentiableOn.fun_sum fun p _ => (hP p.1).mul (hQ p.2)

private theorem p59_poly_coeff_diff_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {P : E → D5Poly}
    (hP : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U) (k : ℕ) :
    ∀ e, DifferentiableOn ℂ (fun x => ((P x) ^ k).coeff e) U := by
  induction k with
  | zero => intro e; simpa only [pow_zero] using differentiableOn_const ((1 : D5Poly).coeff e)
  | succ k ih => intro e; simpa only [pow_succ] using p59_poly_coeff_diff_mul ih hP e

private theorem p59_poly_coeff_diff_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [DecidableEq ι] {U : Set E} (s : Finset ι) {P : ι → E → D5Poly}
    (hP : ∀ a ∈ s, ∀ e, DifferentiableOn ℂ (fun x => (P a x).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (∏ a ∈ s, P a x).coeff e) U := by
  induction s using Finset.induction_on with
  | empty => intro e; simpa only [Finset.prod_empty] using differentiableOn_const ((1 : D5Poly).coeff e)
  | @insert a s ha ih =>
    intro e
    simpa only [Finset.prod_insert ha] using
      p59_poly_coeff_diff_mul (hP a (Finset.mem_insert_self a s))
        (ih fun b hb => hP b (Finset.mem_insert_of_mem hb)) e

private theorem p59_pderiv_coeff (α : Index) (P : D5Poly) (d : Index →₀ ℕ) :
    (pderiv α P).coeff d = ((d α : ℂ) + 1) * P.coeff (d + Finsupp.single α 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [MvPolynomial.pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h0 : e α = 0
    · have hne : e ≠ d + Finsupp.single α 1 := by
        intro h
        have := congrArg (fun f : Index →₀ ℕ => f α) h
        simp [h0] at this
      simp [h0, hne]
    · have hiff : e - Finsupp.single α 1 = d ↔ e = d + Finsupp.single α 1 := by
        constructor
        · intro h; ext β
          have hβ := congrArg (fun f : Index →₀ ℕ => f β) h
          by_cases hβα : β = α
          · subst hβα; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.add_apply] at hβ ⊢; omega
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hβα,
              tsub_zero, add_zero] at hβ ⊢; exact hβ
        · intro h; rw [h]; ext β
          by_cases hβα : β = α
          · subst hβα; simp
          · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_of_ne hβα,
              add_zero, tsub_zero]
      by_cases he : e = d + Finsupp.single α 1
      · have hsub : e - Finsupp.single α 1 = d := hiff.mpr he
        have hea : e α = d α + 1 := by rw [he]; simp
        rw [hsub, hea, he]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · have hsub : e - Finsupp.single α 1 ≠ d := fun h => he (hiff.mp h)
        simp [he, hsub]
  | add P Q ihP ihQ =>
    rw [map_add, p59_d5_coeff_add, p59_d5_coeff_add, ihP, ihQ]; ring

private theorem p59_wRayD_coeff (k : Index → ℂ) (P : D5Poly) (d : Index →₀ ℕ) :
    (wRayD k P).coeff d =
      ∑ α : Index, k α * (((d α : ℂ) + 1) * P.coeff (d + Finsupp.single α 1)) := by
  change (∑ α : Index, k α • pderiv α P).coeff d = _
  rw [coeff_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [coeff_smul, smul_eq_mul, p59_pderiv_coeff]

private theorem p59_wSliceI_coeff (a : Index) (P : D5Poly) (d : Index →₀ ℕ) :
    (wSliceI a P).coeff d =
      if d a = 0 then 0 else ((d a : ℂ)⁻¹) * P.coeff (d - Finsupp.single a 1) := by
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    have hmon : wSliceI a (monomial e c) =
        (((e a : ℂ) + 1)⁻¹) • monomial (e + Finsupp.single a 1) c := by
      unfold wSliceI
      change (Finsupp.lsum ℂ fun f : Index →₀ ℕ =>
        (((f a : ℂ) + 1)⁻¹) • monomial (f + Finsupp.single a 1)) (Finsupp.single e c) = _
      rw [Finsupp.lsum_single]; rfl
    rw [hmon, coeff_smul, coeff_monomial, coeff_monomial, smul_eq_mul]
    by_cases hda : d a = 0
    · have hne : e + Finsupp.single a 1 ≠ d := fun h => by
        have := congrArg (fun f : Index →₀ ℕ => f a) h; simp [hda] at this
      simp [hda, hne]
    · have hiff : e + Finsupp.single a 1 = d ↔ e = d - Finsupp.single a 1 := by
        constructor
        · intro h; rw [← h]; ext β
          by_cases hβa : β = a
          · subst hβa; simp
          · simp
        · intro h; rw [h]; ext β
          by_cases hβa : β = a
          · subst hβa; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hβa]
      by_cases he : e = d - Finsupp.single a 1
      · have hadd : e + Finsupp.single a 1 = d := hiff.mpr he
        have hea : (e a : ℂ) + 1 = (d a : ℂ) := by
          have : e a + 1 = d a := by rw [← hadd]; simp
          exact_mod_cast this
        rw [hadd, hea, he]; simp only [hda, ↓reduceIte]
      · have hadd : e + Finsupp.single a 1 ≠ d := fun h => he (hiff.mp h)
        simp [hda, hadd, he]
  | add P Q ihP ihQ =>
    rw [map_add, p59_d5_coeff_add, p59_d5_coeff_add, ihP, ihQ]; split_ifs <;> ring

private theorem p59_wShear_hom {m : ℕ} (a : Index) (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wShear a k P ∈ d5Hom m := by
  have heq : P = ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
      P.coeff e • monomial e 1 := by
    ext d; rw [coeff_sum]
    by_cases hd : d.degree = m
    · rw [Finset.sum_eq_single d]
      · simp
      · intro e _ hed; simp [coeff_monomial, hed]
      · intro hnot; exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd) hnot
    · rw [hP.coeff_eq_zero hd]; symm
      refine Finset.sum_eq_zero fun e he => ?_
      have hed : e ≠ d := fun h => hd (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he)
      simp [coeff_monomial, hed]
  rw [heq, map_sum]
  refine (d5Hom m).sum_mem fun e he => ?_
  rw [map_smul]; refine (d5Hom m).smul_mem _ ?_
  have hmon : monomial e (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ e α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_prod]
  have hdeg : ∑ α : Index, e α = m := by
    rw [← p59_finsupp_deg_sum]
    exact (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he
  rw [← hdeg]
  have hlin : ∀ α : Index, (wShear a k (X α : D5Poly)) ∈ d5Hom 1 := fun α => by
    simp only [wShear, aeval_X]; split_ifs
    · exact isHomogeneous_X ℂ a
    · exact (isHomogeneous_X ℂ α).add
        (by simpa [zero_add] using (isHomogeneous_C _ (k α)).mul (isHomogeneous_X ℂ a))
  have hprod_hom : ∀ (s : Finset Index),
      (∏ α ∈ s, (wShear a k (X α : D5Poly)) ^ e α) ∈ d5Hom (∑ α ∈ s, e α) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact isHomogeneous_one Index ℂ
    | @insert α s hα ih =>
      rw [Finset.prod_insert hα, Finset.sum_insert hα]
      have hpow : (wShear a k (X α : D5Poly)) ^ e α ∈ d5Hom (e α) := by
        change ((wShear a k (X α : D5Poly)) ^ e α).IsHomogeneous (e α)
        simpa [one_mul] using (hlin α).pow (e α)
      exact hpow.mul ih
  simpa only [map_pow] using hprod_hom Finset.univ

private theorem p59_wSliceI_hom {m : ℕ} (a : Index) {P : D5Poly} (hP : P ∈ d5Hom m) :
    wSliceI a P ∈ d5Hom (m + 1) := by
  intro d hd; rw [p59_wSliceI_coeff] at hd; split_ifs at hd with hda
  · exact absurd rfl hd
  · have hcoeff : P.coeff (d - Finsupp.single a 1) ≠ 0 := right_ne_zero_of_mul hd
    have hdeg : (d - Finsupp.single a 1).degree = m :=
      p59_finsupp_wt_deg (d - Finsupp.single a 1) ▸ hP hcoeff
    have hd_deg : d.degree = (d - Finsupp.single a 1).degree + 1 := by
      rw [p59_finsupp_deg_sum d, p59_finsupp_deg_sum (d - Finsupp.single a 1),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hrest : ∑ β ∈ Finset.univ.erase a, d β =
          ∑ β ∈ Finset.univ.erase a, ((d - Finsupp.single a 1 : Index →₀ ℕ) β) :=
        Finset.sum_congr rfl fun β hβ => by
          simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hβ)]
      rw [hrest]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    rw [p59_finsupp_wt_deg]; omega

private theorem p59_wRayD_hom {m : ℕ} (k : Index → ℂ) {P : D5Poly} (hP : P ∈ d5Hom (m + 1)) :
    wRayD k P ∈ d5Hom m := by
  intro d hd; rw [p59_wRayD_coeff] at hd
  obtain ⟨α, _, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hcoeff : P.coeff (d + Finsupp.single α 1) ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hα)
  have hdeg : (d + Finsupp.single α 1).degree = m + 1 :=
    p59_finsupp_wt_deg (d + Finsupp.single α 1) ▸ hP hcoeff
  have hadd : (d + Finsupp.single α 1).degree = d.degree + 1 := by
    rw [p59_finsupp_deg_sum d, p59_finsupp_deg_sum (d + Finsupp.single α 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    have hrest : ∑ β ∈ Finset.univ.erase α, ((d + Finsupp.single α 1 : Index →₀ ℕ) β) =
        ∑ β ∈ Finset.univ.erase α, d β :=
      Finset.sum_congr rfl fun β hβ => by
        simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hβ)]
    rw [hrest]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
  rw [p59_finsupp_wt_deg]; omega

private theorem p59_poly_aeval_hom_coeff_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {m : ℕ} {P : E → D5Poly} {g : E → Index → D5Poly}
    (hP_hom : ∀ x ∈ U, P x ∈ d5Hom m)
    (hP_diff : ∀ e, DifferentiableOn ℂ (fun x => (P x).coeff e) U)
    (hg_diff : ∀ α e, DifferentiableOn ℂ (fun x => (g x α).coeff e) U) :
    ∀ e, DifferentiableOn ℂ (fun x => (aeval (g x) (P x)).coeff e) U := by
  intro e
  let S := (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset
  have hfun : DifferentiableOn ℂ (fun x => ∑ d ∈ S, (P x).coeff d *
      (∏ α : Index, g x α ^ d α).coeff e) U :=
    DifferentiableOn.fun_sum fun d _ => (hP_diff d).mul
      (p59_poly_coeff_diff_finset_prod Finset.univ (fun α _ => p59_poly_coeff_diff_pow (hg_diff α) (d α)) e)
  refine hfun.congr fun x hx => ?_
  have hPx : P x = ∑ d ∈ S, (P x).coeff d • monomial d (1 : ℂ) := by
    ext d'; rw [coeff_sum]
    by_cases hd' : d'.degree = m
    · rw [Finset.sum_eq_single d']
      · simp
      · intro d _ hdd'; simp [coeff_monomial, hdd']
      · intro hnot; exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr hd') hnot
    · rw [(hP_hom x hx).coeff_eq_zero hd']; symm
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : d ≠ d' := fun h => hd' (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp hd)
      simp [coeff_monomial, hne]
  conv_lhs => rw [hPx]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hmon : monomial d (1 : ℂ) = ∏ α : Index, (X α : D5Poly) ^ d α := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [map_smul, coeff_smul, smul_eq_mul, hmon, map_prod]
  simp only [map_pow, aeval_X]

private theorem p59_wNullFrame_diff (σ : P1P1Chart) (α : Index) :
    Differentiable ℂ (fun p : ℂ × ℂ => wNullFrame σ p α) := by
  have hspin : ∀ (s : Bool) (i : Fin 2) (f : ℂ × ℂ → ℂ), Differentiable ℂ f →
      Differentiable ℂ (fun p => wSpin s (f p) i) := fun s i f hf => by
    unfold wSpin; split_ifs
    · exact differentiable_const 1
    · exact hf
  exact (hspin σ.1 α.1 Prod.fst differentiable_fst).mul (hspin σ.2 α.2 Prod.snd differentiable_snd)

private theorem p59_contactPolynomialLift_param_diff
    {k : ℕ} {V : Set (GenerationParam k)} {r : ℝ} {n : ℕ}
    {b : GenerationParam k → WChart0}
    (hb_hom : ∀ p ∈ V, ∀ σ, ∀ q ∈ p1p1ChartDomain r, b p σ q ∈ d5Hom n)
    (hb_diff : ∀ σ e, DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => (b v.1 σ v.2).coeff e) (V ×ˢ p1p1ChartDomain r))
    (σ : P1P1Chart) (e : Index →₀ ℕ) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => (contactPolynomialLift n (b v.1) σ v.2).coeff e)
      (V ×ˢ p1p1ChartDomain r) := by
  let U := V ×ˢ p1p1ChartDomain r
  let a := wPivot σ
  let K : GenerationParam k × (ℂ × ℂ) → Index → ℂ := fun v => wNullFrame σ v.2
  have hk_diff : ∀ α, DifferentiableOn ℂ (fun v => K v α) U := fun α =>
    ((p59_wNullFrame_diff σ α).comp differentiable_snd).differentiableOn
  have hshear_g : ∀ (s : ℂ), ∀ α d, DifferentiableOn ℂ (fun v =>
      ((if α = a then (X a : D5Poly) else X α + C (s * K v α) * X a)).coeff d) U := by
    intro s α d; split_ifs
    · exact differentiableOn_const _
    · refine p59_poly_coeff_diff_add (fun _ => differentiableOn_const _)
        (p59_poly_coeff_diff_mul (fun e' => ?_) (fun _ => differentiableOn_const _)) d
      by_cases he0 : e' = 0
      · subst he0; simpa only [coeff_zero_C] using (hk_diff α).const_mul s
      · simp only [coeff_C, Ne.symm he0, ↓reduceIte]; exact differentiableOn_const (0 : ℂ)
  have h1_hom : ∀ v ∈ U, wShear a (K v) (b v.1 σ v.2) ∈ d5Hom n :=
    fun v hv => p59_wShear_hom a (K v) (hb_hom v.1 hv.1 σ v.2 hv.2)
  have h1_diff : ∀ d, DifferentiableOn ℂ (fun v => (wShear a (K v) (b v.1 σ v.2)).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff (fun v hv => hb_hom v.1 hv.1 σ v.2 hv.2) (hb_diff σ)
      (by simpa [one_mul] using hshear_g 1)
  have h2_hom : ∀ v ∈ U, wSliceI a (wShear a (K v) (b v.1 σ v.2)) ∈ d5Hom (n + 1) :=
    fun v hv => p59_wSliceI_hom a (h1_hom v hv)
  have h2_diff : ∀ d, DifferentiableOn ℂ (fun v => (wSliceI a (wShear a (K v) (b v.1 σ v.2))).coeff d) U := by
    intro d
    have heq : (fun v => (wSliceI a (wShear a (K v) (b v.1 σ v.2))).coeff d) =
        fun v => if d a = 0 then 0 else ((d a : ℂ)⁻¹) * (wShear a (K v) (b v.1 σ v.2)).coeff (d - Finsupp.single a 1) :=
      funext fun v => p59_wSliceI_coeff a _ d
    rw [heq]; by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h1_diff _).const_mul ((d a : ℂ)⁻¹)
  have h3_hom : ∀ v ∈ U, wSliceI a (wSliceI a (wShear a (K v) (b v.1 σ v.2))) ∈ d5Hom (n + 2) :=
    fun v hv => p59_wSliceI_hom a (h2_hom v hv)
  have h3_diff : ∀ d, DifferentiableOn ℂ
      (fun v => (wSliceI a (wSliceI a (wShear a (K v) (b v.1 σ v.2)))).coeff d) U := by
    intro d
    have heq : (fun v => (wSliceI a (wSliceI a (wShear a (K v) (b v.1 σ v.2)))).coeff d) =
        fun v => if d a = 0 then 0 else
          ((d a : ℂ)⁻¹) * (wSliceI a (wShear a (K v) (b v.1 σ v.2))).coeff (d - Finsupp.single a 1) :=
      funext fun v => p59_wSliceI_coeff a _ d
    rw [heq]; by_cases hda : d a = 0
    · simp only [hda, ↓reduceIte]; exact differentiableOn_const 0
    · simp only [hda, ↓reduceIte]; exact (h2_diff _).const_mul ((d a : ℂ)⁻¹)
  have h4_hom : ∀ v ∈ U, wRayI2 a (K v) (b v.1 σ v.2) ∈ d5Hom (n + 2) :=
    fun v hv => p59_wShear_hom a (-K v) (h3_hom v hv)
  have h4_diff : ∀ d, DifferentiableOn ℂ (fun v => (wRayI2 a (K v) (b v.1 σ v.2)).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff h3_hom h3_diff (fun α d => by
      simpa only [Pi.neg_apply, neg_one_mul] using hshear_g (-1) α d)
  have h5_hom : ∀ v ∈ U, wRayD (K v) (wRayI2 a (K v) (b v.1 σ v.2)) ∈ d5Hom (n + 1) :=
    fun v hv => p59_wRayD_hom (K v) (h4_hom v hv)
  have h5_diff : ∀ d, DifferentiableOn ℂ
      (fun v => (wRayD (K v) (wRayI2 a (K v) (b v.1 σ v.2))).coeff d) U := fun d => by
    simp_rw [p59_wRayD_coeff]
    exact DifferentiableOn.fun_sum fun α _ => (hk_diff α).mul ((h4_diff _).const_mul ((d α : ℂ) + 1))
  have hret_g : ∀ α d, DifferentiableOn ℂ (fun v => ((X α : D5Poly) - K v α • X a).coeff d) U :=
    fun α d => p59_poly_coeff_diff_sub (fun _ => differentiableOn_const _)
      (p59_poly_coeff_diff_smul (hk_diff α) (fun _ => differentiableOn_const _)) d
  have h6_diff : ∀ d, DifferentiableOn ℂ
      (fun v => (c1ReturnToSlice (K v) (X a) (wRayD (K v) (wRayI2 a (K v) (b v.1 σ v.2)))).coeff d) U :=
    p59_poly_aeval_hom_coeff_diff h5_hom h5_diff hret_g
  exact p59_poly_coeff_diff_smul (differentiableOn_const ((n : ℂ) + 1))
    (p59_poly_coeff_diff_sub h5_diff h6_diff) e

private theorem p59_polyFirst_coeff_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_ft13_flat_normal_v1]
    [P59HoloHyp T_5_ft13_repair_series_v1]
    [P59HoloHyp T_holo_circle_integral_differentiable]
    {k : ℕ} {V : Set (GenerationParam k)} (hV : IsOpen V)
    {s R₀ δ : ℝ} (hs1 : 1 < s) (hsR : s < R₀) (hδ : 0 < δ)
    {h : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 i j l v.2)
      (V ×ˢ ft13TripleTube δ R₀ i j l))
    (n : ℕ) (σ τ : P1P1Chart) (e : Index →₀ ℕ) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) =>
        (contactRepairPolynomialFirst (n + 3) s (ft13NormalPart (n + 3) (h v.1)) σ τ v.2).coeff e)
      (V ×ˢ p1p1Overlap s σ τ) := by
  have hR₀ : 1 < R₀ := hs1.trans hsR
  by_cases he : e.degree = n + 3
  · have hcongr : EqOn (fun v : GenerationParam k × (ℂ × ℂ) =>
        (contactRepairPolynomialFirst (n + 3) s (ft13NormalPart (n + 3) (h v.1)) σ τ v.2).coeff e)
        (fun v => contactRepairContourCochain s
          (fun x y t q => (ft13NormalPart (n + 3) (h v.1) x y t q).coeff e) σ τ v.2)
        (V ×ˢ p1p1Overlap s σ τ) := fun v _ => by
      unfold contactRepairPolynomialFirst
      dsimp only
      rw [coeff_sum, Finset.sum_eq_single e]
      · simp
      · intro d _ hde; simp [coeff_monomial, hde]
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset.mpr he) hnot
    have hnorm_d : ∀ x y t, DifferentiableOn ℂ
        (fun v : GenerationParam k × (ℂ × ℂ) => (ft13NormalPart (n + 3) (h v.1) x y t v.2).coeff e)
        (V ×ˢ p1p1Overlap3 R₀ x y t) :=
      fun x y t => p59_normalPart_coeff_joint_diff hV hδ hR₀ hh (n + 3) e x y t
    exact (p59_contourCochain_param_diff (e := fun p x y t q =>
      (ft13NormalPart (n + 3) (h p) x y t q).coeff e) hV hs1 hsR hnorm_d σ τ).congr hcongr
  · have hzero : EqOn (fun v : GenerationParam k × (ℂ × ℂ) =>
        (contactRepairPolynomialFirst (n + 3) s (ft13NormalPart (n + 3) (h v.1)) σ τ v.2).coeff e)
        (fun _ => 0) (V ×ˢ p1p1Overlap s σ τ) := fun v _ => by
      unfold contactRepairPolynomialFirst
      dsimp only
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : d ≠ e := fun h => he (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset.mp hd)
      simp [coeff_monomial, hne]
    exact (differentiableOn_const (0 : ℂ)).congr hzero

private theorem p59_polySecond_coeff_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_ft13_flat_normal_v1]
    [P59HoloHyp T_5_ft13_repair_series_v1]
    [P59HoloHyp T_holo_circle_integral_differentiable]
    {k : ℕ} {V : Set (GenerationParam k)} (hV : IsOpen V)
    {r s R₀ δ : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀) (hδ : 0 < δ)
    {h : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 i j l v.2)
      (V ×ˢ ft13TripleTube δ R₀ i j l))
    (n : ℕ) (σ : P1P1Chart) (e : Index →₀ ℕ) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) =>
        (contactRepairPolynomialSecond (n + 2) s r
          (contactRepairPolynomialFirst (n + 3) s (ft13NormalPart (n + 3) (h v.1))) σ v.2).coeff e)
      (V ×ˢ p1p1ChartDomain r) := by
  have hs1 : 1 < s := hr.trans hrs
  let a : GenerationParam k → WChart1 := fun p =>
    contactRepairPolynomialFirst (n + 3) s (ft13NormalPart (n + 3) (h p))
  by_cases he : e.degree = n + 2
  · have hsym_diff : ∀ u w, DifferentiableOn ℂ
        (fun v : GenerationParam k × (ℂ × ℂ) =>
          (contactPolynomialSymbol (n + 2) u v.2 (a v.1 u w v.2)).coeff e)
        (V ×ˢ p1p1Overlap s u w) := by
      intro u w
      have hrew : (fun v : GenerationParam k × (ℂ × ℂ) =>
          (contactPolynomialSymbol (n + 2) u v.2 (a v.1 u w v.2)).coeff e) =
          fun v => (((n + 2 : ℕ) : ℂ) + 1)⁻¹ * ∑ α : Index, wNullFrame u v.2 α *
            (((e α : ℂ) + 1) * (a v.1 u w v.2).coeff (e + Finsupp.single α 1)) := funext fun v => by
        simp only [contactPolynomialSymbol, coeff_smul, smul_eq_mul, p59_wRayD_coeff]
      rw [hrew]
      refine (DifferentiableOn.fun_sum fun α _ => ?_).const_mul _
      exact (((p59_wNullFrame_diff u α).comp (f := fun v : GenerationParam k × (ℂ × ℂ) => v.2)
        differentiable_snd).differentiableOn).mul
        ((p59_polyFirst_coeff_joint_diff hV hs1 hsR hδ hh n u w (e + Finsupp.single α 1)).const_mul
          ((e α : ℂ) + 1))
    have hcongr : EqOn (fun v : GenerationParam k × (ℂ × ℂ) =>
        (contactRepairPolynomialSecond (n + 2) s r (a v.1) σ v.2).coeff e)
        (fun v => contactRepairLinePrimitive (E := ℂ) 2 2 s r
          (fun u w _ q => (contactPolynomialSymbol (n + 2) u q (a v.1 u w q)).coeff e) σ 0 v.2)
        (V ×ˢ p1p1ChartDomain r) := fun v _ => by
      unfold contactRepairPolynomialSecond
      dsimp only
      rw [coeff_sum, Finset.sum_eq_single e]
      · simp
      · intro d _ hde; simp [coeff_monomial, hde]
      · intro hnot
        exact absurd ((Finsupp.finite_of_degree_eq (σ := Index) (n + 2)).mem_toFinset.mpr he) hnot
    exact (p59_linePrimitive_param_diff (c := fun p u w q =>
      (contactPolynomialSymbol (n + 2) u q (a p u w q)).coeff e) hV hr hrs hsym_diff σ).congr hcongr
  · have hzero : EqOn (fun v : GenerationParam k × (ℂ × ℂ) =>
        (contactRepairPolynomialSecond (n + 2) s r (a v.1) σ v.2).coeff e)
        (fun _ => 0) (V ×ˢ p1p1ChartDomain r) := fun v _ => by
      unfold contactRepairPolynomialSecond
      dsimp only
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : d ≠ e := fun h => he (h ▸ (Finsupp.finite_of_degree_eq (σ := Index) (n + 2)).mem_toFinset.mp hd)
      simp [coeff_monomial, hne]
    exact (differentiableOn_const (0 : ℂ)).congr hzero

private theorem p59_repairDegree_readBack_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_ft13_flat_normal_v1]
    [P59HoloHyp T_5_ft13_repair_degree_bounds_v1]
    [P59HoloHyp T_5_ft13_repair_series_v1]
    [P59HoloHyp T_holo_circle_integral_differentiable]
    {k : ℕ} {V : Set (GenerationParam k)} (hV : IsOpen V)
    {r s R₀ δ δ'' M : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 i j l v.2)
      (V ×ˢ ft13TripleTube δ R₀ i j l))
    (hb : ∀ p ∈ V, ∀ i j l, ∀ w ∈ ft13TripleTube δ R₀ i j l, ‖h p i j l w‖ ≤ M)
    (hc : ∀ p ∈ V, ft13IsK5CocycleOn δ R₀ (h p))
    (n : ℕ) (i j : K5Chart) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) (h v.1))) i j v.2)
      (V ×ˢ ft13OverlapTube δ'' r j i) := by
  have hR₀ : 1 < R₀ := (hr.trans hrs).trans hsR
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs1 : 1 < s := hr.trans hrs
  let a : GenerationParam k → WChart1 := fun p =>
    contactRepairPolynomialFirst (n + 3) s (ft13NormalPart (n + 3) (h p))
  let b : GenerationParam k → WChart0 := fun p => contactRepairPolynomialSecond (n + 2) s r (a p)
  have hb_hom : ∀ p ∈ V, ∀ σ, ∀ q ∈ p1p1ChartDomain r, b p σ q ∈ d5Hom (n + 2) := fun p _ σ q _ =>
    (d5Hom (n + 2)).sum_mem fun e he => isHomogeneous_monomial _
      ((Finsupp.finite_of_degree_eq (σ := Index) (n + 2)).mem_toFinset.mp he)
  have hb_diff : ∀ σ e, DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) => (b v.1 σ v.2).coeff e) (V ×ˢ p1p1ChartDomain r) :=
    fun σ e => p59_polySecond_coeff_joint_diff hV hr hrs hsR hδ hh n σ e
  have hdeg_diff : ∀ e, DifferentiableOn ℂ
      (fun v : GenerationParam k × (ℂ × ℂ) =>
        (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) (h v.1)) i.swap j.swap v.2).coeff e)
      (V ×ˢ p1p1Overlap r i.swap j.swap) := fun e =>
    p59_poly_coeff_diff_sub
      (fun d => (p59_polyFirst_coeff_joint_diff hV hs1 hsR hδ hh n i.swap j.swap d).mono
        fun _ hv => ⟨hv.1, hSer.2.2.2.1 hr0 hrs.le hv.2⟩)
      (p59_poly_coeff_diff_sub
        (p59_poly_coeff_diff_smul
          (((p59_p1p1Mult_one_diff i.swap j.swap).comp (f := fun v : GenerationParam k × (ℂ × ℂ) => v.2)
            differentiable_snd).differentiableOn)
          (fun d => (p59_contactPolynomialLift_param_diff hb_hom hb_diff j.swap d).comp
            (differentiableOn_fst.prodMk
              ((p59_p1p1Coord_diff hr i.swap j.swap).comp differentiableOn_snd fun _ hv => hv.2))
            fun v hv => by
              have hsw := hSer.2.2.1 hr0 hv.2
              exact ⟨hv.1, ⟨hsw.1.1, False.elim⟩, ⟨hsw.2.1, False.elim⟩⟩))
        (fun d => (p59_contactPolynomialLift_param_diff hb_hom hb_diff i.swap d).mono
          fun _ hv => ⟨hv.1, ⟨hv.2.1.1, False.elim⟩, ⟨hv.2.2.1, False.elim⟩⟩)) e
  let U_ov := V ×ˢ ft13OverlapTube δ'' r j i
  let S_fin := (Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).toFinset
  have hpair_24 : Differentiable ℂ (fun v : GenerationParam k × P9Pt => (v.2 2, v.2 4)) :=
    (p59_snd_apply_diff 2).prodMk (p59_snd_apply_diff 4)
  have hcoord : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
      (v.1, p1p1Coord j.swap i.swap (v.2 2, v.2 4))) U_ov :=
    differentiableOn_fst.prodMk
      ((p59_p1p1Coord_diff hr j.swap i.swap).comp hpair_24.differentiableOn fun _ hv => hv.2.2)
  have hmult : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
      (k5Multiplier j i v.2)⁻¹) U_ov := by
    have heq : (fun v : GenerationParam k × P9Pt => (k5Multiplier j i v.2)⁻¹) =
        fun v => p1p1Mult 1 1 j.swap i.swap (v.2 2, v.2 4) :=
      funext fun v => hFN.2.2.2.2.2.2.1 j i v.2
    rw [heq]
    exact ((p59_p1p1Mult_one_diff j.swap i.swap).comp hpair_24).differentiableOn
  have hsum_d : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
      (k5Multiplier j i v.2)⁻¹ * ∑ e ∈ S_fin,
        (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) (h v.1)) i.swap j.swap
          (p1p1Coord j.swap i.swap (v.2 2, v.2 4))).coeff e *
        ∏ α : Index, (ft13CutPoint j.swap v.2 α) ^ (e α)) U_ov := by
    refine hmult.mul (DifferentiableOn.fun_sum fun e _ => ?_)
    refine ((hdeg_diff e).comp hcoord fun v hv => ⟨hv.1, hSer.2.2.1 hr0 hv.2.2⟩).mul ?_
    refine p59_diffOn_finset_prod Finset.univ fun α _ => ?_
    have hcut_α : Differentiable ℂ (fun v : GenerationParam k × P9Pt => ft13CutPoint j.swap v.2 α) :=
      ((differentiable_apply α : Differentiable ℂ (fun f : Index → ℂ => f α)).comp
        (hFN.2.2.2.2.2.2.2.2.2.1 j.swap)).comp (f := fun v : GenerationParam k × P9Pt => v.2)
        differentiable_snd
    exact (hcut_α.pow (e α)).differentiableOn
  have hhh : ∀ p ∈ V, ∀ x y l, DifferentiableOn ℂ (h p x y l) (ft13TripleTube δ R₀ x y l) :=
    fun p hp x y l => (hh x y l).comp ((differentiableOn_const p).prodMk differentiableOn_id)
      fun _ hw => ⟨hp, hw⟩
  refine hsum_d.congr fun v hv => ?_
  let ρ : ℝ := δ / (2 * (1 + R₀))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : (1 + R₀) * ρ < δ := by
    dsimp [ρ]
    have : (1 + R₀) * (δ / (2 * (1 + R₀))) = δ / 2 := by field_simp [show (1 + R₀) ≠ 0 by positivity]
    linarith
  have hprops := hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hR₀ hρ hρδ hM (hhh v.1 hv.1) (hb v.1 hv.1) (n + 3)
  have hcoc' := hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hδ hR₀ (hhh v.1 hv.1) (hc v.1 hv.1) (n + 3)
  have hspec := hDeg.1 (n + 2) r s R₀ hr hrs hsR (ft13NormalPart (n + 3) (h v.1))
    hprops.1 hcoc' (fun x y t q _ => hFN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 3) (h v.1) x y t q)
    hprops.2.2
  have hhom := (hspec.1 i.swap j.swap _ (hSer.2.2.1 hr0 hv.2.2)).1
  unfold ft13ReadBack
  congr 1
  rw [MvPolynomial.eval_eq']
  have hsub : (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) (h v.1)) i.swap j.swap
      (p1p1Coord j.swap i.swap (v.2 2, v.2 4))).support ⊆ S_fin := fun e he => by
    rw [(Finsupp.finite_of_degree_eq (σ := Index) (n + 3)).mem_toFinset]
    change e.degree = n + 3
    rw [← p59_finsupp_wt_deg]
    exact hhom (MvPolynomial.mem_support_iff.mp he)
  exact Finset.sum_subset hsub fun e _ he => by
    rw [MvPolynomial.notMem_support_iff.mp he, zero_mul]

private theorem p59_repair_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_ft13_flat_normal_v1]
    [P59HoloHyp T_5_ft13_repair_degree_bounds_v1]
    [P59HoloHyp T_5_ft13_repair_series_v1]
    [P59HoloHyp T_holo_circle_integral_differentiable]
    [P59HoloHyp T_holo_series_differentiable]
    {k : ℕ} {P : GenerationPresentation} (hP : IsP59RepairPresentation P)
    {V : Set (GenerationParam k)} (hV : IsOpen V)
    {r s R₀ δ M : ℝ} (hr : 1 < r) (hrs : r < s) (hsR : s < R₀) (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 i j l v.2)
      (V ×ˢ ft13TripleTube δ R₀ i j l))
    (hb : ∀ p ∈ V, ∀ i j l, ∀ w ∈ ft13TripleTube δ R₀ i j l, ‖h p i j l w‖ ≤ M)
    (hc : ∀ p ∈ V, ft13IsK5CocycleOn δ R₀ (h p)) :
    ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
      (∀ i j, DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt => P.repair (h v.1) i j v.2)
        (V ×ˢ ft13OverlapTube δ'' r j i)) ∧
      ((∀ p ∈ V, ∀ i j l, h p i j l ∈ k5CubicGauge (ft13TripleTube δ R₀ i j l)) →
        let U := ft13OverlapTube δ'' r
        ∀ p ∈ V,
          (∀ i j, AnalyticOnNhd ℂ (P.repair (h p) i j) (U j i)) ∧
          (∀ i j, P.repair (h p) i j ∈ k5CubicGauge (U j i)) ∧
          (∀ i j l, ∀ z ∈ U i j, z ∈ U i l → k5Transition i j z ∈ U j l →
            P.repair (h p) j l (k5Transition i l z) +
                k5Multiplier j l (k5Transition i j z) *
                  P.repair (h p) i j (k5Transition i j z) -
              P.repair (h p) i l (k5Transition i l z) =
                h p i j l (k5Transition i l z))) := by
  obtain ⟨δ'', C_bd, hδ'', hδ''_le, _, hunif⟩ := hP.2.2.2.2.2.2 hr hrs hsR hδ
  have hhh : ∀ p ∈ V, ∀ i j l, DifferentiableOn ℂ (h p i j l) (ft13TripleTube δ R₀ i j l) :=
    fun p hp i j l => (hh i j l).comp ((differentiableOn_const p).prodMk differentiableOn_id)
      fun _ hw => ⟨hp, hw⟩
  refine ⟨δ'', hδ'', hδ''_le, ?_, ?_⟩
  · intro i j
    have hopen : IsOpen (V ×ˢ ft13OverlapTube δ'' r j i) := hV.prod (hSer.1 δ'' r j i)
    have hser := (hSeries (GenerationParam k × P9Pt) ℕ (V ×ˢ ft13OverlapTube δ'' r j i)
      (fun n v => ft13ReadBack (ft13RepairDegree (n + 2) r s (ft13NormalPart (n + 3) (h v.1))) i j v.2)
      hopen (fun n => p59_repairDegree_readBack_joint_diff hV hr hrs hsR hδ hM hh hb hc n i j)
      (fun x hx => by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x hx
        exact ⟨ε, hε, hball, fun n => C_bd * M * (1 / 2 : ℝ) ^ n,
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _,
          fun n y hy => ((hunif hM (hhh y.1 (hball hy).1) (hb y.1 (hball hy).1)
            (hc y.1 (hball hy).1)).1 i j y.2 (hball hy).2).2 n⟩)).1
    exact hser.congr fun v hv =>
      ((hunif hM (hhh v.1 hv.1) (hb v.1 hv.1) (hc v.1 hv.1)).1 i j v.2 hv.2).1
  · intro hcub
    dsimp only
    intro p hp
    exact (hunif hM (hhh p hp) (hb p hp) (hc p hp)).2 (hcub p hp)

/-! ## Part 5–7: Joint holomorphicity of `generationPointFromLog`, `generationPointComp`, `ft13ZeroLift`, `ft12DefectOf` -/

private theorem p59_contactField_joint_diff
    [P59HoloHyp T_holo_osgood]
    {k : ℕ} {V : Set (GenerationParam k)} {U_tgt : Set P9Pt}
    (hV : IsOpen V) (hU_tgt : IsOpen U_tgt)
    {f g : GenerationParam k → P9Pt → ℂ}
    (hf : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => f v.1 v.2) (V ×ˢ U_tgt))
    (hg : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => g v.1 v.2) (V ×ˢ U_tgt)) :
    DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => p9ContactField (f v.1) (g v.1) v.2)
      (V ×ˢ U_tgt) := by
  have hc : ∀ m : Fin 5, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => v.2 m) (V ×ˢ U_tgt) :=
    fun m => (p59_snd_apply_diff m).differentiableOn
  have hfd : ∀ m : Fin 5, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => p9D m (f v.1) v.2) (V ×ˢ U_tgt) :=
    fun m => p59_family_fderiv_diff hV hU_tgt hf (Pi.single m 1)
  have hgd : ∀ m : Fin 5, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => p9D m (g v.1) v.2) (V ×ˢ U_tgt) :=
    fun m => p59_family_fderiv_diff hV hU_tgt hg (Pi.single m 1)
  unfold p9ContactField
  exact ((((((hf.sub ((hc 2).mul (hfd 2))).sub ((hc 3).mul (hfd 3))).mul (hgd 0)).add
    ((hfd 2).mul (hgd 1))).add
    ((hfd 3).mul (hgd 4))).add
    ((((hc 2).mul (hfd 0)).sub (hfd 1)).mul (hgd 2))).add
    ((((hc 3).mul (hfd 0)).sub (hfd 4)).mul (hgd 3))

private theorem p59_logAction_joint_diff
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_holo_osgood]
    {k : ℕ} (M : ℕ) {V : Set (GenerationParam k)} {U_tgt : Set P9Pt}
    {h : GenerationParam k → ℕ → P9Pt → ℂ} {f : GenerationParam k → P9Pt → JetAlgebra M}
    (hV : IsOpen V) (hU_tgt : IsOpen U_tgt)
    (hh : ∀ m, 1 ≤ m → m ≤ M →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 m v.2) (V ×ˢ U_tgt))
    (hf : ∀ r ≤ M, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff M (f v.1 v.2) r) (V ×ˢ U_tgt))
    (r : ℕ) (hr : r ≤ M) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => jetCoeff M (generationLogAction M (h v.1) (f v.1) v.2) r)
      (V ×ˢ U_tgt) := by
  have heq : (fun v : GenerationParam k × P9Pt =>
      jetCoeff M (generationLogAction M (h v.1) (f v.1) v.2) r) =
      fun v => hamiltonianLogSlice M r (fun a b =>
        p9ContactField (h v.1 (a + 1)) (fun y => jetCoeff M (f v.1 y) b) v.2) :=
    funext fun v => hGlue.1 M r hr _
  rw [heq]
  unfold hamiltonianLogSlice
  refine DifferentiableOn.fun_sum fun a ha => DifferentiableOn.fun_sum fun b hb => ?_
  by_cases hcond : r = a + 1 + b
  · simp only [hcond, ↓reduceIte]
    exact p59_contactField_joint_diff hV hU_tgt
      (f := fun p => h p (a + 1)) (g := fun p y => jetCoeff M (f p y) b)
      (hh (a + 1) (Nat.succ_pos a) (Finset.mem_range.mp ha))
      (hf b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)))
  · simp only [hcond, ↓reduceIte]
    exact differentiableOn_const 0

private theorem p59_pointFromLog_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_5_jet_coeff_basic]
    [P59HoloHyp T_holo_osgood]
    {k : ℕ} (M : ℕ) {i j : K5Chart} {V : Set (GenerationParam k)} {U_src U_tgt : Set P9Pt}
    {h : GenerationParam k → ℕ → P9Pt → ℂ}
    (hV : IsOpen V) (_hU_src : IsOpen U_src) (hU_tgt : IsOpen U_tgt)
    (hsub : U_src ⊆ k5Overlap i j) (hmaps : MapsTo (k5Transition i j) U_src U_tgt)
    (hh : ∀ m, 1 ≤ m → m ≤ M →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 m v.2) (V ×ˢ U_tgt))
    (q : Fin 5) (l : ℕ) (hl : l ≤ M) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff M (generationPointFromLog M (h v.1) i j v.2 q) l)
      (V ×ˢ U_src) := by
  have hiter : ∀ (n : ℕ) (r : ℕ), r ≤ M →
      DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt =>
          jetCoeff M (((generationLogAction M (h v.1))^[n]) (fun w => algebraMap ℂ _ (w q)) v.2) r)
        (V ×ˢ U_tgt) := by
    intro n
    induction n with
    | zero =>
      intro r _
      have heq : (fun v : GenerationParam k × P9Pt =>
          jetCoeff M (algebraMap ℂ (JetAlgebra M) (v.2 q)) r) =
          fun v => if r = 0 then v.2 q else 0 := funext fun v => (hJBasic M).2.2.2.1 (v.2 q) r
      simp only [Function.iterate_zero, id_eq]
      rw [heq]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte]
        exact (p59_snd_apply_diff q).differentiableOn
      · simp only [hr0, ↓reduceIte]
        exact differentiableOn_const 0
    | succ n ih =>
      intro r hr
      simp only [Function.iterate_succ_apply']
      exact p59_logAction_joint_diff M hV hU_tgt hh
        (f := fun p y => ((generationLogAction M (h p))^[n]) (fun w => algebraMap ℂ _ (w q)) y) ih r hr
  have htarget : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff M (∑ n ∈ Finset.range (M + 1),
          algebraMap ℂ _ (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction M (h v.1))^[n]) (fun w => algebraMap ℂ _ (w q)) v.2) l)
      (V ×ˢ U_tgt) := by
    have hcoeff_sum : ∀ (S : Finset ℕ) (F : ℕ → JetAlgebra M),
        jetCoeff M (∑ n ∈ S, F n) l = ∑ n ∈ S, jetCoeff M (F n) l := by
      intro S F; induction S using Finset.induction_on with
      | empty =>
        have h0 : (0 : JetAlgebra M) = algebraMap ℂ (JetAlgebra M) 0 := (map_zero _).symm
        rw [Finset.sum_empty, Finset.sum_empty, h0, (hJBasic M).2.2.2.1 0 l]; split_ifs <;> rfl
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, (hJBasic M).1, ih]
    have hrew : (fun v : GenerationParam k × P9Pt =>
        jetCoeff M (∑ n ∈ Finset.range (M + 1),
          algebraMap ℂ _ (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction M (h v.1))^[n]) (fun w => algebraMap ℂ _ (w q)) v.2) l) =
        fun v => ∑ n ∈ Finset.range (M + 1), (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
          jetCoeff M (((generationLogAction M (h v.1))^[n]) (fun w => algebraMap ℂ _ (w q)) v.2) l :=
      funext fun v => by
        rw [hcoeff_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Algebra.smul_def, (hJBasic M).2.1]
    rw [hrew]
    exact DifferentiableOn.fun_sum fun n _ => (hiter n l hl).const_mul _
  have htr_map : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => (v.1, k5Transition i j v.2)) (V ×ˢ U_src) :=
    differentiableOn_fst.prodMk
      ((p59_k5Transition_diff i j).comp differentiableOn_snd fun _ hv => hsub hv.2)
  unfold generationPointFromLog
  exact fun v hv =>
    DifferentiableWithinAt.comp
      (g := fun u : GenerationParam k × P9Pt =>
        jetCoeff M (∑ n ∈ Finset.range (M + 1),
          algebraMap ℂ _ (((-1 : ℂ) ^ n) / (n.factorial : ℂ)) *
            ((generationLogAction M (h u.1))^[n]) (fun w => algebraMap ℂ _ (w q)) u.2) l)
      (f := fun u : GenerationParam k × P9Pt => (u.1, k5Transition i j u.2))
      v (htarget (v.1, k5Transition i j v.2) ⟨hv.1, hmaps hv.2⟩) (htr_map v hv)
      (show MapsTo (fun u : GenerationParam k × P9Pt => (u.1, k5Transition i j u.2))
        (V ×ˢ U_src) (V ×ˢ U_tgt) from fun u hu => ⟨hu.1, hmaps hu.2⟩)

private theorem p59_jetLift_eq_sum [P59HoloHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (hJBasic M).2.2.1 a k hk

private theorem p59_pointComp_joint_diff
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_5_jet_coeff_basic]
    [P59HoloHyp T_6_amp_coeff_spatial_deriv]
    [P59HoloHyp T_6_jet_coeff_trunc_formula]
    [P59HoloHyp T_holo_osgood]
    {k : ℕ} (M : ℕ) {V : Set (GenerationParam k)} {U W : Set P9Pt}
    {f g : GenerationParam k → P9Pt → Fin 5 → JetAlgebra M}
    (hV : IsOpen V) (hU : IsOpen U) (hW : IsOpen W)
    (hg : ∀ d l, l ≤ M →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff M (g v.1 v.2 d) l) (V ×ˢ U))
    (hf : ∀ d l, l ≤ M →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff M (f v.1 v.2 d) l) (V ×ˢ W))
    (hbody : ∀ p ∈ V, ∀ z ∈ U, stagePointJetBody M (g p z) ∈ W)
    (q : Fin 5) (l : ℕ) (hl : l ≤ M) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff M (generationPointComp M (f v.1) (g v.1) v.2 q) l)
      (V ×ˢ U) := by
  have hg_lift : ∀ d, AnalyticOnNhd ℂ
      (fun u : ℂ × (GenerationParam k × P9Pt) => jetLift M (g u.2.1 u.2.2 d) u.1)
      (Set.univ ×ˢ (V ×ˢ U)) := by
    intro d
    have hdiff : DifferentiableOn ℂ
        (fun u : ℂ × (GenerationParam k × P9Pt) =>
          ∑ r ∈ Finset.range (M + 1), jetCoeff M (g u.2.1 u.2.2 d) r * u.1 ^ r)
        (Set.univ ×ˢ (V ×ˢ U)) :=
      DifferentiableOn.fun_sum fun r hr =>
        ((hg d r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).comp differentiableOn_snd
          fun _ hu => hu.2).mul (differentiableOn_fst.pow r)
    intro u hu
    exact (hOsgood (ℂ × (GenerationParam k × P9Pt)) (Set.univ ×ˢ (V ×ˢ U)) _
      (isOpen_univ.prod (hV.prod hU)) hdiff u hu).congr
      (Filter.Eventually.of_forall fun u' => (p59_jetLift_eq_sum M _ _).symm)
  have hf_lift : AnalyticOnNhd ℂ
      (fun u : ℂ × (GenerationParam k × P9Pt) => jetLift M (f u.2.1 u.2.2 q) u.1)
      (Set.univ ×ˢ (V ×ˢ W)) := by
    have hdiff : DifferentiableOn ℂ
        (fun u : ℂ × (GenerationParam k × P9Pt) =>
          ∑ r ∈ Finset.range (M + 1), jetCoeff M (f u.2.1 u.2.2 q) r * u.1 ^ r)
        (Set.univ ×ˢ (V ×ˢ W)) :=
      DifferentiableOn.fun_sum fun r hr =>
        ((hf q r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).comp differentiableOn_snd
          fun _ hu => hu.2).mul (differentiableOn_fst.pow r)
    intro u hu
    exact (hOsgood (ℂ × (GenerationParam k × P9Pt)) (Set.univ ×ˢ (V ×ˢ W)) _
      (isOpen_univ.prod (hV.prod hW)) hdiff u hu).congr
      (Filter.Eventually.of_forall fun u' => (p59_jetLift_eq_sum M _ _).symm)
  let Φ : ℂ × (GenerationParam k × P9Pt) → ℂ × (GenerationParam k × P9Pt) :=
    fun u => (u.1, (u.2.1, fun d => jetLift M (g u.2.1 u.2.2 d) u.1))
  have hΦ_ana : ∀ u ∈ Set.univ ×ˢ (V ×ˢ U), AnalyticAt ℂ Φ u := fun u hu =>
    analyticAt_fst.prod
      ((((ContinuousLinearMap.fst ℂ (GenerationParam k) P9Pt).comp
          (ContinuousLinearMap.snd ℂ ℂ (GenerationParam k × P9Pt))).analyticAt u).prod
        (AnalyticAt.pi fun d => hg_lift d u hu))
  intro v₀ hv₀
  have hΦ0_in : Φ (0, v₀) ∈ Set.univ ×ˢ (V ×ˢ W) := by
    refine ⟨trivial, hv₀.1, ?_⟩
    have h0 : (fun d => jetLift M (g v₀.1 v₀.2 d) 0) = stagePointJetBody M (g v₀.1 v₀.2) :=
      funext fun d => hGlue.2.2.2.2.2.2.2.1 M (g v₀.1 v₀.2 d)
    change (fun d => jetLift M (g v₀.1 v₀.2 d) 0) ∈ W
    rw [h0]
    exact hbody v₀.1 hv₀.1 v₀.2 hv₀.2
  have hpre : Φ ⁻¹' (Set.univ ×ˢ (V ×ˢ W)) ∈ 𝓝 ((0 : ℂ), v₀) :=
    (hΦ_ana (0, v₀) ⟨trivial, hv₀⟩).continuousAt.preimage_mem_nhds
      ((isOpen_univ.prod (hV.prod hW)).mem_nhds hΦ0_in)
  have hVU_nhds : (Set.univ ×ˢ (V ×ˢ U)) ∈ 𝓝 ((0 : ℂ), v₀) :=
    (isOpen_univ.prod (hV.prod hU)).mem_nhds ⟨trivial, hv₀⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre hVU_nhds)
  let U₀ : Set (GenerationParam k × P9Pt) := Metric.ball v₀ ρ
  have hF_ana : AnalyticOnNhd ℂ
      (fun u : ℂ × (GenerationParam k × P9Pt) =>
        jetLift M (f u.2.1 (fun d => jetLift M (g u.2.1 u.2.2 d) u.1) q) u.1)
      (Metric.ball (0 : ℂ) ρ ×ˢ U₀) := by
    intro u hu
    have hu_b : u ∈ Metric.ball ((0 : ℂ), v₀) ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩
    exact (hf_lift (Φ u) (hball hu_b).1).comp (hΦ_ana u (hball hu_b).2)
  have hamp := (hAmp (GenerationParam k × P9Pt) U₀ ρ _ isOpen_ball hρ hF_ana).1 l v₀
    (Metric.mem_ball_self hρ)
  have heq : (fun v : GenerationParam k × P9Pt =>
      jetCoeff M (generationPointComp M (f v.1) (g v.1) v.2 q) l) =
      fun v => ampTaylorCoeff (fun ε => jetLift M (f v.1 (fun d => jetLift M (g v.1 v.2 d) ε) q) ε) l :=
    funext fun v => by unfold generationPointComp; rw [hJTrunc]; simp [hl]
  rw [heq]
  exact hamp.differentiableAt.differentiableWithinAt

private theorem p59_zeroInvPoint_rem_coeff_eq
    [P59HoloHyp T_5_jet_coeff_basic]
    (N : ℕ) (a : JetAlgebra (N + 1)) (c : ℂ) (l : ℕ) :
    jetCoeff (N + 1) (a - c • highestGenerator N) l =
      jetCoeff (N + 1) a l - (if l = N + 1 then c else 0) := by
  rw [sub_eq_add_neg, ← neg_smul, (hJBasic (N + 1)).1, (hJBasic (N + 1)).2.1,
    highestGenerator, (hJBasic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl]
  split_ifs <;> ring

private theorem p59_zeroInvPoint_sub_alg_coeff
    [P59HoloHyp T_5_jet_coeff_basic]
    (N : ℕ) (a : JetAlgebra (N + 1)) (c : ℂ) :
    jetCoeff (N + 1) (a - algebraMap ℂ (JetAlgebra (N + 1)) c) (N + 1) =
      jetCoeff (N + 1) a (N + 1) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (algebraMap ℂ (JetAlgebra (N + 1)) c),
    (hJBasic (N + 1)).1, (hJBasic (N + 1)).2.1, (hJBasic (N + 1)).2.2.2.1]
  simp

private theorem p59_zeroInvPoint_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_flat_charts_cocycle]
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_5_ft13_zero_lift_base_v1]
    [P59HoloHyp T_5_jet_coeff_basic]
    [P59HoloHyp T_5_jet_lift]
    [P59HoloHyp T_6_amp_coeff_spatial_deriv]
    [P59HoloHyp T_6_jet_coeff_trunc_formula]
    [P59HoloHyp T_holo_osgood]
    {k N : ℕ} {V : Set (GenerationParam k)} {δ R : ℝ}
    {prev : GenerationParam k → GenerationStage N}
    (hV : IsOpen V)
    (hlog : ∀ i j m, m ≤ N →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (prev v.1).logCoeff i j m v.2)
        (V ×ˢ supplementTubeOverlap δ R j i))
    (hpt : ∀ i j q l, l ≤ N →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff N ((prev v.1).point i j v.2 q) l)
        (V ×ˢ supplementTubeOverlap δ R i j))
    (i j : K5Chart) (q : Fin 5) (l : ℕ) (hl : l ≤ N + 1) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff (N + 1) (ft13ZeroInvPoint (prev v.1) i j v.2 q) l)
      (V ×ˢ supplementTubeOverlap δ R i j) := by
  have hov_open : ∀ a b : K5Chart, IsOpen (supplementTubeOverlap δ R a b) :=
    fun a b => hGlue.2.2.2.2.2.1 δ R a b
  have hov_maps : ∀ a b : K5Chart, MapsTo (k5Transition a b)
      (supplementTubeOverlap δ R a b) (supplementTubeOverlap δ R b a) := fun a b z hz =>
    ⟨hz.2.2, (hCoc.2.1 a b z hz.2.1).1, by rw [(hCoc.2.1 a b z hz.2.1).2]; exact hz.1⟩
  have hzlog_diff : ∀ a b m, 1 ≤ m → m ≤ N + 1 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
        ft13ZeroLog (prev v.1) a b m v.2) (V ×ˢ supplementTubeOverlap δ R b a) := by
    intro a b m _ _; unfold ft13ZeroLog; split_ifs with hm
    · exact hlog a b m hm
    · exact differentiableOn_const 0
  have hG0_diff : ∀ d r, r ≤ N + 1 → DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff (N + 1) (jetCoeffLift N ((prev v.1).point i j v.2 d)) r)
      (V ×ˢ supplementTubeOverlap δ R i j) := by
    intro d r _
    by_cases hrN : r ≤ N
    · exact (hpt i j d r hrN).congr fun v _ => (hJLift N).2.1 _ r
    · refine (differentiableOn_const (0 : ℂ)).congr fun v _ => ?_
      rw [(hJLift N).2.1, (hJBasic N).2.2.1 _ r (by omega)]
  have hF_diff : ∀ d r, r ≤ N + 1 → DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff (N + 1) (generationPointFromLog (N + 1) (ft13ZeroLog (prev v.1) j i) j i v.2 d) r)
      (V ×ˢ supplementTubeOverlap δ R j i) :=
    fun d r hr => p59_pointFromLog_joint_diff (N + 1) (h := fun p => ft13ZeroLog (prev p) j i)
      hV (hov_open j i) (hov_open i j) (fun _ hz => hz.2.1) (hov_maps j i) (hzlog_diff j i) d r hr
  let F_comp : GenerationParam k × P9Pt → ℂ := fun v =>
    jetCoeff (N + 1)
      (generationPointComp (N + 1) (fun y d => jetCoeffLift N ((prev v.1).point i j y d))
        (generationPointFromLog (N + 1) (ft13ZeroLog (prev v.1) j i) j i) v.2 q -
        algebraMap ℂ _ (v.2 q)) (N + 1)
  have hcomp_diff : DifferentiableOn ℂ F_comp (V ×ˢ supplementTubeOverlap δ R j i) := by
    have h1 := p59_pointComp_joint_diff (N + 1)
      (f := fun p y d => jetCoeffLift N ((prev p).point i j y d))
      (g := fun p => generationPointFromLog (N + 1) (ft13ZeroLog (prev p) j i) j i)
      hV (hov_open j i) (hov_open i j) hF_diff hG0_diff
      (fun p _ z hz => by rw [hZBase.2.2.1]; exact hov_maps j i hz) q (N + 1) le_rfl
    exact h1.congr fun v _ => p59_zeroInvPoint_sub_alg_coeff N _ (v.2 q)
  have htr_map : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => (v.1, k5Transition i j v.2))
      (V ×ˢ supplementTubeOverlap δ R i j) :=
    differentiableOn_fst.prodMk
      ((p59_k5Transition_diff i j).comp differentiableOn_snd fun _ hv => hv.2.2.1)
  have hr_pull : DifferentiableOn ℂ (fun v => F_comp (v.1, k5Transition i j v.2))
      (V ×ˢ supplementTubeOverlap δ R i j) :=
    fun v hv =>
      DifferentiableWithinAt.comp (g := F_comp)
        (f := fun u : GenerationParam k × P9Pt => (u.1, k5Transition i j u.2))
        v (hcomp_diff (v.1, k5Transition i j v.2) ⟨hv.1, hov_maps i j hv.2⟩) (htr_map v hv)
        (show MapsTo (fun u : GenerationParam k × P9Pt => (u.1, k5Transition i j u.2))
          (V ×ˢ supplementTubeOverlap δ R i j) (V ×ˢ supplementTubeOverlap δ R j i) from
          fun u hu => ⟨hu.1, hov_maps i j hu.2⟩)
  have hmain : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff (N + 1) (jetCoeffLift N ((prev v.1).point i j v.2 q)) l -
          if l = N + 1 then F_comp (v.1, k5Transition i j v.2) else 0)
      (V ×ˢ supplementTubeOverlap δ R i j) := by
    by_cases hlN : l = N + 1
    · simp only [hlN, ↓reduceIte]
      exact fun v hv => (hG0_diff q (N + 1) le_rfl v hv).sub (hr_pull v hv)
    · simp only [hlN, ↓reduceIte, sub_zero]
      exact hG0_diff q l hl
  exact hmain.congr fun v _ => p59_zeroInvPoint_rem_coeff_eq N _ _ l

private theorem p59_zeroLift_point_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_flat_charts_cocycle]
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_5_ft13_zero_lift_base_v1]
    [P59HoloHyp T_5_jet_coeff_basic]
    [P59HoloHyp T_5_jet_lift]
    [P59HoloHyp T_6_amp_coeff_spatial_deriv]
    [P59HoloHyp T_6_jet_coeff_trunc_formula]
    [P59HoloHyp T_holo_osgood]
    {k N : ℕ} {P : GenerationPresentation}
    {V : Set (GenerationParam k)} {δ R : ℝ}
    {prev : GenerationParam k → GenerationStage N}
    (hV : IsOpen V)
    (hlog : ∀ i j m, m ≤ N →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (prev v.1).logCoeff i j m v.2)
        (V ×ˢ supplementTubeOverlap δ R j i))
    (hpt : ∀ i j q l, l ≤ N →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff N ((prev v.1).point i j v.2 q) l)
        (V ×ˢ supplementTubeOverlap δ R i j))
    (i j : K5Chart) (q : Fin 5) (l : ℕ) (hl : l ≤ N + 1) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt =>
        jetCoeff (N + 1) ((ft13ZeroLift P (prev v.1)).point i j v.2 q) l)
      (V ×ˢ supplementTubeOverlap δ R i j) := by
  have hov_open : ∀ a b : K5Chart, IsOpen (supplementTubeOverlap δ R a b) :=
    fun a b => hGlue.2.2.2.2.2.1 δ R a b
  have hov_maps : ∀ a b : K5Chart, MapsTo (k5Transition a b)
      (supplementTubeOverlap δ R a b) (supplementTubeOverlap δ R b a) := fun a b z hz =>
    ⟨hz.2.2, (hCoc.2.1 a b z hz.2.1).1, by rw [(hCoc.2.1 a b z hz.2.1).2]; exact hz.1⟩
  have hzlog_diff : ∀ a b m, 1 ≤ m → m ≤ N + 1 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
        ft13ZeroLog (prev v.1) a b m v.2) (V ×ˢ supplementTubeOverlap δ R b a) := by
    intro a b m _ _; unfold ft13ZeroLog; split_ifs with hm
    · exact hlog a b m hm
    · exact differentiableOn_const 0
  unfold ft13ZeroLift
  dsimp only
  split_ifs with hij hind
  · have heq : (fun v : GenerationParam k × P9Pt =>
        jetCoeff (N + 1) (algebraMap ℂ (JetAlgebra (N + 1)) (v.2 q)) l) =
        fun v => if l = 0 then v.2 q else 0 := funext fun v => (hJBasic (N + 1)).2.2.2.1 (v.2 q) l
    rw [heq]; split_ifs
    · exact (p59_snd_apply_diff q).differentiableOn
    · exact differentiableOn_const 0
  · exact p59_pointFromLog_joint_diff (N + 1) (h := fun p => ft13ZeroLog (prev p) i j)
      hV (hov_open i j) (hov_open j i) (fun _ hz => hz.2.1) (hov_maps i j) (hzlog_diff i j) q l hl
  · exact p59_zeroInvPoint_joint_diff hV hlog hpt i j q l hl

private theorem p59_zeroLift_body
    [P59HoloHyp T_5_flat_charts_cocycle]
    [P59HoloHyp T_5_ft13_zero_lift_base_v1]
    {N : ℕ} {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {δ R : ℝ} {prev : GenerationStage N}
    (hfin : IsFiniteContactStage prev)
    (hsub : ∀ i j, supplementTubeOverlap δ R i j ⊆ prev.overlap i j)
    (hptlog : ∀ i j, P.independent i j → ∀ z ∈ prev.overlap i j, ∀ q,
      prev.point i j z q = generationPointFromLog N (prev.logCoeff i j) i j z q)
    (a b : K5Chart) {z : P9Pt} (hz : z ∈ supplementTubeOverlap δ R a b) :
    stagePointJetBody (N + 1) ((ft13ZeroLift P prev).point a b z) = k5Transition a b z := by
  unfold ft13ZeroLift
  dsimp only
  split_ifs with hab hind
  · subst hab
    funext d
    show residue (N + 1) (algebraMap ℂ (JetAlgebra (N + 1)) (z d)) = k5Transition a a z d
    rw [(residue (N + 1)).commutes, (hCoc.1 a z).2.1]; rfl
  · exact hZBase.2.2.1 (N + 1) _ a b z
  · funext d
    unfold ft13ZeroInvPoint
    dsimp only
    show residue (N + 1) (jetCoeffLift N (prev.point a b z d) - _ • highestGenerator N) =
      k5Transition a b z d
    have hres_hg : residue (N + 1) (highestGenerator N) = 0 := by
      rw [highestGenerator, map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero N)]
    have hres_lift : residue (N + 1) (jetCoeffLift N (prev.point a b z d)) =
        residue N (prev.point a b z d) := by
      unfold jetCoeffLift; rw [residue_mk]
      have h0 := congrArg (residue N) (coefficientPolynomial_represents N (prev.point a b z d))
      rwa [residue_mk] at h0
    rw [map_sub, map_smul, hres_hg, smul_zero, sub_zero, hres_lift]
    exact congrFun (hZBase.2.2.2.1 hP hfin hptlog hsub a b hz) d

private theorem p59_zeroLift_defect_joint_diff
    [P59HoloHyp T_5_1_flat_transition_analytic_at]
    [P59HoloHyp T_5_flat_charts_cocycle]
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_5_ft13_zero_lift_base_v1]
    [P59HoloHyp T_5_jet_coeff_basic]
    [P59HoloHyp T_5_jet_lift]
    [P59HoloHyp T_6_amp_coeff_spatial_deriv]
    [P59HoloHyp T_6_jet_coeff_trunc_formula]
    [P59HoloHyp T_holo_osgood]
    {k N : ℕ} {P : GenerationPresentation} (hP : IsGenerationPresentation P)
    {V : Set (GenerationParam k)} {δ R : ℝ}
    {prev : GenerationParam k → GenerationStage N}
    (hV : IsOpen V) (_hδ : 0 < δ) (_hR : 1 < R)
    (hfin : ∀ p ∈ V, IsFiniteContactStage (prev p))
    (hsub : ∀ p ∈ V, ∀ i j, supplementTubeOverlap δ R i j ⊆ (prev p).overlap i j)
    (hptlog : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (prev p).overlap i j, ∀ q,
      (prev p).point i j z q = generationPointFromLog N ((prev p).logCoeff i j) i j z q)
    (hlog : ∀ i j m, m ≤ N →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (prev v.1).logCoeff i j m v.2)
        (V ×ˢ supplementTubeOverlap δ R j i))
    (hpt : ∀ i j q l, l ≤ N →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff N ((prev v.1).point i j v.2 q) l)
        (V ×ˢ supplementTubeOverlap δ R i j)) :
    (∀ i j q l, l ≤ N + 1 →
      DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt =>
          jetCoeff (N + 1) ((ft13ZeroLift P (prev v.1)).point i j v.2 q) l)
        (V ×ˢ supplementTubeOverlap δ R i j)) ∧
    ∀ {δ' R' : ℝ}, 0 < δ' → 1 < R' →
      (∀ i j l, ft13TripleTube δ' R' i j l ⊆
        supplementTubeOverlap δ R l i ∩ supplementTubeOverlap δ R l j ∩
          (k5Transition l i) ⁻¹' (supplementTubeOverlap δ R i j)) →
      ∀ i j l,
        DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt =>
            ft12DefectOf (ft13ZeroLift P (prev v.1)) i j l v.2)
          (V ×ˢ ft13TripleTube δ' R' i j l) := by
  have hov_open : ∀ a b : K5Chart, IsOpen (supplementTubeOverlap δ R a b) :=
    fun a b => hGlue.2.2.2.2.2.1 δ R a b
  have hov_maps : ∀ a b : K5Chart, MapsTo (k5Transition a b)
      (supplementTubeOverlap δ R a b) (supplementTubeOverlap δ R b a) := fun a b z hz =>
    ⟨hz.2.2, (hCoc.2.1 a b z hz.2.1).1, by rw [(hCoc.2.1 a b z hz.2.1).2]; exact hz.1⟩
  have hpt_z := p59_zeroLift_point_joint_diff (P := P) hV hlog hpt
  refine ⟨hpt_z, ?_⟩
  intro δ' R' _ _ htri i j l
  let W_s : Set P9Pt := supplementTubeOverlap δ R i j ∩
    (supplementTubeOverlap δ R i l ∩ (k5Transition i j) ⁻¹' (supplementTubeOverlap δ R j l))
  have hW_open : IsOpen W_s := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have h1 := (hov_open i j).mem_nhds hz.1
    have h2 := (hov_open i l).mem_nhds hz.2.1
    have hcont : ContinuousAt (k5Transition i j) z :=
      (hTr i j (hov_open i j) (fun _ hx => hx.2.1) z hz.1).continuousAt
    have h3 := hcont.preimage_mem_nhds ((hov_open j l).mem_nhds hz.2.2)
    exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 h3))
      fun _ hw => ⟨hw.1, hw.2.1, hw.2.2⟩
  let D_comp : Fin 5 → GenerationParam k × P9Pt → ℂ := fun q v =>
    jetCoeff (N + 1)
      (generationPointComp (N + 1) ((ft13ZeroLift P (prev v.1)).point j l)
          ((ft13ZeroLift P (prev v.1)).point i j) v.2 q -
        (ft13ZeroLift P (prev v.1)).point i l v.2 q) (N + 1)
  have hdisp : ∀ q : Fin 5, DifferentiableOn ℂ (D_comp q) (V ×ˢ W_s) := by
    intro q
    have h1 := p59_pointComp_joint_diff (N + 1)
      (f := fun p => (ft13ZeroLift P (prev p)).point j l)
      (g := fun p => (ft13ZeroLift P (prev p)).point i j)
      hV hW_open (hov_open j l)
      (fun d r hr => (hpt_z i j d r hr).mono (Set.prod_mono Subset.rfl fun _ hz => hz.1))
      (fun d r hr => hpt_z j l d r hr)
      (fun p hp z hz => by
        rw [p59_zeroLift_body hP (hfin p hp) (hsub p hp) (hptlog p hp) i j hz.1]; exact hz.2.2)
      q (N + 1) le_rfl
    have h2 : DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt =>
          jetCoeff (N + 1) ((ft13ZeroLift P (prev v.1)).point i l v.2 q) (N + 1)) (V ×ˢ W_s) :=
      (hpt_z i l q (N + 1) le_rfl).mono (Set.prod_mono Subset.rfl fun _ hz => hz.2.1)
    have hdiff : DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt =>
          jetCoeff (N + 1) (generationPointComp (N + 1) ((ft13ZeroLift P (prev v.1)).point j l)
              ((ft13ZeroLift P (prev v.1)).point i j) v.2 q) (N + 1) -
            jetCoeff (N + 1) ((ft13ZeroLift P (prev v.1)).point i l v.2 q) (N + 1))
        (V ×ˢ W_s) := fun v hv => (h1 v hv).sub (h2 v hv)
    exact hdiff.congr fun v _ => by
      dsimp [D_comp]
      rw [sub_eq_add_neg, ← neg_one_smul ℂ, (hJBasic (N + 1)).1, (hJBasic (N + 1)).2.1]; ring
  have htr_li : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => (v.1, k5Transition l i v.2))
      (V ×ˢ ft13TripleTube δ' R' i j l) :=
    differentiableOn_fst.prodMk
      ((p59_k5Transition_diff l i).comp differentiableOn_snd fun _ hv => (htri i j l hv.2).1.1.2.1)
  have hmaps_tri : MapsTo (fun v : GenerationParam k × P9Pt => (v.1, k5Transition l i v.2))
      (V ×ˢ ft13TripleTube δ' R' i j l) (V ×ˢ W_s) := by
    intro v hv
    have htr := htri i j l hv.2
    have hli := hov_maps l i htr.1.1
    have htr_ij : k5Transition i j (k5Transition l i v.2) = k5Transition l j v.2 :=
      (hCoc.2.2.1 l i j v.2 htr.1.1.2.1 htr.2.2.1).2.1
    refine ⟨hv.1, htr.2, hli, ?_⟩
    show k5Transition i j (k5Transition l i v.2) ∈ supplementTubeOverlap δ R j l
    rw [htr_ij]
    exact hov_maps l j htr.1.2
  have hpull : ∀ q : Fin 5, DifferentiableOn ℂ (fun v => D_comp q (v.1, k5Transition l i v.2))
      (V ×ˢ ft13TripleTube δ' R' i j l) := fun q v hv =>
    DifferentiableWithinAt.comp (g := D_comp q)
      (f := fun u : GenerationParam k × P9Pt => (u.1, k5Transition l i u.2))
      v (hdisp q (v.1, k5Transition l i v.2) (hmaps_tri hv)) (htr_li v hv) hmaps_tri
  have hc : ∀ m : Fin 5, DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => v.2 m) (V ×ˢ ft13TripleTube δ' R' i j l) :=
    fun m => (p59_snd_apply_diff m).differentiableOn
  unfold ft12DefectOf k5Alpha
  intro v hv
  exact (((hpull 0 v hv).add ((hc 2 v hv).mul (hpull 1 v hv))).add
    ((hc 3 v hv).mul (hpull 4 v hv))).neg

/-! ## Part 8: Joint `(p, ε, x)`-analyticity of `ft5RawOfAux` -/

private theorem p59_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private def p59FlatAnswer : Fin 10 → ℂ := ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0]

private theorem p59_flat_unpack_eq_metric :
    trialUnpack p59FlatAnswer = FixedTangent.metric := by
  ext ⟨a1, a2⟩ ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
    norm_num [trialUnpack, trialMetricSpinIndex, p59FlatAnswer, FixedTangent.metric, epsilonLower]

private theorem p59_flat_solves :
    ((algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors)).mulVec p59FlatAnswer =
      nineTraceRhs := by
  change Matrix.mulVec (fun i j => algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors i j))
    p59FlatAnswer = nineTraceRhs
  funext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, nineDirectionSystem, nineFlatCovectors,
    nineDirectionGrid, nineQuadRow, nineTraceRhs, p59FlatAnswer, Fin.sum_univ_succ] <;> rfl

private theorem p59_flat_covectors_match (j : Fin 9) :
    nineSpinEntries (fun i =>
      (ft2ScalarCLM (false, false)
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) (Pi.single i 1)) =
      fun s => algebraMap ℚ ℂ (nineFlatCovectors j s) := by
  funext s
  fin_cases j <;> fin_cases s <;>
    norm_num [nineSpinEntries, ft2ScalarCLM, p1Hat, p1Other, nineFlatCovectors, nineDirectionGrid]

private theorem p59_compact_ball_min_radius
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {K : Set (E₁ × E₂)} {U : Set (E₁ × ℂ × E₂)} {η₀ : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hη₀ : 0 < η₀)
    (hK_in : ∀ q ∈ K, (q.1, (0 : ℂ), q.2) ∈ U) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧
      ∀ q ∈ K, ∀ ε ∈ Metric.ball (0 : ℂ) η, (q.1, ε, q.2) ∈ U := by
  let S : Set ((E₁ × E₂) × ℂ) := {u | (u.1.1, u.2, u.1.2) ∈ U}
  have hS_open : IsOpen S :=
    hU.preimage
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have hrad_ex : ∀ q ∈ K, ∃ r > 0, Metric.ball q r ×ˢ Metric.ball (0 : ℂ) r ⊆ S := by
    intro q hq
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hS_open (q, (0 : ℂ)) (hK_in q hq)
    refine ⟨r, hr, fun u hu => hb ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hu.1, Metric.mem_ball.mp hu.2⟩
  let rad : E₁ × E₂ → ℝ := fun q => if hq : q ∈ K then Classical.choose (hrad_ex q hq) else 1
  have hrad_pos : ∀ q ∈ K, 0 < rad q := fun q hq => by
    dsimp [rad]; rw [dite_eq_left hq]; exact (Classical.choose_spec (hrad_ex q hq)).1
  have hrad_sub : ∀ q ∈ K, Metric.ball q (rad q) ×ˢ Metric.ball (0 : ℂ) (rad q) ⊆ S := fun q hq => by
    dsimp [rad]; rw [dite_eq_left hq]; exact (Classical.choose_spec (hrad_ex q hq)).2
  obtain ⟨s, hsK, hs_fin, hcov⟩ := hK.elim_finite_subcover_image
    (c := fun q => Metric.ball q (rad q))
    (fun _ _ => Metric.isOpen_ball)
    (fun q hq => Set.mem_biUnion hq (Metric.mem_ball_self (hrad_pos q hq)))
  let sf : Finset (E₁ × E₂) := hs_fin.toFinset
  let η : ℝ := sf.fold min η₀ rad
  have hη_pos : 0 < η := by
    have : ∀ t : Finset (E₁ × E₂), (∀ q ∈ t, 0 < rad q) → 0 < t.fold min η₀ rad := by
      intro t; induction t using Finset.induction_on with
      | empty => intro _; exact hη₀
      | @insert a t ha ih =>
        intro ht; rw [Finset.fold_insert ha]
        exact lt_min (ht a (Finset.mem_insert_self a t))
          (ih fun q hq => ht q (Finset.mem_insert_of_mem hq))
    exact this sf fun q hq => hrad_pos q (hsK (hs_fin.mem_toFinset.mp hq))
  have hη_le_η₀ : η ≤ η₀ := by
    have : ∀ t : Finset (E₁ × E₂), t.fold min η₀ rad ≤ η₀ := by
      intro t; induction t using Finset.induction_on with
      | empty => exact le_rfl
      | @insert a t ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih
    exact this sf
  have hη_le_mem : ∀ q ∈ s, η ≤ rad q := by
    have : ∀ (t : Finset (E₁ × E₂)) (q : E₁ × E₂), q ∈ t → t.fold min η₀ rad ≤ rad q := by
      intro t; induction t using Finset.induction_on with
      | empty => intro _ h; exact False.elim (Finset.notMem_empty _ h)
      | @insert a t ha ih =>
        intro q hq; rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hq with rfl | hqt
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih q hqt)
    exact fun q hq => this sf q (hs_fin.mem_toFinset.mpr hq)
  refine ⟨η, hη_pos, hη_le_η₀, fun q hq ε hε => ?_⟩
  have hmem := hcov hq
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨q₀, hq₀s, hq₀b⟩ := hmem
  exact hrad_sub q₀ (hsK hq₀s)
    (show (q, ε) ∈ Metric.ball q₀ (rad q₀) ×ˢ Metric.ball (0 : ℂ) (rad q₀) from
      ⟨hq₀b, Metric.ball_subset_ball (hη_le_mem q₀ hq₀s) hε⟩)

private theorem p59_nineSystem_joint_analytic
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_5_jet_coeff_basic]
    [P59HoloHyp T_holo_osgood]
    {k M : ℕ} {V : Set (GenerationParam k)} {rPt rDir η₀ : ℝ}
    {f : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra M}
    (hV : IsOpen V) (hrDir : 1 < rDir)
    (hf : ∀ l ≤ M,
      DifferentiableOn ℂ
        (fun v : GenerationParam k × MPt × K5Dir =>
          jetCoeff M (f v.1 (false, false) v.2.1 v.2.2) l)
        (V ×ˢ (Metric.ball (0 : MPt) rPt ×ˢ Metric.ball (0 : K5Dir) rDir)))
    (hflat : ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, ∀ q : K5Dir,
      residue M (f p (false, false) x q) = ft2FlatScalar (false, false) x q) :
    (∀ a b : Fin 10, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt =>
        trialNineDirectionSystem (fun e => ft4GraphLift (f v.1) e (false, false)) (v.2.1, v.2.2) a b)
      (V ×ˢ (Metric.ball (0 : ℂ) η₀ ×ˢ Metric.ball (0 : MPt) rPt))) ∧
    ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt,
      trialNineDirectionSystem (fun e => ft4GraphLift (f p) e (false, false)) (0, x) =
        (algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors) := by
  let W : Set (GenerationParam k × ℂ × MPt) := V ×ˢ (Metric.ball (0 : ℂ) η₀ ×ˢ Metric.ball (0 : MPt) rPt)
  have hW_open : IsOpen W := hV.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  let Fg : GenerationParam k → ℂ → MPt → K5Dir → ℂ := fun p e => ft4GraphLift (f p) e (false, false)
  have hcov_ana : ∀ (j : Fin 9) (i : Index), AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => nineGraphCovectors (Fg v.1 v.2.1) v.2.2 j i) W := by
    intro j i
    let qj : K5Dir := ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
    have hqj : qj ∈ Metric.ball (0 : K5Dir) rDir := by
      rw [mem_ball_zero_iff]; exact (p59_grid_norm_le_one j).trans_lt hrDir
    have hE0_open : IsOpen (V ×ˢ Metric.ball (0 : ℂ) η₀) := hV.prod Metric.isOpen_ball
    have hG_diff : DifferentiableOn ℂ
        (fun u : (GenerationParam k × ℂ) × MPt => Fg u.1.1 u.1.2 u.2 qj)
        ((V ×ˢ Metric.ball (0 : ℂ) η₀) ×ˢ Metric.ball (0 : MPt) rPt) := by
      have heq : (fun u : (GenerationParam k × ℂ) × MPt => Fg u.1.1 u.1.2 u.2 qj) =
          fun u => ∑ l ∈ Finset.range (M + 1),
            jetCoeff M (f u.1.1 (false, false) u.2 qj) l * u.1.2 ^ l :=
        funext fun u => p59_jetLift_eq_sum M _ _
      rw [heq]
      have hmap_u : DifferentiableOn ℂ
          (fun u : (GenerationParam k × ℂ) × MPt => (u.1.1, (u.2, qj)))
          ((V ×ˢ Metric.ball (0 : ℂ) η₀) ×ˢ Metric.ball (0 : MPt) rPt) :=
        ((differentiable_fst.comp (f := fun u : (GenerationParam k × ℂ) × MPt => u.1)
            differentiable_fst).differentiableOn).prodMk
          (differentiableOn_snd.prodMk (differentiableOn_const qj))
      have heps_u : Differentiable ℂ (fun u : (GenerationParam k × ℂ) × MPt => u.1.2) :=
        differentiable_snd.comp (f := fun u : (GenerationParam k × ℂ) × MPt => u.1)
          differentiable_fst
      exact DifferentiableOn.fun_sum fun l hl =>
        ((hf l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).comp hmap_u
          fun _ hu => ⟨hu.1.1, hu.2, hqj⟩).mul ((heps_u.pow l).differentiableOn)
    have hfd := p59_family_fderiv_diff hE0_open Metric.isOpen_ball hG_diff (Pi.single i 1)
    have hswap_W : Differentiable ℂ
        (fun v : GenerationParam k × ℂ × MPt => ((v.1, v.2.1), v.2.2)) :=
      (differentiable_fst.prodMk
        (differentiable_fst.comp (f := fun v : GenerationParam k × ℂ × MPt => v.2)
          differentiable_snd)).prodMk
        (differentiable_snd.comp (f := fun v : GenerationParam k × ℂ × MPt => v.2)
          differentiable_snd)
    have hfd_W : DifferentiableOn ℂ
        (fun v : GenerationParam k × ℂ × MPt => nineGraphCovectors (Fg v.1 v.2.1) v.2.2 j i) W :=
      hfd.comp hswap_W.differentiableOn fun _ hv => ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩
    exact hOsgood (GenerationParam k × ℂ × MPt) W _ hW_open hfd_W
  refine ⟨?_, ?_⟩
  · intro a b
    have hspin : ∀ (j : Fin 9) (s : Fin 4), AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt =>
          nineSpinEntries (nineGraphCovectors (Fg v.1 v.2.1) v.2.2 j) s) W := by
      intro j s; fin_cases s <;> exact hcov_ana j _
    have hrow : ∀ (j : Fin 9) (c : Fin 10), AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt =>
          nineQuadRow (nineSpinEntries (nineGraphCovectors (Fg v.1 v.2.1) v.2.2 j)) c) W := by
      intro j c
      fin_cases c
      · exact (hspin j 0).mul (hspin j 0)
      · exact (analyticOnNhd_const.mul (hspin j 0)).mul (hspin j 1)
      · exact (analyticOnNhd_const.mul (hspin j 0)).mul (hspin j 2)
      · exact (analyticOnNhd_const.mul (hspin j 0)).mul (hspin j 3)
      · exact (hspin j 1).mul (hspin j 1)
      · exact (analyticOnNhd_const.mul (hspin j 1)).mul (hspin j 2)
      · exact (analyticOnNhd_const.mul (hspin j 1)).mul (hspin j 3)
      · exact (hspin j 2).mul (hspin j 2)
      · exact (analyticOnNhd_const.mul (hspin j 2)).mul (hspin j 3)
      · exact (hspin j 3).mul (hspin j 3)
    fin_cases a
    · exact hrow 0 b
    · exact hrow 1 b
    · exact hrow 2 b
    · exact hrow 3 b
    · exact hrow 4 b
    · exact hrow 5 b
    · exact hrow 6 b
    · exact hrow 7 b
    · exact hrow 8 b
    · exact analyticOnNhd_const
  · intro p hp x hx
    have hcov0 : ∀ j : Fin 9, nineSpinEntries (nineGraphCovectors (Fg p 0) x j) =
        fun s => algebraMap ℚ ℂ (nineFlatCovectors j s) := by
      intro j
      let u : ℂ × ℂ := nineDirectionGrid j
      have hloc : (fun y : MPt => Fg p 0 y ![u.1, u.2]) =ᶠ[𝓝 x]
          fun y : MPt => ft2FlatScalar (false, false) y ![u.1, u.2] := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        show jetLift M (f p (false, false) y ![u.1, u.2]) 0 = _
        rw [hGlue.2.2.2.2.2.2.2.1, hflat p hp y hy]
      have hfd_flat : ∀ i : Index,
          fderiv ℂ (fun y : MPt => ft2FlatScalar (false, false) y ![u.1, u.2]) x (Pi.single i 1) =
            (ft2ScalarCLM (false, false) ![u.1, u.2]) (Pi.single i 1) := by
        intro i
        have heq : (fun y : MPt => ft2FlatScalar (false, false) y ![u.1, u.2]) =
            ⇑(ft2ScalarCLM (false, false) ![u.1, u.2]) := funext fun y => by
          simp [ft2FlatScalar, ft2ScalarCLM, p1Hat, p1Other]
        rw [heq, ContinuousLinearMap.fderiv]
      have heq_f : ∀ i : Index, nineGraphCovectors (Fg p 0) x j i =
          (ft2ScalarCLM (false, false) ![u.1, u.2]) (Pi.single i 1) := fun i => by
        unfold nineGraphCovectors
        rw [hloc.fderiv_eq, hfd_flat i]
      have hspin_eq : nineSpinEntries (nineGraphCovectors (Fg p 0) x j) =
          nineSpinEntries (fun i => (ft2ScalarCLM (false, false) ![u.1, u.2]) (Pi.single i 1)) := by
        funext s; fin_cases s <;> exact heq_f _
      rw [hspin_eq]
      exact p59_flat_covectors_match j
    funext a b
    change trialNineDirectionSystem (Fg p) (0, x) a b =
      algebraMap ℚ ℂ (nineDirectionSystem nineFlatCovectors a b)
    refine Fin.lastCases ?_ (fun k => ?_) a
    · change (![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℂ) b =
        algebraMap ℚ ℂ ((![0, 0, 0, 2, 0, -2, 0, 0, 0, 0] : Fin 10 → ℚ) b)
      fin_cases b <;> norm_num
    · have hrow_l : trialNineDirectionSystem (Fg p) (0, x) k.castSucc b =
          nineQuadRow (nineSpinEntries (nineGraphCovectors (Fg p 0) x k)) b := by
        fin_cases k <;> rfl
      have hrow_r : nineDirectionSystem nineFlatCovectors k.castSucc b =
          nineQuadRow (nineFlatCovectors k) b := by
        fin_cases k <;> rfl
      rw [hrow_l, hrow_r, hcov0 k]
      fin_cases b <;> simp [nineQuadRow]

private theorem p59_rawMetric_joint_analytic
    [P59HoloHyp T_5_2_nine_grid_right_inverse]
    [P59HoloHyp T_5_ft13_repair_gluing_v1]
    [P59HoloHyp T_5_jet_coeff_basic]
    [P59HoloHyp T_holo_osgood]
    {k M : ℕ} {V V' : Set (GenerationParam k)} {rPt rPt' rDir η₀ : ℝ}
    {f : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra M}
    {d : GenerationParam k → ℂ → MPt → ℂ}
    (hV : IsOpen V) (_hV' : IsOpen V') (hVc : IsCompact (closure V')) (hVsub : closure V' ⊆ V)
    (_hrPt' : 0 < rPt') (hrPt_lt : rPt' < rPt) (hrDir : 1 < rDir) (hη₀ : 0 < η₀)
    (hf : ∀ l ≤ M,
      DifferentiableOn ℂ
        (fun v : GenerationParam k × MPt × K5Dir =>
          jetCoeff M (f v.1 (false, false) v.2.1 v.2.2) l)
        (V ×ˢ (Metric.ball (0 : MPt) rPt ×ˢ Metric.ball (0 : K5Dir) rDir)))
    (hflat : ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, ∀ q : K5Dir,
      residue M (f p (false, false) x q) = ft2FlatScalar (false, false) x q)
    (hd : AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => d v.1 v.2.1 v.2.2)
      (V ×ˢ (Metric.ball (0 : ℂ) η₀ ×ˢ Metric.ball (0 : MPt) rPt)))
    (hd0 : ∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, d p 0 x = 1) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧
      (∀ p ∈ V', ∀ ε ∈ Metric.ball (0 : ℂ) η, ∀ x ∈ Metric.ball (0 : MPt) rPt',
        d p ε x ≠ 0 ∧
        (trialNineDirectionSystem (fun e => ft4GraphLift (f p) e (false, false)) (ε, x)).det ≠ 0 ∧
        (trialUnpack (trialNineDirectionCoefficients
          (fun e => ft4GraphLift (f p) e (false, false)) (ε, x))).det ≠ 0) ∧
      ∀ a₁ b₁ : Index,
        AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × MPt =>
            ft5RawOfAux (fun e => ft4GraphLift (f v.1) e (false, false)) (d v.1)
              v.2.1 v.2.2 a₁ b₁)
          (V' ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt')) := by
  let W : Set (GenerationParam k × ℂ × MPt) := V ×ˢ (Metric.ball (0 : ℂ) η₀ ×ˢ Metric.ball (0 : MPt) rPt)
  have hW_open : IsOpen W := hV.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  let Fg : GenerationParam k → ℂ → MPt → K5Dir → ℂ := fun p e => ft4GraphLift (f p) e (false, false)
  obtain ⟨hsys_ana, hsys_0⟩ := p59_nineSystem_joint_analytic hV hrDir hf hflat
  have hsys0_det : ((algebraMap ℚ ℂ).mapMatrix (nineDirectionSystem nineFlatCovectors)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact ((Matrix.isUnit_det_of_right_inverse hGrid).map (algebraMap ℚ ℂ)).ne_zero
  have hmdet : FixedTangent.metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero
  have hdetA_ana : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × MPt =>
      (trialNineDirectionSystem (Fg v.1) (v.2.1, v.2.2)).det) W := fun v hv =>
    AnalyticMatrixInverse.analyticAt_det
      (fun u : GenerationParam k × ℂ × MPt => trialNineDirectionSystem (Fg u.1) (u.2.1, u.2.2))
      (fun a b => hsys_ana a b v hv)
  have hB_ana : ∀ v ∈ W,
      (trialNineDirectionSystem (Fg v.1) (v.2.1, v.2.2)).det ≠ 0 →
      ∀ a b : Index, AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt =>
        trialUnpack (trialNineDirectionCoefficients (Fg u.1) (u.2.1, u.2.2)) a b) v := by
    intro v hv hdet a b
    have hcoeff : ∀ r : Fin 10, AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt =>
        trialNineDirectionCoefficients (Fg u.1) (u.2.1, u.2.2) r) v := fun r =>
      Finset.analyticAt_fun_sum Finset.univ fun c _ =>
        (AnalyticMatrixInverse.analyticAt_inverse_component
          (fun u : GenerationParam k × ℂ × MPt => trialNineDirectionSystem (Fg u.1) (u.2.1, u.2.2))
          (fun i j => hsys_ana i j v hv) hdet r c).fun_mul analyticAt_const
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      exact hcoeff _
  let U_good : Set (GenerationParam k × ℂ × MPt) :=
    {v ∈ W | d v.1 v.2.1 v.2.2 ≠ 0 ∧
      (trialNineDirectionSystem (Fg v.1) (v.2.1, v.2.2)).det ≠ 0 ∧
      (trialUnpack (trialNineDirectionCoefficients (Fg v.1) (v.2.1, v.2.2))).det ≠ 0}
  have hU_good_open : IsOpen U_good := by
    rw [isOpen_iff_mem_nhds]
    intro v ⟨hvW, hdv, hdetA, hdetB⟩
    have h1 : W ∈ 𝓝 v := hW_open.mem_nhds hvW
    have h2 : ∀ᶠ u in 𝓝 v, d u.1 u.2.1 u.2.2 ≠ 0 := (hd v hvW).continuousAt.eventually_ne hdv
    have h3 : ∀ᶠ u in 𝓝 v, (trialNineDirectionSystem (Fg u.1) (u.2.1, u.2.2)).det ≠ 0 :=
      (hdetA_ana v hvW).continuousAt.eventually_ne hdetA
    have hdetB_ana : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt =>
        (trialUnpack (trialNineDirectionCoefficients (Fg u.1) (u.2.1, u.2.2))).det) v :=
      AnalyticMatrixInverse.analyticAt_det
        (fun u : GenerationParam k × ℂ × MPt =>
          trialUnpack (trialNineDirectionCoefficients (Fg u.1) (u.2.1, u.2.2)))
        (hB_ana v hvW hdetA)
    have h4 : ∀ᶠ u in 𝓝 v,
        (trialUnpack (trialNineDirectionCoefficients (Fg u.1) (u.2.1, u.2.2))).det ≠ 0 :=
      hdetB_ana.continuousAt.eventually_ne hdetB
    filter_upwards [h1, h2, h3, h4] with u huW hud huA huB
    exact ⟨huW, hud, huA, huB⟩
  let K_px : Set (GenerationParam k × MPt) := closure V' ×ˢ Metric.closedBall (0 : MPt) rPt'
  have hK_in : ∀ q ∈ K_px, (q.1, (0 : ℂ), q.2) ∈ U_good := by
    intro q ⟨hp, hx⟩
    have hpV : q.1 ∈ V := hVsub hp
    have hxB : q.2 ∈ Metric.ball (0 : MPt) rPt := Metric.closedBall_subset_ball hrPt_lt hx
    have hW_mem : (q.1, (0 : ℂ), q.2) ∈ W := ⟨hpV, Metric.mem_ball_self hη₀, hxB⟩
    have hA0 := hsys_0 q.1 hpV q.2 hxB
    have hB0 : trialUnpack (trialNineDirectionCoefficients (Fg q.1) (0, q.2)) = FixedTangent.metric := by
      have hsol : trialNineDirectionCoefficients (Fg q.1) (0, q.2) = p59FlatAnswer := by
        unfold trialNineDirectionCoefficients
        rw [← p59_flat_solves, ← hA0, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [hA0]; exact hsys0_det)),
          Matrix.one_mulVec]
      rw [hsol, p59_flat_unpack_eq_metric]
    exact ⟨hW_mem, by rw [hd0 q.1 hpV q.2 hxB]; exact one_ne_zero,
      by rw [hA0]; exact hsys0_det, by rw [hB0]; exact hmdet⟩
  obtain ⟨η, hη_pos, hη_le, hgood_K⟩ := p59_compact_ball_min_radius
    (hVc.prod (isCompact_closedBall (0 : MPt) rPt')) hU_good_open hη₀ hK_in
  have hprod_good : ∀ p ∈ V', ∀ ε ∈ Metric.ball (0 : ℂ) η, ∀ x ∈ Metric.ball (0 : MPt) rPt',
      (p, ε, x) ∈ U_good := fun p hp ε hε x hx =>
    hgood_K (p, x) ⟨subset_closure hp, Metric.ball_subset_closedBall hx⟩ ε hε
  refine ⟨η, hη_pos, hη_le,
    fun p hp ε hε x hx => (hprod_good p hp ε hε x hx).2, fun a₁ b₁ v hv => ?_⟩
  obtain ⟨hvW, hdv, hdetA, hdetB⟩ := hprod_good v.1 hv.1 v.2.1 hv.2.1 v.2.2 hv.2.2
  have hinv_d : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt => (d u.1 u.2.1 u.2.2 ^ 2)⁻¹) v :=
    ((hd v hvW).pow 2).fun_inv (pow_ne_zero 2 hdv)
  have hmet : AnalyticAt ℂ (fun u : GenerationParam k × ℂ × MPt =>
      trialMetricOfGraph (Fg u.1) u.2.1 u.2.2 a₁ b₁) v :=
    AnalyticMatrixInverse.analyticAt_inverse_component
      (fun u : GenerationParam k × ℂ × MPt =>
        trialUnpack (trialNineDirectionCoefficients (Fg u.1) (u.2.1, u.2.2)))
      (hB_ana v hvW hdetA) hdetB a₁ b₁
  exact hinv_d.fun_mul hmet

@[expose] public section

theorem S_5_9_family_holo_tools_v1_v1
    (h_tr : T_5_1_flat_transition_analytic_at)
    (h_grid : T_5_2_nine_grid_right_inverse)
    (h_coc : T_5_flat_charts_cocycle)
    (h_fn : T_5_ft13_flat_normal_v1)
    (h_deg : T_5_ft13_repair_degree_bounds_v1)
    (h_ser : T_5_ft13_repair_series_v1)
    (h_glue : T_5_ft13_repair_gluing_v1)
    (h_zbase : T_5_ft13_zero_lift_base_v1)
    (h_jbasic : T_5_jet_coeff_basic)
    (h_jlift : T_5_jet_lift)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_jtrunc : T_6_jet_coeff_trunc_formula)
    (h_ci : T_holo_circle_integral_differentiable)
    (h_osgood : T_holo_osgood)
    (h_series : T_holo_series_differentiable) :
    T_5_9_family_holo_tools_v1 := by
  have : P59HoloHyp T_5_1_flat_transition_analytic_at := ⟨h_tr⟩
  have : P59HoloHyp T_5_2_nine_grid_right_inverse := ⟨h_grid⟩
  have : P59HoloHyp T_5_flat_charts_cocycle := ⟨h_coc⟩
  have : P59HoloHyp T_5_ft13_flat_normal_v1 := ⟨h_fn⟩
  have : P59HoloHyp T_5_ft13_repair_degree_bounds_v1 := ⟨h_deg⟩
  have : P59HoloHyp T_5_ft13_repair_series_v1 := ⟨h_ser⟩
  have : P59HoloHyp T_5_ft13_repair_gluing_v1 := ⟨h_glue⟩
  have : P59HoloHyp T_5_ft13_zero_lift_base_v1 := ⟨h_zbase⟩
  have : P59HoloHyp T_5_jet_coeff_basic := ⟨h_jbasic⟩
  have : P59HoloHyp T_5_jet_lift := ⟨h_jlift⟩
  have : P59HoloHyp T_6_amp_coeff_spatial_deriv := ⟨h_amp⟩
  have : P59HoloHyp T_6_jet_coeff_trunc_formula := ⟨h_jtrunc⟩
  have : P59HoloHyp T_holo_circle_integral_differentiable := ⟨h_ci⟩
  have : P59HoloHyp T_holo_osgood := ⟨h_osgood⟩
  have : P59HoloHyp T_holo_series_differentiable := ⟨h_series⟩
  exact ⟨
    fun hK hU hKU => p59_exists_precompact_open hK hU hKU,
    fun hKp hKx hsub hf => p59_compact_prod_bound hKp hKx hsub hf,
    fun hU hW hf v => p59_family_fderiv_diff hU hW hf v,
    fun hP => p59_repair_joint_diff hP,
    fun M => p59_pointFromLog_joint_diff M,
    fun M => p59_pointComp_joint_diff M,
    fun hP => p59_zeroLift_defect_joint_diff hP,
    fun hV => p59_rawMetric_joint_analytic hV⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
