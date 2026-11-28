module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_fixed_rule_s1_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_family_realize
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_normal_division_series
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_family_radius
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_supported
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_iff_exp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family_lists_iff_arrays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_cech_differential_vectors
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_exp_transfer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_derived_dual_support
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_op_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_base_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_contact_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_zero_lift_cubic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Filter Set
open scoped Topology BigOperators Classical

private class P59S1Ctx : Prop where
  f_hHolo : T_5_9_family_holo_tools_v1
  f_hDom : T_3_1_cech_domain_geometry
  f_hReal : T_3_1_cech_family_realize
  f_hDivSer : T_3_1_normal_division_series
  f_hCRad : T_3_1_residue_contour_family_radius
  f_hListArr : T_3_1_residue_family_lists_iff_arrays
  f_hVec : T_5_1_contact_cech_differential_vectors
  f_hDualFam : T_5_derived_dual_family
  f_hCoc : T_5_flat_charts_cocycle
  f_hCon : T_5_flat_charts_contact
  f_hGlue : T_5_ft13_repair_gluing_v1
  f_hRepOp : T_5_ft13_repair_op_v1
  f_hZBase : T_5_ft13_zero_lift_base_v1
  f_hZCon : T_5_ft13_zero_lift_contact_v1
  f_hZCub : T_5_ft13_zero_lift_cubic_v1
  f_hResIndep : T_3_1_residue_contour_rep_independent
  f_hResCorr : T_3_1_residue_correspondence
  f_hResSupp : T_3_1_residue_encoder_supported
  f_hResFact : T_3_1_residue_factorial_iff_exp
  f_hDualExp : T_5_derived_dual_exp_transfer
  f_hDualSupp : T_5_derived_dual_support
  f_hIdCalc : T_5_ideal_calculus
  f_hIdPull : T_5_ideal_pullback
  f_hJBasic : T_5_jet_coeff_basic
  f_hJTrunc : T_6_jet_coeff_trunc_formula
  f_hOsg : T_holo_osgood

private abbrev hHolo [h : P59S1Ctx] : T_5_9_family_holo_tools_v1 := h.f_hHolo
private abbrev hDom [h : P59S1Ctx] : T_3_1_cech_domain_geometry := h.f_hDom
private abbrev hReal [h : P59S1Ctx] : T_3_1_cech_family_realize := h.f_hReal
private abbrev hDivSer [h : P59S1Ctx] : T_3_1_normal_division_series := h.f_hDivSer
private abbrev hCRad [h : P59S1Ctx] : T_3_1_residue_contour_family_radius := h.f_hCRad
private abbrev hListArr [h : P59S1Ctx] : T_3_1_residue_family_lists_iff_arrays := h.f_hListArr
private abbrev hVec [h : P59S1Ctx] : T_5_1_contact_cech_differential_vectors := h.f_hVec
private abbrev hDualFam [h : P59S1Ctx] : T_5_derived_dual_family := h.f_hDualFam
private abbrev hCoc [h : P59S1Ctx] : T_5_flat_charts_cocycle := h.f_hCoc
private abbrev hCon [h : P59S1Ctx] : T_5_flat_charts_contact := h.f_hCon
private abbrev hGlue [h : P59S1Ctx] : T_5_ft13_repair_gluing_v1 := h.f_hGlue
private abbrev hRepOp [h : P59S1Ctx] : T_5_ft13_repair_op_v1 := h.f_hRepOp
private abbrev hZBase [h : P59S1Ctx] : T_5_ft13_zero_lift_base_v1 := h.f_hZBase
private abbrev hZCon [h : P59S1Ctx] : T_5_ft13_zero_lift_contact_v1 := h.f_hZCon
private abbrev hZCub [h : P59S1Ctx] : T_5_ft13_zero_lift_cubic_v1 := h.f_hZCub
private abbrev hResIndep [h : P59S1Ctx] : T_3_1_residue_contour_rep_independent := h.f_hResIndep
private abbrev hResCorr [h : P59S1Ctx] : T_3_1_residue_correspondence := h.f_hResCorr
private abbrev hResSupp [h : P59S1Ctx] : T_3_1_residue_encoder_supported := h.f_hResSupp
private abbrev hResFact [h : P59S1Ctx] : T_3_1_residue_factorial_iff_exp := h.f_hResFact
private abbrev hDualExp [h : P59S1Ctx] : T_5_derived_dual_exp_transfer := h.f_hDualExp
private abbrev hDualSupp [h : P59S1Ctx] : T_5_derived_dual_support := h.f_hDualSupp
private abbrev hIdCalc [h : P59S1Ctx] : T_5_ideal_calculus := h.f_hIdCalc
private abbrev hIdPull [h : P59S1Ctx] : T_5_ideal_pullback := h.f_hIdPull
private abbrev hJBasic [h : P59S1Ctx] : T_5_jet_coeff_basic := h.f_hJBasic
private abbrev hJTrunc [h : P59S1Ctx] : T_6_jet_coeff_trunc_formula := h.f_hJTrunc
private abbrev hOsg [h : P59S1Ctx] : T_holo_osgood := h.f_hOsg

/-! ## Shared tube and ideal helpers -/

private theorem p59_s1_tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hR, hz.2.2.2.2.trans_le hR⟩

private theorem p59_s1_ov_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ R₁ i j ⊆ supplementTubeOverlap δ₂ R₂ i j := fun _ hz =>
  ⟨p59_s1_tube_mono hδ hR hz.1, hz.2.1, p59_s1_tube_mono hδ hR hz.2.2⟩

private theorem p59_s1_ov_swap [P59S1Ctx]
    {δ R : ℝ} {i j : K5Chart} {z : P9Pt} (hz : z ∈ supplementTubeOverlap δ R i j) :
    k5Transition i j z ∈ supplementTubeOverlap δ R j i := by
  obtain ⟨hov, back⟩ := hCoc.2.1 i j z hz.2.1
  exact ⟨hz.2.2, hov, back.symm ▸ hz.1⟩

private theorem p59_s1_ov_open [P59S1Ctx]
    (δ R : ℝ) (i j : K5Chart) : IsOpen (supplementTubeOverlap δ R i j) :=
  hGlue.2.2.2.2.2.1 δ R i j

private theorem p59_s1_k5Transition_diff [P59S1Ctx] (i j : K5Chart) :
    DifferentiableOn ℂ (k5Transition i j) (k5Overlap i j) :=
  fun z hz => (hCon.1 i j z hz).1.differentiableWithinAt

private theorem p59_s1_zero_cubicGauge [P59S1Ctx]
    {U : Set P9Pt} (hU : IsOpen U) :
    (fun _ : P9Pt => (0 : ℂ)) ∈ k5CubicGauge U := by
  obtain ⟨c0, _, _, mul, gen, _, _, _, _, congr, _, _⟩ := hIdCalc 5 k5NormalIdx U hU
  have z0 := (c0 _).2 (analyticOnNhd_const (v := (0 : ℂ)))
  have x := gen 0 (by decide : (0 : Fin 5) ∈ k5NormalIdx)
  have a := mul 1 1 _ _ x x
  have b := mul 2 1 _ _ a x
  exact congr 3 _ _ (mul 0 3 _ _ z0 b) fun _ _ => by simp

private theorem p59_s1_cubicGauge_mono [P59S1Ctx]
    {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {h : P9Pt → ℂ} (hh : h ∈ k5CubicGauge U) : h ∈ k5CubicGauge V :=
  (hIdCalc 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1 3 h V hV hVU hh

private theorem p59_s1_cubicGauge_analytic [P59S1Ctx]
    {U : Set P9Pt} (hU : IsOpen U) {h : P9Pt → ℂ} (hh : h ∈ k5CubicGauge U) :
    AnalyticOnNhd ℂ h U := by
  obtain ⟨c0, down, _⟩ := hIdCalc 5 k5NormalIdx U hU
  exact (c0 h).1 (down 0 h (down 1 h (down 2 h hh)))

private theorem p59_s1_snd_apply_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} [Fintype ι] (m : ι) :
    Differentiable ℂ (fun v : E × (ι → ℂ) => v.2 m) :=
  (differentiable_apply m : Differentiable ℂ (fun f : ι → ℂ => f m)).comp
    (f := fun v : E × (ι → ℂ) => v.2) differentiable_snd

private theorem p59_s1_contactVector_joint_diff [P59S1Ctx]
    {k : ℕ} {V : Set (GenerationParam k)} {U : Set P9Pt}
    {f : GenerationParam k → P9Pt → ℂ}
    (hV : IsOpen V) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => f v.1 v.2) (V ×ˢ U))
    (q : Fin 5) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => p81ContactVector (f v.1) v.2 q) (V ×ˢ U) := by
  have hc : ∀ m : Fin 5, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => v.2 m) (V ×ˢ U) :=
    fun m => (p59_s1_snd_apply_diff m).differentiableOn
  have hd : ∀ m : Fin 5,
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => p9D m (f v.1) v.2) (V ×ˢ U) :=
    fun m => hHolo.2.2.1 hV hU hf (Pi.single m 1)
  fin_cases q
  · exact (hf.sub ((hc 2).mul (hd 2))).sub ((hc 3).mul (hd 3))
  · exact hd 2
  · exact ((hc 2).mul (hd 0)).sub (hd 1)
  · exact ((hc 3).mul (hd 0)).sub (hd 4)
  · exact hd 3

/-! ## Case `N = 0`: family-uniform first-lift stage (`k = 0` and bounded family) -/

private def p59S1BaseCoords (w : P9Base) : CechPt := (![w 0, w 1], w 2)

private theorem p59_s1_baseCoords_analytic (w : P9Base) : AnalyticAt ℂ p59S1BaseCoords w := by
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro i; fin_cases i <;> exact (ContinuousLinearMap.proj _ : P9Base →L[ℂ] ℂ).analyticAt w
  · exact (ContinuousLinearMap.proj 2 : P9Base →L[ℂ] ℂ).analyticAt w

private theorem p59_s1_baseCoords_diff : Differentiable ℂ p59S1BaseCoords :=
  fun w => (p59_s1_baseCoords_analytic w).differentiableAt

private theorem p59_s1_normalDivision_family {k : ℕ} {T : Set (Fin k → ℂ)} {m : ℤ}
    {c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ} (hc : IsCechHoloArrayFamily m k T c) (right : Bool) :
    IsCechHoloArrayFamily (m - 1) k T (fun p => normalDivisionArray right (c p)) := by
  obtain ⟨hT, hsupp, ⟨A, B, hA, hB, hbd⟩, hdiff⟩ := hc
  refine ⟨hT, ?_, ⟨A * B, B, mul_nonneg hA hB.le, hB, ?_⟩, ?_⟩
  · intro p hp n a j bad
    cases right
    · simp only [normalDivisionArray, Bool.false_eq_true, ite_false]
      split_ifs with ha
      · exact hsupp p hp (n + 1) a j fun h' => bad ⟨ha, by have := h'.2; push_cast at this; omega⟩
      · rfl
    · simp only [normalDivisionArray, ite_true]
      split_ifs with ha
      · exact hsupp p hp (n + 1) (n + 1) j fun h' => bad ⟨by omega, by have := h'.2; push_cast at this; omega⟩
      · rfl
  · intro p hp n a j
    have step : ∀ v : ℕ, ‖c p (n + 1) v j‖ ≤ A * B * B ^ n := fun v => by
      calc ‖c p (n + 1) v j‖ ≤ A * B ^ (n + 1) := hbd p hp (n + 1) v j
        _ = A * B * B ^ n := by rw [pow_succ]; ring
    cases right <;> simp only [normalDivisionArray, Bool.false_eq_true, ite_false, ite_true] <;>
      split_ifs
    all_goals first | exact step _ | simpa using mul_nonneg (mul_nonneg hA hB.le) (pow_nonneg hB.le n)
  · intro n a j
    cases right <;> simp only [normalDivisionArray, Bool.false_eq_true, ite_false, ite_true] <;>
      split_ifs
    all_goals first | exact hdiff _ _ _ | exact differentiableOn_const 0

private theorem p59_s1_normalSeriesBaseIdeal_family
    [P59S1Ctx]
    {k : ℕ} {T : Set (Fin k → ℂ)} (d : ℕ)
    (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ) (hc : IsCechHoloArrayFamily ((d : ℤ) - 2) k T c) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 1 < ρ ∧
      DifferentiableOn ℂ
        (fun v : (Fin k → ℂ) × CechPt => cechNormalSeries ((d : ℤ) - 2) (c v.1) v.2)
        (T ×ˢ cechOverlapDomain δ ρ) ∧
      (∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ,
        Summable (fun n => cechNormalTerm ((d : ℤ) - 2) (c t) n p)) ∧
      ∀ t ∈ T, ∀ U ⊆ p59S1BaseCoords ⁻¹' cechOverlapDomain δ ρ,
        (fun w => cechNormalSeries ((d : ℤ) - 2) (c t) (p59S1BaseCoords w)) ∈
          k5GenIdeal {0, 1} U d := by
  induction d generalizing c with
  | zero =>
    obtain ⟨δ, ρ, ⟨_, hδ, hρ, hdiff, _⟩, hsum⟩ := hReal _ k T c hc
    refine ⟨δ, ρ, hδ, hρ, hdiff, fun t ht p hp => (hsum t ht p hp).summable, ?_⟩
    intro t ht U hsub w hw
    have hslice : DifferentiableOn ℂ (cechNormalSeries ((0 : ℕ) - 2) (c t))
        (cechOverlapDomain δ ρ) :=
      hdiff.comp ((differentiableOn_const t).prodMk differentiableOn_id) fun _ hp => ⟨ht, hp⟩
    exact (hOsg CechPt _ _ (hDom δ ρ).2.1 hslice _ (hsub hw)).comp (p59_s1_baseCoords_analytic w)
  | succ n ih =>
    let m : ℤ := ((n + 1 : ℕ) : ℤ) - 2
    have hwt : m - 1 = (n : ℤ) - 2 := by dsimp [m]; omega
    have harr : ∀ b : Bool, IsCechHoloArrayFamily ((n : ℤ) - 2) k T
        (fun t => normalDivisionArray b (c t)) := fun b =>
      hwt ▸ p59_s1_normalDivision_family hc b
    obtain ⟨δ, ρ, ⟨_, hδ, hρ, hdiff, _⟩, hsum⟩ := hReal m k T c hc
    obtain ⟨a, s, ha, hs, _, sa, ga⟩ := ih _ (harr false)
    obtain ⟨b, t, hb, ht, _, sb, gb⟩ := ih _ (harr true)
    let e := min δ (min a b)
    let R := min ρ (min s t)
    have hleft : cechOverlapDomain e R ⊆ cechOverlapDomain a s :=
      ((hDom a s).2.2.2.1 e R ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _))).2
    have hright : cechOverlapDomain e R ⊆ cechOverlapDomain b t :=
      ((hDom b t).2.2.2.1 e R ((min_le_right _ _).trans (min_le_right _ _))
        ((min_le_right _ _).trans (min_le_right _ _))).2
    have hpar : cechOverlapDomain e R ⊆ cechOverlapDomain δ ρ :=
      ((hDom δ ρ).2.2.2.1 e R (min_le_left _ _) (min_le_left _ _)).2
    refine ⟨e, R, lt_min hδ (lt_min ha hb), lt_min hρ (lt_min hs ht),
      hdiff.mono (Set.prod_mono Subset.rfl hpar),
      fun u hu p hp => (hsum u hu p (hpar hp)).summable, ?_⟩
    intro u hu U hsub
    let g (j : Fin 3) (w : P9Base) := cechNormalSeries ((n : ℤ) - 2)
      (normalDivisionArray (if j = 0 then false else true) (c u)) (p59S1BaseCoords w)
    refine ⟨g, ?_, ?_⟩
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simpa [g] using ga u hu U (fun _ h => hleft (hsub h))
      · simpa [g] using gb u hu U (fun _ h => hright (hsub h))
    · intro w hw
      have hsums : ∀ v : Bool,
          Summable (fun l => cechNormalTerm (m - 1) (normalDivisionArray v (c u)) l (p59S1BaseCoords w)) := by
        intro v; rw [hwt]; cases v
        · exact sa u hu _ (hleft (hsub hw))
        · exact sb u hu _ (hright (hsub hw))
      have heq := hDivSer (m := m) (by dsimp [m]; omega) (c u) (p59S1BaseCoords w) hsums
      rw [hwt] at heq
      simpa [g, p59S1BaseCoords, m] using heq

private def p59FlSpinLinearRead (s : Bool) (z : ℂ) (L : ℂ × ℂ) : ℂ :=
  if s then z * L.1 + L.2 else L.1 + z * L.2

private def p59FlSpinNorthAngle (s : Bool) (z : ℂ) : ℂ := if s then z⁻¹ else z

private def p59FlSpinNorthWeight (s : Bool) (z : ℂ) : ℂ := if s then z else (1 : ℂ)

private def p59FlSpinChartIndex (s : Bool) : ℂ := if s then 1 else 0

private def p59FlAmbientSpinFoot (neg : Bool) (σ : P1P1Chart) (z : P9Pt) : P9Base :=
  if neg then
    let e := -z 0 - z 2 * z 1 - z 4 * z 3
    let u := if σ.2 then z 3 else e
    let v := if σ.2 then e else z 3
    ![if σ.1 then u / z 2 else u, if σ.1 then v / z 2 else v, p59FlSpinNorthAngle σ.1 (z 2)]
  else
    let u := if σ.1 then z 1 else z 0
    let v := if σ.1 then z 0 else z 1
    ![if σ.2 then u / z 4 else u, if σ.2 then v / z 4 else v, p59FlSpinNorthAngle σ.2 (z 4)]

private def p59FlOriginalSpinPair (a : OriginalInputRep) (neg : Bool) (z : P9Base) : ℂ × ℂ :=
  if neg then
    let G := fun w : P9Base => derivedDualClass (residueMinusArray (generationMinus a)) (![w 0, w 1], w 2)
    (-p9BaseD 1 G z, p9BaseD 0 G z)
  else
    let F := fun w : P9Base => residueEncoderPlus (generationPlus a) (![w 0, w 1], w 2)
    (p9BaseD 1 F z, -p9BaseD 0 F z)

private def p59FlAmbientCochain (a : OriginalInputRep) (σ τ : P1P1Chart) (z : P9Pt) : ℂ :=
  (p59FlSpinChartIndex τ.2 - p59FlSpinChartIndex σ.2) * p59FlSpinNorthWeight σ.2 (z 4) *
    p59FlSpinLinearRead σ.1 (z 2) (p59FlOriginalSpinPair a false (p59FlAmbientSpinFoot false σ z)) +
  (p59FlSpinChartIndex τ.1 - p59FlSpinChartIndex σ.1) * p59FlSpinNorthWeight σ.1 (z 2) *
    p59FlSpinLinearRead σ.2 (z 4) (p59FlOriginalSpinPair a true (p59FlAmbientSpinFoot true σ z))

private def p59FlLogH (a : OriginalInputRep) (i j : K5Chart) (z : P9Pt) : ℂ :=
  p59FlAmbientCochain a j.swap i.swap z

private def p59FlSpinFootRegular (neg : Bool) (i : P1P1Chart) (U : Set P9Pt) : Prop :=
  ∀ z ∈ U, (if neg then i.1 else i.2) = true → (if neg then z 2 else z 4) ≠ 0

private def p59FlRawFoot (b : Bool) (i : P1P1Chart) (z : P9Pt) : CechPt :=
  let e := -z 0 - z 2 * z 1 - z 4 * z 3
  if b then (if i.2 then ![z 3, e] else ![e, z 3], z 2)
  else (if i.1 then ![z 1, z 0] else ![z 0, z 1], z 4)

private theorem p59_flNorthFoot (b : Bool) (i : P1P1Chart) (z : P9Pt) :
    p59S1BaseCoords (p59FlAmbientSpinFoot b i z) =
      (if (if b then i.1 else i.2) then cechSouthCoord (p59FlRawFoot b i z) else p59FlRawFoot b i z) := by
  obtain ⟨i₁, i₂⟩ := i
  cases b <;> cases i₁ <;> cases i₂ <;> apply Prod.ext
  all_goals first | rfl | (funext d; fin_cases d <;> rfl)

private theorem p59_flInverseBound (b : Bool) (i j : P1P1Chart) (z : P9Pt) (r R : ℝ)
    (hz : z ∈ supplementTubeOverlap r R i.swap j.swap) (jump : if b then i.1 ≠ j.1 else i.2 ≠ j.2) :
    (p59FlRawFoot b i z).2 ≠ 0 ∧ ‖(p59FlRawFoot b i z).2‖ < R ∧ ‖(p59FlRawFoot b i z).2⁻¹‖ < R := by
  obtain ⟨i₁, i₂⟩ := i; obtain ⟨j₁, j₂⟩ := j
  cases b <;> cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
    first | exact False.elim (jump rfl)
          | exact ⟨hz.2.1.1 (by decide), hz.1.2.2.2.2, hz.2.2.2.2.2.2⟩
          | exact ⟨hz.2.1.2 (by decide), hz.1.2.2.2.1, hz.2.2.2.2.2.1⟩

private theorem p59_flAmbientFootTubeBounds [P59S1Ctx]
    {δ R : ℝ} (hd : 0 < δ) (hr : 1 < R) :
    ∃ s : ℝ, 0 < s ∧ ∀ (b : Bool) (i j : P1P1Chart), (if b then i.1 ≠ j.1 else i.2 ≠ j.2) →
      MapsTo (p59S1BaseCoords ∘ p59FlAmbientSpinFoot b i)
        (supplementTubeOverlap s R i.swap j.swap) (cechOverlapDomain δ R) := by
  let B := δ / (1 + R)
  let s := B / (1 + 2 * R)
  have r := zero_lt_one.trans hr
  have bpos : 0 < B := div_pos hd (by linarith)
  have spos : 0 < s := div_pos bpos (by linarith)
  have first : B * (1 + R) = δ := div_mul_cancel₀ _ (by linarith)
  have second : s * (1 + 2 * R) = B := div_mul_cancel₀ _ (by linarith)
  have small : s < B := by nlinarith [mul_pos spos r]
  have Bδ : B < δ := by nlinarith [mul_pos bpos r]
  refine ⟨s, spos, ?_⟩
  intro b i j jump z hz
  let p := p59FlRawFoot b i z
  have bounds := p59_flInverseBound b i j z s R hz jump
  have dual : ‖-z 0 - z 2 * z 1 - z 4 * z 3‖ < B := by
    have q := norm_sub_le (-z 0 - z 2 * z 1) (z 4 * z 3)
    have a := norm_sub_le (-z 0) (z 2 * z 1)
    rw [norm_neg, norm_mul] at a; rw [norm_mul] at q
    have m := mul_le_mul hz.1.2.2.2.1.le hz.1.2.1.le (norm_nonneg _) r.le
    have n := mul_le_mul hz.1.2.2.2.2.le hz.1.2.2.1.le (norm_nonneg _) r.le
    nlinarith [hz.1.1]
  have normal : ∀ l : Fin 2, ‖p.1 l‖ < B := fun l => by
    obtain ⟨i₁, i₂⟩ := i
    cases b <;> cases i₁ <;> cases i₂ <;> fin_cases l <;>
      first | exact dual | exact hz.1.1.trans small | exact hz.1.2.1.trans small
            | exact hz.1.2.2.1.trans small
  have member : p ∈ cechOverlapDomain δ R := by
    refine ⟨⟨(pi_norm_lt_iff hd).2 (fun l => (normal l).trans Bδ), bounds.2.1⟩, bounds.1,
      ⟨(pi_norm_lt_iff hd).2 ?_, bounds.2.2⟩⟩
    intro l
    change ‖p.1 l / p.2‖ < δ
    rw [div_eq_mul_inv, norm_mul]
    have le := mul_le_mul (normal l).le bounds.2.2.le (norm_nonneg _) bpos.le
    nlinarith
  change p59S1BaseCoords (p59FlAmbientSpinFoot b i z) ∈ _
  rw [p59_flNorthFoot]
  by_cases hc : (if b then i.1 else i.2) = true
  · simp only [hc, ↓reduceIte]; exact ((hDom δ R).2.2.1 p member).1
  · simp only [hc]; exact member

private theorem p59_flAmbientFootIdeal [P59S1Ctx]
    (neg : Bool) (i : P1P1Chart) (U : Set P9Pt) (V : Set P9Base)
    (op : IsOpen U) (ov : IsOpen V) (nz : p59FlSpinFootRegular neg i U)
    (into : MapsTo (p59FlAmbientSpinFoot neg i) U V)
    (n : ℕ) (f : P9Base → ℂ) (hf : f ∈ k5BaseIdeal V n) :
    (fun z => f (p59FlAmbientSpinFoot neg i z)) ∈ k5Ideal U n := by
  obtain ⟨zero, _, combine, product, gen, _, _, _, _, congr, _, _⟩ :=
    hIdCalc 5 k5NormalIdx U op
  let X := fun (m : Fin 5) (z : P9Pt) => z m
  have ax : ∀ m : Fin 5, AnalyticOnNhd ℂ (X m) U := fun m =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) m).analyticOnNhd U
  let E := fun z : P9Pt => -z 0 - z 2 * z 1 - z 4 * z 3
  have aE : AnalyticOnNhd ℂ E U :=
    ((ax 0).neg.fun_sub ((ax 2).mul (ax 1))).fun_sub ((ax 4).mul (ax 3))
  have x0 := gen 0 (by decide : (0 : Fin 5) ∈ k5NormalIdx)
  have x1 := gen 1 (by decide : (1 : Fin 5) ∈ k5NormalIdx)
  have x3 := gen 3 (by decide : (3 : Fin 5) ∈ k5NormalIdx)
  have e1 : E ∈ k5Ideal U 1 := by
    have a := product 0 1 _ _ ((zero _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) x0
    have b := product 0 1 _ _ ((zero _).2 (ax 2)) x1
    have c := product 0 1 _ _ ((zero _).2 (ax 4)) x3
    exact congr 1 _ E (combine 1 _ _ (combine 1 _ _ a b).2 c).2 fun z _ => by
      change -1 * z 0 - z 2 * z 1 - z 4 * z 3 = _; simp [E]
  have divide : ∀ (H : P9Pt → ℂ) (m : Fin 5), H ∈ k5Ideal U 1 → (∀ z ∈ U, z m ≠ 0) →
      (fun z => H z / z m) ∈ k5Ideal U 1 := fun H m ih hm => by
    have unit : AnalyticOnNhd ℂ (fun z : P9Pt => (z m)⁻¹) U := fun z hz => (ax m z hz).inv (hm z hz)
    exact congr 1 _ _ (product 0 1 _ _ ((zero _).2 unit) ih) fun z _ => by
      simp [div_eq_mul_inv, mul_comm]
  apply hIdPull 5 3 k5NormalIdx {0, 1} U V (p59FlAmbientSpinFoot neg i) op ov into _ _ n f hf
  · intro z hz
    apply analyticAt_pi_iff.mpr; intro m
    obtain ⟨i₁, i₂⟩ := i
    cases neg <;> cases i₁ <;> cases i₂ <;> fin_cases m <;>
      simp only [p59FlAmbientSpinFoot, p59FlSpinNorthAngle, Bool.false_eq_true, ite_false, ite_true] <;>
      first | exact ax _ z hz | exact aE z hz | exact (ax _ z hz).inv (nz z hz rfl)
            | exact (ax _ z hz).div (ax _ z hz) (nz z hz rfl)
            | exact (aE z hz).div (ax _ z hz) (nz z hz rfl)
  · intro m hm
    have idx : m = 0 ∨ m = 1 := by simpa using hm
    obtain ⟨i₁, i₂⟩ := i
    rcases idx with rfl | rfl <;> cases neg <;> cases i₁ <;> cases i₂ <;>
      first | exact x0 | exact x1 | exact x3 | exact e1
            | exact divide _ _ x0 (fun z hz => nz z hz rfl)
            | exact divide _ _ x1 (fun z hz => nz z hz rfl)
            | exact divide _ _ x3 (fun z hz => nz z hz rfl)
            | exact divide _ _ e1 (fun z hz => nz z hz rfl)

private theorem p59_flAmbientSpinFoot_diff (neg : Bool) (i : P1P1Chart) (U : Set P9Pt)
    (nz : p59FlSpinFootRegular neg i U) :
    DifferentiableOn ℂ (p59FlAmbientSpinFoot neg i) U := by
  have ax : ∀ m : Fin 5, DifferentiableOn ℂ (fun z : P9Pt => z m) U :=
    fun m => (differentiable_apply m).differentiableOn
  have aE : DifferentiableOn ℂ (fun z : P9Pt => -z 0 - z 2 * z 1 - z 4 * z 3) U :=
    ((ax 0).neg.sub ((ax 2).mul (ax 1))).sub ((ax 4).mul (ax 3))
  have hdiv : ∀ {f g : P9Pt → ℂ}, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
      (∀ z ∈ U, g z ≠ 0) → DifferentiableOn ℂ (fun z => f z / g z) U := fun {f g} hf hg hne => by
    have heq : (fun z => f z / g z) = fun z => f z * (g z)⁻¹ := funext fun z => div_eq_mul_inv _ _
    rw [heq]
    exact fun z hz => (hf z hz).mul ((hg z hz).inv (hne z hz))
  refine differentiableOn_pi.mpr fun m => ?_
  obtain ⟨i₁, i₂⟩ := i
  cases neg <;> cases i₁ <;> cases i₂ <;> fin_cases m <;>
    simp only [p59FlAmbientSpinFoot, p59FlSpinNorthAngle, Bool.false_eq_true, ite_false, ite_true] <;>
    first | exact ax _ | exact aE | exact (ax _).inv (fun z hz => nz z hz rfl)
          | exact hdiv (ax _) (ax _) (fun z hz => nz z hz rfl)
          | exact hdiv aE (ax _) (fun z hz => nz z hz rfl)

private theorem p59_flLinearReadCubic [P59S1Ctx] {U : Set P9Pt} (op : IsOpen U)
    (s f : Bool) (d m : Fin 5) (a : ℂ) (L : P9Pt → ℂ × ℂ)
    (h₁ : (fun z => (L z).1) ∈ k5Ideal U 3) (h₂ : (fun z => (L z).2) ∈ k5Ideal U 3) :
    (fun z => a * p59FlSpinNorthWeight f (z m) * p59FlSpinLinearRead s (z d) (L z)) ∈ k5Ideal U 3 := by
  obtain ⟨zero, _, add, mul, _, _, _, _, _, _, _, _⟩ := hIdCalc 5 k5NormalIdx U op
  have coord : ∀ j : Fin 5, AnalyticOnNhd ℂ (fun z : P9Pt => z j) U := fun j =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticOnNhd U
  have weight : AnalyticOnNhd ℂ (fun z : P9Pt => a * p59FlSpinNorthWeight f (z m)) U := by
    cases f
    · exact (analyticOnNhd_const (v := a * (1 : ℂ)) : AnalyticOnNhd ℂ (fun _ : P9Pt => a * 1) U)
    · exact (analyticOnNhd_const (v := a) : AnalyticOnNhd ℂ (fun _ : P9Pt => a) U).mul (coord m)
  have linear : (fun z => p59FlSpinLinearRead s (z d) (L z)) ∈ k5Ideal U 3 := by
    cases s
    · exact (add 3 _ _ h₁ (mul 0 3 _ _ ((zero _).2 (coord d)) h₂)).1
    · exact (add 3 _ _ (mul 0 3 _ _ ((zero _).2 (coord d)) h₁) h₂).1
  exact mul 0 3 _ _ ((zero _).2 weight) linear

private theorem p59_flAmbientCubicHamiltonians [P59S1Ctx]
    (a : OriginalInputRep) (V : Set P9Base) (ov : IsOpen V)
    (hp : (fun w => residueEncoderPlus (generationPlus a) (p59S1BaseCoords w)) ∈ k5BaseIdeal V 4)
    (hn : (fun w => derivedDualClass (residueMinusArray (generationMinus a)) (p59S1BaseCoords w)) ∈
      k5BaseIdeal V 4)
    (i j : P1P1Chart) (U : Set P9Pt) (op : IsOpen U)
    (site : ∀ b : Bool, (if b then i.1 ≠ j.1 else i.2 ≠ j.2) →
      p59FlSpinFootRegular b i U ∧ MapsTo (p59FlAmbientSpinFoot b i) U V) :
    p59FlAmbientCochain a i j ∈ k5CubicGauge U := by
  obtain ⟨c0, _, add, mul, _, _, _, _, _, congr, _, _⟩ := hIdCalc 5 k5NormalIdx U op
  obtain ⟨_, _, _, _, _, _, _, diff, _, _, _, _⟩ := hIdCalc 3 {0, 1} V ov
  have negI : ∀ H : P9Pt → ℂ, H ∈ k5Ideal U 3 → (fun z => -H z) ∈ k5Ideal U 3 := fun H h =>
    congr 3 _ _ (mul 0 3 _ _ ((c0 _).2 (analyticOnNhd_const (v := (-1 : ℂ)))) h)
      fun z _ => by change -1 * H z = -H z; ring
  have zeroI : (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal U 3 := p59_s1_zero_cubicGauge op
  let p := fun z => p59FlOriginalSpinPair a false (p59FlAmbientSpinFoot false i z)
  let n := fun z => p59FlOriginalSpinPair a true (p59FlAmbientSpinFoot true i z)
  let pos := fun z : P9Pt => (p59FlSpinChartIndex j.2 - p59FlSpinChartIndex i.2) *
    p59FlSpinNorthWeight i.2 (z 4) * p59FlSpinLinearRead i.1 (z 2) (p z)
  let neg := fun z : P9Pt => (p59FlSpinChartIndex j.1 - p59FlSpinChartIndex i.1) *
    p59FlSpinNorthWeight i.1 (z 2) * p59FlSpinLinearRead i.2 (z 4) (n z)
  have hpos : pos ∈ k5Ideal U 3 := by
    by_cases same : i.2 = j.2
    · simpa only [pos, same, sub_self, zero_mul] using zeroI
    obtain ⟨ok, mapped⟩ := site false same
    exact p59_flLinearReadCubic op i.1 i.2 2 4 _ p
      (p59_flAmbientFootIdeal false i U V op ov ok mapped 3 _ (diff 3 _ 1 hp))
      (negI _ (p59_flAmbientFootIdeal false i U V op ov ok mapped 3 _ (diff 3 _ 0 hp)))
  have hneg : neg ∈ k5Ideal U 3 := by
    by_cases same : i.1 = j.1
    · simpa only [neg, same, sub_self, zero_mul] using zeroI
    obtain ⟨ok, mapped⟩ := site true same
    exact p59_flLinearReadCubic op i.2 i.1 4 2 _ n
      (negI _ (p59_flAmbientFootIdeal true i U V op ov ok mapped 3 _ (diff 3 _ 1 hn)))
      (p59_flAmbientFootIdeal true i U V op ov ok mapped 3 _ (diff 3 _ 0 hn))
  exact (add 3 pos neg hpos hneg).1

private theorem p59_fl_logH_diag (a : OriginalInputRep) (i : K5Chart) (z : P9Pt) :
    p59FlLogH a i i z = 0 := by simp [p59FlLogH, p59FlAmbientCochain]

private theorem p59_fl_logH_incoming_plus (a : OriginalInputRep) (z : P9Pt) :
    p59FlLogH a (true, false) (false, false) z = generationInitialPlus a z := by
  simp [p59FlLogH, p59FlAmbientCochain, p59FlAmbientSpinFoot, p59FlSpinNorthAngle,
    p59FlSpinNorthWeight, p59FlSpinChartIndex, p59FlSpinLinearRead, p59FlOriginalSpinPair,
    generationInitialPlus, p9PosLift, p9PosChart, sub_eq_add_neg]

private theorem p59_fl_logH_incoming_minus (a : OriginalInputRep) (z : P9Pt) :
    p59FlLogH a (false, true) (false, false) z = generationInitialMinus a z := by
  simp [p59FlLogH, p59FlAmbientCochain, p59FlAmbientSpinFoot, p59FlSpinNorthAngle,
    p59FlSpinNorthWeight, p59FlSpinChartIndex, p59FlSpinLinearRead, p59FlOriginalSpinPair,
    generationInitialMinus, p9NegLift, p9NegChart, sub_eq_add_neg]

private theorem p59_fl_ambientSpinFoot_flipKappa (neg : Bool) (c : K5Chart) (z : P9Pt) (hz2 : z 2 ≠ 0) :
    p59FlAmbientSpinFoot neg (c.1, !c.2).swap (k5FlipKappa z) = p59FlAmbientSpinFoot neg c.swap z := by
  obtain ⟨c₁, c₂⟩ := c
  cases neg <;> cases c₁ <;> cases c₂ <;> funext d <;> fin_cases d <;>
    simp [p59FlAmbientSpinFoot, p59FlSpinNorthAngle, k5FlipKappa]
  all_goals field_simp [hz2]
  all_goals ring

private theorem p59_fl_ambientSpinFoot_flipPi (neg : Bool) (c : K5Chart) (z : P9Pt) (hz4 : z 4 ≠ 0) :
    p59FlAmbientSpinFoot neg (!c.1, c.2).swap (k5FlipPi z) = p59FlAmbientSpinFoot neg c.swap z := by
  obtain ⟨c₁, c₂⟩ := c
  cases neg <;> cases c₁ <;> cases c₂ <;> funext d <;> fin_cases d <;>
    simp [p59FlAmbientSpinFoot, p59FlSpinNorthAngle, k5FlipPi]
  all_goals field_simp [hz4]
  all_goals ring

private theorem p59_fl_ambientSpinFoot_inv (neg : Bool) (i j : K5Chart) (z : P9Pt)
    (hz : z ∈ k5Overlap i j) :
    p59FlAmbientSpinFoot neg j.swap (k5Transition i j z) = p59FlAmbientSpinFoot neg i.swap z := by
  obtain ⟨i₁, i₂⟩ := i; obtain ⟨j₁, j₂⟩ := j; obtain ⟨h1, h2⟩ := hz
  unfold k5Transition; dsimp only
  by_cases hc2 : i₂ = j₂
  · subst hc2
    by_cases hc1 : i₁ = j₁
    · subst hc1; simp
    · have hj1 : j₁ = !i₁ := by cases i₁ <;> cases j₁ <;> simp_all
      subst hj1; simp only [ite_true, ite_false, Bool.eq_not_self]
      exact p59_fl_ambientSpinFoot_flipPi neg (i₁, i₂) z (h1 (by cases i₁ <;> simp))
  · have hj2 : j₂ = !i₂ := by cases i₂ <;> cases j₂ <;> simp_all
    subst hj2
    have hz2 : z 2 ≠ 0 := h2 (by cases i₂ <;> simp)
    by_cases hc1 : i₁ = j₁
    · subst hc1; simp only [ite_true, ite_false, Bool.eq_not_self]
      exact p59_fl_ambientSpinFoot_flipKappa neg (i₁, i₂) z hz2
    · have hj1 : j₁ = !i₁ := by cases i₁ <;> cases j₁ <;> simp_all
      subst hj1
      have hz4 : (k5FlipKappa z) 4 ≠ 0 := h1 (by cases i₁ <;> simp)
      simp only [ite_false, Bool.eq_not_self]
      rw [p59_fl_ambientSpinFoot_flipPi neg (i₁, !i₂) (k5FlipKappa z) hz4,
        p59_fl_ambientSpinFoot_flipKappa neg (i₁, i₂) z hz2]

private theorem p59_fl_k5Transition_2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem p59_fl_k5Transition_4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem p59_fl_weight_trans (s t : Bool) (u : ℂ) (hu : s ≠ t → u ≠ 0) :
    (if s = t then (1 : ℂ) else u⁻¹) * p59FlSpinNorthWeight s u =
      p59FlSpinNorthWeight t (if s = t then u else u⁻¹) := by
  cases s <;> cases t <;> simp_all [p59FlSpinNorthWeight]

private theorem p59_fl_read_trans (s t : Bool) (u : ℂ) (hu : s ≠ t → u ≠ 0) (L : ℂ × ℂ) :
    (if s = t then (1 : ℂ) else u⁻¹) * p59FlSpinLinearRead s u L =
      p59FlSpinLinearRead t (if s = t then u else u⁻¹) L := by
  cases s <;> cases t <;> simp_all [p59FlSpinLinearRead]
  all_goals field_simp [*]

private theorem p59_fl_logH_cocycle [P59S1Ctx]
    (a : OriginalInputRep) (i j l : K5Chart) (y : P9Pt) (hy : y ∈ k5Overlap l j) :
    p59FlLogH a j l y + contactSectionPush j l (p59FlLogH a i j) y - p59FlLogH a i l y = 0 := by
  have hback := hCoc.2.1 l j y hy
  set x : P9Pt := k5Transition l j y
  have hx_jl : x ∈ k5Overlap j l := hback.1
  have hxy : k5Transition j l x = y := hback.2
  have hfootF : p59FlAmbientSpinFoot false j.swap x = p59FlAmbientSpinFoot false l.swap y := by
    rw [← hxy, p59_fl_ambientSpinFoot_inv false j l x hx_jl]
  have hfootT : p59FlAmbientSpinFoot true j.swap x = p59FlAmbientSpinFoot true l.swap y := by
    rw [← hxy, p59_fl_ambientSpinFoot_inv true j l x hx_jl]
  have hy4 : y 4 = if j.1 = l.1 then x 4 else (x 4)⁻¹ := by rw [← hxy, p59_fl_k5Transition_4]
  have hy2 : y 2 = if j.2 = l.2 then x 2 else (x 2)⁻¹ := by rw [← hxy, p59_fl_k5Transition_2]
  have hw1 := p59_fl_weight_trans j.1 l.1 (x 4) hx_jl.1
  have hw2 := p59_fl_weight_trans j.2 l.2 (x 2) hx_jl.2
  have hr2 := p59_fl_read_trans j.2 l.2 (x 2) hx_jl.2
    (p59FlOriginalSpinPair a false (p59FlAmbientSpinFoot false l.swap y))
  have hr1 := p59_fl_read_trans j.1 l.1 (x 4) hx_jl.1
    (p59FlOriginalSpinPair a true (p59FlAmbientSpinFoot true l.swap y))
  rw [← hy4] at hw1 hr1; rw [← hy2] at hw2 hr2
  have hpush : contactSectionPush j l (p59FlLogH a i j) y =
      (p59FlSpinChartIndex i.1 - p59FlSpinChartIndex j.1) * p59FlSpinNorthWeight l.1 (y 4) *
        p59FlSpinLinearRead l.2 (y 2) (p59FlOriginalSpinPair a false (p59FlAmbientSpinFoot false l.swap y)) +
      (p59FlSpinChartIndex i.2 - p59FlSpinChartIndex j.2) * p59FlSpinNorthWeight l.2 (y 2) *
        p59FlSpinLinearRead l.1 (y 4) (p59FlOriginalSpinPair a true (p59FlAmbientSpinFoot true l.swap y)) := by
    change k5Multiplier j l x * p59FlLogH a i j x = _
    unfold k5Multiplier p59FlLogH p59FlAmbientCochain
    rw [hfootF, hfootT]; simp only [Prod.fst_swap, Prod.snd_swap]
    rw [← hw1, ← hw2, ← hr1, ← hr2]; ring
  rw [hpush]; simp only [p59FlLogH, p59FlAmbientCochain, Prod.swap]; ring

private theorem p59_fl_firstPointLog [P59S1Ctx]
    (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 5) :
    generationPointFromLog 1 h i j z q =
      algebraMap ℂ (JetAlgebra 1) (k5Transition i j z q) -
        algebraMap ℂ (JetAlgebra 1) (p81ContactVector (h 1) (k5Transition i j z) q) *
          parameter 1 := by
  have c0 : (fun w : P9Pt => jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) (w q)) 0) =
      (fun w => w q) := funext fun w => by simpa only [ite_true] using (hJBasic 1).2.2.2.1 (w q) 0
  have hcomp : p9ContactField (h 1) (fun w => w q) (k5Transition i j z) =
      p81ContactVector (h 1) (k5Transition i j z) q := by
    have read : ∀ m : Fin 5, p9D m (fun w => w q) (k5Transition i j z) =
        (Pi.single m (1 : ℂ) : P9Pt) q := fun m =>
      congrArg (fun L : P9Pt →L[ℂ] ℂ => L (Pi.single m 1))
        ((hasFDerivAt_apply (𝕜 := ℂ) q (k5Transition i j z)).fderiv)
    simp only [p9ContactField, read]; fin_cases q <;> simp [p81ContactVector]
  have nil : parameter 1 ^ 2 = 0 := parameter_pow_succ 1
  simp only [generationPointFromLog, generationLogAction, Finset.sum_range_succ,
    Finset.sum_range_zero, Function.iterate_zero, Function.iterate_one, id_eq, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add, add_zero, one_mul,
    map_one, map_neg, neg_one_mul, nil, mul_zero, c0, hcomp]
  ring

private theorem p59_fl_jetCoeff_firstPoint [P59S1Ctx] (a b : ℂ) (m : ℕ) :
    jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) m =
      if m = 0 then a else if m = 1 then -b else 0 := by
  have hsub : algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1 =
      algebraMap ℂ (JetAlgebra 1) a + (-b) • parameter 1 := by
    rw [sub_eq_add_neg, ← Algebra.smul_def, neg_smul]
  rw [hsub, (hJBasic 1).1, (hJBasic 1).2.1, (hJBasic 1).2.2.2.1 a m]
  have hp : jetCoeff 1 (parameter 1) m = if m = 1 then 1 else 0 := by
    simpa only [pow_one] using (hJBasic 1).2.2.2.2.1 1 m (le_refl 1)
  rw [hp]; split_ifs <;> (try omega) <;> ring

private theorem p59_fl_jetLift_firstPoint [P59S1Ctx] (a b ε : ℂ) :
    jetLift 1 (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) ε =
      a - ε * b := by
  have heval : jetLift 1
      (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) ε =
      ∑ l ∈ Finset.range 2,
        jetCoeff 1 (algebraMap ℂ (JetAlgebra 1) a - algebraMap ℂ (JetAlgebra 1) b * parameter 1) l *
          ε ^ l := by
    refine Polynomial.eval_eq_sum_range' (n := 2) (Nat.lt_add_one_iff.mpr ?_) ε
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun k hk => (hJBasic 1).2.2.1 _ k hk
  rw [heval, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    p59_fl_jetCoeff_firstPoint, p59_fl_jetCoeff_firstPoint]
  simp; ring

private theorem p59_fl_p81ContactVector_analyticAt {h : P9Pt → ℂ} {y : P9Pt} (hh : AnalyticAt ℂ h y)
    (d : Fin 5) : AnalyticAt ℂ (fun w => p81ContactVector h w d) y := by
  have hc : ∀ m : Fin 5, AnalyticAt ℂ (fun w : P9Pt => w m) y :=
    fun m => (ContinuousLinearMap.proj m : P9Pt →L[ℂ] ℂ).analyticAt y
  have hd : ∀ m : Fin 5, AnalyticAt ℂ (p9D m h) y := fun m => by
    show AnalyticAt ℂ (fun w => fderiv ℂ h w (Pi.single m (1 : ℂ))) y
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single m (1 : ℂ) : P9Pt)).analyticAt (fderiv ℂ h y)).comp
      (f := fderiv ℂ h) (hh.fderiv (𝕜 := ℂ))
  fin_cases d
  · exact (hh.sub ((hc 2).mul (hd 2))).sub ((hc 3).mul (hd 3))
  · exact hd 2
  · exact ((hc 2).mul (hd 0)).sub (hd 1)
  · exact ((hc 3).mul (hd 0)).sub (hd 4)
  · exact hd 3

private theorem p59_fl_isOpen_k5Overlap (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have hne : ∀ (P : Prop) (d : Fin 5), IsOpen {x : P9Pt | P → x d ≠ 0} := fun P d => by
    by_cases h : P
    · simpa [h] using isOpen_ne.preimage (continuous_apply d)
    · simp [h]
  exact (hne (i.1 ≠ j.1) 4).inter (hne (i.2 ≠ j.2) 2)

private theorem p59_fl_point_comp
    [P59S1Ctx]
    (a : OriginalInputRep) (H : K5Chart → K5Chart → ℕ → P9Pt → ℂ)
    (hH1 : ∀ i j, H i j 1 = p59FlLogH a i j) {i j l : K5Chart} {z : P9Pt}
    (hz_ij : z ∈ k5Overlap i j) (hx_jl : k5Transition i j z ∈ k5Overlap j l)
    (hAn_ij : AnalyticAt ℂ (p59FlLogH a i j) (k5Transition i j z))
    (hAn_jl : AnalyticAt ℂ (p59FlLogH a j l) (k5Transition i l z))
    (hAn_il : AnalyticAt ℂ (p59FlLogH a i l) (k5Transition i l z)) (d : Fin 5) :
    generationPointComp 1
      (fun w q => generationPointFromLog 1 (H j l) j l w q)
      (fun w q => generationPointFromLog 1 (H i j) i j w q) z d =
      generationPointFromLog 1 (H i l) i l z d := by
  set x : P9Pt := k5Transition i j z
  have hcoc := hCoc.2.2.1 i j l z hz_ij hx_jl
  set y : P9Pt := k5Transition i l z
  have hxy : k5Transition j l x = y := hcoc.2.1
  have hy_lj : y ∈ k5Overlap l j := by rw [← hxy]; exact (hCoc.2.1 j l x hx_jl).1
  have hAn_jl' : AnalyticAt ℂ (p59FlLogH a j l) (k5Transition j l x) := by rwa [hxy]
  have hAn_il' : AnalyticAt ℂ (p59FlLogH a i l) (k5Transition j l x) := by rwa [hxy]
  have hev : (fun w => p59FlLogH a j l w + contactSectionPush j l (p59FlLogH a i j) w - p59FlLogH a i l w)
      =ᶠ[𝓝 (k5Transition j l x)] (fun _ => (0 : ℂ)) := by
    rw [hxy]
    exact Filter.eventually_of_mem ((p59_fl_isOpen_k5Overlap l j).mem_nhds hy_lj)
      fun w hw => p59_fl_logH_cocycle a i j l w hw
  have hvec := hVec j l x hx_jl (p59FlLogH a i j) (p59FlLogH a j l) (p59FlLogH a i l) (fun _ => 0)
    hAn_ij.differentiableAt hAn_jl'.differentiableAt hAn_il'.differentiableAt hev
  have hvec0 : p81ContactVector (fun _ : P9Pt => (0 : ℂ)) (k5Transition j l x) = 0 := by
    funext q; fin_cases q <;> simp [p81ContactVector, p9D]
  dsimp only at hvec; rw [hvec0, hxy] at hvec
  have hvec_d : fderiv ℂ (k5Transition j l) x (p81ContactVector (p59FlLogH a i j) x) d +
      p81ContactVector (p59FlLogH a j l) y d = p81ContactVector (p59FlLogH a i l) y d := by
    have h0 := congrFun hvec d
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h0
    linear_combination h0
  let v₁ : P9Pt := p81ContactVector (p59FlLogH a i j) x
  let u : ℂ → P9Pt := fun ε => x - ε • v₁
  let F : ℂ → ℂ := fun ε =>
    k5Transition j l (u ε) d - ε * p81ContactVector (p59FlLogH a j l) (k5Transition j l (u ε)) d
  have hcomp_eq : generationPointComp 1
      (fun w q => generationPointFromLog 1 (H j l) j l w q)
      (fun w q => generationPointFromLog 1 (H i j) i j w q) z d = jetTrunc 1 F := by
    unfold generationPointComp; congr 1; funext ε
    have hu_eq : (fun s => jetLift 1 (generationPointFromLog 1 (H i j) i j z s) ε) = u ε := by
      funext s; rw [p59_fl_firstPointLog, hH1 i j, p59_fl_jetLift_firstPoint]; rfl
    rw [hu_eq]; dsimp only; rw [p59_fl_firstPointLog, hH1 j l, p59_fl_jetLift_firstPoint]
  have hu0 : u 0 = x := by simp [u]
  have hu_deriv : HasDerivAt u (-v₁) 0 := by
    simpa [u] using (hasDerivAt_const (0 : ℂ) x).fun_sub ((hasDerivAt_id (0 : ℂ)).smul_const v₁)
  have hT_diff : DifferentiableAt ℂ (k5Transition j l) x := (hCon.1 j l x hx_jl).1
  have hTu : HasDerivAt (fun ε => k5Transition j l (u ε)) (fderiv ℂ (k5Transition j l) x (-v₁)) 0 := by
    have h := (hu0.symm ▸ hT_diff.hasFDerivAt).comp_hasDerivAt 0 hu_deriv
    simpa only [Function.comp_def, hu0] using h
  have hTu_d : HasDerivAt (fun ε => k5Transition j l (u ε) d)
      (-(fderiv ℂ (k5Transition j l) x v₁ d)) 0 := by
    have h1 := ((ContinuousLinearMap.proj d : P9Pt →L[ℂ] ℂ).hasFDerivAt
      (x := k5Transition j l (u 0))).comp_hasDerivAt 0 hTu
    change HasDerivAt (fun ε => k5Transition j l (u ε) d) ((fderiv ℂ (k5Transition j l) x (-v₁)) d) 0 at h1
    rwa [map_neg, Pi.neg_apply] at h1
  have hg_diff : DifferentiableAt ℂ
      (fun ε => p81ContactVector (p59FlLogH a j l) (k5Transition j l (u ε)) d) 0 := by
    have h1 : DifferentiableAt ℂ (fun w : P9Pt => p81ContactVector (p59FlLogH a j l) w d)
        (k5Transition j l (u 0)) := by
      rw [hu0, hxy]; exact (p59_fl_p81ContactVector_analyticAt hAn_jl d).differentiableAt
    exact DifferentiableAt.comp (g := fun w => p81ContactVector (p59FlLogH a j l) w d)
      (f := fun ε => k5Transition j l (u ε)) 0 h1 hTu.differentiableAt
  have hmul : HasDerivAt
      (fun ε => ε * p81ContactVector (p59FlLogH a j l) (k5Transition j l (u ε)) d)
      (p81ContactVector (p59FlLogH a j l) y d) 0 := by
    simpa [hu0, hxy] using (hasDerivAt_id (0 : ℂ)).fun_mul hg_diff.hasDerivAt
  have hF_deriv : HasDerivAt F (-p81ContactVector (p59FlLogH a i l) y d) 0 := by
    have h1 := hTu_d.fun_sub hmul
    have heq : -(fderiv ℂ (k5Transition j l) x v₁ d) - p81ContactVector (p59FlLogH a j l) y d =
        -p81ContactVector (p59FlLogH a i l) y d := by dsimp [v₁]; rw [← hvec_d]; ring
    rwa [heq] at h1
  have hF0 : F 0 = y d := by simp [F, hu0, hxy]
  rw [hcomp_eq, p59_fl_firstPointLog, hH1 i l]
  apply (hJBasic 1).2.2.2.2.2
  intro m hm; rw [hJTrunc, p59_fl_jetCoeff_firstPoint]; simp only [hm, ↓reduceIte]
  interval_cases m
  · simp [ampTaylorCoeff, hF0]; rfl
  · simp [ampTaylorCoeff, hF_deriv.deriv]; rfl

private theorem p59_s1_step_zero_bounded_logs_diff
    [P59S1Ctx]
    {k : ℕ} {a : GenerationInput k} {V' : Set (GenerationParam k)}
    {Z : Set P9Base} {δ₁ ρb δ_t r_t : ℝ}
    (hIn : IsGenerationInput a) (hV'_base : V' ⊆ a.base) (hZ_open : IsOpen Z)
    (hδ_le1 : δ_t ≤ δ₁) (hr_le1 : r_t ≤ ρb)
    (hsites : ∀ (b : Bool) (i j : P1P1Chart),
      (if b then i.1 ≠ j.1 else i.2 ≠ j.2) →
      MapsTo (p59FlAmbientSpinFoot b i) (supplementTubeOverlap δ₁ ρb i.swap j.swap) Z)
    (hFP_diff : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Base =>
        residueEncoderPlus (generationPlus (a.input v.1)) (p59S1BaseCoords v.2)) (a.base ×ˢ Z))
    (hFN_diff : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Base =>
        derivedDualClass (residueMinusArray (generationMinus (a.input v.1))) (p59S1BaseCoords v.2))
      (a.base ×ˢ Z))
    (i j : K5Chart) :
    DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => p59FlLogH (a.input v.1) i j v.2)
      (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
  let Uov := supplementTubeOverlap δ_t r_t j i
  have hU_sub : Uov ⊆ supplementTubeOverlap δ₁ ρb j i := p59_s1_ov_mono hδ_le1 hr_le1 j i
  have hDP0 := hHolo.2.2.1 hIn.1 hZ_open hFP_diff (Pi.single 0 1)
  have hDP1 := hHolo.2.2.1 hIn.1 hZ_open hFP_diff (Pi.single 1 1)
  have hDN0 := hHolo.2.2.1 hIn.1 hZ_open hFN_diff (Pi.single 0 1)
  have hDN1 := hHolo.2.2.1 hIn.1 hZ_open hFN_diff (Pi.single 1 1)
  have hspin_pair_diff : ∀ neg : Bool,
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Base =>
        (p59FlOriginalSpinPair (a.input v.1) neg v.2).1) (a.base ×ˢ Z) ∧
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Base =>
        (p59FlOriginalSpinPair (a.input v.1) neg v.2).2) (a.base ×ˢ Z) := by
    intro neg; cases neg
    · exact ⟨hDP1, hDP0.neg⟩
    · exact ⟨hDN1.neg, hDN0⟩
  have hterm_diff : ∀ (neg : Bool) (s f : Bool) (c_sc : ℂ) (d_idx w_idx : Fin 5),
      (c_sc ≠ 0 → p59FlSpinFootRegular neg j.swap Uov ∧ MapsTo (p59FlAmbientSpinFoot neg j.swap) Uov Z) →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
        c_sc * p59FlSpinNorthWeight f (v.2 w_idx) *
          p59FlSpinLinearRead s (v.2 d_idx)
            (p59FlOriginalSpinPair (a.input v.1) neg (p59FlAmbientSpinFoot neg j.swap v.2)))
        (V' ×ˢ Uov) := by
    intro neg s f c_sc d_idx w_idx hsite
    by_cases hc0 : c_sc = 0
    · subst hc0; simpa only [zero_mul] using differentiableOn_const (0 : ℂ)
    · obtain ⟨hreg, hmap⟩ := hsite hc0
      have hfoot_d : DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt => (v.1, p59FlAmbientSpinFoot neg j.swap v.2))
          (V' ×ˢ Uov) :=
        differentiableOn_fst.prodMk ((p59_flAmbientSpinFoot_diff neg j.swap Uov hreg).comp
          differentiableOn_snd fun _ hv => hv.2)
      have hmaps_ft : MapsTo
          (fun u : GenerationParam k × P9Pt => (u.1, p59FlAmbientSpinFoot neg j.swap u.2))
          (V' ×ˢ Uov) (a.base ×ˢ Z) := fun u hu => ⟨hV'_base hu.1, hmap hu.2⟩
      have hL1 : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
          (p59FlOriginalSpinPair (a.input v.1) neg (p59FlAmbientSpinFoot neg j.swap v.2)).1)
          (V' ×ˢ Uov) := fun v hv =>
        DifferentiableWithinAt.comp
          (g := fun u : GenerationParam k × P9Base => (p59FlOriginalSpinPair (a.input u.1) neg u.2).1)
          (f := fun u : GenerationParam k × P9Pt => (u.1, p59FlAmbientSpinFoot neg j.swap u.2))
          v ((hspin_pair_diff neg).1 _ (hmaps_ft hv)) (hfoot_d v hv) hmaps_ft
      have hL2 : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
          (p59FlOriginalSpinPair (a.input v.1) neg (p59FlAmbientSpinFoot neg j.swap v.2)).2)
          (V' ×ˢ Uov) := fun v hv =>
        DifferentiableWithinAt.comp
          (g := fun u : GenerationParam k × P9Base => (p59FlOriginalSpinPair (a.input u.1) neg u.2).2)
          (f := fun u : GenerationParam k × P9Pt => (u.1, p59FlAmbientSpinFoot neg j.swap u.2))
          v ((hspin_pair_diff neg).2 _ (hmaps_ft hv)) (hfoot_d v hv) hmaps_ft
      have hwt : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
          c_sc * p59FlSpinNorthWeight f (v.2 w_idx)) (V' ×ˢ Uov) := by
        cases f
        · exact differentiableOn_const (c_sc * 1)
        · exact fun v _ =>
            (differentiableWithinAt_const c_sc).mul
              ((p59_s1_snd_apply_diff (E := GenerationParam k) w_idx v).differentiableWithinAt)
      have hlin : DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
          p59FlSpinLinearRead s (v.2 d_idx)
            (p59FlOriginalSpinPair (a.input v.1) neg (p59FlAmbientSpinFoot neg j.swap v.2)))
          (V' ×ˢ Uov) := by
        cases s
        · exact fun v hv =>
            (hL1 v hv).add
              ((p59_s1_snd_apply_diff (E := GenerationParam k) d_idx v).differentiableWithinAt.mul (hL2 v hv))
        · exact fun v hv =>
            ((p59_s1_snd_apply_diff (E := GenerationParam k) d_idx v).differentiableWithinAt.mul (hL1 v hv)).add
              (hL2 v hv)
      exact fun v hv => (hwt v hv).mul (hlin v hv)
  have h1 := hterm_diff false j.swap.1 j.swap.2
    (p59FlSpinChartIndex i.swap.2 - p59FlSpinChartIndex j.swap.2) 2 4 fun hne => by
    have hne' : j.swap.2 ≠ i.swap.2 := fun h => hne (by rw [h, sub_self])
    exact ⟨fun z hz _ => hz.2.1.1 hne', fun z hz => hsites false j.swap i.swap hne' (hU_sub hz)⟩
  have h2 := hterm_diff true j.swap.2 j.swap.1
    (p59FlSpinChartIndex i.swap.1 - p59FlSpinChartIndex j.swap.1) 4 2 fun hne => by
    have hne' : j.swap.1 ≠ i.swap.1 := fun h => hne (by rw [h, sub_self])
    exact ⟨fun z hz _ => hz.2.1.2 hne', fun z hz => hsites true j.swap i.swap hne' (hU_sub hz)⟩
  exact fun v hv => (h1 v hv).add (h2 v hv)

private theorem p59_s1_step_zero_bounded_logs
    [P59S1Ctx]
    {k : ℕ} {a : GenerationInput k} {V' : Set (GenerationParam k)} {δ R : ℝ}
    (hIn : IsGenerationInput a) (hBnd : IsBoundedGenerationInput a)
    (hV'_base : V' ⊆ a.base) (hδ : 0 < δ) (hR : 1 < R) :
    ∃ δ_t r_t : ℝ, 0 < δ_t ∧ δ_t ≤ δ ∧ 1 < r_t ∧ r_t ≤ R ∧
      (∀ p ∈ a.base, ∀ i j : K5Chart,
        p59FlLogH (a.input p) i j ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i)) ∧
      (∀ i j : K5Chart,
        DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => p59FlLogH (a.input v.1) i j v.2)
          (V' ×ˢ supplementTubeOverlap δ_t r_t j i)) := by
  obtain ⟨δ_in, ρ_in, _, _, hFamP, hFamM, _, _, _⟩ := hBnd
  obtain ⟨U, hU_fam, hU_rec⟩ := (hCRad.1 k a.base δ_in ρ_in _ hFamP).1
  obtain ⟨W_fam, hW_fam, hW_rec⟩ := (hCRad.1 k a.base δ_in ρ_in _ hFamM).2
  have hU_eq : ∀ p ∈ a.base, generationPlus (a.input p) = U p :=
    fun p hp => funext (hU_rec p hp).2
  have hW_eq : ∀ p ∈ a.base, generationMinus (a.input p) = W_fam p :=
    fun p hp => funext (hW_rec p hp).2
  have hArrP : IsCechHoloArrayFamily 2 k a.base (fun p => residuePlusArray (U p)) :=
    (hListArr.1 k a.base U).mp hU_fam
  have hArrM : IsCechHoloArrayFamily (-6) k a.base (fun p => residueMinusArray (W_fam p)) :=
    (hListArr.2 k a.base W_fam).mp hW_fam
  have hArrD : IsCechHoloArrayFamily 2 k a.base (fun p => derivedDualArray (residueMinusArray (W_fam p))) :=
    (hDualFam k a.base _).mp hArrM
  obtain ⟨δp, ρp, hδp, hρp, hDiffP, _, hIdP⟩ := p59_s1_normalSeriesBaseIdeal_family 4 _ hArrP
  obtain ⟨δn, ρn, hδn, hρn, hDiffN, _, hIdN⟩ := p59_s1_normalSeriesBaseIdeal_family 4 _ hArrD
  let δb := min δp δn
  let ρb := min ρp ρn
  have hδb : 0 < δb := lt_min hδp hδn
  have hρb : 1 < ρb := lt_min hρp hρn
  let Z : Set P9Base := p59S1BaseCoords ⁻¹' cechOverlapDomain δb ρb
  have hZ_open : IsOpen Z := (hDom δb ρb).2.1.preimage p59_s1_baseCoords_diff.continuous
  have hinP : cechOverlapDomain δb ρb ⊆ cechOverlapDomain δp ρp :=
    ((hDom δp ρp).2.2.2.1 δb ρb (min_le_left _ _) (min_le_left _ _)).2
  have hinN : cechOverlapDomain δb ρb ⊆ cechOverlapDomain δn ρn :=
    ((hDom δn ρn).2.2.2.1 δb ρb (min_le_right _ _) (min_le_right _ _)).2
  have hbase_map : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Base => (v.1, p59S1BaseCoords v.2)) (a.base ×ˢ Z) :=
    differentiableOn_fst.prodMk
      (p59_s1_baseCoords_diff.comp (f := fun v : GenerationParam k × P9Base => v.2)
        differentiable_snd).differentiableOn
  have hFP_diff : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Base =>
        residueEncoderPlus (generationPlus (a.input v.1)) (p59S1BaseCoords v.2))
      (a.base ×ˢ Z) := by
    have hmapsP : MapsTo (fun u : GenerationParam k × P9Base => (u.1, p59S1BaseCoords u.2))
        (a.base ×ˢ Z) (a.base ×ˢ cechOverlapDomain δp ρp) := fun u hu => ⟨hu.1, hinP hu.2⟩
    have h1 : DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Base => residueEncoderPlus (U v.1) (p59S1BaseCoords v.2))
        (a.base ×ˢ Z) := fun v hv =>
      DifferentiableWithinAt.comp
        (g := fun u : GenerationParam k × CechPt => residueEncoderPlus (U u.1) u.2)
        (f := fun u : GenerationParam k × P9Base => (u.1, p59S1BaseCoords u.2))
        v (hDiffP _ (hmapsP hv)) (hbase_map v hv) hmapsP
    exact h1.congr fun v hv => by rw [hU_eq v.1 hv.1]
  have hFN_diff : DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Base =>
        derivedDualClass (residueMinusArray (generationMinus (a.input v.1))) (p59S1BaseCoords v.2))
      (a.base ×ˢ Z) := by
    have hmapsN : MapsTo (fun u : GenerationParam k × P9Base => (u.1, p59S1BaseCoords u.2))
        (a.base ×ˢ Z) (a.base ×ˢ cechOverlapDomain δn ρn) := fun u hu => ⟨hu.1, hinN hu.2⟩
    have h1 : DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Base =>
          derivedDualClass (residueMinusArray (W_fam v.1)) (p59S1BaseCoords v.2))
        (a.base ×ˢ Z) := fun v hv =>
      DifferentiableWithinAt.comp
        (g := fun u : GenerationParam k × CechPt => derivedDualClass (residueMinusArray (W_fam u.1)) u.2)
        (f := fun u : GenerationParam k × P9Base => (u.1, p59S1BaseCoords u.2))
        v (hDiffN _ (hmapsN hv)) (hbase_map v hv) hmapsN
    exact h1.congr fun v hv => by rw [hW_eq v.1 hv.1]
  have hFP_id : ∀ p ∈ a.base,
      (fun w => residueEncoderPlus (generationPlus (a.input p)) (p59S1BaseCoords w)) ∈ k5BaseIdeal Z 4 := by
    intro p hp; rw [hU_eq p hp]
    exact fun w hw => ⟨Z, hZ_open, hw, Subset.rfl, hIdP p hp Z fun _ h => hinP h⟩
  have hFN_id : ∀ p ∈ a.base,
      (fun w => derivedDualClass (residueMinusArray (generationMinus (a.input p))) (p59S1BaseCoords w)) ∈
        k5BaseIdeal Z 4 := by
    intro p hp; rw [hW_eq p hp]
    exact fun w hw => ⟨Z, hZ_open, hw, Subset.rfl, hIdN p hp Z fun _ h => hinN h⟩
  obtain ⟨δ₁, hδ₁, hsites⟩ := p59_flAmbientFootTubeBounds hδb hρb
  let δ_t := min δ δ₁
  let r_t := min R ρb
  have hδ_t : 0 < δ_t := lt_min hδ hδ₁
  have hr_t : 1 < r_t := lt_min hR hρb
  have hδ_le : δ_t ≤ δ := min_le_left _ _
  have hr_le : r_t ≤ R := min_le_left _ _
  have hδ_le1 : δ_t ≤ δ₁ := min_le_right _ _
  have hr_le1 : r_t ≤ ρb := min_le_right _ _
  refine ⟨δ_t, r_t, hδ_t, hδ_le, hr_t, hr_le, ?_,
    p59_s1_step_zero_bounded_logs_diff hIn hV'_base hZ_open hδ_le1 hr_le1 hsites hFP_diff hFN_diff⟩
  intro p hp i j
  have h1 : p59FlLogH (a.input p) i j ∈ k5CubicGauge (supplementTubeOverlap δ₁ ρb j i) := by
    refine p59_flAmbientCubicHamiltonians (a.input p) Z hZ_open (hFP_id p hp) (hFN_id p hp)
      j.swap i.swap _ (p59_s1_ov_open δ₁ ρb j i) fun b jump => ⟨?_, hsites b j.swap i.swap jump⟩
    intro z hz _; cases b
    · exact hz.2.1.1 jump
    · exact hz.2.1.2 jump
  exact p59_s1_cubicGauge_mono (p59_s1_ov_open δ₁ ρb j i) (p59_s1_ov_open δ_t r_t j i)
    (p59_s1_ov_mono hδ_le1 hr_le1 j i) h1

private def p59S1ZeroStage (δ_t r_t : ℝ) (H : K5Chart → K5Chart → ℕ → P9Pt → ℂ) :
    GenerationStage 1 :=
  { sec5JunkStage 1 with
    chart := fun _ => k5Tube δ_t r_t
    overlap := supplementTubeOverlap δ_t r_t
    logCoeff := H
    point := fun i j z q => generationPointFromLog 1 (H i j) i j z q
    trialDefect := 0 }

private theorem p59_s1_step_zero_bounded_fin
    [P59S1Ctx]
    {δ_t r_t : ℝ} (hδ_t : 0 < δ_t) (hr_t : 1 < r_t)
    (a_in : OriginalInputRep) (H : K5Chart → K5Chart → ℕ → P9Pt → ℂ)
    (hH1 : ∀ i j, H i j 1 = p59FlLogH a_in i j)
    (hH_cg : ∀ i j m, H i j m ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i)) :
    IsFiniteContactStage (p59S1ZeroStage δ_t r_t H) := by
  have hH1_an : ∀ i j, AnalyticOnNhd ℂ (p59FlLogH a_in i j)
      (supplementTubeOverlap δ_t r_t j i) := fun i j => by
    rw [← hH1 i j]
    exact p59_s1_cubicGauge_analytic (p59_s1_ov_open δ_t r_t j i) (hH_cg i j 1)
  have hdiag : ∀ i z q, generationPointFromLog 1 (H i i) i i z q = algebraMap ℂ (JetAlgebra 1) (z q) := by
    intro i z q
    rw [p59_fl_firstPointLog]
    have h0 : H i i 1 = fun _ => (0 : ℂ) := by rw [hH1]; exact funext (p59_fl_logH_diag a_in i)
    have hv0 : p81ContactVector (fun _ : P9Pt => (0 : ℂ)) (k5Transition i i z) q = 0 := by
      fin_cases q <;> simp [p81ContactVector, p9D]
    rw [h0, hv0, (hCoc.1 i z).2.1]; simp
  have hcomp_all : ∀ i j l, ∀ z ∈ supplementTubeOverlap δ_t r_t i j,
      k5Transition i j z ∈ supplementTubeOverlap δ_t r_t j l → ∀ d,
        generationPointComp 1 (fun y q => generationPointFromLog 1 (H j l) j l y q)
          (fun y q => generationPointFromLog 1 (H i j) i j y q) z d =
          generationPointFromLog 1 (H i l) i l z d := by
    intro i j l z hz hjl d
    have hcoc := hCoc.2.2.1 i j l z hz.2.1 hjl.2.1
    have hz_il : z ∈ supplementTubeOverlap δ_t r_t i l := ⟨hz.1, hcoc.1, hcoc.2.1 ▸ hjl.2.2⟩
    exact p59_fl_point_comp a_in H hH1 hz.2.1 hjl.2.1
      (hH1_an i j _ (p59_s1_ov_swap hz))
      (hH1_an j l _ (hcoc.2.1 ▸ p59_s1_ov_swap hjl))
      (hH1_an i l _ (p59_s1_ov_swap hz_il)) d
  refine hGlue.2.2.2.2.2.2.1 1 (p59S1ZeroStage δ_t r_t H) δ_t r_t hδ_t hr_t ?_
    (fun i x _ q => hdiag i x q)
    (fun i j x _ => hZBase.2.2.1 1 (H i j) i j x)
    (fun i j l x hx_ij _ hx_jl q => hcomp_all i j l x hx_ij hx_jl q)
  intro i j q
  exact hZBase.2.2.2.2.1 1 (H i j) (p59_s1_ov_open δ_t r_t j i) (fun _ hz => hz.2.1)
    (fun _ hz => p59_s1_ov_swap hz)
    (fun m hm1 hm2 => by
      have hm1' : m = 1 := by omega
      rw [hm1', hH1]
      exact (hH1_an i j).differentiableOn) q

private theorem p59_s1_step_zero_bounded_repair
    [P59S1Ctx]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {δ R δ_t r_t : ℝ} {prev : GenerationStage 0}
    (hP : IsP59RepairPresentation P) (hδ_le : δ_t ≤ δ) (hr_le : r_t ≤ R)
    (hsub_chart : ∀ i, k5Tube δ R ⊆ prev.chart i)
    (hsub_ov : ∀ i j, supplementTubeOverlap δ R i j ⊆ prev.overlap i j)
    (p : GenerationParam k) (H : K5Chart → K5Chart → ℕ → P9Pt → ℂ)
    (hH0 : ∀ i j, H i j 0 = prev.logCoeff i j 0)
    (hH1 : ∀ i j, H i j 1 = p59FlLogH (a.input p) i j)
    (hH_cg : ∀ i j m, H i j m ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i))
    (hC_fin : IsFiniteContactStage (p59S1ZeroStage δ_t r_t H)) :
    Sec5StepRepair P a p prev
      ⟨{ p59S1ZeroStage δ_t r_t H with trialDefect := 0 }, sec5JunkReadout,
        p59S1ZeroStage δ_t r_t H, p59S1ZeroStage δ_t r_t H,
        sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ := by
  let C := p59S1ZeroStage δ_t r_t H
  have hsub0 : ∀ i j, supplementTubeOverlap δ_t r_t i j ⊆ prev.overlap i j := fun i j =>
    (p59_s1_ov_mono hδ_le hr_le i j).trans (hsub_ov i j)
  have hcomp_zero : ∀ i j l, ∀ x ∈ supplementTubeOverlap δ_t r_t i j,
      x ∈ supplementTubeOverlap δ_t r_t i l →
      k5Transition i j x ∈ supplementTubeOverlap δ_t r_t j l →
      (0 : ℂ) = -k5Alpha (k5Transition i l x) fun q =>
        jetCoeff 1 (generationPointComp 1 (C.point j l) (C.point i j) x q - C.point i l x q) 1 := by
    intro i j l x hx_ij _ hx_jl
    have hcomp := (hC_fin.2.2.2.2.2.2 i j l x hx_ij
      (show stagePointJetBody 1 (C.point i j x) ∈ supplementTubeOverlap δ_t r_t j l from
        (hZBase.2.2.1 1 (H i j) i j x).symm ▸ hx_jl)).2
    have hzero : jetCoeff 1 (0 : JetAlgebra 1) 1 = 0 := by
      simpa using (hJBasic 1).2.2.2.1 0 1
    dsimp only [C]
    simp only [hcomp, sub_self, hzero, k5Alpha, mul_zero, add_zero, neg_zero]
  refine ⟨⟨fun _ _ => Subset.rfl,
    fun i j _ _ _ => ⟨fun h => absurd rfl h,
      fun n hn => by obtain rfl := Nat.eq_zero_of_le_zero hn; exact congrFun (hH0 i j) _⟩,
    fun _ => ⟨fun z _ => by change H (true, false) (false, false) 1 z = _; rw [hH1]; exact p59_fl_logH_incoming_plus (a.input p) z,
      fun z _ => by change H (false, true) (false, false) 1 z = _; rw [hH1]; exact p59_fl_logH_incoming_minus (a.input p) z⟩,
    fun _ _ _ _ _ _ => rfl,
    fun i j z hz q => (hC_fin.2.2.2.2.2.1 i j z hz).2 q,
    hcomp_zero⟩,
    hC_fin, fun _ _ => Subset.rfl, ?_, ?_, ?_, fun _ _ _ _ _ _ => rfl,
    fun _ => Subset.rfl, hsub0,
    fun i => (p59_s1_tube_mono hδ_le hr_le).trans (hsub_chart i),
    fun _ i j _ => hH_cg i j 1⟩
  · intro i j; change P.repair 0 i j ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i)
    rw [hP.2.2.1]; exact p59_s1_zero_cubicGauge (p59_s1_ov_open δ_t r_t j i)
  · intro i j l z _ _ _ _ _
    change P.repair 0 j l (k5Transition i l z) +
        k5Multiplier j l (k5Transition i j z) * P.repair 0 i j (k5Transition i j z) -
      P.repair 0 i l (k5Transition i l z) = (0 : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) i j l (k5Transition i l z)
    rw [hP.2.2.1]; simp
  · intro i j _ z _
    refine ⟨?_, fun t ht => by obtain rfl := Nat.eq_zero_of_le_zero ht; exact congrFun (hH0 i j) _⟩
    change H i j 1 z = H i j 1 z - P.repair 0 i j z
    rw [hP.2.2.1]; simp

private theorem p59_s1_step_zero_bounded_contact
    [P59S1Ctx]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V' : Set (GenerationParam k)} {δ_t r_t : ℝ}
    (H : GenerationParam k → K5Chart → K5Chart → ℕ → P9Pt → ℂ)
    (hV' : IsOpen V') (hδ_t : 0 < δ_t) (hr_t : 1 < r_t)
    (hH1 : ∀ p i j, H p i j 1 = p59FlLogH (a.input p) i j)
    (hH_cg : ∀ p ∈ V', ∀ i j m, H p i j m ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i))
    (hH_diff : ∀ i j m, m ≤ 1 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => H v.1 i j m v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i)) :
    (∀ p ∈ V', IsFiniteContactStage (p59S1ZeroStage δ_t r_t (H p))) ∧
    IsFamilyUniformContactData P V' δ_t r_t (fun p => p59S1ZeroStage δ_t r_t (H p)) := by
  have hC_fin : ∀ p ∈ V', IsFiniteContactStage (p59S1ZeroStage δ_t r_t (H p)) := fun p hp =>
    p59_s1_step_zero_bounded_fin hδ_t hr_t (a.input p) (H p) (hH1 p) (hH_cg p hp)
  have hpt_diff : ∀ i j q l, l ≤ 1 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt =>
        jetCoeff 1 (generationPointFromLog 1 (H v.1 i j) i j v.2 q) l)
        (V' ×ˢ supplementTubeOverlap δ_t r_t i j) := fun i j q l hl =>
    hHolo.2.2.2.2.1 (h := fun p => H p i j) 1 hV'
      (p59_s1_ov_open δ_t r_t i j) (p59_s1_ov_open δ_t r_t j i)
      (fun _ hz => hz.2.1) (fun _ hz => p59_s1_ov_swap hz)
      (fun m _ hm => hH_diff i j m hm) q l hl
  refine ⟨hC_fin, hδ_t, hr_t, fun _ _ => ⟨rfl, rfl⟩, hC_fin, fun _ _ _ _ _ _ _ _ => rfl,
    hH_cg, fun p _ i j z _ => hZBase.2.2.1 1 (H p i j) i j z, hH_diff, hpt_diff⟩

private theorem p59_s1_step_zero_bounded_assemble
    [P59S1Ctx]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R δ_t r_t : ℝ}
    {S : GenerationParam k → GenerationStage 0 × SourceStageReadout}
    (H : GenerationParam k → K5Chart → K5Chart → ℕ → P9Pt → ℂ)
    (hP : IsP59RepairPresentation P) (hV' : IsOpen V') (hV'_V : V' ⊆ V)
    (hδ_t : 0 < δ_t) (hδ_le : δ_t ≤ δ) (hr_t : 1 < r_t) (hr_le : r_t ≤ R)
    (hTube_all : ∀ p ∈ V, (∀ i, k5Tube δ R ⊆ (S p).1.chart i) ∧
      ∀ i j, supplementTubeOverlap δ R i j ⊆ (S p).1.overlap i j)
    (hH0 : ∀ p i j, H p i j 0 = (S p).1.logCoeff i j 0)
    (hH1 : ∀ p i j, H p i j 1 = p59FlLogH (a.input p) i j)
    (hH_cg : ∀ p ∈ V', ∀ i j m, H p i j m ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i))
    (hH_diff : ∀ i j m, m ≤ 1 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => H v.1 i j m v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i)) :
    ∃ (zeroLift trial : GenerationParam k → GenerationStage 1)
      (D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
      IsFamilyUniformContactData P V' δ_t r_t trial ∧
      (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ 0,
        (trial p).logCoeff i j t z = (S p).1.logCoeff i j t z) ∧
      (∀ p ∈ V', D_trial p = 0 ∧
        (∀ z ∈ (trial p).overlap (false, false) (true, false),
          (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
        (∀ z ∈ (trial p).overlap (false, false) (false, true),
          (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) ∧
        (∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i,
          (zeroLift p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z)) ∧
      (∀ p ∈ V', ∀ i j,
        (∀ q : Fin 5, JetHolomorphicOn 1 (fun z => (zeroLift p).point i j z q)
          ((trial p).overlap i j)) ∧
        ∀ z ∈ (trial p).overlap i j,
          (fun q => residue 1 ((zeroLift p).point i j z q)) = k5Transition i j z) ∧
      ∀ p ∈ V',
        Sec5StepRepair P a p (S p).1
          ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
            zeroLift p, trial p, sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ := by
  obtain ⟨hC_fin, hCont⟩ :=
    p59_s1_step_zero_bounded_contact (P := P) (a := a) H hV' hδ_t hr_t hH1 hH_cg hH_diff
  refine ⟨fun p => p59S1ZeroStage δ_t r_t (H p), fun p => p59S1ZeroStage δ_t r_t (H p), fun _ => 0,
    hCont, ?_, ?_, ?_, ?_⟩
  · intro p _ i j _ z _ t ht
    obtain rfl := Nat.eq_zero_of_le_zero ht
    exact congrFun (hH0 p i j) z
  · intro p _
    refine ⟨rfl, fun z _ => ?_, fun z _ => ?_, fun i j _ z _ => ?_⟩
    · change H p (true, false) (false, false) 1 z = _
      rw [hH1]; exact p59_fl_logH_incoming_plus (a.input p) z
    · change H p (false, true) (false, false) 1 z = _
      rw [hH1]; exact p59_fl_logH_incoming_minus (a.input p) z
    · change H p i j 1 z = p59FirstLiftLog (a.input p) i j z
      rw [hH1]; rfl
  · intro p hp i j
    exact ⟨(hC_fin p hp).2.2.2.2.1 i j, fun z _ => hZBase.2.2.1 1 (H p i j) i j z⟩
  · intro p hp
    exact p59_s1_step_zero_bounded_repair hP hδ_le hr_le
      (hTube_all p (hV'_V hp)).1 (hTube_all p (hV'_V hp)).2
      p (H p) (hH0 p) (hH1 p) (hH_cg p hp) (hC_fin p hp)

private theorem p59_s1_step_zero_bounded
    [P59S1Ctx]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S : GenerationParam k → GenerationStage 0 × SourceStageReadout}
    (hP : IsP59RepairPresentation P) (hIn : IsGenerationInput a) (hBnd : IsBoundedGenerationInput a)
    (hV' : IsOpen V') (hV'sub : closure V' ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S) :
    ∃ (δ_t r_t : ℝ)
      (zeroLift trial : GenerationParam k → GenerationStage 1)
      (D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
      0 < δ_t ∧ δ_t ≤ δ ∧ 1 < r_t ∧ r_t ≤ R ∧ r_t < 3 ∧
      IsFamilyUniformContactData P V' δ_t r_t trial ∧
      (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ 0,
        (trial p).logCoeff i j t z = (S p).1.logCoeff i j t z) ∧
      (∀ p ∈ V', D_trial p = 0 ∧
        (∀ z ∈ (trial p).overlap (false, false) (true, false),
          (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
        (∀ z ∈ (trial p).overlap (false, false) (false, true),
          (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) ∧
        (∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i,
          (zeroLift p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z)) ∧
      (∀ p ∈ V', ∀ i j,
        (∀ q : Fin 5, JetHolomorphicOn 1 (fun z => (zeroLift p).point i j z q)
          ((trial p).overlap i j)) ∧
        ∀ z ∈ (trial p).overlap i j,
          (fun q => residue 1 ((zeroLift p).point i j z q)) = k5Transition i j z) ∧
      ∀ p ∈ V',
        Sec5StepRepair P a p (S p).1
          ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
            zeroLift p, trial p, sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ := by
  rcases hS with ⟨_, hV_base, hδ, hR, hR3, _, _, _, hInv_all, _, hTube_all, _, _, _, _, hLogDiff0, _, _, _, _, _⟩
  have hV'_V : V' ⊆ V := subset_closure.trans hV'sub
  have hV'_base : V' ⊆ a.base := hV'_V.trans hV_base
  obtain ⟨δ_t, r_t, hδ_t, hδ_le, hr_t, hr_le, hfl_cg, hfl_diff⟩ :=
    p59_s1_step_zero_bounded_logs hIn hBnd hV'_base hδ hR
  let H : GenerationParam k → K5Chart → K5Chart → ℕ → P9Pt → ℂ := fun p i j n =>
    if n = 0 then (S p).1.logCoeff i j 0 else if n = 1 then p59FlLogH (a.input p) i j else 0
  have hH_cg : ∀ p ∈ V', ∀ i j m, H p i j m ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i) := by
    intro p hp i j m
    cases m with
    | zero =>
      have hInv := (hInv_all p (hV'_V hp)).1
      have hsub0 : supplementTubeOverlap δ_t r_t j i ⊆ (S p).1.overlap j i :=
        (p59_s1_ov_mono hδ_le hr_le j i).trans ((hTube_all p (hV'_V hp)).2 j i)
      exact p59_s1_cubicGauge_mono (hInv.1.2.1.2.1 j i).1 (p59_s1_ov_open δ_t r_t j i) hsub0
        (hInv.1.2.2.2 i j 0)
    | succ m =>
      cases m with
      | zero => exact hfl_cg p (hV'_base hp) i j
      | succ _ => exact p59_s1_zero_cubicGauge (p59_s1_ov_open δ_t r_t j i)
  have hH_diff : ∀ i j m, m ≤ 1 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => H v.1 i j m v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
    intro i j m hm
    interval_cases m
    · exact (hLogDiff0 i j 0 le_rfl).mono
        (Set.prod_mono hV'_V (p59_s1_ov_mono hδ_le hr_le j i))
    · exact hfl_diff i j
  obtain ⟨zeroLift, trial, D_trial, hCont, hLow, hSeed, hZL_hol, hRep⟩ :=
    p59_s1_step_zero_bounded_assemble H hP hV' hV'_V hδ_t hδ_le hr_t hr_le
      hTube_all (fun _ _ _ => rfl) (fun _ _ _ => rfl) hH_cg hH_diff
  exact ⟨δ_t, r_t, zeroLift, trial, D_trial, hδ_t, hδ_le, hr_t, hr_le, hr_le.trans_lt hR3,
    hCont, hLow, hSeed, hZL_hol, hRep⟩

private theorem p59_fl_encoderMatch (m : ℤ) (F : CechPt → ℂ) (c : ℕ → ℕ → ℕ → ℂ)
    {δ ρ d r : ℝ} (hd : 0 < d) (hr : 1 < r) (dd : d ≤ δ) (rr : r ≤ ρ)
    (g h : CechPt → ℂ) (dg : DifferentiableOn ℂ g (cechChartDomain d r))
    (dh : DifferentiableOn ℂ h (cechChartDomain d r))
    (hs : ∀ z ∈ cechOverlapDomain d r, HasSum (fun n => cechNormalTerm m c n z) (F z - cechDiff m g h z)) :
    CechCohomologous m δ ρ F d r (cechNormalSeries m c) := by
  refine ⟨d, r, hd, hr, dd, le_rfl, rr, le_rfl, g, h, dg, dh, ?_⟩
  intro z hz
  have eq : cechNormalSeries m c z = F z - cechDiff m g h z := (hs z hz).tsum_eq
  change F z - cechNormalSeries m c z = cechDiff m g h z
  rw [eq]; abel

private theorem p59_s1_step_zero_k0
    [P59S1Ctx]
    {P : GenerationPresentation} {a : GenerationInput 0}
    {V V' : Set (GenerationParam 0)} {δ R rPt rDir η : ℝ}
    {S : GenerationParam 0 → GenerationStage 0 × SourceStageReadout}
    (hP : IsP59RepairPresentation P) (hIn : IsGenerationInput a)
    (hV' : IsOpen V') (hV'sub : closure V' ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S) :
    ∃ (δ_t r_t : ℝ)
      (zeroLift trial : GenerationParam 0 → GenerationStage 1)
      (D_trial : GenerationParam 0 → K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
      0 < δ_t ∧ δ_t ≤ δ ∧ 1 < r_t ∧ r_t ≤ R ∧ r_t < 3 ∧
      IsFamilyUniformContactData P V' δ_t r_t trial ∧
      (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ 0,
        (trial p).logCoeff i j t z = (S p).1.logCoeff i j t z) ∧
      (∀ p ∈ V', D_trial p = 0 ∧
        (∀ z ∈ (trial p).overlap (false, false) (true, false),
          (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
        (∀ z ∈ (trial p).overlap (false, false) (false, true),
          (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) ∧
        (∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i,
          (zeroLift p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z)) ∧
      (∀ p ∈ V', ∀ i j,
        (∀ q : Fin 5, JetHolomorphicOn 1 (fun z => (zeroLift p).point i j z q)
          ((trial p).overlap i j)) ∧
        ∀ z ∈ (trial p).overlap i j,
          (fun q => residue 1 ((zeroLift p).point i j z q)) = k5Transition i j z) ∧
      ∀ p ∈ V',
        Sec5StepRepair P a p (S p).1
          ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
            zeroLift p, trial p, sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ := by
  rcases hS with ⟨_, hV_base, hδ, hR, hR3, _, _, _, hInv_all, _, hTube_all, _, _, _, _, _, _, _, _, _, _⟩
  have hV'_V : V' ⊆ V := subset_closure.trans hV'sub
  have hV'_base : V' ⊆ a.base := hV'_V.trans hV_base
  by_cases hne : V'.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hp₀_eq : ∀ p : GenerationParam 0, p = p₀ := fun p => funext fun i => Fin.elim0 i
    have ha : IsOriginalInput (a.input p₀) := hIn.2.2.2.2.1 p₀ (hV'_base hp₀)
    obtain ⟨U_rec, hU_rec, d, r, hd, hr, dd, rr, g, h_g, dg, dh, hs⟩ :=
      hResCorr.1.1 _ _ _ ha.1
    obtain ⟨V_rec, hV_rec, e, s, he, hh, ed, sr, g', h', dg', dh', ht⟩ :=
      hResCorr.2.1 _ _ _ ha.2
    have hplus := p59_fl_encoderMatch 2 _ _ hd hr dd rr g h_g dg dh hs
    have hminus := p59_fl_encoderMatch (-6) _ _ he hh ed sr g' h' dg' dh' ht
    obtain ⟨_, _, _, recU⟩ := hResIndep.1.2 U_rec hU_rec _ _ _ d r ha.1 hplus
    obtain ⟨_, _, _, recV⟩ := hResIndep.2.2 V_rec hV_rec _ _ _ e s ha.2 hminus
    have hgp : generationPlus (a.input p₀) = U_rec := funext recU
    have hgm : generationMinus (a.input p₀) = V_rec := funext recV
    have hpos_arr : CechNormalArray 2 (residuePlusArray U_rec) :=
      ⟨hResSupp.1 U_rec, (hResFact.1 U_rec).mp hU_rec⟩
    obtain ⟨A_m, B_m, hAm, hBm, hbm⟩ := (hResFact.2 V_rec).mp hV_rec
    have hs'_m := hResSupp.2 V_rec
    have hneg_arr : CechNormalArray 2 (derivedDualArray (residueMinusArray V_rec)) :=
      ⟨hDualSupp.1 _ hs'_m, A_m, 2 * max B_m 1, hAm, by positivity,
        hDualExp.1 _ A_m B_m hBm hs'_m hbm⟩
    have hArrP : IsCechHoloArrayFamily 2 0 Set.univ (fun _ => residuePlusArray U_rec) :=
      ⟨isOpen_univ, fun _ _ => hpos_arr.1,
        let ⟨A, B, hA, hB, hb⟩ := hpos_arr.2; ⟨A, B, hA, hB, fun _ _ => hb⟩,
        fun _ _ _ => differentiableOn_const _⟩
    have hArrN : IsCechHoloArrayFamily 2 0 Set.univ (fun _ => derivedDualArray (residueMinusArray V_rec)) :=
      ⟨isOpen_univ, fun _ _ => hneg_arr.1,
        let ⟨A, B, hA, hB, hb⟩ := hneg_arr.2; ⟨A, B, hA, hB, fun _ _ => hb⟩,
        fun _ _ _ => differentiableOn_const _⟩
    obtain ⟨δp, ρp, hδp, hρp, _, _, hIdP⟩ := p59_s1_normalSeriesBaseIdeal_family 4 _ hArrP
    obtain ⟨δn, ρn, hδn, hρn, _, _, hIdN⟩ := p59_s1_normalSeriesBaseIdeal_family 4 _ hArrN
    let δb := min δp δn
    let ρb := min ρp ρn
    have hδb : 0 < δb := lt_min hδp hδn
    have hρb : 1 < ρb := lt_min hρp hρn
    let Z : Set P9Base := p59S1BaseCoords ⁻¹' cechOverlapDomain δb ρb
    have hZ_open : IsOpen Z := (hDom δb ρb).2.1.preimage p59_s1_baseCoords_diff.continuous
    have hinP : cechOverlapDomain δb ρb ⊆ cechOverlapDomain δp ρp :=
      ((hDom δp ρp).2.2.2.1 δb ρb (min_le_left _ _) (min_le_left _ _)).2
    have hinN : cechOverlapDomain δb ρb ⊆ cechOverlapDomain δn ρn :=
      ((hDom δn ρn).2.2.2.1 δb ρb (min_le_right _ _) (min_le_right _ _)).2
    have hFP_id : (fun w => residueEncoderPlus (generationPlus (a.input p₀)) (p59S1BaseCoords w)) ∈
        k5BaseIdeal Z 4 := by
      rw [hgp]; exact fun w hw => ⟨Z, hZ_open, hw, Subset.rfl, hIdP p₀ (Set.mem_univ _) Z fun _ h => hinP h⟩
    have hFN_id : (fun w => derivedDualClass (residueMinusArray (generationMinus (a.input p₀))) (p59S1BaseCoords w)) ∈
        k5BaseIdeal Z 4 := by
      rw [hgm]; exact fun w hw => ⟨Z, hZ_open, hw, Subset.rfl, hIdN p₀ (Set.mem_univ _) Z fun _ h => hinN h⟩
    obtain ⟨δ₁, hδ₁, hsites⟩ := p59_flAmbientFootTubeBounds hδb hρb
    let δ_t := min δ δ₁
    let r_t := min R ρb
    have hδ_t : 0 < δ_t := lt_min hδ hδ₁
    have hr_t : 1 < r_t := lt_min hR hρb
    have hδ_le : δ_t ≤ δ := min_le_left _ _
    have hr_le : r_t ≤ R := min_le_left _ _
    have hδ_le1 : δ_t ≤ δ₁ := min_le_right _ _
    have hr_le1 : r_t ≤ ρb := min_le_right _ _
    have hfl_cg : ∀ i j : K5Chart,
        p59FlLogH (a.input p₀) i j ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i) := fun i j => by
      have h1 : p59FlLogH (a.input p₀) i j ∈ k5CubicGauge (supplementTubeOverlap δ₁ ρb j i) := by
        refine p59_flAmbientCubicHamiltonians (a.input p₀) Z hZ_open hFP_id hFN_id
          j.swap i.swap _ (p59_s1_ov_open δ₁ ρb j i) fun b jump => ⟨?_, hsites b j.swap i.swap jump⟩
        intro z hz _; cases b
        · exact hz.2.1.1 jump
        · exact hz.2.1.2 jump
      exact p59_s1_cubicGauge_mono (p59_s1_ov_open δ₁ ρb j i) (p59_s1_ov_open δ_t r_t j i)
        (p59_s1_ov_mono hδ_le1 hr_le1 j i) h1
    let H : GenerationParam 0 → K5Chart → K5Chart → ℕ → P9Pt → ℂ := fun p i j n =>
      if n = 0 then (S p).1.logCoeff i j 0 else if n = 1 then p59FlLogH (a.input p) i j else 0
    have hH_cg : ∀ p ∈ V', ∀ i j m, H p i j m ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i) := by
      intro p hp i j m
      rw [hp₀_eq p]
      cases m with
      | zero =>
        have hInv := (hInv_all p₀ (hV'_V hp₀)).1
        have hsub0 : supplementTubeOverlap δ_t r_t j i ⊆ (S p₀).1.overlap j i :=
          (p59_s1_ov_mono hδ_le hr_le j i).trans ((hTube_all p₀ (hV'_V hp₀)).2 j i)
        exact p59_s1_cubicGauge_mono (hInv.1.2.1.2.1 j i).1 (p59_s1_ov_open δ_t r_t j i) hsub0
          (hInv.1.2.2.2 i j 0)
      | succ m =>
        cases m with
        | zero => exact hfl_cg i j
        | succ _ => exact p59_s1_zero_cubicGauge (p59_s1_ov_open δ_t r_t j i)
    have hH_diff : ∀ i j m, m ≤ 1 →
        DifferentiableOn ℂ (fun v : GenerationParam 0 × P9Pt => H v.1 i j m v.2)
          (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := fun i j m _ => by
      have h1 : DifferentiableOn ℂ (H p₀ i j m) (supplementTubeOverlap δ_t r_t j i) :=
        (p59_s1_cubicGauge_analytic (p59_s1_ov_open δ_t r_t j i) (hH_cg p₀ hp₀ i j m)).differentiableOn
      exact (h1.comp differentiableOn_snd fun _ hv => hv.2).congr fun v _ => by rw [hp₀_eq v.1]; rfl
    obtain ⟨zeroLift, trial, D_trial, hCont, hLow, hSeed, hZL_hol, hRep⟩ :=
      p59_s1_step_zero_bounded_assemble H hP hV' hV'_V hδ_t hδ_le hr_t hr_le
        hTube_all (fun _ _ _ => rfl) (fun _ _ _ => rfl) hH_cg hH_diff
    exact ⟨δ_t, r_t, zeroLift, trial, D_trial, hδ_t, hδ_le, hr_t, hr_le, hr_le.trans_lt hR3,
      hCont, hLow, hSeed, hZL_hol, hRep⟩
  · have hempty : ∀ p, p ∉ V' := fun p hp => hne ⟨p, hp⟩
    exact ⟨δ, R, fun _ => sec5JunkStage 1, fun _ => sec5JunkStage 1, fun _ => 0,
      hδ, le_rfl, hR, le_rfl, hR3,
      ⟨hδ, hR, fun p hp => absurd hp (hempty p), fun p hp => absurd hp (hempty p),
       fun p hp => absurd hp (hempty p), fun p hp => absurd hp (hempty p),
       fun p hp => absurd hp (hempty p),
       fun _ _ _ _ v hv => absurd hv.1 (hempty v.1),
       fun _ _ _ _ _ v hv => absurd hv.1 (hempty v.1)⟩,
      fun p hp => absurd hp (hempty p), fun p hp => absurd hp (hempty p),
      fun p hp => absurd hp (hempty p), fun p hp => absurd hp (hempty p)⟩

private theorem p59_s1_step_zero
    [P59S1Ctx]
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S : GenerationParam k → GenerationStage 0 × SourceStageReadout}
    (hP : IsP59RepairPresentation P) (hIn : IsGenerationInput a)
    (hV' : IsOpen V') (hV'sub : closure V' ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S) :
    ∃ (δ_t r_t : ℝ)
      (zeroLift trial : GenerationParam k → GenerationStage 1)
      (D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
      0 < δ_t ∧ δ_t ≤ δ ∧ 1 < r_t ∧ r_t ≤ R ∧ r_t < 3 ∧
      IsFamilyUniformContactData P V' δ_t r_t trial ∧
      (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ 0,
        (trial p).logCoeff i j t z = (S p).1.logCoeff i j t z) ∧
      (∀ p ∈ V', D_trial p = 0 ∧
        (∀ z ∈ (trial p).overlap (false, false) (true, false),
          (trial p).logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
        (∀ z ∈ (trial p).overlap (false, false) (false, true),
          (trial p).logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z) ∧
        (∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i,
          (zeroLift p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z)) ∧
      (∀ p ∈ V', ∀ i j,
        (∀ q : Fin 5, JetHolomorphicOn 1 (fun z => (zeroLift p).point i j z q)
          ((trial p).overlap i j)) ∧
        ∀ z ∈ (trial p).overlap i j,
          (fun q => residue 1 ((zeroLift p).point i j z q)) = k5Transition i j z) ∧
      ∀ p ∈ V',
        Sec5StepRepair P a p (S p).1
          ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
            zeroLift p, trial p, sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ := by
  rcases hIn.2.2.2.2.2 with rfl | hBnd
  · exact p59_s1_step_zero_k0 hP hIn hV' hV'sub hS
  · exact p59_s1_step_zero_bounded hP hIn hBnd hV' hV'sub hS

/-! ## Case `N + 1`: family-uniform zero-lift + uniform `IsP59RepairPresentation` repair -/

private def p59ClosedTripleBox (δ R : ℝ) (i j l : K5Chart) : Set P9Pt :=
  {w : P9Pt | ‖w 0‖ ≤ δ ∧ ‖w 1‖ ≤ δ ∧ ‖w 3‖ ≤ δ ∧ ‖w 2‖ ≤ R ∧ ‖w 4‖ ≤ R ∧
    ((l.2 ≠ j.2 ∨ l.2 ≠ i.2) → R⁻¹ ≤ ‖w 2‖) ∧
    ((l.1 ≠ j.1 ∨ l.1 ≠ i.1) → R⁻¹ ≤ ‖w 4‖)}

private theorem p59_tripleTube_subset_closedBox {δ R : ℝ} (i j l : K5Chart) :
    ft13TripleTube δ R i j l ⊆ p59ClosedTripleBox δ R i j l := fun _ hw =>
  ⟨hw.1.1.le, hw.1.2.1.le, hw.1.2.2.1.le, hw.1.2.2.2.1.le, hw.1.2.2.2.2.le,
    fun h => (hw.2.1.2 h).le, fun h => (hw.2.2.2 h).le⟩

private theorem p59_closedBox_subset_tripleTube {δ₁ δ₂ R₁ R₂ : ℝ}
    (hδ : δ₁ < δ₂) (hR₁ : 1 < R₁) (hR : R₁ < R₂) (i j l : K5Chart) :
    p59ClosedTripleBox δ₁ R₁ i j l ⊆ ft13TripleTube δ₂ R₂ i j l := fun _ hw =>
  ⟨⟨hw.1.trans_lt hδ, hw.2.1.trans_lt hδ, hw.2.2.1.trans_lt hδ,
    hw.2.2.2.1.trans_lt hR, hw.2.2.2.2.1.trans_lt hR⟩,
   ⟨⟨hw.2.2.2.1.trans_lt hR, fun h => (inv_strictAnti₀ (zero_lt_one.trans hR₁) hR).trans_le (hw.2.2.2.2.2.1 h)⟩,
    ⟨hw.2.2.2.2.1.trans_lt hR, fun h => (inv_strictAnti₀ (zero_lt_one.trans hR₁) hR).trans_le (hw.2.2.2.2.2.2 h)⟩⟩⟩

private theorem p59_closedTripleBox_compact {δ R : ℝ} (hδ : 0 < δ) (i j l : K5Chart) :
    IsCompact (p59ClosedTripleBox δ R i j l) := by
  have hclosed : IsClosed (p59ClosedTripleBox δ R i j l) := by
    have h0 : IsClosed {w : P9Pt | ‖w 0‖ ≤ δ} := isClosed_le (continuous_apply 0).norm continuous_const
    have h1 : IsClosed {w : P9Pt | ‖w 1‖ ≤ δ} := isClosed_le (continuous_apply 1).norm continuous_const
    have h3 : IsClosed {w : P9Pt | ‖w 3‖ ≤ δ} := isClosed_le (continuous_apply 3).norm continuous_const
    have h2 : IsClosed {w : P9Pt | ‖w 2‖ ≤ R} := isClosed_le (continuous_apply 2).norm continuous_const
    have h4 : IsClosed {w : P9Pt | ‖w 4‖ ≤ R} := isClosed_le (continuous_apply 4).norm continuous_const
    have hc2 : IsClosed {w : P9Pt | (l.2 ≠ j.2 ∨ l.2 ≠ i.2) → R⁻¹ ≤ ‖w 2‖} := by
      by_cases h : l.2 ≠ j.2 ∨ l.2 ≠ i.2
      · simpa [h] using isClosed_le continuous_const (continuous_apply 2).norm
      · simp [h]
    have hc4 : IsClosed {w : P9Pt | (l.1 ≠ j.1 ∨ l.1 ≠ i.1) → R⁻¹ ≤ ‖w 4‖} := by
      by_cases h : l.1 ≠ j.1 ∨ l.1 ≠ i.1
      · simpa [h] using isClosed_le continuous_const (continuous_apply 4).norm
      · simp [h]
    exact h0.inter (h1.inter (h3.inter (h2.inter (h4.inter (hc2.inter hc4)))))
  have hmax : 0 ≤ max δ R := le_max_of_le_left hδ.le
  have hsub : p59ClosedTripleBox δ R i j l ⊆ closedBall (0 : P9Pt) (max δ R) := fun w hw => by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hmax]
    intro d; fin_cases d
    · exact hw.1.trans (le_max_left _ _)
    · exact hw.2.1.trans (le_max_left _ _)
    · exact hw.2.2.2.1.trans (le_max_right _ _)
    · exact hw.2.2.1.trans (le_max_left _ _)
    · exact hw.2.2.2.2.1.trans (le_max_right _ _)
  exact (isCompact_closedBall (0 : P9Pt) (max δ R)).of_isClosed_subset hclosed hsub

private theorem p59_k5FlipKappa_box {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) {w : P9Pt}
    (h0 : ‖w 0‖ ≤ δ) (h1 : ‖w 1‖ ≤ δ) (h3 : ‖w 3‖ ≤ δ) (h4 : ‖w 4‖ ≤ R) (hl2 : R⁻¹ ≤ ‖w 2‖) :
    ‖k5FlipKappa w 0‖ ≤ R * δ ∧ ‖k5FlipKappa w 1‖ ≤ R * δ ∧ ‖k5FlipKappa w 3‖ ≤ R * δ ∧
      ‖k5FlipKappa w 2‖ ≤ R ∧ ‖k5FlipKappa w 4‖ ≤ R ∧
      (R⁻¹ ≤ ‖w 4‖ → R⁻¹ ≤ ‖k5FlipKappa w 4‖) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hinv2 : ‖w 2‖⁻¹ ≤ R := inv_le_of_inv_le₀ hR0 hl2
  refine ⟨h1.trans (le_mul_of_one_le_left hδ.le hR.le),
    h0.trans (le_mul_of_one_le_left hδ.le hR.le), ?_, ?_, h4, fun h => h⟩
  · change ‖w 3 / w 2‖ ≤ R * δ
    rw [norm_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hinv2 h3 (norm_nonneg _) hR0.le
  · change ‖(w 2)⁻¹‖ ≤ R; rwa [norm_inv]

private theorem p59_k5FlipPi_box {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) {w : P9Pt}
    (h0 : ‖w 0‖ ≤ δ) (h1 : ‖w 1‖ ≤ δ) (h3 : ‖w 3‖ ≤ δ) (h2 : ‖w 2‖ ≤ R) (h4 : ‖w 4‖ ≤ R)
    (hl4 : R⁻¹ ≤ ‖w 4‖) :
    ‖k5FlipPi w 0‖ ≤ 3 * R * δ ∧ ‖k5FlipPi w 1‖ ≤ 3 * R * δ ∧ ‖k5FlipPi w 3‖ ≤ 3 * R * δ ∧
      ‖k5FlipPi w 2‖ ≤ R ∧ ‖k5FlipPi w 4‖ ≤ R ∧
      (R⁻¹ ≤ ‖w 2‖ → R⁻¹ ≤ ‖k5FlipPi w 2‖) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hinv4 : ‖w 4‖⁻¹ ≤ R := inv_le_of_inv_le₀ hR0 hl4
  refine ⟨?_, ?_, ?_, h2, ?_, fun h => h⟩
  · change ‖w 0 / w 4‖ ≤ 3 * R * δ
    rw [norm_div, div_eq_mul_inv, mul_comm]
    have := mul_le_mul hinv4 h0 (norm_nonneg _) hR0.le; nlinarith
  · change ‖w 1 / w 4‖ ≤ 3 * R * δ
    rw [norm_div, div_eq_mul_inv, mul_comm]
    have := mul_le_mul hinv4 h1 (norm_nonneg _) hR0.le; nlinarith
  · change ‖-(w 0 + w 2 * w 1 + w 4 * w 3)‖ ≤ 3 * R * δ
    rw [norm_neg]
    have hsum : ‖w 0 + w 2 * w 1 + w 4 * w 3‖ ≤ ‖w 0‖ + ‖w 2‖ * ‖w 1‖ + ‖w 4‖ * ‖w 3‖ := by
      calc ‖w 0 + w 2 * w 1 + w 4 * w 3‖ ≤ ‖w 0 + w 2 * w 1‖ + ‖w 4 * w 3‖ := norm_add_le _ _
        _ ≤ (‖w 0‖ + ‖w 2 * w 1‖) + ‖w 4 * w 3‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖w 0‖ + ‖w 2‖ * ‖w 1‖ + ‖w 4‖ * ‖w 3‖ := by rw [norm_mul, norm_mul]
    have h21 := mul_le_mul h2 h1 (norm_nonneg _) hR0.le
    have h43 := mul_le_mul h4 h3 (norm_nonneg _) hR0.le
    nlinarith
  · change ‖(w 4)⁻¹‖ ≤ R; rwa [norm_inv]

private theorem p59_k5Transition_box {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) {a b : K5Chart} {w : P9Pt}
    (h0 : ‖w 0‖ ≤ δ) (h1 : ‖w 1‖ ≤ δ) (h3 : ‖w 3‖ ≤ δ) (h2 : ‖w 2‖ ≤ R) (h4 : ‖w 4‖ ≤ R)
    (hl2 : a.2 ≠ b.2 → R⁻¹ ≤ ‖w 2‖) (hl4 : a.1 ≠ b.1 → R⁻¹ ≤ ‖w 4‖) :
    w ∈ k5Overlap a b ∧
    ‖k5Transition a b w 0‖ ≤ 3 * R ^ 2 * δ ∧ ‖k5Transition a b w 1‖ ≤ 3 * R ^ 2 * δ ∧
      ‖k5Transition a b w 3‖ ≤ 3 * R ^ 2 * δ ∧
      ‖k5Transition a b w 2‖ ≤ R ∧ ‖k5Transition a b w 4‖ ≤ R := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hov : w ∈ k5Overlap a b :=
    ⟨fun hne => norm_pos_iff.mp ((inv_pos.mpr hR0).trans_le (hl4 hne)),
     fun hne => norm_pos_iff.mp ((inv_pos.mpr hR0).trans_le (hl2 hne))⟩
  refine ⟨hov, ?_⟩
  have hR2 : 1 < R ^ 2 := by nlinarith
  have hR2' : R < R ^ 2 := by nlinarith
  unfold k5Transition
  by_cases ha1 : a.1 = b.1 <;> by_cases ha2 : a.2 = b.2
  · simp only [ha1, ha2, ↓reduceIte]
    have hle : δ ≤ 3 * R ^ 2 * δ := by nlinarith
    exact ⟨h0.trans hle, h1.trans hle, h3.trans hle, h2, h4⟩
  · simp only [ha1, ha2, ↓reduceIte]
    obtain ⟨k0, k1, k3, k2, k4, _⟩ := p59_k5FlipKappa_box hδ hR h0 h1 h3 h4 (hl2 ha2)
    have hle : R * δ ≤ 3 * R ^ 2 * δ := by nlinarith
    exact ⟨k0.trans hle, k1.trans hle, k3.trans hle, k2, k4⟩
  · simp only [ha1, ha2, ↓reduceIte]
    obtain ⟨p0, p1, p3, p2, p4, _⟩ := p59_k5FlipPi_box hδ hR h0 h1 h3 h2 h4 (hl4 ha1)
    have hle : 3 * R * δ ≤ 3 * R ^ 2 * δ := by nlinarith
    exact ⟨p0.trans hle, p1.trans hle, p3.trans hle, p2, p4⟩
  · simp only [ha1, ha2, ↓reduceIte]
    obtain ⟨k0, k1, k3, k2, k4, kl4⟩ := p59_k5FlipKappa_box hδ hR h0 h1 h3 h4 (hl2 ha2)
    obtain ⟨p0, p1, p3, p2, p4, _⟩ :=
      p59_k5FlipPi_box (mul_pos hR0 hδ) hR k0 k1 k3 k2 k4 (kl4 (hl4 ha1))
    have hrew : 3 * R * (R * δ) = 3 * R ^ 2 * δ := by ring
    rw [hrew] at p0 p1 p3
    exact ⟨p0, p1, p3, p2, p4⟩

private theorem p59_closedTripleBox_subset_targetTriple
    [P59S1Ctx]
    {δ₀ R₀ : ℝ} (hδ₀ : 0 < δ₀) (hR₀ : 1 < R₀) (i j l : K5Chart) :
    let R₁ : ℝ := (1 + R₀) / 2
    let δ₁ : ℝ := δ₀ / (4 * R₁ ^ 2)
    let S₀ := supplementTubeOverlap δ₀ R₀
    p59ClosedTripleBox δ₁ R₁ i j l ⊆ S₀ l i ∩ S₀ l j ∩ (k5Transition l i) ⁻¹' (S₀ i j) := by
  intro R₁ δ₁ S₀ w hw
  have hR₁ : 1 < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < R₀ := by dsimp [R₁]; linarith
  have hR₁0 : 0 < R₁ := zero_lt_one.trans hR₁
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have h3_lt : 3 * R₁ ^ 2 * δ₁ < δ₀ := by
    dsimp [δ₁]
    have hden : (4 * R₁ ^ 2) ≠ 0 := by positivity
    have heq : 3 * R₁ ^ 2 * (δ₀ / (4 * R₁ ^ 2)) = (3 / 4) * δ₀ := by field_simp [hden]
    linarith
  have hδ₁_lt : δ₁ < δ₀ := by nlinarith [show (1 : ℝ) ≤ R₁ ^ 2 by nlinarith]
  obtain ⟨h0, h1, h3, h2, h4, hl2, hl4⟩ := hw
  have hw_tube : w ∈ k5Tube δ₀ R₀ :=
    ⟨h0.trans_lt hδ₁_lt, h1.trans_lt hδ₁_lt, h3.trans_lt hδ₁_lt, h2.trans_lt hR₁_lt, h4.trans_lt hR₁_lt⟩
  obtain ⟨hov_li, li0, li1, li3, li2, li4⟩ :=
    p59_k5Transition_box hδ₁ hR₁ h0 h1 h3 h2 h4 (fun h => hl2 (Or.inr h)) (fun h => hl4 (Or.inr h))
  obtain ⟨hov_lj, lj0, lj1, lj3, lj2, lj4⟩ :=
    p59_k5Transition_box hδ₁ hR₁ h0 h1 h3 h2 h4 (fun h => hl2 (Or.inl h)) (fun h => hl4 (Or.inl h))
  have hli_tube : k5Transition l i w ∈ k5Tube δ₀ R₀ :=
    ⟨li0.trans_lt h3_lt, li1.trans_lt h3_lt, li3.trans_lt h3_lt, li2.trans_lt hR₁_lt, li4.trans_lt hR₁_lt⟩
  have hlj_tube : k5Transition l j w ∈ k5Tube δ₀ R₀ :=
    ⟨lj0.trans_lt h3_lt, lj1.trans_lt h3_lt, lj3.trans_lt h3_lt, lj2.trans_lt hR₁_lt, lj4.trans_lt hR₁_lt⟩
  have hli_ov_ij : k5Transition l i w ∈ k5Overlap i j := by
    have hcoords : ((k5Transition l i w) 2, (k5Transition l i w) 4) =
        p1p1Coord l.swap i.swap (w 2, w 4) := hRepOp.1
    have hpos : 0 < R₁⁻¹ := inv_pos.mpr hR₁0
    refine ⟨fun h1ne => ?_, fun h2ne => ?_⟩
    · have h4eq : (k5Transition l i w) 4 = p1FactorCoord l.1 i.1 (w 4) := by
        simpa [p1p1Coord] using congrArg Prod.snd hcoords
      rw [h4eq]
      have hdisj : l.1 ≠ j.1 ∨ l.1 ≠ i.1 := by
        by_cases hli1 : l.1 = i.1
        · exact Or.inl (hli1.symm ▸ h1ne)
        · exact Or.inr hli1
      have hw4_nz : w 4 ≠ 0 := norm_pos_iff.mp (hpos.trans_le (hl4 hdisj))
      by_cases hli1 : l.1 = i.1
      · simp only [p1FactorCoord, hli1, ↓reduceIte]; exact hw4_nz
      · simp only [p1FactorCoord, hli1, ↓reduceIte]; exact inv_ne_zero hw4_nz
    · have h2eq : (k5Transition l i w) 2 = p1FactorCoord l.2 i.2 (w 2) := by
        simpa [p1p1Coord] using congrArg Prod.fst hcoords
      rw [h2eq]
      have hdisj : l.2 ≠ j.2 ∨ l.2 ≠ i.2 := by
        by_cases hli2 : l.2 = i.2
        · exact Or.inl (hli2.symm ▸ h2ne)
        · exact Or.inr hli2
      have hw2_nz : w 2 ≠ 0 := norm_pos_iff.mp (hpos.trans_le (hl2 hdisj))
      by_cases hli2 : l.2 = i.2
      · simp only [p1FactorCoord, hli2, ↓reduceIte]; exact hw2_nz
      · simp only [p1FactorCoord, hli2, ↓reduceIte]; exact inv_ne_zero hw2_nz
  have hcomp : k5Transition i j (k5Transition l i w) = k5Transition l j w :=
    (hCoc.2.2.1 l i j w hov_li hli_ov_ij).2.1
  exact ⟨⟨⟨hw_tube, hov_li, hli_tube⟩, ⟨hw_tube, hov_lj, hlj_tube⟩⟩,
    ⟨hli_tube, hli_ov_ij, hcomp.symm ▸ hlj_tube⟩⟩

private theorem p59_s1_step_succ
    [P59S1Ctx]
    {k n : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η : ℝ}
    {S : GenerationParam k → GenerationStage (n + 1) × SourceStageReadout}
    (hP : IsP59RepairPresentation P)
    (hV' : IsOpen V') (hVc : IsCompact (closure V')) (hV'sub : closure V' ⊆ V)
    (hS : IsFamilyUniformStageData P a V δ R rPt rDir η S) :
    ∃ (δ_t r_t : ℝ)
      (zeroLift trial : GenerationParam k → GenerationStage (n + 2))
      (D_trial : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
      0 < δ_t ∧ δ_t ≤ δ ∧ 1 < r_t ∧ r_t ≤ R ∧ r_t < 3 ∧
      IsFamilyUniformContactData P V' δ_t r_t trial ∧
      (∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (trial p).overlap j i, ∀ t ≤ n + 1,
        (trial p).logCoeff i j t z = (S p).1.logCoeff i j t z) ∧
      (∀ p ∈ V', ∀ i j,
        (∀ q : Fin 5, JetHolomorphicOn (n + 2) (fun z => (zeroLift p).point i j z q)
          ((trial p).overlap i j)) ∧
        ∀ z ∈ (trial p).overlap i j,
          (fun q => residue (n + 2) ((zeroLift p).point i j z q)) = k5Transition i j z) ∧
      ∀ p ∈ V',
        Sec5StepRepair P a p (S p).1
          ⟨{ trial p with trialDefect := D_trial p }, sec5JunkReadout,
            zeroLift p, trial p, sec5JunkReadout, sec5JunkStage (n + 2), sec5JunkReadout⟩ := by
  have hV : IsOpen V := hS.1
  have hV'_V : V' ⊆ V := subset_closure.trans hV'sub
  have hδ : 0 < δ := hS.2.2.1
  have hR : 1 < R := hS.2.2.2.1
  have hR3 : R < 3 := hS.2.2.2.2.1
  let U_z : GenerationParam k → GenerationStage (n + 2) := fun p => ft13ZeroLift P (S p).1
  let D : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ := fun p => ft12DefectOf (U_z p)
  let R₁ : ℝ := (1 + R) / 2
  let δ₁ : ℝ := δ / (4 * R₁ ^ 2)
  have hR₁ : 1 < R₁ := by dsimp [R₁]; linarith
  have hR₁_lt : R₁ < R := by dsimp [R₁]; linarith
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  let R₂ : ℝ := (1 + R₁) / 2
  let δ₂ : ℝ := δ₁ / 2
  have hR₂ : 1 < R₂ := by dsimp [R₂]; linarith
  have hR₂_lt : R₂ < R₁ := by dsimp [R₂]; linarith
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hδ₂_lt : δ₂ < δ₁ := by dsimp [δ₂]; linarith
  let s_rep : ℝ := (1 + R₂) / 2
  let r_t : ℝ := (1 + s_rep) / 2
  have hr_t1 : 1 < r_t := by dsimp [r_t, s_rep]; linarith
  have hr_s : r_t < s_rep := by dsimp [r_t, s_rep]; linarith
  have hs_R₂ : s_rep < R₂ := by dsimp [s_rep]; linarith
  have hr_t0 : 0 < r_t := zero_lt_one.trans hr_t1
  have hr_t_lt_R : r_t < R := (hr_s.trans hs_R₂).trans (hR₂_lt.trans hR₁_lt)
  have hbox_sub : ∀ i j l, p59ClosedTripleBox δ₁ R₁ i j l ⊆
      supplementTubeOverlap δ R l i ∩ supplementTubeOverlap δ R l j ∩
        (k5Transition l i) ⁻¹' (supplementTubeOverlap δ R i j) :=
    fun i j l => p59_closedTripleBox_subset_targetTriple hδ hR i j l
  have htri_sub : ∀ i j l, ft13TripleTube δ₁ R₁ i j l ⊆
      supplementTubeOverlap δ R l i ∩ supplementTubeOverlap δ R l j ∩
        (k5Transition l i) ⁻¹' (supplementTubeOverlap δ R i j) :=
    fun i j l => (p59_tripleTube_subset_closedBox i j l).trans (hbox_sub i j l)
  -- Joint holomorphicity of `U_z.point` and `D` on `V ×ˢ ft13TripleTube δ₁ R₁`
  have hprev_fin : ∀ p ∈ V, IsFiniteContactStage (S p).1 := fun p hp => (hS.2.2.2.2.2.2.2.2.1 p hp).1.1.2.1
  have hprev_ov : ∀ p ∈ V, ∀ i j, supplementTubeOverlap δ R i j ⊆ (S p).1.overlap i j :=
    fun p hp => (hS.2.2.2.2.2.2.2.2.2.2.1 p hp).2
  have hprev_ind : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S p).1.overlap i j, ∀ q,
      (S p).1.point i j z q = generationPointFromLog (n + 1) ((S p).1.logCoeff i j) i j z q :=
    fun p hp => (hS.2.2.2.2.2.2.2.2.1 p hp).1.1.2.2.1
  have hprev_cg : ∀ p ∈ V, ∀ i j m, (S p).1.logCoeff i j m ∈ k5CubicGauge ((S p).1.overlap j i) :=
    fun p hp => (hS.2.2.2.2.2.2.2.2.1 p hp).1.1.2.2.2
  obtain ⟨hUz_pt_diff, hD_diff_fn⟩ := hHolo.2.2.2.2.2.2.1 hP.1 hV hδ hR hprev_fin hprev_ov hprev_ind
    hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD_diff₁ : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => D v.1 i j l v.2)
      (V ×ˢ ft13TripleTube δ₁ R₁ i j l) := hD_diff_fn hδ₁ hR₁ htri_sub
  -- Uniform bound `M_all` on `closure V' ×ˢ p59ClosedTripleBox δ₂ R₂` via Card A2 (2)
  have hbd_each : ∀ i j l : K5Chart, ∃ M : ℝ, 0 ≤ M ∧
      ∀ p ∈ closure V', ∀ w ∈ p59ClosedTripleBox δ₂ R₂ i j l, ‖D p i j l w‖ ≤ M := fun i j l =>
    hHolo.2.1 hVc (p59_closedTripleBox_compact hδ₂ i j l)
      (Set.prod_mono hV'sub (p59_closedBox_subset_tripleTube hδ₂_lt hR₂ hR₂_lt i j l))
      (hD_diff₁ i j l).continuousOn
  let M_all : ℝ := ∑ i : K5Chart, ∑ j : K5Chart, ∑ l : K5Chart, Classical.choose (hbd_each i j l)
  have hM_nn : 0 ≤ M_all :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun l _ => (Classical.choose_spec (hbd_each i j l)).1
  have hD_bd : ∀ p ∈ V', ∀ i j l, ∀ w ∈ ft13TripleTube δ₂ R₂ i j l, ‖D p i j l w‖ ≤ M_all := by
    intro p hp i j l w hw
    have h1 : ‖D p i j l w‖ ≤ Classical.choose (hbd_each i j l) :=
      (Classical.choose_spec (hbd_each i j l)).2 p (subset_closure hp) w
        (p59_tripleTube_subset_closedBox i j l hw)
    have h2 : Classical.choose (hbd_each i j l) ≤
        ∑ l' : K5Chart, Classical.choose (hbd_each i j l') :=
      Finset.single_le_sum (fun l' _ => (Classical.choose_spec (hbd_each i j l')).1) (Finset.mem_univ l)
    have h3 : (∑ l' : K5Chart, Classical.choose (hbd_each i j l')) ≤
        ∑ j' : K5Chart, ∑ l' : K5Chart, Classical.choose (hbd_each i j' l') :=
      Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun l' _ =>
        (Classical.choose_spec (hbd_each i j' l')).1) (Finset.mem_univ j)
    have h4 : (∑ j' : K5Chart, ∑ l' : K5Chart, Classical.choose (hbd_each i j' l')) ≤ M_all :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ =>
        Finset.sum_nonneg fun l' _ => (Classical.choose_spec (hbd_each i' j' l')).1) (Finset.mem_univ i)
    exact h1.trans (h2.trans (h3.trans h4))
  have hD_diff₂ : ∀ i j l, DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => D v.1 i j l v.2)
      (V' ×ˢ ft13TripleTube δ₂ R₂ i j l) := fun i j l =>
    (hD_diff₁ i j l).mono (Set.prod_mono hV'_V
      ((p59_tripleTube_subset_closedBox i j l).trans
        (p59_closedBox_subset_tripleTube hδ₂_lt hR₂ hR₂_lt i j l)))
  -- Fiberwise K5 cocycle and cubic gauge on `ft13TripleTube δ₂ R₂`
  have htri_sub₂ : ∀ i j l, ft13TripleTube δ₂ R₂ i j l ⊆
      supplementTubeOverlap δ R l i ∩ supplementTubeOverlap δ R l j ∩
        (k5Transition l i) ⁻¹' (supplementTubeOverlap δ R i j) := fun i j l =>
    ((p59_tripleTube_subset_closedBox i j l).trans
      (p59_closedBox_subset_tripleTube hδ₂_lt hR₂ hR₂_lt i j l)).trans (htri_sub i j l)
  have hD_coc : ∀ p ∈ V', ft13IsK5CocycleOn δ₂ R₂ (D p) := by
    intro p hp i j l m z _ _ hz_im t1 t2 t3 _
    let y := k5Transition i m z
    have hW1 := htri_sub₂ j l m t1
    have hW2 := htri_sub₂ i l m t2
    have hW3 := htri_sub₂ i j m t3
    have hback_im : k5Transition m i y = z := (hCoc.2.1 i m z hz_im).2
    have hz_Sij : z ∈ supplementTubeOverlap δ R i j := hback_im ▸ hW3.2
    have hz_Sil : z ∈ supplementTubeOverlap δ R i l := hback_im ▸ hW2.2
    have hz_Sim : z ∈ supplementTubeOverlap δ R i m := hback_im ▸ p59_s1_ov_swap hW3.1.1
    have hmj : k5Transition m j y = k5Transition i j z := (hCoc.2.2.1 i m j z hz_im hW1.1.1.2.1).2.1
    have hml : k5Transition m l y = k5Transition i l z := (hCoc.2.2.1 i m l z hz_im hW2.1.2.2.1).2.1
    have hy_Sjl : k5Transition i j z ∈ supplementTubeOverlap δ R j l := hmj ▸ hW1.2
    have hy_Sjm : k5Transition i j z ∈ supplementTubeOverlap δ R j m := hmj ▸ p59_s1_ov_swap hW1.1.1
    have hw_Slm : k5Transition i l z ∈ supplementTubeOverlap δ R l m := hml ▸ p59_s1_ov_swap hW2.1.2
    exact hZBase.2.2.2.2.2.2.2 hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp))
      (hprev_cg p (hV'_V hp)) (hprev_ov p (hV'_V hp)) i j l m hz_Sij hz_Sil hz_Sim hy_Sjl hy_Sjm hw_Slm
  have hD_cg : ∀ p ∈ V', ∀ i j l, D p i j l ∈ k5CubicGauge (ft13TripleTube δ₂ R₂ i j l) := by
    intro p hp i j l
    have hprop := hZCub hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp))
      (hprev_cg p (hV'_V hp)) (hprev_ov p (hV'_V hp)) i j l
    exact p59_s1_cubicGauge_mono
      (by
        rw [isOpen_iff_mem_nhds]
        intro w hw
        have h1 := (p59_s1_ov_open δ R l i).mem_nhds hw.1.1
        have h2 := (p59_s1_ov_open δ R l j).mem_nhds hw.1.2
        have h3 := (hCon.1 l i w hw.1.1.2.1).1.continuousAt.preimage_mem_nhds
          ((p59_s1_ov_open δ R i j).mem_nhds hw.2)
        exact Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem h1 h2) h3) fun _ h => h)
      (hRepOp.2.1 δ₂ R₂ i j l) (htri_sub₂ i j l) hprop.1
  -- Apply Card A2 clause (4): uniform `δ''` and jointly holomorphic `b p := P.repair (D p)`!
  obtain ⟨δ'', hδ'', _, hb_joint_diff, hb_fib⟩ :=
    hHolo.2.2.2.1 hP hV' hr_t1 hr_s hs_R₂ hδ₂ hM_nn hD_diff₂ hD_bd hD_coc
  have hb_props := hb_fib hD_cg
  let δ_t : ℝ := min δ δ''
  have hδ_t : 0 < δ_t := lt_min hδ hδ''
  have hδ_le : δ_t ≤ δ := min_le_left _ _
  have hδ_le'' : δ_t ≤ δ'' := min_le_right _ _
  let b : GenerationParam k → K5Chart → K5Chart → P9Pt → ℂ := fun p => P.repair (D p)
  let tr : GenerationParam k → GenerationStage (n + 2) := fun p =>
    { sec5RepairFromCochain (n + 1) P (U_z p) (b p) with
      chart := fun _ => k5Tube δ_t r_t
      overlap := supplementTubeOverlap δ_t r_t }
  have hS_sub0 : ∀ i j, supplementTubeOverlap δ_t r_t i j ⊆ supplementTubeOverlap δ R i j :=
    fun i j => p59_s1_ov_mono hδ_le hr_t_lt_R.le i j
  have hS_sub_ov'' : ∀ i j, supplementTubeOverlap δ_t r_t i j ⊆ ft13OverlapTube δ'' r_t i j := fun i j =>
    (hRepOp.2.2.2.1 hr_t1 i j).trans (hRepOp.2.2.1 hδ_le'' hr_t0 le_rfl i j)
  -- Fiberwise contact stage, independent points, body, cubic gauge, Sec5StepRepair
  have htr_fin : ∀ p ∈ V', IsFiniteContactStage (tr p) := by
    intro p hp
    obtain ⟨hU_hol, _, hU_body, _, _, hU_triple⟩ :=
      hZBase.2.2.2.2.2.2.1 hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp))
        (hprev_cg p (hV'_V hp)) (hprev_ov p (hV'_V hp))
    obtain ⟨hb_ana, _, hb_coc⟩ := hb_props p hp
    refine hGlue.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1)
      (hGlue.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1))
      (hGlue.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1))
      P (U_z p) (b p) δ_t r_t hδ_t hr_t1
      (fun i j d m => (hU_hol i j d m).mono (hS_sub0 i j))
      (fun i x _ d => by simp [U_z, ft13ZeroLift])
      (fun i j x hx => hU_body i j x (hS_sub0 i j hx))
      (fun i j x hx => hb_ana i j _ (hS_sub_ov'' j i (p59_s1_ov_swap hx)))
      (fun i j l x hx_ij hx_il hx_jl => hb_coc i j l x
        (hS_sub_ov'' i j hx_ij) (hS_sub_ov'' i l hx_il) (hS_sub_ov'' j l hx_jl))
      (fun i j l x hx_ij hx_il hx_jl =>
        ⟨hU_triple i j l x (hS_sub0 i j hx_ij) (hS_sub0 i l hx_il) (hS_sub0 j l hx_jl),
         hZCon hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp)) (hprev_cg p (hV'_V hp))
           (hprev_ov p (hV'_V hp)) i j l (hS_sub0 i j hx_ij) (hS_sub0 i l hx_il) (hS_sub0 j l hx_jl)⟩)
  have htr_ind : ∀ p ∈ V', ∀ i j, P.independent i j → ∀ z ∈ (tr p).overlap i j, ∀ q,
      (tr p).point i j z q = generationPointFromLog (n + 2) ((tr p).logCoeff i j) i j z q := by
    intro p hp i j hij z hz q
    obtain ⟨_, _, _, _, hU_ind, _⟩ :=
      hZBase.2.2.2.2.2.2.1 hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp))
        (hprev_cg p (hV'_V hp)) (hprev_ov p (hV'_V hp))
    have hlog0 : (U_z p).logCoeff i j (n + 2) = fun _ => 0 := by
      funext w; simp [U_z, ft13ZeroLift, ft13ZeroLog]
    have hpt := hGlue.2.2.2.2.1 (n + 1) P (U_z p) (b p) i j hij z (p59_s1_ov_open δ_t r_t j i)
      (p59_s1_ov_swap hz) (by rw [hlog0]; exact differentiableAt_const 0)
      ((hb_props p hp).1 i j _ (hS_sub_ov'' j i (p59_s1_ov_swap hz))).differentiableAt
      (funext fun d => hU_ind i j hij z (hS_sub0 i j hz) d)
    exact congrFun hpt q
  have htr_body : ∀ p ∈ V', ∀ i j, ∀ z ∈ (tr p).overlap i j,
      (fun q => residue (n + 2) ((tr p).point i j z q)) = k5Transition i j z := by
    intro p hp i j z hz
    obtain ⟨_, _, hU_body, _, _, _⟩ :=
      hZBase.2.2.2.2.2.2.1 hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp))
        (hprev_cg p (hV'_V hp)) (hprev_ov p (hV'_V hp))
    funext d
    change residue (n + 2) ((U_z p).point i j z d +
      p81ContactVector (b p i j) (k5Transition i j z) d • highestGenerator (n + 1)) = k5Transition i j z d
    rw [map_add, Algebra.smul_def, map_mul, highestGenerator, map_pow, residue_parameter,
      zero_pow (Nat.succ_ne_zero (n + 1)), mul_zero, add_zero]
    exact congrFun (hU_body i j z (hS_sub0 i j hz)) d
  have hb_cg_S : ∀ p ∈ V', ∀ i j, b p i j ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i) :=
    fun p hp i j => p59_s1_cubicGauge_mono (by
      have hkt : IsOpen (k5Tube δ'' r_t) := by
        have hlt : ∀ (d : Fin 5) (c : ℝ), IsOpen {x : P9Pt | ‖x d‖ < c} :=
          fun d c => isOpen_lt (continuous_apply d).norm continuous_const
        exact (hlt 0 δ'').inter ((hlt 1 δ'').inter ((hlt 3 δ'').inter ((hlt 2 r_t).inter (hlt 4 r_t))))
      have hov : IsOpen {z : P9Pt | (z 2, z 4) ∈ p1p1Overlap r_t j.swap i.swap} := by
        have fac : ∀ (d : Fin 5) (cut : Prop),
            IsOpen {z : P9Pt | ‖z d‖ < r_t ∧ (cut → r_t⁻¹ < ‖z d‖)} := fun d cut => by
          by_cases h : cut
          · have heq : {z : P9Pt | ‖z d‖ < r_t ∧ (cut → r_t⁻¹ < ‖z d‖)} =
                {z : P9Pt | ‖z d‖ < r_t} ∩ {z : P9Pt | r_t⁻¹ < ‖z d‖} := by ext z; simp [h]
            rw [heq]
            exact (isOpen_lt (continuous_apply d).norm continuous_const).inter
              (isOpen_lt continuous_const (continuous_apply d).norm)
          · have heq : {z : P9Pt | ‖z d‖ < r_t ∧ (cut → r_t⁻¹ < ‖z d‖)} =
                {z : P9Pt | ‖z d‖ < r_t} := by ext z; simp [h]
            rw [heq]; exact isOpen_lt (continuous_apply d).norm continuous_const
        exact (fac 2 (j.swap.1 ≠ i.swap.1)).inter (fac 4 (j.swap.2 ≠ i.swap.2))
      exact hkt.inter hov)
      (p59_s1_ov_open δ_t r_t j i) (hS_sub_ov'' j i) ((hb_props p hp).2.1 i j)
  have htr_cg : ∀ p ∈ V', ∀ i j m, (tr p).logCoeff i j m ∈ k5CubicGauge ((tr p).overlap j i) := by
    intro p hp i j m
    obtain ⟨_, _, hadd, _, _, _, _, _, _, hcongr, _, _⟩ :=
      hIdCalc 5 k5NormalIdx (supplementTubeOverlap δ_t r_t j i) (p59_s1_ov_open δ_t r_t j i)
    have hzero_cg : (0 : P9Pt → ℂ) ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i) :=
      p59_s1_zero_cubicGauge (p59_s1_ov_open δ_t r_t j i)
    by_cases hm : m ≤ n + 1
    · have hprev_S : (S p).1.logCoeff i j m ∈ k5CubicGauge (supplementTubeOverlap δ_t r_t j i) :=
        p59_s1_cubicGauge_mono ((hprev_fin p (hV'_V hp)).2.1 j i).1 (p59_s1_ov_open δ_t r_t j i)
          ((hS_sub0 j i).trans (hprev_ov p (hV'_V hp) j i)) (hprev_cg p (hV'_V hp) i j m)
      refine hcongr 3 _ _ hprev_S fun w _ => ?_
      exact ((hGlue.2.2.2.1 (n + 1) P (U_z p) (b p) i j w m hm).trans
        (by simp [U_z, ft13ZeroLift, ft13ZeroLog, hm])).symm
    · by_cases htop : P.independent i j ∧ m = n + 2
      · refine hcongr 3 _ _ (hadd 3 _ _ hzero_cg (hb_cg_S p hp i j)).2 fun w _ => ?_
        simp [tr, sec5RepairFromCochain, htop, U_z, ft13ZeroLift, ft13ZeroLog]
      · refine hcongr 3 _ _ hzero_cg fun w _ => ?_
        simp [tr, sec5RepairFromCochain, htop, U_z, ft13ZeroLift, ft13ZeroLog, hm]
  -- Joint `(p, z)`-differentiability of `tr.logCoeff` and `tr.point`
  have htr_log_diff : ∀ i j m, m ≤ n + 2 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (tr v.1).logCoeff i j m v.2)
        (V' ×ˢ supplementTubeOverlap δ_t r_t j i) := by
    intro i j m _
    by_cases hm : m ≤ n + 1
    · have heq : EqOn (fun v : GenerationParam k × P9Pt => (tr v.1).logCoeff i j m v.2)
          (fun v => (S v.1).1.logCoeff i j m v.2) (V' ×ˢ supplementTubeOverlap δ_t r_t j i) :=
        fun v _ => (hGlue.2.2.2.1 (n + 1) P (U_z v.1) (b v.1) i j v.2 m hm).trans
          (by simp [U_z, ft13ZeroLift, ft13ZeroLog, hm])
      exact ((hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j m hm).mono
        (Set.prod_mono hV'_V (hS_sub0 j i))).congr heq
    · by_cases htop : P.independent i j ∧ m = n + 2
      · have heq : EqOn (fun v : GenerationParam k × P9Pt => (tr v.1).logCoeff i j m v.2)
            (fun v => -(b v.1 i j v.2)) (V' ×ˢ supplementTubeOverlap δ_t r_t j i) :=
          fun v _ => by simp [tr, sec5RepairFromCochain, htop, U_z, ft13ZeroLift, ft13ZeroLog]
        exact (((hb_joint_diff i j).mono (Set.prod_mono Subset.rfl (hS_sub_ov'' j i))).neg).congr heq
      · have heq : EqOn (fun v : GenerationParam k × P9Pt => (tr v.1).logCoeff i j m v.2)
            (fun _ => 0) (V' ×ˢ supplementTubeOverlap δ_t r_t j i) :=
          fun v _ => by simp [tr, sec5RepairFromCochain, htop, U_z, ft13ZeroLift, ft13ZeroLog, hm]
        exact (differentiableOn_const (0 : ℂ)).congr heq
  have htr_pt_diff : ∀ i j q l, l ≤ n + 2 →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff (n + 2) ((tr v.1).point i j v.2 q) l)
        (V' ×ˢ supplementTubeOverlap δ_t r_t i j) := by
    intro i j q l hl
    have hrew : (fun v : GenerationParam k × P9Pt => jetCoeff (n + 2) ((tr v.1).point i j v.2 q) l) =
        fun v => jetCoeff (n + 2) ((U_z v.1).point i j v.2 q) l +
          (if l = n + 2 then p81ContactVector (b v.1 i j) (k5Transition i j v.2) q else 0) :=
      funext fun v => by
        change jetCoeff (n + 2) ((U_z v.1).point i j v.2 q +
          p81ContactVector (b v.1 i j) (k5Transition i j v.2) q • highestGenerator (n + 1)) l = _
        rw [(hJBasic (n + 2)).1, (hJBasic (n + 2)).2.1, highestGenerator,
          (hJBasic (n + 2)).2.2.2.2.1 (n + 2) l le_rfl]
        split_ifs <;> ring
    rw [hrew]
    refine ((hUz_pt_diff i j q l hl).mono (Set.prod_mono hV'_V (hS_sub0 i j))).add ?_
    by_cases hln : l = n + 2
    · simp only [hln, ↓reduceIte]
      have hvec_d := p59_s1_contactVector_joint_diff (f := fun p w => P.repair (D p) i j w)
        hV' (p59_s1_ov_open δ_t r_t j i)
        ((hb_joint_diff i j).mono (Set.prod_mono Subset.rfl (hS_sub_ov'' j i))) q
      exact hvec_d.comp (differentiableOn_fst.prodMk
        ((p59_s1_k5Transition_diff i j).comp differentiableOn_snd fun _ hv => hv.2.2.1))
        fun v hv => ⟨hv.1, p59_s1_ov_swap hv.2⟩
    · simp only [hln, ↓reduceIte]; exact differentiableOn_const 0
  -- Package all outputs!
  refine ⟨δ_t, r_t, U_z, tr, D, hδ_t, hδ_le, hr_t1, hr_t_lt_R.le, hr_t_lt_R.trans hR3,
    ⟨hδ_t, hr_t1, fun _ _ => ⟨rfl, rfl⟩, htr_fin, htr_ind, htr_cg, htr_body, htr_log_diff, htr_pt_diff⟩,
    fun p _ i j _ z _ t ht => (hGlue.2.2.2.1 (n + 1) P (U_z p) (b p) i j z t ht).trans
      (by simp [U_z, ft13ZeroLift, ft13ZeroLog, ht]), ?_, ?_⟩
  · intro p hp i j
    obtain ⟨hU_hol, _, hU_body, _, _, _⟩ :=
      hZBase.2.2.2.2.2.2.1 hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp))
        (hprev_cg p (hV'_V hp)) (hprev_ov p (hV'_V hp))
    exact ⟨fun q l => (hU_hol i j q l).mono (hS_sub0 i j), fun z hz => hU_body i j z (hS_sub0 i j hz)⟩
  intro p hp
  obtain ⟨_, _, _, hU_inv, hU_ind, _⟩ :=
    hZBase.2.2.2.2.2.2.1 hP.1 (hprev_fin p (hV'_V hp)) (hprev_ind p (hV'_V hp))
      (hprev_cg p (hV'_V hp)) (hprev_ov p (hV'_V hp))
  have hS_sub_prev : ∀ i j, supplementTubeOverlap δ_t r_t i j ⊆ (S p).1.overlap i j :=
    fun i j => (hS_sub0 i j).trans (hprev_ov p (hV'_V hp) i j)
  refine ⟨⟨hS_sub_prev,
    fun i j _ z _ => ⟨fun _ => by simp [U_z, ft13ZeroLift, ft13ZeroLog],
      fun m hm => by simp [U_z, ft13ZeroLift, ft13ZeroLog, hm]⟩,
    fun h => absurd h (Nat.succ_ne_zero n),
    fun i j hij z hz q => hU_ind i j hij z (hS_sub0 i j hz) q,
    fun i j z hz q => hU_inv i j z (hS_sub0 i j hz) q,
    fun i j l x _ hx_il _ => by
      change D p i j l (k5Transition i l x) = _
      unfold D ft12DefectOf
      rw [(hCoc.2.1 i l x hx_il.2.1).2]⟩,
    htr_fin p hp, fun _ _ => Subset.rfl, hb_cg_S p hp,
    fun i j l z hz_ij hz_il hz_jl => (hb_props p hp).2.2 i j l z
      (hS_sub_ov'' i j hz_ij) (hS_sub_ov'' i l hz_il) (hS_sub_ov'' j l hz_jl),
    fun i j hij z _ => ⟨by simp [tr, sec5RepairFromCochain, hij, b],
      fun t ht => (hGlue.2.2.2.1 (n + 1) P (U_z p) (b p) i j z t ht).trans
        (by simp [U_z, ft13ZeroLift, ft13ZeroLog, ht])⟩,
    htr_ind p hp, fun _ => Subset.rfl, hS_sub_prev,
    fun i => (p59_s1_tube_mono hδ_le hr_t_lt_R.le).trans ((hS.2.2.2.2.2.2.2.2.2.2.1 p (hV'_V hp)).1 i),
    fun h => absurd h (Nat.succ_ne_zero n)⟩

@[expose] public section

theorem S_5_9_fixed_rule_s1_step_v1_v1
    (h_dom : T_3_1_cech_domain_geometry)
    (h_real : T_3_1_cech_family_realize)
    (h_divser : T_3_1_normal_division_series)
    (h_crad : T_3_1_residue_contour_family_radius)
    (h_resindep : T_3_1_residue_contour_rep_independent)
    (h_rescorr : T_3_1_residue_correspondence)
    (h_ressupp : T_3_1_residue_encoder_supported)
    (h_resfact : T_3_1_residue_factorial_iff_exp)
    (h_listarr : T_3_1_residue_family_lists_iff_arrays)
    (h_vec : T_5_1_contact_cech_differential_vectors)
    (h_holo : T_5_9_family_holo_tools_v1)
    (h_dualexp : T_5_derived_dual_exp_transfer)
    (h_dualfam : T_5_derived_dual_family)
    (h_dualsupp : T_5_derived_dual_support)
    (h_coc : T_5_flat_charts_cocycle)
    (h_con : T_5_flat_charts_contact)
    (h_glue : T_5_ft13_repair_gluing_v1)
    (h_repop : T_5_ft13_repair_op_v1)
    (h_zbase : T_5_ft13_zero_lift_base_v1)
    (h_zcon : T_5_ft13_zero_lift_contact_v1)
    (h_zcub : T_5_ft13_zero_lift_cubic_v1)
    (h_idcalc : T_5_ideal_calculus)
    (h_idpull : T_5_ideal_pullback)
    (h_jbasic : T_5_jet_coeff_basic)
    (h_jtrunc : T_6_jet_coeff_trunc_formula)
    (h_osg : T_holo_osgood) :
    T_5_9_fixed_rule_s1_step_v1 := by
  have : P59S1Ctx := ⟨h_holo, h_dom, h_real, h_divser, h_crad, h_listarr, h_vec, h_dualfam, h_coc, h_con, h_glue, h_repop, h_zbase, h_zcon, h_zcub, h_resindep, h_rescorr, h_ressupp, h_resfact, h_dualexp, h_dualsupp, h_idcalc, h_idpull, h_jbasic, h_jtrunc, h_osg⟩
  intro k N P a V V' δ R rPt rDir η S hP hIn hV' hVc hV'sub hS
  cases N with
  | zero =>
    obtain ⟨δ_t, r_t, zL, tr, D_t, hδ_t, hδ_le, hr_t, hr_le, hr3, hcon, hlog, h0, hzl, hrep⟩ :=
      p59_s1_step_zero hP hIn hV' hV'sub hS
    exact ⟨δ_t, r_t, zL, tr, D_t, hδ_t, hδ_le, hr_t, hr_le, hr3, hcon, hlog, fun _ => h0, hzl, hrep⟩
  | succ n =>
    obtain ⟨δ_t, r_t, zL, tr, D_t, hδ_t, hδ_le, hr_t, hr_le, hr3, hcon, hlog, hzl, hrep⟩ :=
      p59_s1_step_succ hP hV' hVc hV'sub hS
    exact ⟨δ_t, r_t, zL, tr, D_t, hδ_t, hδ_le, hr_t, hr_le, hr3, hcon, hlog,
      fun h => absurd h (Nat.succ_ne_zero n), hzl, hrep⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
