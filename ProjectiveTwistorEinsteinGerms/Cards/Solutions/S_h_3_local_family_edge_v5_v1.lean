module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_family_edge_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_standard_moving_uniform_v1
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/- The inverse-function and conic-window estimates below are the local
arguments of S_h_4b2b_universal_intertwiner_uniform_v1_v1. They are repeated
here as private lemmas since we need to apply them on the *output* domains
of the intertwiner construction, without changing its representatives. -/

private lemma h3edge_analyticAt_prod {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have heq : (fun y => (f y, g y)) =
      fun y => ContinuousLinearMap.inl ℂ F G (f y) + ContinuousLinearMap.inr ℂ F G (g y) :=
    funext fun y => Prod.ext (add_zero _).symm (zero_add _).symm
  rw [heq]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h3edge_isOpen_h3Tube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma h3edge_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h3edge_isOpen_opModDom {V : Set H3ModQ} (hOV : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hOV.preimage (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h3edge_isConic_opModDom (V : Set H3ModQ) :
    ∀ pt ∈ {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0},
      pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈
        {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  fun _ h => ⟨h.2, fun _ hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩

/-- Restriction of `opModIsAnalytic` to an open conic subset. -/
private lemma h3edge_opMod_restr {d : ℤ} {W U : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOU : IsOpen U) (hCU : ∀ pt ∈ U, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ U)
    (hUW : U ⊆ W) (hv : opModIsAnalytic d W v) : opModIsAnalytic d U v := by
  have hsub : opModToH3Set U ⊆ opModToH3Set W := fun _ h => hUW h
  have hOS : IsOpen (opModToH3Set U) :=
    hOU.preimage (((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd)
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hUW hpt),
    ⟨hOS, fun _ h c hc => (hCU _ h).2 c hc, fun _ h => (hCU _ h).1,
     fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub hqt) c hc⟩,
     fun K hK hKs => hv.2.2.2.2.2 K hK (hKs.trans hsub)⟩⟩

/-- Local right inverse for a holomorphic map `F : E_μ × X → E_μ × X` having a holomorphic left
inverse `G` on finite-dimensional `E_μ × X`. -/
private lemma h3edge_local_right_inv_gen {E X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {U_F U_G : Set (E × X)} {F G : E × X → E × X} {x0 : E × X}
    (hOUF : IsOpen U_F) (hOUG : IsOpen U_G) (hx0 : x0 ∈ U_F)
    (hF : AnalyticOnNhd ℂ F U_F) (hG : AnalyticOnNhd ℂ G U_G)
    (hMaps : Set.MapsTo F U_F U_G) (hLeft : ∀ x ∈ U_F, G (F x) = x) :
    ∃ N : Set (E × X), IsOpen N ∧ F x0 ∈ N ∧ N ⊆ U_G ∧
      ∀ y ∈ N, G y ∈ U_F ∧ F (G y) = y := by
  have hFa : HasStrictFDerivAt F (fderiv ℂ F x0) x0 := (hF x0 hx0).hasStrictFDerivAt
  have hGa : HasFDerivAt G (fderiv ℂ G (F x0)) (F x0) :=
    (hG (F x0) (hMaps hx0)).differentiableAt.hasFDerivAt
  have hEv : G ∘ F =ᶠ[𝓝 x0] id :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U_F, hOUF.mem_nhds hx0, fun x hx => hLeft x hx⟩
  have hComp : (fderiv ℂ G (F x0)).comp (fderiv ℂ F x0) = ContinuousLinearMap.id ℂ (E × X) :=
    (hGa.comp x0 hFa.hasFDerivAt).unique ((hasFDerivAt_id x0).congr_of_eventuallyEq hEv)
  have hLeftL : ∀ v : E × X, fderiv ℂ G (F x0) (fderiv ℂ F x0 v) = v := fun v =>
    congrArg (fun L : (E × X) →L[ℂ] (E × X) => L v) hComp
  have hInj : Function.Injective (fderiv ℂ F x0).toLinearMap := fun a b hab => by
    change fderiv ℂ F x0 a = fderiv ℂ F x0 b at hab
    have := congrArg (fderiv ℂ G (F x0)) hab; rwa [hLeftL, hLeftL] at this
  have hSurj : Function.Surjective (fderiv ℂ F x0).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hInj
  have hRightL : ∀ w : E × X, fderiv ℂ F x0 (fderiv ℂ G (F x0) w) = w := fun w => by
    obtain ⟨v, rfl⟩ := hSurj w; exact congrArg (fderiv ℂ F x0) (hLeftL v)
  let eL : (E × X) ≃L[ℂ] (E × X) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℂ F x0) (fderiv ℂ G (F x0)) hLeftL hRightL
  have : CompleteSpace (E × X) := FiniteDimensional.complete ℂ (E × X)
  have hFa' : HasStrictFDerivAt F (eL : (E × X) →L[ℂ] (E × X)) x0 := hFa
  let chart := hFa'.toOpenPartialHomeomorph F
  have hx0_src : x0 ∈ chart.source := hFa'.mem_toOpenPartialHomeomorph_source
  have hFx0_tgt : F x0 ∈ chart.target := by
    rw [← hFa'.toOpenPartialHomeomorph_coe]; exact chart.map_source hx0_src
  have hsymm_Fx0 : chart.symm (F x0) = x0 := by
    rw [← hFa'.toOpenPartialHomeomorph_coe]; exact chart.left_inv hx0_src
  have hOpen1 : IsOpen (chart.target ∩ chart.symm ⁻¹' U_F) :=
    chart.continuousOn_symm.isOpen_inter_preimage chart.open_target hOUF
  refine ⟨(chart.target ∩ chart.symm ⁻¹' U_F) ∩ U_G, hOpen1.inter hOUG,
    ⟨⟨hFx0_tgt, by show chart.symm (F x0) ∈ U_F; rw [hsymm_Fx0]; exact hx0⟩, hMaps hx0⟩,
    Set.inter_subset_right, fun y hy => ?_⟩
  have hFsym : F (chart.symm y) = y := by
    rw [← hFa'.toOpenPartialHomeomorph_coe]; exact chart.right_inv hy.1.1
  have hGeq : G y = chart.symm y := by
    conv_lhs => rw [← hFsym]
    exact hLeft _ hy.1.2
  rw [hGeq]; exact ⟨hy.1.2, hFsym⟩

/-- Shrink a conic coordinate tube around `(μ0, (![0, q0 0, q0 1], ![1, 0, 0]))` so a jointly
continuous `p`-homogeneous map `F` sends the entire conic tube into a conic open target `W`. -/
private lemma h3edge_conic_tube_shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {μ0 : E} {q0 : H3ModQ}
    {F : E × F1PhasePt → F1PhasePt} {W : Set F1PhasePt}
    (hOΩ : IsOpen Ω) (hOV : IsOpen V) (hμ0 : μ0 ∈ Ω) (hq0 : q0 ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hOW : IsOpen W) (hCW : f1IsConic W)
    (hCont : ContinuousAt F (μ0, (![0, q0 0, q0 1], ![1, 0, 0])))
    (hHom : ∀ μ ∈ Ω, ∀ pt ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 →
      F (μ, (pt.1, c • pt.2)) = ((F (μ, pt)).1, c • (F (μ, pt)).2))
    (hAt0 : F (μ0, (![0, q0 0, q0 1], ![1, 0, 0])) ∈ W) :
    ∃ (Ω' : Set E) (ρ : ℝ), IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < ρ ∧ ρ ≤ rZ ∧ ρ ≤ rTh ∧
      Metric.ball q0 ρ ⊆ V ∧
      ∀ μ ∈ Ω', Set.MapsTo (fun pt => F (μ, pt)) (h3Tube (Metric.ball q0 ρ) ρ ρ) W := by
  set pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  have hN1 : Ω ×ˢ Metric.ball pt0 1 ∈ 𝓝 (μ0, pt0) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (hOΩ.mem_nhds hμ0)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨δ, hδ_p, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hN1 (hCont.preimage_mem_nhds (hOW.mem_nhds hAt0)))
  obtain ⟨ρV, hρV_p, hρV_sub⟩ := Metric.isOpen_iff.mp hOV q0 hq0
  let ρ : ℝ := min (min δ ρV) (min rZ rTh)
  have hρ_p : 0 < ρ := lt_min (lt_min hδ_p hρV_p) (lt_min hrZ hrTh)
  have hρ_δ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_V : ρ ≤ ρV := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Z : ρ ≤ rZ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_Th : ρ ≤ rTh := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨Ω ∩ Metric.ball μ0 δ, ρ, hOΩ.inter Metric.isOpen_ball, ⟨hμ0, Metric.mem_ball_self hδ_p⟩,
    Set.inter_subset_left, hρ_p, hρ_Z, hρ_Th, (Metric.ball_subset_ball hρ_V).trans hρV_sub,
    fun μ hμ pt hpt => ?_⟩
  set pt' : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
  have hpt'_dist : dist pt' pt0 < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simpa [pt', pt0] using hpt.2.2.1.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (0 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (1 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simp [pt', pt0, inv_mul_cancel₀ hpt.1, hδ_p]
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.1.trans_le hρ_δ
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.2.trans_le hρ_δ
  have hFpt' : F (μ, pt') ∈ W :=
    (hδ_sub (Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt (Metric.mem_ball.mp hμ.2) hpt'_dist))).2
  have hpt'_mem : pt' ∈ h3Tube V rZ rTh := by
    have h1 := h3edge_isConic_h3Tube V rZ rTh pt
      ⟨hpt.1, hρV_sub (Metric.ball_subset_ball hρ_V hpt.2.1), hpt.2.2.1.trans_le hρ_Z,
        hpt.2.2.2.1.trans_le hρ_Th, hpt.2.2.2.2.trans_le hρ_Th⟩ (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
    exact h1
  have hpt_eq : pt = (pt'.1, pt.2 0 • pt'.2) :=
    Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
  dsimp only
  rw [show (μ, pt) = (μ, (pt'.1, pt.2 0 • pt'.2)) from Prod.ext rfl hpt_eq,
    hHom μ hμ.1 pt' hpt'_mem (pt.2 0) hpt.1]
  exact hCW _ hFpt' (pt.2 0) hpt.1

/-- Step 1: Local right inverses for `χ` and `Φ`, and conic extension of `ΦInv`. -/
private lemma h3edge_step1_right_inv
    {E_μ : Type} [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
    {Ω_μ : Set E_μ} {μ0 : E_μ} {V_src V_tgt : Set H3ModQ} {q0 : H3ModQ}
    {rZ_s rTh_s rZ_t rTh_t : ℝ}
    {Φ ΦInv : E_μ → F1PhasePt → F1PhasePt}
    {χ χInv : E_μ → H3ModQ → H3ModQ} {lam J : E_μ → H3ModQ → ℂ}
    (hOΩ : IsOpen Ω_μ) (hμ0 : μ0 ∈ Ω_μ)
    (hOVs : IsOpen V_src) (hOVt : IsOpen V_tgt) (hq0 : q0 ∈ V_tgt)
    (hrZs : 0 < rZ_s) (hrThs : 0 < rTh_s) (hrZt : 0 < rZ_t) (hrTht : 0 < rTh_t)
    (hΦ_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => Φ p.1 p.2) (Ω_μ ×ˢ h3Tube V_tgt rZ_t rTh_t))
    (hΦInv_ana : AnalyticOnNhd ℂ (fun p : E_μ × F1PhasePt => ΦInv p.1 p.2) (Ω_μ ×ˢ h3Tube V_src rZ_s rTh_s))
    (hχ_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χ p.1 p.2) (Ω_μ ×ˢ V_tgt))
    (hχInv_ana : AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => χInv p.1 p.2) (Ω_μ ×ˢ V_src))
    (hBase : ∀ μ ∈ Ω_μ, ∀ q ∈ V_tgt,
      χ μ q ∈ V_src ∧ χInv μ (χ μ q) = q ∧ lam μ q ≠ 0 ∧ J μ q ≠ 0 ∧
      (J μ q) ^ 2 =
        fderiv ℂ (fun w : H3ModQ => χ μ w 0) q ![1, 0] *
        fderiv ℂ (fun w : H3ModQ => χ μ w 1) q ![0, 1] -
        fderiv ℂ (fun w : H3ModQ => χ μ w 0) q ![0, 1] *
        fderiv ℂ (fun w : H3ModQ => χ μ w 1) q ![1, 0])
    (hPhase : ∀ μ ∈ Ω_μ,
      Set.MapsTo (Φ μ) (h3Tube V_tgt rZ_t rTh_t) (h3Tube V_src rZ_s rTh_s) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ΦInv μ (Φ μ pt) = pt) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
        Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
      (∀ pt ∈ h3Tube V_tgt rZ_t rTh_t, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ V_tgt, ∀ t : ℂ, t ≠ 0 →
        Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ μ q 0, χ μ q 1], ![lam μ q * t, 0, 0]))) :
    ∃ (Ω_r : Set E_μ) (ρ_r rZ_r rTh_r : ℝ),
      IsOpen Ω_r ∧ μ0 ∈ Ω_r ∧ Ω_r ⊆ Ω_μ ∧ 0 < ρ_r ∧ 0 < rZ_r ∧ 0 < rTh_r ∧
      rZ_r ≤ rZ_s ∧ rTh_r ≤ rTh_s ∧
      Metric.ball (χ μ0 q0) ρ_r ⊆ V_src ∧
      (∀ μ ∈ Ω_r, ∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, χInv μ q ∈ V_tgt ∧ χ μ (χInv μ q) = q) ∧
      (∀ μ ∈ Ω_r,
        Set.MapsTo (ΦInv μ) (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) (h3Tube V_tgt rZ_t rTh_t) ∧
        (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, Φ μ (ΦInv μ z) = z) ∧
        (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
          ΦInv μ (z.1, c • z.2) = ((ΦInv μ z).1, c • (ΦInv μ z).2)) ∧
        (∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, ∀ t : ℂ, t ≠ 0 →
          ΦInv μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χInv μ q 0, χInv μ q 1], ![(lam μ (χInv μ q))⁻¹ * t, 0, 0]))) := by
  have hOU_src : IsOpen (h3Tube V_src rZ_s rTh_s) := h3edge_isOpen_h3Tube hOVs rZ_s rTh_s
  have hOU_tgt : IsOpen (h3Tube V_tgt rZ_t rTh_t) := h3edge_isOpen_h3Tube hOVt rZ_t rTh_t
  have hCU_tgt : f1IsConic (h3Tube V_tgt rZ_t rTh_t) := h3edge_isConic_h3Tube V_tgt rZ_t rTh_t
  obtain ⟨N_χ, hONχ, hMemNχ, hNχ_sub, hNχ_inv⟩ := h3edge_local_right_inv_gen (x0 := (μ0, q0))
    (hOΩ.prod hOVt) (hOΩ.prod hOVs) ⟨hμ0, hq0⟩
    (fun p hp => h3edge_analyticAt_prod analyticAt_fst (hχ_ana p hp))
    (fun p hp => h3edge_analyticAt_prod analyticAt_fst (hχInv_ana p hp))
    (fun p hp => ⟨hp.1, (hBase p.1 hp.1 p.2 hp.2).1⟩)
    (fun p hp => Prod.ext rfl (hBase p.1 hp.1 p.2 hp.2).2.1)
  set pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  have hpt0_mem : pt0 ∈ h3Tube V_tgt rZ_t rTh_t :=
    ⟨one_ne_zero, by simpa [pt0, h3BaseQ, show (![q0 0, q0 1] : H3ModQ) = q0 from funext fun i => by fin_cases i <;> rfl] using hq0,
      by simp [pt0, hrZt], by simp [pt0, hrTht], by simp [pt0, hrTht]⟩
  obtain ⟨N_Φ, hONΦ, hMemNΦ, hNΦ_sub, hNΦ_inv⟩ := h3edge_local_right_inv_gen (x0 := (μ0, pt0))
    (hOΩ.prod hOU_tgt) (hOΩ.prod hOU_src) ⟨hμ0, hpt0_mem⟩
    (fun p hp => h3edge_analyticAt_prod analyticAt_fst (hΦ_ana p hp))
    (fun p hp => h3edge_analyticAt_prod analyticAt_fst (hΦInv_ana p hp))
    (fun p hp => ⟨hp.1, (hPhase p.1 hp.1).1 hp.2⟩)
    (fun p hp => Prod.ext rfl ((hPhase p.1 hp.1).2.1 p.2 hp.2))
  -- Build conic open neighborhood Ω_r ×ˢ h3Tube (B (χ μ0 q0) ρ_r) rZ_r rTh_r where ΦInv is right-inverse & homogeneous!
  have hΦpt0_eq : Φ μ0 pt0 = (![0, χ μ0 q0 0, χ μ0 q0 1], ![lam μ0 q0, 0, 0]) := by
    simpa [pt0] using (hPhase μ0 hμ0).2.2.2.2 q0 hq0 1 one_ne_zero
  have hlam00_ne : lam μ0 q0 ≠ 0 := (hBase μ0 hμ0 q0 hq0).2.2.1
  obtain ⟨δ_χ, hδχ_p, hδχ_sub⟩ := Metric.isOpen_iff.mp hONχ (μ0, χ μ0 q0) hMemNχ
  obtain ⟨δ_Φ, hδΦ_p, hδΦ_sub⟩ := Metric.isOpen_iff.mp hONΦ (μ0, Φ μ0 pt0) hMemNΦ
  let Ω_r : Set E_μ := Ω_μ ∩ Metric.ball μ0 (min δ_χ δ_Φ)
  let ρ_r : ℝ := min δ_χ (δ_Φ / (1 + ‖lam μ0 q0‖))
  let rZ_r : ℝ := min rZ_s δ_Φ
  let rTh_r : ℝ := min rTh_s (δ_Φ / (1 + ‖lam μ0 q0‖))
  have hOΩr : IsOpen Ω_r := hOΩ.inter Metric.isOpen_ball
  have hμ0r : μ0 ∈ Ω_r := ⟨hμ0, Metric.mem_ball_self (lt_min hδχ_p hδΦ_p)⟩
  have hΩr_sub : Ω_r ⊆ Ω_μ := Set.inter_subset_left
  have hρr_p : 0 < ρ_r := lt_min hδχ_p (div_pos hδΦ_p (by positivity))
  have hrZr_p : 0 < rZ_r := lt_min hrZs hδΦ_p
  have hrThr_p : 0 < rTh_r := lt_min hrThs (div_pos hδΦ_p (by positivity))
  have hBr_sub_Vs : Metric.ball (χ μ0 q0) ρ_r ⊆ V_src := fun q hq => by
    have hmem : (μ0, q) ∈ Metric.ball (μ0, χ μ0 q0) δ_χ := Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδχ_p ((Metric.mem_ball.mp hq).trans_le (min_le_left _ _)))
    exact (hNχ_sub (hδχ_sub hmem)).2
  have hχInv_r : ∀ μ ∈ Ω_r, ∀ q ∈ Metric.ball (χ μ0 q0) ρ_r,
      χInv μ q ∈ V_tgt ∧ χ μ (χInv μ q) = q := fun μ hμ q hq => by
    have hmem : (μ, q) ∈ N_χ := hδχ_sub (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hμ.2).trans_le (min_le_left _ _))
        ((Metric.mem_ball.mp hq).trans_le (min_le_left _ _))))
    have h := hNχ_inv (μ, q) hmem
    exact ⟨h.1.2, congrArg Prod.snd h.2⟩
  have hΦInv_r : ∀ μ ∈ Ω_r,
      Set.MapsTo (ΦInv μ) (h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r) (h3Tube V_tgt rZ_t rTh_t) ∧
      (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, Φ μ (ΦInv μ z) = z) ∧
      (∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r, ∀ c : ℂ, c ≠ 0 →
        ΦInv μ (z.1, c • z.2) = ((ΦInv μ z).1, c • (ΦInv μ z).2)) ∧
      (∀ q ∈ Metric.ball (χ μ0 q0) ρ_r, ∀ t : ℂ, t ≠ 0 →
        ΦInv μ (![0, q 0, q 1], ![t, 0, 0]) =
          (![0, χInv μ q 0, χInv μ q 1], ![(lam μ (χInv μ q))⁻¹ * t, 0, 0])) := by
    intro μ hμ
    have hCore : ∀ z ∈ h3Tube (Metric.ball (χ μ0 q0) ρ_r) rZ_r rTh_r,
        ΦInv μ z ∈ h3Tube V_tgt rZ_t rTh_t ∧ Φ μ (ΦInv μ z) = z := fun z hz => by
      set c_sc : ℂ := lam μ0 q0 / z.2 0
      have hc_ne : c_sc ≠ 0 := div_ne_zero hlam00_ne hz.1
      set w : F1PhasePt := (z.1, c_sc • z.2)
      have hw_dist : dist w (Φ μ0 pt0) < δ_Φ := by
        rw [hΦpt0_eq, Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm, pi_norm_lt_iff hδΦ_p]
          intro i; fin_cases i
          · simpa [w] using hz.2.2.1.trans_le (min_le_right _ _)
          · have hq := (pi_norm_lt_iff hρr_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2.1) (0 : Fin 2)
            have hle : ρ_r ≤ δ_Φ := (min_le_right _ _).trans
              (div_le_self hδΦ_p.le (by linarith [norm_nonneg (lam μ0 q0)]))
            simpa [w, h3BaseQ] using hq.trans_le hle
          · have hq := (pi_norm_lt_iff hρr_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2.1) (1 : Fin 2)
            have hle : ρ_r ≤ δ_Φ := (min_le_right _ _).trans
              (div_le_self hδΦ_p.le (by linarith [norm_nonneg (lam μ0 q0)]))
            simpa [w, h3BaseQ] using hq.trans_le hle
        · rw [dist_eq_norm, pi_norm_lt_iff hδΦ_p]
          have hpos : 0 < 1 + ‖lam μ0 q0‖ := by positivity
          intro i; fin_cases i
          · simp [w, c_sc, div_mul_cancel₀ _ hz.1, hδΦ_p]
          · have h1 : ‖(lam μ0 q0 / z.2 0) * z.2 1‖ = ‖lam μ0 q0‖ * ‖z.2 1 / z.2 0‖ := by
              rw [show (lam μ0 q0 / z.2 0) * z.2 1 = lam μ0 q0 * (z.2 1 / z.2 0) by ring, norm_mul]
            change ‖(lam μ0 q0 / z.2 0) * z.2 1 - 0‖ < δ_Φ
            rw [sub_zero, h1]
            have hlt : ‖z.2 1 / z.2 0‖ < δ_Φ / (1 + ‖lam μ0 q0‖) := hz.2.2.2.1.trans_le (min_le_right _ _)
            calc ‖lam μ0 q0‖ * ‖z.2 1 / z.2 0‖
                ≤ (1 + ‖lam μ0 q0‖) * ‖z.2 1 / z.2 0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ < (1 + ‖lam μ0 q0‖) * (δ_Φ / (1 + ‖lam μ0 q0‖)) := mul_lt_mul_of_pos_left hlt hpos
              _ = δ_Φ := mul_div_cancel₀ _ hpos.ne'
          · have h1 : ‖(lam μ0 q0 / z.2 0) * z.2 2‖ = ‖lam μ0 q0‖ * ‖z.2 2 / z.2 0‖ := by
              rw [show (lam μ0 q0 / z.2 0) * z.2 2 = lam μ0 q0 * (z.2 2 / z.2 0) by ring, norm_mul]
            change ‖(lam μ0 q0 / z.2 0) * z.2 2 - 0‖ < δ_Φ
            rw [sub_zero, h1]
            have hlt : ‖z.2 2 / z.2 0‖ < δ_Φ / (1 + ‖lam μ0 q0‖) := hz.2.2.2.2.trans_le (min_le_right _ _)
            calc ‖lam μ0 q0‖ * ‖z.2 2 / z.2 0‖
                ≤ (1 + ‖lam μ0 q0‖) * ‖z.2 2 / z.2 0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ < (1 + ‖lam μ0 q0‖) * (δ_Φ / (1 + ‖lam μ0 q0‖)) := mul_lt_mul_of_pos_left hlt hpos
              _ = δ_Φ := mul_div_cancel₀ _ hpos.ne'
      have hw_mem : (μ, w) ∈ N_Φ := hδΦ_sub (Metric.mem_ball.mpr (by
        rw [Prod.dist_eq]; exact max_lt ((Metric.mem_ball.mp hμ.2).trans_le (min_le_right _ _)) hw_dist))
      have hInv_w := hNΦ_inv (μ, w) hw_mem
      set pt_z : F1PhasePt := ((ΦInv μ w).1, c_sc⁻¹ • (ΦInv μ w).2)
      have hptz_mem : pt_z ∈ h3Tube V_tgt rZ_t rTh_t := hCU_tgt _ hInv_w.1.2 c_sc⁻¹ (inv_ne_zero hc_ne)
      have hΦptz : Φ μ pt_z = z := by
        have hΦw : Φ μ (ΦInv μ w) = w := congrArg Prod.snd hInv_w.2
        rw [(hPhase μ (hΩr_sub hμ)).2.2.1 (ΦInv μ w) hInv_w.1.2 c_sc⁻¹ (inv_ne_zero hc_ne), hΦw]
        exact Prod.ext rfl (by simp [w, smul_smul, inv_mul_cancel₀ hc_ne])
      have hΦInvz : ΦInv μ z = pt_z := by rw [← hΦptz]; exact (hPhase μ (hΩr_sub hμ)).2.1 pt_z hptz_mem
      rw [hΦInvz]; exact ⟨hptz_mem, hΦptz⟩
    refine ⟨fun z hz => (hCore z hz).1, fun z hz => (hCore z hz).2, fun z hz c hc => ?_, fun q hq t ht => ?_⟩
    · have hpt := (hCore z hz).1
      have hsc : ((ΦInv μ z).1, c • (ΦInv μ z).2) ∈ h3Tube V_tgt rZ_t rTh_t := hCU_tgt _ hpt c hc
      have h1 : Φ μ ((ΦInv μ z).1, c • (ΦInv μ z).2) = (z.1, c • z.2) := by
        rw [(hPhase μ (hΩr_sub hμ)).2.2.1 _ hpt c hc, (hCore z hz).2]
      rw [← h1]; exact (hPhase μ (hΩr_sub hμ)).2.1 _ hsc
    · have hqi := hχInv_r μ hμ q hq
      have hlam_ne : lam μ (χInv μ q) ≠ 0 := (hBase μ (hΩr_sub hμ) _ hqi.1).2.2.1
      set ptq : F1PhasePt := (![0, χInv μ q 0, χInv μ q 1], ![(lam μ (χInv μ q))⁻¹ * t, 0, 0])
      have hptq_mem : ptq ∈ h3Tube V_tgt rZ_t rTh_t :=
        ⟨mul_ne_zero (inv_ne_zero hlam_ne) ht,
          by simpa [ptq, h3BaseQ, show (![χInv μ q 0, χInv μ q 1] : H3ModQ) = χInv μ q from funext fun i => by fin_cases i <;> rfl] using hqi.1,
          by simp [ptq, hrZt], by simp [ptq, hrTht], by simp [ptq, hrTht]⟩
      have hΦptq : Φ μ ptq = (![0, q 0, q 1], ![t, 0, 0]) := by
        have h := (hPhase μ (hΩr_sub hμ)).2.2.2.2 (χInv μ q) hqi.1 ((lam μ (χInv μ q))⁻¹ * t) (mul_ne_zero (inv_ne_zero hlam_ne) ht)
        simpa [ptq, hqi.2, ← mul_assoc, mul_inv_cancel₀ hlam_ne] using h
      rw [← hΦptq]; exact (hPhase μ (hΩr_sub hμ)).2.1 ptq hptq_mem
  exact ⟨Ω_r, ρ_r, rZ_r, rTh_r, hOΩr, hμ0r, hΩr_sub, hρr_p, hrZr_p, hrThr_p,
    min_le_left _ _, min_le_left _ _, hBr_sub_Vs, hχInv_r, hΦInv_r⟩

private lemma h3edge_tube_mono {V W : Set H3ModQ} {z θ Z Θ : ℝ}
    (hV : V ⊆ W) (hz : z ≤ Z) (hθ : θ ≤ Θ) : h3Tube V z θ ⊆ h3Tube W Z Θ :=
  fun _ hp => ⟨hp.1, hV hp.2.1, hp.2.2.1.trans_le hz, hp.2.2.2.1.trans_le hθ,
    hp.2.2.2.2.trans_le hθ⟩

private lemma h3edge_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

/-- The same moving-input argument applies in both directions. The estimates
on the generator are restricted from the window returned by the construction. -/
private lemma h3edge_moving (hMove : T_h_4c2b_hom_standard_moving_uniform_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω B : Set E} {V W W₀ : Set H3ModQ} {z θ Z Θ : ℝ}
    {ψ : E → F1ZSym → F1ZSym} {τ : E → OpModSec → OpModSec}
    (hB : IsOpen B) (hBΩ : B ⊆ Ω) (hV : IsOpen V) (hW : IsOpen W) (hWW : W ⊆ W₀)
    (hz : 0 < z) (hθ : 0 < θ) (hZ : 0 < Z) (hΘ : 0 < Θ)
    (hSemi : ∀ μ ∈ B, h4IsOpModSemiOn (h3Tube V z θ) (h1SymbolCone V) (h1SymbolCone W)
      h4GermStdModAct h4GermStdModAct (ψ μ) (τ μ))
    (hOp : ∀ (m : ℤ) (P : E → F1ZSym), h2FamilyIsAnalytic m B (h3Tube V z θ) P →
      h2FamilyIsAnalytic m B (h3Tube W Z Θ) (fun μ => ψ μ (P μ)))
    (hAn : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun x : E × G1ModPt => opModToH3Form 0 (τ x.1 opModGen0) r x.2.1 x.2.2)
      (Ω ×ˢ g1ConeDom W₀))
    (hBd : ∀ (K : Set E) (L : Set G1ModPt), IsCompact K → K ⊆ Ω →
      IsCompact L → L ⊆ g1ConeDom W₀ →
      ∃ M A : ℝ, g1ModHasUniformGevrey K L (fun μ => opModToH3Form 0 (τ μ opModGen0)) M A)
    (d : ℤ) (v : E → OpModSec) (hv : h4JointModuleFamilyV1 B V d v) :
    h4JointModuleFamilyV1 B W d (fun μ => τ μ (v μ)) := by
  have hw : h3ConeDom W ⊆ g1ConeDom W₀ := fun _ hp => ⟨hWW hp.1, hp.2⟩
  have hm := hMove E B V W z θ Z Θ ψ τ d v hB hV hW hz hθ hZ hΘ hSemi hOp
    hv.1 hv.2.1 hv.2.2 (fun r => (hAn r).mono (Set.prod_mono hBΩ hw))
    (fun K L hK hKs hL hLs => hBd K L hK (hKs.trans hBΩ) hL (hLs.trans hw))
  exact ⟨fun μ hμ => (hSemi μ hμ).2.2.2.1 d _ (hv.1 μ hμ), hm.2.2⟩

/-- The action is the germ action on global representatives. Enlarge the
source of a semilinearity assertion by restricting the hypotheses on its
sections and operators. No extension of a section is needed. -/
private lemma h3edge_enlarge_source {V V' W : Set H3ModQ} {z θ : ℝ}
    {ψ : F1ZSym → F1ZSym} {τ : OpModSec → OpModSec}
    (hV : IsOpen V) (hVV : V ⊆ V')
    (h : h4IsOpModSemiOn (h3Tube V z θ) (h1SymbolCone V) (h1SymbolCone W)
      h4GermStdModAct h4GermStdModAct ψ τ) :
    h4IsOpModSemiOn (h3Tube V' z θ) (h1SymbolCone V') (h1SymbolCone W)
      h4GermStdModAct h4GermStdModAct ψ τ := by
  have hc : h1SymbolCone V ⊆ h1SymbolCone V' := fun _ hp => ⟨hVV hp.1, hp.2⟩
  have hr {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone V') v) :
      opModIsAnalytic d (h1SymbolCone V) v :=
    h3edge_opMod_restr (h3edge_isOpen_opModDom hV) (h3edge_isConic_opModDom V) hc hv
  refine ⟨fun d v w hv hw he => h.1 d v w (hr hv) (hr hw) (fun k p hp => he k p (hc hp)),
    fun d v w hv hw => h.2.1 d v w (hr hv) (hr hw),
    fun d c v hv => h.2.2.1 d c v (hr hv),
    fun d v hv => h.2.2.2.1 d v (hr hv), ?_⟩
  intro m d P v hP hv
  have ht : h3Tube V z θ ⊆ h3Tube V' z θ := h3edge_tube_mono hVV le_rfl le_rfl
  refine h.2.2.2.2 m d P v ⟨fun k hk p hp => hP.1 k hk p (ht hp),
    h3edge_isOpen_h3Tube hV z θ, h3edge_isConic_h3Tube V z θ, ?_, ?_⟩ (hr hv)
  · exact fun r => ⟨(hP.2.2.2.1 r).1.mono ht, fun p hp => (hP.2.2.2.1 r).2 p (ht hp)⟩
  · exact fun K hK hKs => hP.2.2.2.2 K hK (hKs.trans ht)

/-- Obtain both maps from the operator data. Restrict around the reverse
image first and then around the forward image to ensure fixed product windows.
For the round trips, take an open angular preimage separately at each parameter. -/
theorem S_h_3_local_family_edge_v5_v1
    (hGen : T_h_4b2b_universal_intertwiner_uniform_v1)
    (hMove : T_h_4c2b_hom_standard_moving_uniform_v1) :
    T_h_3_local_family_edge_v5 := by
  intro E _ _ _ Ω μ0 Vs Vt q0 z θ Z Θ Φ ΦInv χ χInv lam J ψ ψInv
    hΩ hμ0 hVs hCs hVt hCt hq0 hz hθ hZ hΘ
    hΦ hΦInv hχ hχInv hlam hJ hBase hPhase hψ hψInv hψi hf hr
  obtain ⟨ABig, TBig, S, ZBig, ΘBig, τ, τInv, hABig, hμABig, hABigΩ,
      hTBig, _, hqTBig, hTBigt, hS, _, hqS, hSs, hZBig, hZBigZ, hΘBig, hΘBigΘ, hTS, _, hBoth,
      _, hGenF, hGenR, hBdF, hBdR⟩ :=
    hGen E Ω μ0 Vs Vt q0 z θ Z Θ Φ ΦInv χ χInv lam J ψ ψInv
      hΩ hμ0 hVs hCs hVt hCt hq0 hz hθ hZ hΘ
      hΦ hΦInv hχ hχInv hlam hJ hBase hPhase hψ hψInv hψi
      (hf Ω hΩ Set.Subset.rfl) (hr Ω hΩ Set.Subset.rfl)
  -- Make the entire target tube land over S. Therefore an arbitrary
  -- compatible source V1 in Vs may be intersected with S at no cost.
  have hTBigsub := h3edge_tube_mono hTBigt hZBigZ hΘBigΘ
  obtain ⟨A, Z', hA, hμA, hAA, hZ', hZZ, hΘΘ, hTT, hToS⟩ :=
    h3edge_conic_tube_shrink (F := fun x : E × F1PhasePt => Φ x.1 x.2)
      hABig hTBig hμABig hqTBig hZBig hΘBig (h3edge_isOpen_h3Tube hS z θ)
      (h3edge_isConic_h3Tube S z θ)
      (hΦ _ ⟨hμ0, h3edge_axis_mem hq0 hZ hΘ one_ne_zero⟩).continuousAt
      (fun μ hμ p hp => (hPhase μ (hABigΩ hμ)).2.2.1 p (hTBigsub hp))
      (by
        change Φ μ0 _ ∈ _
        rw [(hPhase μ0 hμ0).2.2.2.2 q0 hq0 1 one_ne_zero]
        exact h3edge_axis_mem hqS hz hθ (mul_ne_zero (hBase μ0 hμ0 q0 hq0).2.2.1 one_ne_zero))
  let T := Metric.ball q0 Z'
  let Θ' := Z'
  have hAΩ := hAA.trans hABigΩ
  have hT : IsOpen T := Metric.isOpen_ball
  have hTc : IsPreconnected T := (convex_ball _ _).isPreconnected
  have hqT : q0 ∈ T := Metric.mem_ball_self hZ'
  have hTt : T ⊆ Vt := hTT.trans hTBigt
  have hΘ' : 0 < Θ' := hZ'
  have hZ'Z := hZZ.trans hZBigZ
  have hΘ'Θ := hΘΘ.trans hΘBigΘ
  have hTsub := h3edge_tube_mono hTt hZ'Z hΘ'Θ
  -- The output T is the new target parent. Find a reverse tube into T.
  obtain ⟨R, a, sz, sθ, hR, hμR, hRA, ha, hsz, hsθ, hszz, hsθθ, _, hRB, hRP⟩ :=
    h3edge_step1_right_inv (Φ := Φ) (ΦInv := ΦInv) (χ := χ) (χInv := χInv)
      (lam := lam) (J := J) hA hμA hVs hT hqT hz hθ hZ' hΘ'
      (hΦ.mono (Set.prod_mono hAΩ hTsub))
      (hΦInv.mono (Set.prod_mono hAΩ Set.Subset.rfl))
      (hχ.mono (Set.prod_mono hAΩ hTt))
      (hχInv.mono (Set.prod_mono hAΩ Set.Subset.rfl))
      (fun μ hμ q hq => hBase μ (hAΩ hμ) q (hTt hq))
      (fun μ hμ => by
        have hp := hPhase μ (hAΩ hμ)
        exact ⟨fun _ h => hp.1 (hTsub h), fun p h => hp.2.1 p (hTsub h),
          fun p h => hp.2.2.1 p (hTsub h), fun p h => hp.2.2.2.1 p (hTsub h),
          fun q h => hp.2.2.2.2 q (hTt h)⟩)
  obtain ⟨b, hb, hbS⟩ := Metric.isOpen_iff.mp hS _ hqS
  let U := Metric.ball (χ μ0 q0) (min a b)
  have hU : IsOpen U := Metric.isOpen_ball
  have hqU : χ μ0 q0 ∈ U := Metric.mem_ball_self (lt_min ha hb)
  have hUS : U ⊆ S := (Metric.ball_subset_ball (min_le_right a b)).trans hbS
  have hUa : U ⊆ Metric.ball (χ μ0 q0) a := Metric.ball_subset_ball (min_le_left _ _)
  have hUs := hUS.trans hSs
  have hRΩ := hRA.trans hAΩ
  -- Normalize the cotangent scale only in the proof of the tube inclusion.
  obtain ⟨O, ρ, hO, hμO, hOR, hρ, hρZ, hρθ, hWT, hFP⟩ :=
    h3edge_conic_tube_shrink (F := fun x : E × F1PhasePt => Φ x.1 x.2)
      hR hT hμR hqT hZ' hΘ' (h3edge_isOpen_h3Tube hU sz sθ)
      (h3edge_isConic_h3Tube U sz sθ)
      (hΦ _ ⟨hμ0, h3edge_axis_mem hq0 hZ hΘ one_ne_zero⟩).continuousAt
      (fun μ hμ p hp => (hPhase μ (hRΩ hμ)).2.2.1 p (hTsub hp))
      (by
        change Φ μ0 _ ∈ _
        rw [(hPhase μ0 hμ0).2.2.2.2 q0 hq0 1 one_ne_zero]
        exact h3edge_axis_mem hqU hsz hsθ (mul_ne_zero (hBase μ0 hμ0 q0 hq0).2.2.1 one_ne_zero))
  let W := Metric.ball q0 ρ
  have hW : IsOpen W := Metric.isOpen_ball
  have hOA := hOR.trans hRA
  have hOΩ := hOA.trans hAΩ
  have hFB (μ : E) (hμ : μ ∈ O) : Set.MapsTo (χ μ) W U := by
    intro q hq
    have hp : Φ μ (![0,q 0,q 1],![1,0,0]) ∈ h3Tube U sz sθ :=
      hFP μ hμ (h3edge_axis_mem hq hρ hρ one_ne_zero)
    rw [(hPhase μ (hOΩ hμ)).2.2.2.2 q (hTt (hWT hq)) 1 one_ne_zero] at hp
    simpa [h3BaseQ, show (![χ μ q 0,χ μ q 1] : H3ModQ) = χ μ q from funext fun i => by
      fin_cases i <;> rfl] using hp.2.1
  have hIB (μ : E) (hμ : μ ∈ O) : Set.MapsTo (χInv μ) U T :=
    fun q hq => (hRB μ (hOR hμ) q (hUa hq)).1
  have hIP (μ : E) (hμ : μ ∈ O) :
      Set.MapsTo (ΦInv μ) (h3Tube U sz sθ) (h3Tube T Z' Θ') :=
    fun _ hp => (hRP μ (hOR hμ)).1 (h3edge_tube_mono hUa le_rfl le_rfl hp)
  have hLoc : ∀ B, IsOpen B → B ⊆ O →
      ∀ (V1 V2 : Set H3ModQ) (z₁ θ₁ z₂ θ₂ : ℝ),
        IsOpen V1 → V1 ⊆ U → IsOpen V2 → V2 ⊆ T →
        0 < z₁ → z₁ ≤ z → 0 < θ₁ → θ₁ ≤ θ →
        0 < z₂ → z₂ ≤ Z' → 0 < θ₂ → θ₂ ≤ Θ' →
        ((∀ μ ∈ B, Set.MapsTo (χ μ) V2 V1) →
          (∀ μ ∈ B, Set.MapsTo (Φ μ) (h3Tube V2 z₂ θ₂) (h3Tube V1 z₁ θ₁)) →
          ∀ (d : ℤ) (v : E → OpModSec), h4JointModuleFamilyV1 B V1 d v →
            h4JointModuleFamilyV1 B V2 d (fun μ => τ μ (v μ))) ∧
        ((∀ μ ∈ B, Set.MapsTo (χInv μ) V1 V2) →
          (∀ μ ∈ B, Set.MapsTo (ΦInv μ) (h3Tube V1 z₁ θ₁) (h3Tube V2 z₂ θ₂)) →
          ∀ (d : ℤ) (w : E → OpModSec), h4JointModuleFamilyV1 B V2 d w →
            h4JointModuleFamilyV1 B V1 d (fun μ => τInv μ (w μ))) := by
    intro B hB hBO V1 V2 z₁ θ₁ z₂ θ₂ h1 h1U h2 h2T hp1 hl1 hp1' hl1' hp2 hl2 hp2' hl2'
    have hBA := (hBO.trans hOA).trans hAA
    have hBΩ := hBO.trans hOΩ
    have h1S := h1U.trans hUS
    have hOne := h3edge_tube_mono (h1S.trans hSs) hl1 hl1'
    have hTwo := h3edge_tube_mono (h2T.trans hTt) (hl2.trans hZ'Z) (hl2'.trans hΘ'Θ)
    have ho1 := h3edge_isOpen_h3Tube h1 z₁ θ₁
    have ho2 := h3edge_isOpen_h3Tube h2 z₂ θ₂
    have hc1 := h3edge_isConic_h3Tube V1 z₁ θ₁
    have hc2 := h3edge_isConic_h3Tube V2 z₂ θ₂
    constructor
    · intro hm hp
      exact h3edge_moving hMove (ψ := ψ) (τ := τ) hB hBA h1 h2 (h2T.trans hTT) hp1 hp1' hp2 hp2'
        (fun μ hμ => (hBoth μ (hBA hμ)).2.1 V1 V2 z₁ θ₁ z₂ θ₂ h1 h1S h2 (h2T.trans hTT)
          hp1 hl1 hp1' hl1' hp2 (hl2.trans hZZ) hp2' (hl2'.trans hΘΘ) (hm μ hμ) (hp μ hμ))
        (fun m P => hf B hB hBΩ _ _ m P ho1 hc1 hOne ho2 hc2 hTwo hp) hGenF hBdF
    · intro hm hp
      exact h3edge_moving hMove (ψ := ψInv) (τ := τInv) hB hBA h2 h1 h1S hp2 hp2' hp1 hp1'
        (fun μ hμ => (hBoth μ (hBA hμ)).2.2.1 V1 V2 z₁ θ₁ z₂ θ₂ h1 h1S h2 (h2T.trans hTT)
          hp1 hl1 hp1' hl1' hp2 (hl2.trans hZZ) hp2' (hl2'.trans hΘΘ) (hm μ hμ) (hp μ hμ))
        (fun m P => hr B hB hBΩ _ _ m P ho1 hc1 hOne ho2 hc2 hTwo hp) hGenR hBdR
  refine ⟨O, T, U, W, Z', Θ', sz, sθ, ρ, τ, τInv, hO, hμO, hOΩ,
    hT, hTc, hqT, hTt, hU, (convex_ball _ _).isPreconnected, hqU, hUs,
    hZ', hZ'Z, hΘ', hΘ'Θ, hsz, hszz, hsθ, hsθθ, hW, (convex_ball _ _).isPreconnected,
    Metric.mem_ball_self hρ, hWT, hρ, hρZ, hρθ, ?_, hLoc,
    (hLoc O hO Set.Subset.rfl U W sz sθ ρ ρ hU Set.Subset.rfl hW hWT
      hsz hszz hsθ hsθθ hρ hρZ hρ hρθ).1 hFB hFP,
    (hLoc O hO Set.Subset.rfl U T sz sθ Z' Θ' hU Set.Subset.rfl hT Set.Subset.rfl
      hsz hszz hsθ hsθθ hZ' le_rfl hΘ' le_rfl).2 hIB hIP⟩
  intro μ hμ
  have hτ := hBoth μ (hAA (hOA hμ))
  have hRight (q : H3ModQ) (hq : q ∈ U) : χ μ (χInv μ q) = q :=
    (hRB μ (hOR hμ) q (hUa hq)).2
  have hcont : ContinuousOn (χ μ) T := by
    intro q hq
    exact (AnalyticAt.comp (f := fun y : H3ModQ => (μ, y))
      (hχ (μ,q) ⟨hOΩ hμ, hTt hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))).continuousAt.continuousWithinAt
  -- Intersect the angular preimage with the target parent. This gives
  -- an actual matched pair. It contains every smaller fixed test window.
  have hRound (Vk Vi Vi₀ : Set H3ModQ)
      (hk : IsOpen Vk) (hkU : Vk ⊆ U) (hi : IsOpen Vi) (hiT : Vi ⊆ T)
      (h0T : Vi₀ ⊆ T) (hrk : Set.MapsTo (χInv μ) Vk Vi) (hfi : Set.MapsTo (χ μ) Vi₀ Vk) :
      (∀ d v, opModIsAnalytic d (h1SymbolCone Vk) v →
        opModEqOn (h1SymbolCone Vk) (τInv μ (τ μ v)) v) ∧
      (∀ d w, opModIsAnalytic d (h1SymbolCone Vi) w →
        opModEqOn (h1SymbolCone Vi₀) (τ μ (τInv μ w)) w) := by
    let L := Vi ∩ χ μ ⁻¹' Vk
    have hL : IsOpen L := (hcont.mono hiT).isOpen_inter_preimage hi hk
    have h0L : Vi₀ ⊆ L := fun q hq => by
      have hq' := hrk (hfi hq)
      rw [(hBase μ (hOΩ hμ) q (hTt (h0T hq))).2.1] at hq'
      exact ⟨hq', hfi hq⟩
    have hInv := hτ.2.2.2 Vk L hk (hkU.trans hUS) hL
      (Set.inter_subset_left.trans (hiT.trans hTT)) (fun _ h => h.2)
      (fun q hq => ⟨hrk hq, show χ μ (χInv μ q) ∈ Vk by rwa [hRight q (hkU hq)]⟩)
    refine ⟨hInv.1, ?_⟩
    intro d w hw k p hp
    have hwL : opModIsAnalytic d (h1SymbolCone L) w :=
      h3edge_opMod_restr (W := h1SymbolCone Vi) (h3edge_isOpen_opModDom hL)
        (h3edge_isConic_opModDom L) (fun _ h => ⟨h.1.1, h.2⟩) hw
    exact hInv.2 d w hwL k p ⟨h0L hp.1, hp.2⟩
  have hFull := hRound U T W hU Set.Subset.rfl hT Set.Subset.rfl hWT (hIB μ hμ) (hFB μ hμ)
  refine ⟨hIB μ hμ, hRight, hIP μ hμ, fun p hp =>
      (hRP μ (hOR hμ)).2.1 p (h3edge_tube_mono hUa le_rfl le_rfl hp),
    hFB μ hμ, hFP μ hμ, fun p hp => hτ.1 p ⟨hTT hp.1, hp.2⟩,
    hFull.1, hFull.2, ?_, ?_, ?_,
    fun Vk Vi Vi₀ hk hkU hi hiT h0T hrk hfi =>
      (hRound Vk Vi Vi₀ hk hkU hi hiT h0T hrk hfi).2⟩
  · intro V1 V2 a₁ b₁ a₂ b₂ h1 _ h2 h2T hp1 hl1 hp1' hl1' hp2 hl2 hp2' hl2' hm hp
    refine h3edge_enlarge_source (h1.inter hS) Set.inter_subset_left
      (hτ.2.1 (V1 ∩ S) V2 a₁ b₁ a₂ b₂ (h1.inter hS) Set.inter_subset_right h2
        (h2T.trans hTT) hp1 hl1 hp1' hl1' hp2 (hl2.trans hZZ) hp2' (hl2'.trans hΘΘ)
        (fun q hq => ⟨hm hq, hTS μ (hAA (hOA hμ)) (hTT (h2T hq))⟩) ?_)
    intro p hpt
    have H := hp hpt
    have H' := hToS μ (hOA hμ) (h3edge_tube_mono h2T hl2 hl2' hpt)
    exact ⟨H.1, ⟨H.2.1, H'.2.1⟩, H.2.2⟩
  · intro V1 V2 a₁ b₁ a₂ b₂ h1 h1U h2 h2T hp1 hl1 hp1' hl1' hp2 hl2 hp2' hl2'
    exact hτ.2.2.1 V1 V2 a₁ b₁ a₂ b₂ h1 (h1U.trans hUS) h2 (h2T.trans hTT)
      hp1 hl1 hp1' hl1' hp2 (hl2.trans hZZ) hp2' (hl2'.trans hΘΘ)
  · intro V1 V2 h1 h1U h2 h2T
    exact hτ.2.2.2 V1 V2 h1 (h1U.trans hUS) h2 (h2T.trans hTT)

end ProjectiveTwistorEinsteinGerms.Cards

end
