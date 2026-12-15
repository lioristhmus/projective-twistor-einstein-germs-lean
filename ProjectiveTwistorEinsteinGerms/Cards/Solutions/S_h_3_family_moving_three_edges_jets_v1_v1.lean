module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_family_moving_three_edges_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_variable_edge_h2_derivative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_parameter_triple_associator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_family_act_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_tangent_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_normalized_fixed_volterra_on_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_volterra_and_g1_buffers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Family-Parameterized Moving Three-Edge & Finite-Jet Export
(`S_h_3_family_moving_three_edges_jets_v1_v1`)

Strategy:
1. Clause (1) combines `T_h_3_variable_edge_h2_derivative_v1` Clause (5) (composed-edge
   moving-input Leibniz rule) and `T_h_3_parameter_triple_associator_v1` Clauses (1)–(2)
   (reverse generator `B₂₀ = -φInv(B₀₂)`, relative unitary `V`, full associator `C = V C_0`,
   and `T_f_8` identification `C = C_sup`), then derives full complex (`h5JetEq`) & real
   (`iteratedFDeriv ℝ`) Fréchet jets on `(D_t ×ˢ Ω) ×ˢ W_out` via `T_h_5_finite_analytic_jets_v1`.
2. Clause (2) uses `T_h_3_fixed_volterra_and_g1_buffers_v1` (at each fixed `μ ∈ Ω` via a trivial
   `ℂ`-parameter lift) to supply all guarded semilinearity and Volterra buffer roundtrips to
   `T_h_3_normalized_fixed_volterra_on_parents_v1`, establishing `τ₀₁ τ₁₂ = C τ₀₂` at every
   `(t, μ) ∈ D_t ×ˢ Ω`. Joint holomorphy and compact-uniform Gevrey-1 bounds follow from
   `T_g_2_tangent_transport_v1` Clause (3c) (using a `ℂ × E` dummy passive extension for the
   composition `τ₀₁ ∘ τ₁₂` and radial hulls on `Metric.ball 0 R_t`) together with
   `T_g_1_family_act_uniform_v1`, yielding all complex (`h5JetEq`) & real (`iteratedFDeriv ℝ`) jets.
3. Clause (3) extracts a finite open subcover of any retained compact `K_param`, glues global
   uniform Gevrey-1 bounds via finite compact closed-ball subcovers (`∑ M_j`, `1 + ∑ A_j`), and
   transfers all finite complex & real Fréchet jets to the entire open neighborhood `(D_t ×ˢ Ω_cov) ×ˢ W`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology BigOperators

/-! ### Section 1: Jet, Radial-Hull, Tube, and Family Helpers -/

private theorem jEq_jets (hH5 : T_h_5_finite_analytic_jets_v1)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Q : Set X} (hQ : IsOpen Q) {f g : X → ℂ}
    (hf : AnalyticOnNhd ℂ f Q) (hEq : EqOn f g Q)
    (N : ℕ) {p : X} (hp : p ∈ Q) :
    h5JetEq N p f g ∧
    ∀ n ≤ N, iteratedFDeriv ℂ n f p = iteratedFDeriv ℂ n g p ∧
      iteratedFDeriv ℝ n f p = iteratedFDeriv ℝ n g p := by
  have he : f =ᶠ[𝓝 p] g := Filter.eventually_of_mem (hQ.mem_nhds hp) hEq
  exact ⟨(hH5 X ℂ ℂ).2.1 N p f g (hf p hp) he,
    fun n _ => ⟨(he.iteratedFDeriv ℂ n).eq_of_nhds, (he.iteratedFDeriv ℝ n).eq_of_nhds⟩⟩

private theorem jFamily_coeff_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (d : ℤ) :
    AnalyticOnNhd ℂ (fun p : E × F1PhasePt => F p.1 d p.2.1 p.2.2) (Ω ×ˢ U) := by
  by_cases hd : d ≤ m
  · let r : ℕ := (m - d).toNat
    have hr : m - (r : ℤ) = d := by dsimp [r]; omega
    have h := (hF.1.2.2.2.2 r).1
    simpa only [hr] using h
  · have hgt : m < d := lt_of_not_ge hd
    intro p hp
    have hev : (fun _ : E × F1PhasePt => (0 : ℂ)) =ᶠ[𝓝 p]
        (fun z : E × F1PhasePt => F z.1 d z.2.1 z.2.2) :=
      Filter.eventually_of_mem ((hF.1.1.prod hF.1.2.1).mem_nhds hp) fun z hz =>
        (hF.1.2.2.2.1 z.1 hz.1 d hgt z.2 hz.2).symm
    exact analyticAt_const.congr hev

private theorem jFamily_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

private theorem jFamily_eval₂ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {D_t : Set ℂ} {Ω : Set E} {U : Set F1PhasePt} {F : ℂ → E → F1ZSym}
    (hF : f4FamilyIsAnalytic m (D_t ×ˢ Ω) U (fun x : ℂ × E => F x.1 x.2))
    {t : ℂ} (ht : t ∈ D_t) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (F t μ) :=
  jFamily_eval (F := fun x : ℂ × E => F x.1 x.2) hF (x := (t, μ)) ⟨ht, hμ⟩

private theorem jFamily_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hΩ' : IsOpen Ω') (hΩsub : Ω' ⊆ Ω)
    (hU' : IsOpen U') (hUc' : f1IsConic U') (hUsub : U' ⊆ U) :
    f4FamilyIsAnalytic m Ω' U' F :=
  ⟨⟨hΩ', hU', hUc', fun x hx d hd q hq => hF.1.2.2.2.1 x (hΩsub hx) d hd q (hUsub hq),
    fun r => ⟨fun x hx => (hF.1.2.2.2.2 r).1 x ⟨hΩsub hx.1, hUsub hx.2⟩,
      fun x hx q hq c hc => (hF.1.2.2.2.2 r).2 x (hΩsub hx) q (hUsub hq) c hc⟩⟩,
   fun S K hS hSsub hK hKsub => hF.2 S K hS (hSsub.trans hΩsub) hK (hKsub.trans hUsub)⟩

private theorem jFamily_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hEq : ∀ x ∈ Ω, f1ZEqOn U (F x) (G x)) :
    f4FamilyIsAnalytic m Ω U G := by
  refine ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun x hx d hd q hq => by rw [← hEq x hx d q hq]; exact hF.1.2.2.2.1 x hx d hd q hq,
    fun r => ⟨fun y hy => ((hF.1.2.2.2.2 r).1 y hy).congr
        (Filter.eventually_of_mem ((hF.1.1.prod hF.1.2.1).mem_nhds hy) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun x hx q hq c hc => by
        change G x (m - r) q.1 (c • q.2) = c ^ (m - r) * G x (m - r) q.1 q.2
        rw [← hEq x hx (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hEq x hx (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 x hx q hq c hc⟩⟩,
    fun S K hS hSΩ hK hKU => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSΩ hK hKU
  refine ⟨M, A, hM, hA, fun x hx => ⟨hM, hA, fun r q hq => ?_⟩⟩
  change ‖G x (m - r) q.1 q.2‖ ≤ _
  rw [← hEq x (hSΩ hx) (m - r) q (hKU hq)]
  exact (hG x hx).2.2 r q hq

private theorem jLocalOpMap_restrict_tgt {U W W' : Set F1PhasePt} {T : F1ZSym → F1ZSym}
    {Ecl : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (h : f1IsLocalOpMap U W T Ecl)
    (hW' : IsOpen W') (hW'c : f1IsConic W') (hSub : W' ⊆ W) :
    f1IsLocalOpMap U W' T Ecl :=
  ⟨fun P Q hPQ d q hq => h.1 P Q hPQ d q (hSub hq),
   fun d q hq => h.2.1 d q (hSub hq),
   fun P Q d q hq => h.2.2.1 P Q d q (hSub hq),
   fun c P d q hq => h.2.2.2.1 c P d q (hSub hq),
   fun m P hP =>
     let hA := (h.2.2.2.2.1 m P hP).1
     ⟨⟨fun d hd q hq => hA.1 d hd q (hSub hq), hW', hW'c,
       fun r => ⟨(hA.2.2.2.1 r).1.mono hSub, fun q hq => (hA.2.2.2.1 r).2 q (hSub hq)⟩,
       fun K hK hKsub => hA.2.2.2.2 K hK (hKsub.trans hSub)⟩,
      fun q hq => (h.2.2.2.2.1 m P hP).2 q (hSub hq)⟩,
   fun m n P Q hP hQ d q hq => h.2.2.2.2.2.1 m n P Q hP hQ d q (hSub hq),
   fun m P hP d q hq => h.2.2.2.2.2.2 m P hP d q (hSub hq)⟩

private theorem jIsOpen_tube {V : Set G1Q} {rZ rTh : ℝ} (hV : IsOpen V) :
    IsOpen (g1Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} := by
    have hc : Continuous g1BaseQ := continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    exact hV.preimage hc
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | ‖pt.2 1‖ < rTh * ‖pt.2 0‖} :=
    isOpen_lt ((continuous_apply 1).comp continuous_snd).norm
      (continuous_const.mul ((continuous_apply 0).comp continuous_snd).norm)
  have h5 : IsOpen {pt : F1PhasePt | ‖pt.2 2‖ < rTh * ‖pt.2 0‖} :=
    isOpen_lt ((continuous_apply 2).comp continuous_snd).norm
      (continuous_const.mul ((continuous_apply 0).comp continuous_snd).norm)
  have hEq : g1Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | g1BaseQ pt ∈ V}) ∩
      ({pt | ‖pt.1 0‖ < rZ} ∩
       ({pt | ‖pt.2 1‖ < rTh * ‖pt.2 0‖} ∩
        {pt | ‖pt.2 2‖ < rTh * ‖pt.2 0‖})) := by
    ext pt
    constructor
    · rintro ⟨h0, hV, hZ, hT1, hT2⟩
      have hp : 0 < ‖pt.2 0‖ := norm_pos_iff.mpr h0
      rw [norm_div, div_lt_iff₀ hp] at hT1 hT2
      exact ⟨⟨h0, hV⟩, ⟨hZ, hT1, hT2⟩⟩
    · rintro ⟨⟨h0, hV⟩, ⟨hZ, hT1, hT2⟩⟩
      have hp : 0 < ‖pt.2 0‖ := norm_pos_iff.mpr h0
      refine ⟨h0, hV, hZ, ?_, ?_⟩
      · rwa [norm_div, div_lt_iff₀ hp]
      · rwa [norm_div, div_lt_iff₀ hp]
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem jConvex_ball (R_t : ℝ) : Convex ℝ (Metric.ball (0 : ℂ) R_t) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_ball, dist_zero_right] at hx hy ⊢
  calc
    ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + b * ‖y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * R_t + b * R_t := by
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha') (mul_le_mul_of_nonneg_left hy.le hb)
    _ = R_t := by rw [← add_mul, hab, one_mul]

private theorem jIsConic_tube (V : Set G1Q) (rZ rTh : ℝ) : f1IsConic (g1Tube V rZ rTh) := by
  intro pt hpt c hc
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private theorem jTube_mono {V₁ V₂ : Set G1Q} {r₁ s₁ r₂ s₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂) :
    g1Tube V₁ r₁ s₁ ⊆ g1Tube V₂ r₂ s₂ := fun _ h =>
  ⟨h.1, hV h.2.1, lt_of_lt_of_le h.2.2.1 hr,
   lt_of_lt_of_le h.2.2.2.1 hs, lt_of_lt_of_le h.2.2.2.2 hs⟩

private theorem jIsOpen_coneDom {V : Set G1Q} (hV : IsOpen V) : IsOpen (g1ConeDom V) :=
  (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

private theorem jCompact_radial_hull {R_t : ℝ} {Kt : Set ℂ}
    (hKt : IsCompact Kt) (hKtSub : Kt ⊆ Metric.ball (0 : ℂ) R_t) :
    ∃ Ct : Set ℂ, IsCompact Ct ∧ Kt ⊆ Ct ∧ Ct ⊆ Metric.ball (0 : ℂ) R_t ∧
      ∀ a ∈ Ct, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ Ct := by
  let g : ℝ × ℂ → ℂ := fun p => (p.1 : ℂ) * p.2
  have hg : Continuous g := (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  refine ⟨g '' (Set.Icc (0 : ℝ) 1 ×ˢ Kt), (isCompact_Icc.prod hKt).image hg, ?_, ?_, ?_⟩
  · intro a ha; exact ⟨(1, a), ⟨⟨zero_le_one, le_rfl⟩, ha⟩, by simp [g]⟩
  · rintro _ ⟨⟨s, a⟩, ⟨hs, ha⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    have ha' : ‖a‖ < R_t := by simpa [Metric.mem_ball, dist_zero_right] using hKtSub ha
    calc
      ‖(s : ℂ) * a‖ = |s| * ‖a‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = s * ‖a‖ := by rw [abs_of_nonneg hs.1]
      _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg a)
      _ = ‖a‖ := one_mul _
      _ < R_t := ha'
  · rintro _ ⟨⟨u, a⟩, ⟨hu, ha⟩, rfl⟩ s hs
    refine ⟨(s * u, a), ⟨⟨mul_nonneg hs.1 hu.1, ?_⟩, ha⟩, by simp [g, Complex.ofReal_mul, mul_assoc]⟩
    calc s * u ≤ 1 * 1 := mul_le_mul hs.2 hu.2 hu.1 zero_le_one
    _ = 1 := one_mul 1

private theorem jMod_smul_joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {W : Set G1ModPt} {c : E → ℂ} {F : E → G1ModForm}
    (hc : AnalyticOnNhd ℂ c Ω)
    (hF_hol : ∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => F p.1 r p.2.1 p.2.2) (Ω ×ˢ W))
    (hF_gev : ∀ (KΩ : Set E) (KW : Set G1ModPt),
      IsCompact KΩ → KΩ ⊆ Ω → IsCompact KW → KW ⊆ W →
      ∃ M A : ℝ, g1ModHasUniformGevrey KΩ KW F M A) :
    (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => g1ModSmul (c p.1) (F p.1) r p.2.1 p.2.2) (Ω ×ˢ W)) ∧
    (∀ (KΩ : Set E) (KW : Set G1ModPt),
      IsCompact KΩ → KΩ ⊆ Ω → IsCompact KW → KW ⊆ W →
      ∃ M A : ℝ, g1ModHasUniformGevrey KΩ KW (fun x => g1ModSmul (c x) (F x)) M A) := by
  refine ⟨fun r p hp => ((hc p.1 hp.1).comp ((ContinuousLinearMap.fst ℂ E G1ModPt).analyticAt p)).mul (hF_hol r p hp),
    fun KΩ KW hKΩ hKΩsub hKW hKWsub => ?_⟩
  obtain ⟨M, A, hM, hA, hB⟩ := hF_gev KΩ KW hKΩ hKΩsub hKW hKWsub
  have hcCont : ContinuousOn c KΩ := fun x hx => (hc x (hKΩsub hx)).continuousAt.continuousWithinAt
  obtain ⟨Mc, hMc⟩ := hKΩ.exists_bound_of_continuousOn hcCont
  let Mc' := max Mc 0
  have hMc'_nn : 0 ≤ Mc' := le_max_right _ _
  refine ⟨Mc' * M, A, mul_nonneg hMc'_nn hM, hA, fun x hx => ⟨mul_nonneg hMc'_nn hM, hA, fun r qt hqt => ?_⟩⟩
  change ‖c x * F x r qt.1 qt.2‖ ≤ _
  rw [norm_mul]
  calc
    ‖c x‖ * ‖F x r qt.1 qt.2‖ ≤ Mc' * (M * A ^ r * (r.factorial : ℝ)) :=
      mul_le_mul ((hMc x hx).trans (le_max_left _ _)) ((hB x hx).2.2 r qt hqt) (norm_nonneg _) hMc'_nn
    _ = Mc' * M * A ^ r * (r.factorial : ℝ) := by ring

private theorem jG1Mod_smul_analytic {d : ℤ} {W : Set G1ModPt} {f : G1ModForm}
    (c : ℂ) (hf : g1ModIsAnalytic d W f) : g1ModIsAnalytic d W (g1ModSmul c f) := by
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun r => ⟨fun qt hqt => analyticAt_const.mul ((hf.2.2.2.1 r).1 qt hqt),
    fun qt hqt s hs => by
      change c * f r qt.1 (s * qt.2) = s ^ (d - r) * (c * f r qt.1 qt.2)
      have hhom : f r qt.1 (s * qt.2) = s ^ (d - r) * f r qt.1 qt.2 := (hf.2.2.2.1 r).2 qt hqt s hs
      rw [hhom]; ring⟩, fun K hK hKW => ?_⟩
  obtain ⟨M, A, hM, hA, hB⟩ := hf.2.2.2.2 K hK hKW
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
  change ‖c * f r qt.1 qt.2‖ ≤ _
  rw [norm_mul]
  calc
    ‖c‖ * ‖f r qt.1 qt.2‖ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (hB r qt hqt) (norm_nonneg c)
    _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

/-! ### Section 2: Clause (1) — Moving Three-Edge Operator Family & Finite Jets -/

private theorem u3Clause1
    (hU1 : T_h_3_variable_edge_h2_derivative_v1)
    (hU2 : T_h_3_parameter_triple_associator_v1)
    (hH5 : T_h_5_finite_analytic_jets_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R_t : ℝ) (Ω : Set E) (W_in W_in_mid W_k_big W_k W_j W_out : Set F1PhasePt)
    (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : ℂ → E → F1PhasePt → F1PhasePt)
    (φ₀₁ φ₁₂ φ₀₂ φInv : ℂ → E → F1ZSym → F1ZSym)
    (B₀₁ B₁₂ B₀₂ : ℂ → E → F1ZSym)
    (C_0 : E → F1ZSym)
    (hRt : 0 < R_t) (hΩ : IsOpen Ω)
    (hWin : IsOpen W_in) (hWinc : f1IsConic W_in) (hWins : W_in ⊆ f1ConicSector)
    (hWmid : IsOpen W_in_mid) (hWmidc : f1IsConic W_in_mid) (hWmidSub : W_in_mid ⊆ W_in)
    (hWkbig : IsOpen W_k_big) (hWkbigc : f1IsConic W_k_big) (hWkbigs : W_k_big ⊆ f1ConicSector)
    (hWk : IsOpen W_k) (hWkc : f1IsConic W_k) (hWkSub : W_k ⊆ W_k_big)
    (hWj : IsOpen W_j) (hWjc : f1IsConic W_j) (hWjs : W_j ⊆ f1ConicSector)
    (hWout : IsOpen W_out) (hWoutc : f1IsConic W_out) (hWoutSub : W_out ⊆ W_in_mid)
    (hCl : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      MapsTo (Φ₀₁ t μ) W_out W_j ∧ MapsTo (Φ₁₂ t μ) W_j W_k ∧ MapsTo (ΦInv t μ) W_k W_in ∧
      ∀ q ∈ W_out, ΦInv t μ (Φ₁₂ t μ (Φ₀₁ t μ q)) = q)
    (hMaps : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      f1IsLocalOpMap W_j W_out (φ₀₁ t μ) (fun f q => f (Φ₀₁ t μ q)) ∧
      f1IsLocalOpMap W_k W_j (φ₁₂ t μ) (fun f q => f (Φ₁₂ t μ q)) ∧
      f1IsLocalOpMap W_in W_k_big (φInv t μ) (fun f q => f (ΦInv t μ q)) ∧
      f1IsLocalOpMap W_in_mid W_k (φInv t μ) (fun f q => f (ΦInv t μ q)) ∧
      f1IsLocalOpMap W_k_big W_in (φ₀₂ t μ) (fun f q => f (Φ₀₂ t μ q)) ∧
      (∀ m P, f1ZIsAnalytic m W_in P → f1ZEqOn W_in_mid (φ₀₂ t μ (φInv t μ P)) P) ∧
      (∀ m X, f1ZIsAnalytic m W_k_big X → f1ZEqOn W_k (φInv t μ (φ₀₂ t μ X)) X))
    (hφ₀₁_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_j Q →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_out (fun x => φ₀₁ x.1 x.2 (Q x)))
    (hφ₁₂_fam : ∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_k Q →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_j (fun x => φ₁₂ x.1 x.2 (Q x)))
    (hφInv_big : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_in P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_k_big (fun x => φInv x.1 x.2 (P x)))
    (hφInv_k : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_in_mid P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_k (fun x => φInv x.1 x.2 (P x)))
    (hB₀₁_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_out (fun x : ℂ × E => B₀₁ x.1 x.2))
    (hB₁₂_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_j (fun x : ℂ × E => B₁₂ x.1 x.2))
    (hB₀₂_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) W_in (fun x : ℂ × E => B₀₂ x.1 x.2))
    (hBskew : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      f1ZEqOn W_out (f1ZAdjoint 1 (B₀₁ t μ)) (f1ZSmul (-1) (B₀₁ t μ)) ∧
      f1ZEqOn W_j (f1ZAdjoint 1 (B₁₂ t μ)) (f1ZSmul (-1) (B₁₂ t μ)) ∧
      f1ZEqOn W_in (f1ZAdjoint 1 (B₀₂ t μ)) (f1ZSmul (-1) (B₀₂ t μ)))
    (hφ₀₁_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) W_j Q →
      let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ q ∈ W_out, ∀ d : ℤ,
        HasDerivAt (fun u => φ₀₁ u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (B₀₁ t μ) (φ₀₁ t μ (Q t)) d q.1 q.2 + φ₀₁ t μ (Q' t) d q.1 q.2) t)
    (hφ₁₂_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) W_k Q →
      let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ q ∈ W_j, ∀ d : ℤ,
        HasDerivAt (fun u => φ₁₂ u μ (Q u) d q.1 q.2)
          (f1ZComm 1 m (B₁₂ t μ) (φ₁₂ t μ (Q t)) d q.1 q.2 + φ₁₂ t μ (Q' t) d q.1 q.2) t)
    (hφ₀₂_leib : ∀ μ ∈ Ω, ∀ (m : ℤ) (X : ℂ → F1ZSym), f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) W_k_big X →
      let X' : ℂ → F1ZSym := fun t d y p => deriv (fun u => X u d y p) t
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ q ∈ W_in_mid, ∀ d : ℤ,
        HasDerivAt (fun u => φ₀₂ u μ (X u) d q.1 q.2)
          (f1ZComm 1 m (B₀₂ t μ) (φ₀₂ t μ (X t)) d q.1 q.2 + φ₀₂ t μ (X' t) d q.1 q.2) t)
    (hC0_fam : f4FamilyIsAnalytic 0 Ω W_in C_0)
    (hC0adj_fam : f4FamilyIsAnalytic 0 Ω W_in (fun μ => f1ZAdjoint 0 (C_0 μ)))
    (hC0_spec : ∀ μ ∈ Ω,
      f1FirstUnitClass W_in (C_0 μ) ∧
      f1ZEqOn W_in (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (C_0 μ)) f1ZOne ∧
      f1ZEqOn W_in (f1ZProd 0 0 (C_0 μ) (f1ZAdjoint 0 (C_0 μ))) f1ZOne ∧
      ∀ m P, f1ZIsAnalytic m W_in P →
        f1ZEqOn W_out (f4TripleAuto (φ₀₁ 0 μ) (φ₁₂ 0 μ) (φInv 0 μ) P)
          (f1ZProd m 0 (f1ZProd 0 m (C_0 μ) P) (f1ZAdjoint 0 (C_0 μ)))) :
    let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
    let D : ℂ → E → F1ZSym → F1ZSym := fun t μ => f4TripleAuto (φ₀₁ t μ) (φ₁₂ t μ) (φInv t μ)
    let R : ℂ → E → F1ZSym := fun t μ =>
      f4TripleGen (φ₀₁ t μ) (φ₁₂ t μ) (φInv t μ) (B₀₁ t μ) (B₁₂ t μ) (B₀₂ t μ)
    let V : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
    let C : ℂ → E → F1ZSym := fun t μ => f1ZProd 0 0 (V t μ) (C_0 μ)
    (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k Q →
      let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
      f4FamilyIsAnalytic m D_t W_out (fun t => φ₀₁ t μ (φ₁₂ t μ (Q t))) ∧
      ∀ t ∈ D_t, ∀ q ∈ W_out, ∀ d : ℤ,
        HasDerivAt (fun u => φ₀₁ u μ (φ₁₂ u μ (Q u)) d q.1 q.2)
          (f1ZComm 1 m (f1ZAdd (B₀₁ t μ) (φ₀₁ t μ (B₁₂ t μ))) (φ₀₁ t μ (φ₁₂ t μ (Q t))) d q.1 q.2 +
            φ₀₁ t μ (φ₁₂ t μ (Q' t)) d q.1 q.2) t) ∧
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => C x.1 x.2) ∧
    f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (C x.1 x.2)) ∧
    (∀ μ ∈ Ω, f1ZEqOn W_out (C 0 μ) (C_0 μ)) ∧
    (∀ t ∈ D_t, ∀ μ ∈ Ω,
      f1FirstUnitClass W_out (C t μ) ∧
      f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
      f1ZEqOn W_out (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne) ∧
    (∀ (m : ℤ) (X : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k_big X →
      let LHS : ℂ × E → F1ZSym := fun x => φ₀₁ x.1 x.2 (φ₁₂ x.1 x.2 (X x))
      let RHS : ℂ × E → F1ZSym := fun x =>
        f1ZProd m 0 (f1ZProd 0 m (C x.1 x.2) (φ₀₂ x.1 x.2 (X x))) (f1ZAdjoint 0 (C x.1 x.2))
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out LHS ∧
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out RHS ∧
      (∀ x ∈ D_t ×ˢ Ω, f1ZEqOn W_out (LHS x) (RHS x)) ∧
      ∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω) ×ˢ W_out →
        let fL : (ℂ × E) × F1PhasePt → ℂ := fun z => LHS z.1 d z.2.1 z.2.2
        let fR : (ℂ × E) × F1PhasePt → ℂ := fun z => RHS z.1 d z.2.1 z.2.2
        h5JetEq N p fL fR ∧
        ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
          iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
    (∀ (W' : Set F1PhasePt) (C_sup : ℂ → E → F1ZSym),
      IsOpen W' → f1IsConic W' → W' ⊆ W_out →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1ZIsAnalytic 0 W' (C_sup t μ) ∧
        f1FirstUnitClass W' (C_sup t μ) ∧
        f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_sup t μ)) (C_sup t μ)) f1ZOne ∧
        f1ZEqOn W' (f1ZProd 0 0 (C_sup t μ) (f1ZAdjoint 0 (C_sup t μ))) f1ZOne ∧
        ∀ i : Fin 3,
          f1ZEqOn W' (D t μ (f1ZCoordY i))
            (f1ZProd 0 0 (f1ZProd 0 0 (C_sup t μ) (f1ZCoordY i)) (f1ZAdjoint 0 (C_sup t μ)))) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W' (C_sup t μ) (C t μ)) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => C_sup x.1 x.2) ∧
      ∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω) ×ˢ W' →
        let fS : (ℂ × E) × F1PhasePt → ℂ := fun z => C_sup z.1.1 z.1.2 d z.2.1 z.2.2
        let fC : (ℂ × E) × F1PhasePt → ℂ := fun z => C z.1.1 z.1.2 d z.2.1 z.2.2
        h5JetEq N p fS fC ∧
        ∀ n ≤ N, iteratedFDeriv ℂ n fS p = iteratedFDeriv ℂ n fC p ∧
          iteratedFDeriv ℝ n fS p = iteratedFDeriv ℝ n fC p) := by
  dsimp only
  let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
  have hD : IsOpen D_t := Metric.isOpen_ball
  -- (1a) Composed edge moving-input Leibniz rule via Unit 1 Clause (5)
  obtain ⟨_, _, _, hCompLeib⟩ :=
    hU1.2.2.2.2 E D_t Ω W_k W_j W_out φ₀₁ φ₁₂
      (fun t μ f q => f (Φ₀₁ t μ q)) (fun t μ f q => f (Φ₁₂ t μ q)) B₀₁ B₁₂
      hD hΩ hWk hWkc (hWkSub.trans hWkbigs) hWj hWjc hWjs
      hWout hWoutc ((hWoutSub.trans hWmidSub).trans hWins)
      (fun t ht μ hμ => ⟨(hMaps t ht μ hμ).1, (hMaps t ht μ hμ).2.1⟩)
      hφ₀₁_fam hφ₁₂_fam hB₀₁_fam hB₁₂_fam
      (fun t ht μ hμ => ⟨(hBskew t ht μ hμ).1, (hBskew t ht μ hμ).2.1⟩)
      hφ₀₁_leib hφ₁₂_leib
  -- Reverse edge fixed-input ODE via Unit 2 Clause (1)
  have hB₀₂_mid : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_in_mid (fun x : ℂ × E => B₀₂ x.1 x.2) :=
    jFamily_restrict hB₀₂_fam (hD.prod hΩ) Subset.rfl hWmid hWmidc hWmidSub
  obtain ⟨_, _, _, hφInv_ode⟩ :=
    hU2.1 E D_t Ω W_in W_in_mid W_k_big W_k φ₀₂ φInv
      (fun t μ f q => f (Φ₀₂ t μ q)) (fun t μ f q => f (ΦInv t μ q)) B₀₂
      hD hΩ hWin hWinc hWins hWmid hWmidc hWmidSub hWkbig hWkbigc hWkbigs hWk hWkc hWkSub
      (fun t ht μ hμ => ⟨(hMaps t ht μ hμ).2.2.1, (hMaps t ht μ hμ).2.2.2.1,
        jLocalOpMap_restrict_tgt (hMaps t ht μ hμ).2.2.2.2.1 hWmid hWmidc hWmidSub,
        (hMaps t ht μ hμ).2.2.2.2.2.1, (hMaps t ht μ hμ).2.2.2.2.2.2⟩)
      hφInv_big hφInv_k hB₀₂_mid
      (fun t ht μ hμ d q hq => (hBskew t ht μ hμ).2.2 d q (hWmidSub hq))
      hφ₀₂_leib
  -- Relative triple associator C = V C_0 via Unit 2 Clause (2)
  have hφInv_in_k : ∀ (m : ℤ) (P : ℂ × E → F1ZSym),
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in P →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k (fun x => φInv x.1 x.2 (P x)) :=
    fun m P hP => jFamily_restrict (hφInv_big m P hP) (hD.prod hΩ) Subset.rfl hWk hWkc hWkSub
  obtain ⟨_, _, _, _, _, _, _, hC_fam, hCadj_fam, hC_init, hC_pt, hC_ident⟩ :=
    hU2.2.1 E R_t Ω W_in W_k W_j W_out Φ₀₁ Φ₁₂ ΦInv φ₀₁ φ₁₂ φInv B₀₁ B₁₂ B₀₂ C_0
      hRt hΩ hWin hWinc hWins hWk hWkc (hWkSub.trans hWkbigs) hWj hWjc hWjs
      hWout hWoutc (hWoutSub.trans hWmidSub)
      hCl
      (fun t ht μ hμ => ⟨(hMaps t ht μ hμ).1, (hMaps t ht μ hμ).2.1,
        jLocalOpMap_restrict_tgt (hMaps t ht μ hμ).2.2.1 hWk hWkc hWkSub⟩)
      hφ₀₁_fam hφ₁₂_fam hφInv_in_k hB₀₁_fam hB₁₂_fam hB₀₂_fam hBskew
      hφ₀₁_leib hφ₁₂_leib
      (fun μ hμ m P hP => (hφInv_ode μ hμ m P hP).2)
      hC0_fam hC0adj_fam hC0_spec
  refine ⟨hCompLeib, hC_fam, hCadj_fam, hC_init,
    fun t ht μ hμ => ⟨(hC_pt t ht μ hμ).1, (hC_pt t ht μ hμ).2.1, (hC_pt t ht μ hμ).2.2.1⟩, ?_, ?_⟩
  · intro m X hX
    let LHS : ℂ × E → F1ZSym := fun x => φ₀₁ x.1 x.2 (φ₁₂ x.1 x.2 (X x))
    let RHS : ℂ × E → F1ZSym := fun x =>
      f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 (f4NegUnitZ (fun τ =>
        f4TripleGen (φ₀₁ τ x.2) (φ₁₂ τ x.2) (φInv τ x.2) (B₀₁ τ x.2) (B₁₂ τ x.2) (B₀₂ τ x.2)) x.1) (C_0 x.2))
        (φ₀₂ x.1 x.2 (X x)))
      (f1ZAdjoint 0 (f1ZProd 0 0 (f4NegUnitZ (fun τ =>
        f4TripleGen (φ₀₁ τ x.2) (φ₁₂ τ x.2) (φInv τ x.2) (B₀₁ τ x.2) (B₁₂ τ x.2) (B₀₂ τ x.2)) x.1) (C_0 x.2)))
    have hX_k : f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k X :=
      jFamily_restrict hX (hD.prod hΩ) Subset.rfl hWk hWkc hWkSub
    have hLHS_fam : f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out LHS :=
      hφ₀₁_fam m _ (hφ₁₂_fam m X hX_k)
    have hEq : ∀ x ∈ D_t ×ˢ Ω, f1ZEqOn W_out (LHS x) (RHS x) := by
      intro x hx
      have hXa : f1ZIsAnalytic m W_k_big (X x) := jFamily_eval hX hx
      have hQ_a : f1ZIsAnalytic m W_in (φ₀₂ x.1 x.2 (X x)) :=
        ((hMaps x.1 hx.1 x.2 hx.2).2.2.2.2.1.2.2.2.2.1 m (X x) hXa).1
      have hInvX : f1ZEqOn W_k (φInv x.1 x.2 (φ₀₂ x.1 x.2 (X x))) (X x) :=
        (hMaps x.1 hx.1 x.2 hx.2).2.2.2.2.2.2 m (X x) hXa
      have hPush : f1ZEqOn W_out (f4TripleAuto (φ₀₁ x.1 x.2) (φ₁₂ x.1 x.2) (φInv x.1 x.2) (φ₀₂ x.1 x.2 (X x))) (LHS x) :=
        (hMaps x.1 hx.1 x.2 hx.2).1.1 _ _ ((hMaps x.1 hx.1 x.2 hx.2).2.1.1 _ _ hInvX)
      have hImpl := (hC_pt x.1 hx.1 x.2 hx.2).2.2.2 m (φ₀₂ x.1 x.2 (X x)) hQ_a
      exact fun d q hq => (hPush d q hq).symm.trans (hImpl d q hq)
    have hRHS_fam : f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out RHS :=
      jFamily_congr hLHS_fam hEq
    refine ⟨hLHS_fam, hRHS_fam, hEq, fun d N p hp => ?_⟩
    exact jEq_jets hH5 ((hD.prod hΩ).prod hWout) (jFamily_coeff_analytic hLHS_fam d)
      (fun z hz => hEq z.1 hz.1 d z.2 hz.2) N hp
  · intro W' C_sup hW' hW'c hW'sub hSup
    obtain ⟨hEqSup, hSup_fam, _⟩ := hC_ident W' C_sup hW' hW'c hW'sub hSup
    refine ⟨hEqSup, hSup_fam, fun d N p hp => ?_⟩
    exact jEq_jets hH5 ((hD.prod hΩ).prod hW') (jFamily_coeff_analytic hSup_fam d)
      (fun z hz => hEqSup z.1.1 hz.1.1 z.1.2 hz.1.2 d z.2 hz.2) N hp

/-! ### Section 3: Clause (2) — Moving Three-Edge Normalized Module Family & Finite Jets -/

private theorem jSwap_B {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {U_B : Set F1PhasePt} {B : ℂ → E → F1ZSym}
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U_B (fun x : ℂ × E => B x.1 x.2)) :
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × F1PhasePt => B p.1.2 p.1.1 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ω ×ˢ D_t) ×ˢ U_B)) ∧
    (∀ (Kμ : Set E) (Ka : Set ℂ) (KU : Set F1PhasePt),
      IsCompact Kμ → Kμ ⊆ Ω → IsCompact Ka → Ka ⊆ D_t → IsCompact KU → KU ⊆ U_B →
      ∃ M A : ℝ, f1DropHasUniformGevrey (Kμ ×ˢ Ka) KU (fun p => f1ToDrop 1 (B p.2 p.1)) M A) := by
  let sw : (E × ℂ) × F1PhasePt →L[ℂ] (ℂ × E) × F1PhasePt :=
    (((ContinuousLinearMap.snd ℂ E ℂ).prod (ContinuousLinearMap.fst ℂ E ℂ)).comp
      (ContinuousLinearMap.fst ℂ (E × ℂ) F1PhasePt)).prod
      (ContinuousLinearMap.snd ℂ (E × ℂ) F1PhasePt)
  refine ⟨fun l p hp => ((hB.1.2.2.2.2 l).1 (sw p) ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩).comp (sw.analyticAt p),
    fun Kμ Ka KU hKμ hKμs hKa hKas hKU hKUs => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hB.2 (Ka ×ˢ Kμ) KU (hKa.prod hKμ) (Set.prod_mono hKas hKμs) hKU hKUs
  exact ⟨M, A, hM, hA, fun p hp => hG (p.2, p.1) ⟨hp.2, hp.1⟩⟩

private theorem jConst_B {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {U_B : Set F1PhasePt} {B : ℂ → E → F1ZSym}
    (hB : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U_B (fun x : ℂ × E => B x.1 x.2))
    {μ₀ : E} (hμ₀ : μ₀ ∈ Ω) :
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (ℂ × ℂ) × F1PhasePt => B p.1.2 μ₀ (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Set.univ ×ˢ D_t) ×ˢ U_B)) ∧
    (∀ (Kc Ka : Set ℂ) (KU : Set F1PhasePt),
      IsCompact Kc → Kc ⊆ Set.univ → IsCompact Ka → Ka ⊆ D_t → IsCompact KU → KU ⊆ U_B →
      ∃ M A : ℝ, f1DropHasUniformGevrey (Kc ×ˢ Ka) KU (fun p => f1ToDrop 1 (B p.2 μ₀)) M A) := by
  refine ⟨fun l p hp => ((hB.1.2.2.2.2 l).1 ((p.1.2, μ₀), p.2) ⟨⟨hp.1.2, hμ₀⟩, hp.2⟩).comp
      (f := fun z : (ℂ × ℂ) × F1PhasePt => ((z.1.2, μ₀), z.2))
      (((((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) F1PhasePt)).analyticAt p).prod
        analyticAt_const).prod ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) F1PhasePt).analyticAt p)),
    fun Kc Ka KU _ _ hKa hKas hKU hKUs => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hB.2 (Ka ×ˢ {μ₀}) KU (hKa.prod isCompact_singleton)
    (Set.prod_mono hKas (Set.singleton_subset_iff.mpr hμ₀)) hKU hKUs
  exact ⟨M, A, hM, hA, fun p hp => hG (p.2, μ₀) ⟨hp.2, rfl⟩⟩

private theorem jConst_flow_holo {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω : Set E} {V_B : Set G1Q}
    {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    (hχ : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B))
    (hη : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B))
    (hlam : AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B))
    (hJ : AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B))
    {μ₀ : E} (hμ₀ : μ₀ ∈ Ω) :
    (∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ μ₀ p.1.2 p.2 i) ((Set.univ ×ˢ D_t) ×ˢ V_B)) ∧
    (∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => η μ₀ p.1.2 p.2 i) ((Set.univ ×ˢ D_t) ×ˢ V_B)) ∧
    AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam μ₀ p.1.2 p.2) ((Set.univ ×ˢ D_t) ×ˢ V_B) ∧
    AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J μ₀ p.1.2 p.2) ((Set.univ ×ˢ D_t) ×ˢ V_B) := by
  let emb : (ℂ × ℂ) × G1Q → (E × ℂ) × G1Q := fun z => ((μ₀, z.1.2), z.2)
  have hemb : ∀ p : (ℂ × ℂ) × G1Q, AnalyticAt ℂ emb p := fun p =>
    (analyticAt_const.prod (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ (ℂ × ℂ) G1Q)).analyticAt p)).prod
      ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) G1Q).analyticAt p)
  exact ⟨fun i p hp => (hχ i (emb p) ⟨⟨hμ₀, hp.1.2⟩, hp.2⟩).comp (hemb p),
    fun i p hp => (hη i (emb p) ⟨⟨hμ₀, hp.1.2⟩, hp.2⟩).comp (hemb p),
    fun p hp => (hlam (emb p) ⟨⟨hμ₀, hp.1.2⟩, hp.2⟩).comp (hemb p),
    fun p hp => (hJ (emb p) ⟨⟨hμ₀, hp.1.2⟩, hp.2⟩).comp (hemb p)⟩

private theorem jEdge_guard_at {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hBuf : T_h_3_fixed_volterra_and_g1_buffers_v1)
    {R_t : ℝ} {Ω : Set E} {V_0 V_1 V_2 V_B : Set G1Q} {rZ rTh : ℝ}
    {N : Set F1PhasePt} {φ : ℂ → E → F1ZSym → F1ZSym} {B : ℂ → E → F1ZSym}
    {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    {M : ℤ → G1ModForm → G1ModForm}
    (hrZ : 0 < rZ) (hrTh : 0 < rTh) {μ₀ : E} (hμ₀ : μ₀ ∈ Ω)
    (hBskew : ∀ t ∈ Metric.ball (0 : ℂ) R_t, g2IsTangentSkewOp (g1Tube V_B rZ rTh) (B t μ₀))
    (hBfam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) (g1Tube V_B rZ rTh) (fun x : ℂ × E => B x.1 x.2))
    (hFlow : g2IsTangentConeFlow (Metric.ball (0 : ℂ) R_t) V_0 V_1 V_2 V_B (fun t => B t μ₀) (χ μ₀) (η μ₀) (lam μ₀) (J μ₀))
    (hχ : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B))
    (hη : ∀ i : Fin 2, AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B))
    (hlam : AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B))
    (hJ : AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B))
    (hMguard : H3BufGuard N (g1ConeDom V_2) (g1ConeDom V_2) (φ 0 μ₀) M)
    (hOde : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m N P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) (g1Tube V_2 rZ rTh) (fun t => φ t μ₀ P) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ l : ℕ, ∀ pt ∈ g1Tube V_1 rZ rTh,
        deriv (fun u => φ u μ₀ P (m - (l : ℤ)) pt.1 pt.2) t =
          f1ZComm 1 m (B t μ₀) (φ t μ₀ P) (m - (l : ℤ)) pt.1 pt.2) :
    ∀ t ∈ Metric.ball (0 : ℂ) R_t,
      H3BufGuard N (g1ConeDom V_2) (g1ConeDom V_1) (φ t μ₀)
        (fun d f => g2TangentEvol (fun a => B a μ₀) (χ μ₀) (η μ₀) (lam μ₀) (J μ₀) (M d f) t) := by
  have hBc := jConst_B hBfam hμ₀
  have hFc := jConst_flow_holo hχ hη hlam hJ hμ₀
  have hV1_sub_V2 : V_1 ⊆ V_2 := hFlow.2.2.2.2.2.2.2.2.1
  have hV1o : IsOpen V_1 := hFlow.2.2.2.2.1
  have h0D : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R_t := hFlow.2.1
  have hG := hBuf.2.1 (E := ℂ) (Ω := Set.univ) (D := Metric.ball (0 : ℂ) R_t)
    (V₀ := V_0) (V₁ := V_1) (V₂ := V_2) (V_B := V_B) (rZ := rZ) (rΘ := rTh)
    (B := fun _ t => B t μ₀) (χ := fun _ => χ μ₀) (η := fun _ => η μ₀)
    (lam := fun _ => lam μ₀) (J := fun _ => J μ₀)
    (N := N) (φ := φ 0 μ₀) (ψ := fun t _ => φ t μ₀) (M := M)
    isOpen_univ (jConvex_ball R_t) hrZ hrTh
    (fun _ _ t ht => hBskew t ht) hBc.1 hBc.2 (fun _ _ => hFlow)
    hFc.1 hFc.2.1 hFc.2.2.1 hFc.2.2.2 hMguard
    (fun _ _ m P hP => by
      obtain ⟨hFam, hDer⟩ := hOde m P hP
      have hFam1 := jFamily_restrict hFam Metric.isOpen_ball Subset.rfl
        (jIsOpen_tube hV1o) (jIsConic_tube V_1 rZ rTh) (jTube_mono hV1_sub_V2 le_rfl le_rfl)
      exact ⟨jFamily_eval hFam h0D, fun a ha => jFamily_eval hFam1 ha,
        fun l => (hFam1.1.2.2.2.2 l).1, fun _ _ _ => rfl, hDer⟩)
  exact fun t ht => hG (0 : ℂ) trivial t ht

private theorem u3Clause2
    (hG1 : T_g_1_local_model_v1)
    (hG1u : T_g_1_family_act_uniform_v1)
    (hG2 : T_g_2_tangent_transport_v1)
    (hNorm : T_h_3_normalized_fixed_volterra_on_parents_v1)
    (hBuf : T_h_3_fixed_volterra_and_g1_buffers_v1)
    (hH5 : T_h_5_finite_analytic_jets_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R_t : ℝ) (Ω : Set E)
    (V₀' Vₘ V₀ V₁ V₂' Vₛ V₂ Vᵦ V_B01 V_B12 V_B02 : Set G1Q)
    (rₘ sₘ r₀ s₀ r₁ s₁ r₂' s₂' rₛ sₛ r₂ s₂ rZ01 rTh01 rZ12 rTh12 rZ02 rTh02 : ℝ)
    (N₀ Nₛ : Set F1PhasePt)
    (φ₀₁ φ₁₂ φ₀₂ φInv : ℂ → E → F1ZSym → F1ZSym)
    (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : ℂ → E → F1PhasePt → F1PhasePt)
    (B₀₁ B₁₂ B₀₂ : ℂ → E → F1ZSym)
    (χ₀₁ η₀₁ χ₁₂ η₁₂ χ₀₂ η₀₂ : E → ℂ → G1Q → G1Q)
    (lam₀₁ J₀₁ lam₁₂ J₁₂ lam₀₂ J₀₂ : E → ℂ → G1Q → ℂ)
    (C : ℂ → E → F1ZSym)
    (M₀₁ M₁₂ M₀₂ MI₀₂ : E → ℤ → G1ModForm → G1ModForm)
    (pt₀ : ℂ → E → G1ModPt) (q₁ : ℂ → E → G1Q)
    (k_sc s₀₁ s₁₂ s₀₂ : ℂ → E → ℂ)
    (hΩ : IsOpen Ω)
    (hV₀' : IsOpen V₀') (hVₘ : IsOpen Vₘ) (hV₀ : IsOpen V₀) (hV₀'m : V₀' ⊆ Vₘ) (hVₘ₀ : Vₘ ⊆ V₀)
    (hV₁ : IsOpen V₁) (hV₂' : IsOpen V₂') (hV₂'p : IsPreconnected V₂') (hV₂'ne : V₂'.Nonempty)
    (hVₛ : IsOpen Vₛ) (hV₂'s : V₂' ⊆ Vₛ) (hVₛ₂ : Vₛ ⊆ V₂) (hV₂ : IsOpen V₂)
    (hVᵦ₀ : Vᵦ ⊆ V₀)
    (hr₀ : 0 < r₀) (hs₀ : 0 < s₀)
    (hrₘ : 0 < rₘ) (hsₘ : 0 < sₘ) (hr₁ : 0 < r₁) (hs₁ : 0 < s₁)
    (hr₂' : 0 < r₂') (hs₂' : 0 < s₂') (hr₂'2 : r₂' ≤ r₂) (hs₂'2 : s₂' ≤ s₂)
    (hrₛ : 0 < rₛ) (hsₛ : 0 < sₛ)
    (hrZ01 : 0 < rZ01) (hrTh01 : 0 < rTh01) (hrZ12 : 0 < rZ12) (hrTh12 : 0 < rTh12)
    (hrZ02 : 0 < rZ02) (hrTh02 : 0 < rTh02)
    (hU₀N₀ : g1Tube V₀ r₀ s₀ ⊆ N₀)
    (hUₛNₛ : g1Tube Vₛ rₛ sₛ ⊆ Nₛ)
    (hOp : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      f1IsLocalOpMap (g1Tube V₁ r₁ s₁) N₀ (φ₀₁ t μ) (fun F p => F (Φ₀₁ t μ p)) ∧
      f1IsLocalOpMap (g1Tube V₂ r₂ s₂) (g1Tube V₁ r₁ s₁) (φ₁₂ t μ) (fun F p => F (Φ₁₂ t μ p)) ∧
      f1IsLocalOpMap (g1Tube V₂ r₂ s₂) N₀ (φ₀₂ t μ) (fun F p => F (Φ₀₂ t μ p)) ∧
      f1IsLocalOpMap N₀ (g1Tube V₂' r₂' s₂') (φInv t μ) (fun F p => F (ΦInv t μ p)) ∧
      (∀ m P, f1ZIsAnalytic m (g1Tube V₂ r₂ s₂) P → f1ZEqOn (g1Tube V₂' r₂' s₂') (φInv t μ (φ₀₂ t μ P)) P) ∧
      (∀ m P, f1ZIsAnalytic m N₀ P → f1ZIsAnalytic m Nₛ (φInv t μ P) ∧
        f1ZEqOn (g1Tube Vₘ rₘ sₘ) (φ₀₂ t μ (φInv t μ P)) P) ∧
      f1FirstUnitClass N₀ (C t μ) ∧
      f1ZEqOn N₀ (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
      f1ZEqOn N₀ (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
      (∀ m P, f1ZIsAnalytic m (g1Tube V₂ r₂ s₂) P →
        f1ZEqOn N₀ (φ₀₁ t μ (φ₁₂ t μ P))
          (f1ZProd m 0 (f1ZProd 0 m (C t μ) (φ₀₂ t μ P)) (f1ZAdjoint 0 (C t μ)))))
    (hC_fam : f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) N₀ (fun x : ℂ × E => C x.1 x.2))
    (hOde01 : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m (g1Tube V₁ r₁ s₁) P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) (g1Tube V₁ rZ01 rTh01) (fun t => φ₀₁ t μ P) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ l : ℕ, ∀ pt ∈ g1Tube V₀ rZ01 rTh01,
        deriv (fun u => φ₀₁ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
          f1ZComm 1 m (B₀₁ t μ) (φ₀₁ t μ P) (m - (l : ℤ)) pt.1 pt.2)
    (hOde12 : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m (g1Tube V₂ r₂ s₂) P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) (g1Tube V₂ rZ12 rTh12) (fun t => φ₁₂ t μ P) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ l : ℕ, ∀ pt ∈ g1Tube V₁ rZ12 rTh12,
        deriv (fun u => φ₁₂ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
          f1ZComm 1 m (B₁₂ t μ) (φ₁₂ t μ P) (m - (l : ℤ)) pt.1 pt.2)
    (hOde02 : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m (g1Tube V₂ r₂ s₂) P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) (g1Tube V₂ rZ02 rTh02) (fun t => φ₀₂ t μ P) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ l : ℕ, ∀ pt ∈ g1Tube V₀ rZ02 rTh02,
        deriv (fun u => φ₀₂ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
          f1ZComm 1 m (B₀₂ t μ) (φ₀₂ t μ P) (m - (l : ℤ)) pt.1 pt.2)
    (hOde02s : ∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m Nₛ P →
      f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_t) (g1Tube Vₛ rZ02 rTh02) (fun t => φ₀₂ t μ P) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ l : ℕ, ∀ pt ∈ g1Tube Vₘ rZ02 rTh02,
        deriv (fun u => φ₀₂ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
          f1ZComm 1 m (B₀₂ t μ) (φ₀₂ t μ P) (m - (l : ℤ)) pt.1 pt.2)
    (hBskew : ∀ μ ∈ Ω, ∀ t ∈ Metric.ball (0 : ℂ) R_t,
      g2IsTangentSkewOp (g1Tube V_B01 rZ01 rTh01) (B₀₁ t μ) ∧
      g2IsTangentSkewOp (g1Tube V_B12 rZ12 rTh12) (B₁₂ t μ) ∧
      g2IsTangentSkewOp (g1Tube V_B02 rZ02 rTh02) (B₀₂ t μ))
    (hB01_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) (g1Tube V_B01 rZ01 rTh01) (fun x : ℂ × E => B₀₁ x.1 x.2))
    (hB12_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) (g1Tube V_B12 rZ12 rTh12) (fun x : ℂ × E => B₁₂ x.1 x.2))
    (hB02_fam : f4FamilyIsAnalytic 1 (Metric.ball (0 : ℂ) R_t ×ˢ Ω) (g1Tube V_B02 rZ02 rTh02) (fun x : ℂ × E => B₀₂ x.1 x.2))
    (hFlows : ∀ μ ∈ Ω,
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) R_t) ∅ V₀ V₁ V_B01 (fun t => B₀₁ t μ) (χ₀₁ μ) (η₀₁ μ) (lam₀₁ μ) (J₀₁ μ) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) R_t) ∅ V₁ V₂ V_B12 (fun t => B₁₂ t μ) (χ₁₂ μ) (η₁₂ μ) (lam₁₂ μ) (J₁₂ μ) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) R_t) Vₛ V₀ V₂ V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) R_t) Vₘ Vₛ Vᵦ V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) R_t) V₂' Vₘ Vₛ V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) R_t) ∅ V₀' V₂' V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ))
    (hFlowAna :
      (∀ i : Fin 2,
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ₀₁ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B01) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η₀₁ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B01) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ₁₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B12) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η₁₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B12) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ₀₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B02) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η₀₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B02)) ∧
      AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam₀₁ p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B01) ∧
      AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J₀₁ p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B01) ∧
      AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam₁₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B12) ∧
      AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J₁₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B12) ∧
      AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam₀₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B02) ∧
      AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J₀₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ Metric.ball (0 : ℂ) R_t) ×ˢ V_B02))
    (hCentral : ∀ μ ∈ Ω,
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₁) f → g1ModIsAnalytic d (g1ConeDom V₁) g →
        g1ModEqOn (g1ConeDom V₁) f g → g1ModEqOn (g1ConeDom V₁) (M₀₁ μ d f) (M₀₁ μ d g)) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom V₁) f → g1ModIsAnalytic d (g1ConeDom V₁) (M₀₁ μ d f)) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₁) f → g1ModIsAnalytic d (g1ConeDom V₁) g →
        g1ModEqOn (g1ConeDom V₁) (M₀₁ μ d (g1ModAdd f g)) (g1ModAdd (M₀₁ μ d f) (M₀₁ μ d g))) ∧
      (∀ d c f, g1ModIsAnalytic d (g1ConeDom V₁) f →
        g1ModEqOn (g1ConeDom V₁) (M₀₁ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₁ μ d f))) ∧
      (∀ m d P f, f1ZIsAnalytic m (g1Tube V₁ r₁ s₁) P → g1ModIsAnalytic d (g1ConeDom V₁) f →
        g1ModEqOn (g1ConeDom V₁) (M₀₁ μ (m + d) (g1Act m P f)) (g1Act m (φ₀₁ 0 μ P) (M₀₁ μ d f))) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₂) f → g1ModIsAnalytic d (g1ConeDom V₂) g →
        g1ModEqOn (g1ConeDom V₂) f g → g1ModEqOn (g1ConeDom V₂) (M₁₂ μ d f) (M₁₂ μ d g)) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom V₂) f → g1ModIsAnalytic d (g1ConeDom V₂) (M₁₂ μ d f)) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₂) f → g1ModIsAnalytic d (g1ConeDom V₂) g →
        g1ModEqOn (g1ConeDom V₂) (M₁₂ μ d (g1ModAdd f g)) (g1ModAdd (M₁₂ μ d f) (M₁₂ μ d g))) ∧
      (∀ d c f, g1ModIsAnalytic d (g1ConeDom V₂) f →
        g1ModEqOn (g1ConeDom V₂) (M₁₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₁₂ μ d f))) ∧
      (∀ m d P f, f1ZIsAnalytic m (g1Tube V₂ r₂ s₂) P → g1ModIsAnalytic d (g1ConeDom V₂) f →
        g1ModEqOn (g1ConeDom V₂) (M₁₂ μ (m + d) (g1Act m P f)) (g1Act m (φ₁₂ 0 μ P) (M₁₂ μ d f))) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₂) f → g1ModIsAnalytic d (g1ConeDom V₂) g →
        g1ModEqOn (g1ConeDom V₂) f g → g1ModEqOn (g1ConeDom V₂) (M₀₂ μ d f) (M₀₂ μ d g)) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom V₂) f → g1ModIsAnalytic d (g1ConeDom V₂) (M₀₂ μ d f)) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₂) f → g1ModIsAnalytic d (g1ConeDom V₂) g →
        g1ModEqOn (g1ConeDom V₂) (M₀₂ μ d (g1ModAdd f g)) (g1ModAdd (M₀₂ μ d f) (M₀₂ μ d g))) ∧
      (∀ d c f, g1ModIsAnalytic d (g1ConeDom V₂) f →
        g1ModEqOn (g1ConeDom V₂) (M₀₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₂ μ d f))) ∧
      (∀ m d P f, f1ZIsAnalytic m (g1Tube V₂ r₂ s₂) P → g1ModIsAnalytic d (g1ConeDom V₂) f →
        g1ModEqOn (g1ConeDom V₂) (M₀₂ μ (m + d) (g1Act m P f)) (g1Act m (φ₀₂ 0 μ P) (M₀₂ μ d f))) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom V₂') f → g1ModIsAnalytic d (g1ConeDom V₂') (M₀₂ μ d f)) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₂') f → g1ModIsAnalytic d (g1ConeDom V₂') g →
        g1ModEqOn (g1ConeDom V₂') f g → g1ModEqOn (g1ConeDom V₂') (M₀₂ μ d f) (M₀₂ μ d g)) ∧
      (∀ d c f, g1ModIsAnalytic d (g1ConeDom V₂') f →
        g1ModEqOn (g1ConeDom V₂') (M₀₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₂ μ d f))) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom Vₛ) f → g1ModIsAnalytic d (g1ConeDom Vₛ) g →
        g1ModEqOn (g1ConeDom Vₛ) f g → g1ModEqOn (g1ConeDom Vₛ) (M₀₂ μ d f) (M₀₂ μ d g)) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom Vₛ) f → g1ModIsAnalytic d (g1ConeDom Vₛ) g →
        g1ModEqOn (g1ConeDom Vₛ) (M₀₂ μ d (g1ModAdd f g)) (g1ModAdd (M₀₂ μ d f) (M₀₂ μ d g))) ∧
      (∀ d c f, g1ModIsAnalytic d (g1ConeDom Vₛ) f →
        g1ModEqOn (g1ConeDom Vₛ) (M₀₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₂ μ d f))) ∧
      (∀ m d P f, f1ZIsAnalytic m Nₛ P → g1ModIsAnalytic d (g1ConeDom Vₛ) f →
        g1ModEqOn (g1ConeDom Vₛ) (M₀₂ μ (m + d) (g1Act m P f)) (g1Act m (φ₀₂ 0 μ P) (M₀₂ μ d f))) ∧
      (∀ d f, g1ModIsAnalytic d (g1ConeDom Vₛ) f →
        g1ModIsAnalytic d (g1ConeDom Vₛ) (M₀₂ μ d f) ∧ g1ModIsAnalytic d (g1ConeDom Vₛ) (MI₀₂ μ d f) ∧
        g1ModEqOn (g1ConeDom Vₛ) (MI₀₂ μ d (M₀₂ μ d f)) f ∧ g1ModEqOn (g1ConeDom Vₛ) (M₀₂ μ d (MI₀₂ μ d f)) f) ∧
      (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₂') f → g1ModIsAnalytic d (g1ConeDom V₂') g →
        g1ModEqOn (g1ConeDom V₂') f g → g1ModEqOn (g1ConeDom V₂') (MI₀₂ μ d f) (MI₀₂ μ d g)))
    (hM01_fam : ∀ (d : ℤ) (g : ℂ × E → G1ModForm),
      (∀ x ∈ Metric.ball (0 : ℂ) R_t ×ˢ Ω, g1ModIsAnalytic d (g1ConeDom V₁) (g x)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => g p.1 r p.2.1 p.2.2) ((Metric.ball (0 : ℂ) R_t ×ˢ Ω) ×ˢ g1ConeDom V₁)) →
      (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kt → Kt ⊆ Metric.ball (0 : ℂ) R_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ g1ConeDom V₁ →
        ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW g M A) →
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => M₀₁ p.1.2 d (g p.1) r p.2.1 p.2.2)
        ((Metric.ball (0 : ℂ) R_t ×ˢ Ω) ×ˢ g1ConeDom V₁)) ∧
      (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kt → Kt ⊆ Metric.ball (0 : ℂ) R_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ g1ConeDom V₁ →
        ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW (fun p => M₀₁ p.2 d (g p)) M A))
    (hM1202_fam : ∀ (d : ℤ) (f : E → G1ModForm),
      (∀ μ ∈ Ω, g1ModIsAnalytic d (g1ConeDom V₂) (f μ)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => f p.1 r p.2.1 p.2.2) (Ω ×ˢ g1ConeDom V₂)) →
      (∀ (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ g1ConeDom V₂ →
        ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW f M A) →
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => M₁₂ p.1 d (f p.1) r p.2.1 p.2.2) (Ω ×ˢ g1ConeDom V₂)) ∧
      (∀ (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ g1ConeDom V₂ →
        ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW (fun μ => M₁₂ μ d (f μ)) M A) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => M₀₂ p.1 d (f p.1) r p.2.1 p.2.2) (Ω ×ˢ g1ConeDom V₂)) ∧
      (∀ (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ g1ConeDom V₂ →
        ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW (fun μ => M₀₂ μ d (f μ)) M A))
    (hpt₀_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => pt₀ x.1 x.2) (Metric.ball (0 : ℂ) R_t ×ˢ Ω))
    (hq₁_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => q₁ x.1 x.2) (Metric.ball (0 : ℂ) R_t ×ˢ Ω))
    (hs₀₁_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => s₀₁ x.1 x.2) (Metric.ball (0 : ℂ) R_t ×ˢ Ω))
    (hs₁₂_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => s₁₂ x.1 x.2) (Metric.ball (0 : ℂ) R_t ×ˢ Ω))
    (hs₀₂_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => s₀₂ x.1 x.2) (Metric.ball (0 : ℂ) R_t ×ˢ Ω))
    (hCal : ∀ t ∈ Metric.ball (0 : ℂ) R_t, ∀ μ ∈ Ω,
      pt₀ t μ ∈ g1ConeDom V₀' ∧ q₁ t μ ∈ V₁ ∧ k_sc t μ ≠ 0 ∧
      Φ₀₁ t μ (![0, (pt₀ t μ).1 0, (pt₀ t μ).1 1], ![1, 0, 0]) =
        (![0, q₁ t μ 0, q₁ t μ 1], ![k_sc t μ, 0, 0]) ∧
      s₀₁ t μ ≠ 0 ∧ s₁₂ t μ ≠ 0 ∧ s₀₁ t μ * s₁₂ t μ = s₀₂ t μ ∧
      g3LeadingCoeff (fun f => g2TangentEvol (fun a => B₀₁ a μ) (χ₀₁ μ) (η₀₁ μ) (lam₀₁ μ) (J₀₁ μ) (M₀₁ μ 0 f) t) (pt₀ t μ) ≠ 0 ∧
      g3LeadingCoeff (fun f => g2TangentEvol (fun a => B₁₂ a μ) (χ₁₂ μ) (η₁₂ μ) (lam₁₂ μ) (J₁₂ μ) (M₁₂ μ 0 f) t) (q₁ t μ, 1) ≠ 0 ∧
      g3LeadingCoeff (fun f => g2TangentEvol (fun a => B₀₂ a μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) (M₀₂ μ 0 f) t) (pt₀ t μ) ≠ 0) :
    let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
    let W₀' := g1ConeDom V₀'
    let W₂ := g1ConeDom V₂
    let S₀₁ := fun μ t m => g2TangentEvol (fun a => B₀₁ a μ) (χ₀₁ μ) (η₀₁ μ) (lam₀₁ μ) (J₀₁ μ) m t
    let S₁₂ := fun μ t m => g2TangentEvol (fun a => B₁₂ a μ) (χ₁₂ μ) (η₁₂ μ) (lam₁₂ μ) (J₁₂ μ) m t
    let S₀₂ := fun μ t m => g2TangentEvol (fun a => B₀₂ a μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) m t
    let T₀₁ := fun t μ d f => S₀₁ μ t (M₀₁ μ d f)
    let T₁₂ := fun t μ d f => S₁₂ μ t (M₁₂ μ d f)
    let T₀₂ := fun t μ d f => S₀₂ μ t (M₀₂ μ d f)
    let e₀₁ := fun t μ => g3LeadingCoeff (T₀₁ t μ 0) (pt₀ t μ)
    let e₁₂ := fun t μ => g3LeadingCoeff (T₁₂ t μ 0) (q₁ t μ, 1)
    let e₀₂ := fun t μ => g3LeadingCoeff (T₀₂ t μ 0) (pt₀ t μ)
    let τ₀₁ := fun t μ d f => g1ModSmul (s₀₁ t μ / e₀₁ t μ) (T₀₁ t μ d f)
    let τ₁₂ := fun t μ d f => g1ModSmul (s₁₂ t μ / e₁₂ t μ) (T₁₂ t μ d f)
    let τ₀₂ := fun t μ d f => g1ModSmul (s₀₂ t μ / e₀₂ t μ) (T₀₂ t μ d f)
    (∀ t ∈ D_t, ∀ μ ∈ Ω, ∀ d f, g1ModIsAnalytic d W₂ f →
      g1ModEqOn W₀' (τ₀₁ t μ d (τ₁₂ t μ d f)) (g3ActDeg0 (C t μ) (τ₀₂ t μ d f))) ∧
    AnalyticOnNhd ℂ (fun x : ℂ × E => e₀₁ x.1 x.2) (D_t ×ˢ Ω) ∧
    AnalyticOnNhd ℂ (fun x : ℂ × E => e₁₂ x.1 x.2) (D_t ×ˢ Ω) ∧
    AnalyticOnNhd ℂ (fun x : ℂ × E => e₀₂ x.1 x.2) (D_t ×ˢ Ω) ∧
    ∀ (d : ℤ) (f : E → G1ModForm),
      (∀ μ ∈ Ω, g1ModIsAnalytic d W₂ (f μ)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => f p.1 r p.2.1 p.2.2) (Ω ×ˢ W₂)) →
      (∀ (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₂ →
        ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW f M A) →
      let LHS : ℂ × E → G1ModForm := fun x => τ₀₁ x.1 x.2 d (τ₁₂ x.1 x.2 d (f x.2))
      let RHS : ℂ × E → G1ModForm := fun x => g3ActDeg0 (C x.1 x.2) (τ₀₂ x.1 x.2 d (f x.2))
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => LHS p.1 r p.2.1 p.2.2)
        ((D_t ×ˢ Ω) ×ˢ W₀')) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => RHS p.1 r p.2.1 p.2.2)
        ((D_t ×ˢ Ω) ×ˢ W₀')) ∧
      (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₀' →
        (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW LHS M A) ∧
        (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW RHS M A)) ∧
      ∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω) ×ˢ W₀' →
        let fL : (ℂ × E) × G1ModPt → ℂ := fun z => LHS z.1 r z.2.1 z.2.2
        let fR : (ℂ × E) × G1ModPt → ℂ := fun z => RHS z.1 r z.2.1 z.2.2
        h5JetEq N p fL fR ∧
        ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
          iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p := by
  dsimp only
  let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
  have hD : IsOpen D_t := Metric.isOpen_ball
  let S₀₁ := fun μ t m => g2TangentEvol (fun a => B₀₁ a μ) (χ₀₁ μ) (η₀₁ μ) (lam₀₁ μ) (J₀₁ μ) m t
  let S₁₂ := fun μ t m => g2TangentEvol (fun a => B₁₂ a μ) (χ₁₂ μ) (η₁₂ μ) (lam₁₂ μ) (J₁₂ μ) m t
  let S₀₂ := fun μ t m => g2TangentEvol (fun a => B₀₂ a μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) m t
  let T₀₁ := fun t μ d f => S₀₁ μ t (M₀₁ μ d f)
  let T₁₂ := fun t μ d f => S₁₂ μ t (M₁₂ μ d f)
  let T₀₂ := fun t μ d f => S₀₂ μ t (M₀₂ μ d f)
  let e₀₁ := fun t μ => g3LeadingCoeff (T₀₁ t μ 0) (pt₀ t μ)
  let e₁₂ := fun t μ => g3LeadingCoeff (T₁₂ t μ 0) (q₁ t μ, 1)
  let e₀₂ := fun t μ => g3LeadingCoeff (T₀₂ t μ 0) (pt₀ t μ)
  let τ₀₁ := fun t μ d f => g1ModSmul (s₀₁ t μ / e₀₁ t μ) (T₀₁ t μ d f)
  let τ₁₂ := fun t μ d f => g1ModSmul (s₁₂ t μ / e₁₂ t μ) (T₁₂ t μ d f)
  let τ₀₂ := fun t μ d f => g1ModSmul (s₀₂ t μ / e₀₂ t μ) (T₀₂ t μ d f)
  -- (2a) Exact degree-d normalized triple module associator at every (t, μ) ∈ D_t ×ˢ Ω
  have hTriple : ∀ t ∈ D_t, ∀ μ ∈ Ω, ∀ d f, g1ModIsAnalytic d (g1ConeDom V₂) f →
      g1ModEqOn (g1ConeDom V₀') (τ₀₁ t μ d (τ₁₂ t μ d f)) (g3ActDeg0 (C t μ) (τ₀₂ t μ d f)) := by
    intro t ht μ hμ
    have hM := hCentral μ hμ
    have hFl := hFlows μ hμ
    have hG01 := jEdge_guard_at hBuf hrZ01 hrTh01 hμ (fun a ha => (hBskew μ hμ a ha).1) hB01_fam
      hFl.1 (fun i => (hFlowAna.1 i).1) (fun i => (hFlowAna.1 i).2.1)
      hFlowAna.2.1 hFlowAna.2.2.1
      ⟨hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2.1⟩ (hOde01 μ hμ) t ht
    have hG12 := jEdge_guard_at hBuf hrZ12 hrTh12 hμ (fun a ha => (hBskew μ hμ a ha).2.1) hB12_fam
      hFl.2.1 (fun i => (hFlowAna.1 i).2.2.1) (fun i => (hFlowAna.1 i).2.2.2.1)
      hFlowAna.2.2.2.1 hFlowAna.2.2.2.2.1
      ⟨hM.2.2.2.2.2.1, hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.1⟩
      (hOde12 μ hμ) t ht
    have hG02 := jEdge_guard_at hBuf hrZ02 hrTh02 hμ (fun a ha => (hBskew μ hμ a ha).2.2) hB02_fam
      hFl.2.2.1 (fun i => (hFlowAna.1 i).2.2.2.2.1) (fun i => (hFlowAna.1 i).2.2.2.2.2)
      hFlowAna.2.2.2.2.2.1 hFlowAna.2.2.2.2.2.2
      ⟨hM.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hM.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      (hOde02 μ hμ) t ht
    have hG02s := jEdge_guard_at hBuf hrZ02 hrTh02 hμ (fun a ha => (hBskew μ hμ a ha).2.2) hB02_fam
      hFl.2.2.2.2.1 (fun i => (hFlowAna.1 i).2.2.2.2.1) (fun i => (hFlowAna.1 i).2.2.2.2.2)
      hFlowAna.2.2.2.2.2.1 hFlowAna.2.2.2.2.2.2
      ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun d f hf => (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 d f hf).1,
       hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      (hOde02s μ hμ) t ht
    have hBc02 := jConst_B hB02_fam hμ
    have hFc02 := jConst_flow_holo (fun i => (hFlowAna.1 i).2.2.2.2.1) (fun i => (hFlowAna.1 i).2.2.2.2.2)
      hFlowAna.2.2.2.2.2.1 hFlowAna.2.2.2.2.2.2 hμ
    have hVolt := hBuf.1 (E := ℂ) (Ω := Set.univ) (D := D_t)
      (V₀' := V₀') (Vₘ := Vₘ) (V₀ := V₀) (Vₛ := Vₛ) (V₂' := V₂') (Vₐ := ∅) (Vᵦ := Vᵦ)
      (W₀ := Vₛ) (W₁ := V₀) (W₂ := V₂) (V_B := V_B02) (rZ := rZ02) (rΘ := rTh02)
      (B := fun _ a => B₀₂ a μ) (χ := fun _ => χ₀₂ μ) (η := fun _ => η₀₂ μ)
      (lam := fun _ => lam₀₂ μ) (J := fun _ => J₀₂ μ) (MI₀₂ μ)
      isOpen_univ (jConvex_ball R_t) hrZ02 hrTh02 hVᵦ₀ Subset.rfl
      (fun _ _ a ha => (hBskew μ hμ a ha).2.2) hBc02.1 hBc02.2
      hFc02.1 hFc02.2.1 hFc02.2.2.1 hFc02.2.2.2
      (fun _ _ => hFl.2.2.2.1) (fun _ _ => hFl.2.2.2.2.1) (fun _ _ => hFl.2.2.2.2.2) (fun _ _ => hFl.2.2.1)
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (0 : ℂ) trivial t ht
    have hOpt := hOp t ht μ hμ
    have hCalt := hCal t ht μ hμ
    exact hNorm V₀' Vₘ V₀ V₁ V₂' Vₛ V₂ r₀ s₀ rₘ sₘ r₀ s₀ r₁ s₁ r₂' s₂' rₛ sₛ r₂ s₂
      N₀ Nₛ (φ₀₁ t μ) (φ₁₂ t μ) (φ₀₂ t μ) (φInv t μ)
      (Φ₀₁ t μ) (Φ₁₂ t μ) (Φ₀₂ t μ) (ΦInv t μ)
      (C t μ) (T₀₁ t μ) (T₁₂ t μ) (M₀₂ μ) (MI₀₂ μ)
      (fun f => S₀₂ μ t f) (g2TangentEvolInv (fun a => B₀₂ a μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) t)
      (pt₀ t μ) (q₁ t μ) (k_sc t μ) (s₀₁ t μ) (s₁₂ t μ) (s₀₂ t μ)
      hV₀' hVₘ hV₀ hV₀'m hVₘ₀ hV₁ hV₂' hV₂'p hV₂'ne hVₛ hV₂'s hVₛ₂ hV₂
      hr₀ hs₀ le_rfl le_rfl hrₘ hsₘ hr₁ hs₁ hr₂' hs₂' hr₂'2 hs₂'2 hrₛ hsₛ
      hCalt.1 hCalt.2.1 hCalt.2.2.1 hCalt.2.2.2.1
      hCalt.2.2.2.2.1 hCalt.2.2.2.2.2.1 hCalt.2.2.2.2.2.2.1
      ⟨jIsOpen_tube hV₀, jIsConic_tube V₀ r₀ s₀, hU₀N₀⟩
      ⟨jIsOpen_tube hVₛ, jIsConic_tube Vₛ rₛ sₛ, hUₛNₛ⟩
      hOpt.1 hOpt.2.1 hOpt.2.2.1 hOpt.2.2.2.1
      hOpt.2.2.2.2.1 hOpt.2.2.2.2.2.1 (jFamily_eval₂ hC_fam ht hμ)
      hOpt.2.2.2.2.2.2.1 hOpt.2.2.2.2.2.2.2.1 hOpt.2.2.2.2.2.2.2.2.1 hOpt.2.2.2.2.2.2.2.2.2
      hG01 hG12 hG02
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hVolt.1 hVolt.2.1 hG02s
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (fun _ f g _ _ he => hVolt.2.2.1 f g he) hVolt.2.2.2.1 hVolt.2.2.2.2.1
      hVolt.2.2.2.2.2.1 hVolt.2.2.2.2.2.2
      hCalt.2.2.2.2.2.2.2.1 hCalt.2.2.2.2.2.2.2.2.1 hCalt.2.2.2.2.2.2.2.2.2
  -- Joint G.2 engines for all three edges (and dummy-passive-extended 01 edge!)
  have hB01_sw := jSwap_B hB01_fam
  have hB12_sw := jSwap_B hB12_fam
  have hB02_sw := jSwap_B hB02_fam
  have hG2_01 := hG2.2.2.1 E Ω D_t ∅ V₀ V₁ V_B01 rZ01 rTh01
    (fun μ t => B₀₁ t μ) χ₀₁ η₀₁ lam₀₁ J₀₁
    hΩ (jConvex_ball R_t) hrZ01 hrTh01
    (fun μ hμ a ha => (hBskew μ hμ a ha).1) hB01_sw.1 hB01_sw.2
    (fun μ hμ => (hFlows μ hμ).1)
    (fun i => (hFlowAna.1 i).1) (fun i => (hFlowAna.1 i).2.1) hFlowAna.2.1 hFlowAna.2.2.1
  have hG2_12 := hG2.2.2.1 E Ω D_t ∅ V₁ V₂ V_B12 rZ12 rTh12
    (fun μ t => B₁₂ t μ) χ₁₂ η₁₂ lam₁₂ J₁₂
    hΩ (jConvex_ball R_t) hrZ12 hrTh12
    (fun μ hμ a ha => (hBskew μ hμ a ha).2.1) hB12_sw.1 hB12_sw.2
    (fun μ hμ => (hFlows μ hμ).2.1)
    (fun i => (hFlowAna.1 i).2.2.1) (fun i => (hFlowAna.1 i).2.2.2.1) hFlowAna.2.2.2.1 hFlowAna.2.2.2.2.1
  have hG2_02 := hG2.2.2.1 E Ω D_t Vₛ V₀ V₂ V_B02 rZ02 rTh02
    (fun μ t => B₀₂ t μ) χ₀₂ η₀₂ lam₀₂ J₀₂
    hΩ (jConvex_ball R_t) hrZ02 hrTh02
    (fun μ hμ a ha => (hBskew μ hμ a ha).2.2) hB02_sw.1 hB02_sw.2
    (fun μ hμ => (hFlows μ hμ).2.2.1)
    (fun i => (hFlowAna.1 i).2.2.2.2.1) (fun i => (hFlowAna.1 i).2.2.2.2.2) hFlowAna.2.2.2.2.2.1 hFlowAna.2.2.2.2.2.2
  -- Dummy-passive-extended G.2 engine on `ℂ × E` for the composed edge `τ₀₁ ∘ τ₁₂`
  let prB : ((ℂ × E) × ℂ) × F1PhasePt →L[ℂ] (E × ℂ) × F1PhasePt :=
    ((((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) ℂ)).prod
        (ContinuousLinearMap.snd ℂ (ℂ × E) ℂ)).comp
      (ContinuousLinearMap.fst ℂ ((ℂ × E) × ℂ) F1PhasePt)).prod
      (ContinuousLinearMap.snd ℂ ((ℂ × E) × ℂ) F1PhasePt)
  let prF : ((ℂ × E) × ℂ) × G1Q →L[ℂ] (E × ℂ) × G1Q :=
    ((((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) ℂ)).prod
        (ContinuousLinearMap.snd ℂ (ℂ × E) ℂ)).comp
      (ContinuousLinearMap.fst ℂ ((ℂ × E) × ℂ) G1Q)).prod
      (ContinuousLinearMap.snd ℂ ((ℂ × E) × ℂ) G1Q)
  have hG2_01_ext := hG2.2.2.1 (ℂ × E) (D_t ×ˢ Ω) D_t ∅ V₀ V₁ V_B01 rZ01 rTh01
    (fun x t => B₀₁ t x.2) (fun x => χ₀₁ x.2) (fun x => η₀₁ x.2) (fun x => lam₀₁ x.2) (fun x => J₀₁ x.2)
    (hD.prod hΩ) (jConvex_ball R_t) hrZ01 hrTh01
    (fun x hx a ha => (hBskew x.2 hx.2 a ha).1)
    (fun l p hp => (hB01_sw.1 l (prB p) ⟨⟨hp.1.1.2, hp.1.2⟩, hp.2⟩).comp (prB.analyticAt p))
    (fun Kx Ka KU hKx hKxs hKa hKas hKU hKUs => by
      obtain ⟨M, A, hM, hA, hG⟩ := hB01_sw.2 (Prod.snd '' Kx) Ka KU
        (hKx.image continuous_snd) (Set.image_subset_iff.mpr fun z hz => (hKxs hz).2) hKa hKas hKU hKUs
      exact ⟨M, A, hM, hA, fun p hp => hG (p.1.2, p.2) ⟨⟨p.1, hp.1, rfl⟩, hp.2⟩⟩)
    (fun x hx => (hFlows x.2 hx.2).1)
    (fun i p hp => ((hFlowAna.1 i).1 (prF p) ⟨⟨hp.1.1.2, hp.1.2⟩, hp.2⟩).comp (prF.analyticAt p))
    (fun i p hp => ((hFlowAna.1 i).2.1 (prF p) ⟨⟨hp.1.1.2, hp.1.2⟩, hp.2⟩).comp (prF.analyticAt p))
    (fun p hp => (hFlowAna.2.1 (prF p) ⟨⟨hp.1.1.2, hp.1.2⟩, hp.2⟩).comp (prF.analyticAt p))
    (fun p hp => (hFlowAna.2.2.1 (prF p) ⟨⟨hp.1.1.2, hp.1.2⟩, hp.2⟩).comp (prF.analyticAt p))
  -- (2b) Joint holomorphy of the leading normalization denominators e₀₁, e₁₂, e₀₂
  have hGen_ana : ∀ (V : Set G1Q), IsOpen V → g1ModIsAnalytic 0 (g1ConeDom V) g1ModGen :=
    fun V hV => (hG1.1.2.1 V hV).1
  have hGen_hol : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (S : Set X) (V : Set G1Q) (r : ℕ),
      AnalyticOnNhd ℂ (fun _ : X × G1ModPt => g1ModGen r (0 : G1Q) (1 : ℂ)) (S ×ˢ g1ConeDom V) :=
    fun _ _ _ _ _ _ => analyticOnNhd_const
  have hGen_gev : ∀ (X : Type) (S : Set X) (KW : Set G1ModPt),
      ∃ M A : ℝ, g1ModHasUniformGevrey S KW (fun _ : X => g1ModGen) M A := fun _ _ _ =>
    ⟨1, 1, zero_le_one, one_pos, fun _ _ => ⟨zero_le_one, one_pos, fun r _ _ => by
      dsimp only [g1ModGen]; split_ifs with h
      · subst h; simp
      · simp⟩⟩
  have hM01_gen := hM01_fam 0 (fun _ => g1ModGen)
    (fun _ _ => hGen_ana V₁ hV₁)
    (fun r => by
      have hEq : (fun p : (ℂ × E) × G1ModPt => g1ModGen r p.2.1 p.2.2) = fun _ => g1ModGen r 0 1 := by
        funext p; unfold g1ModGen; rfl
      rw [hEq]; exact hGen_hol (ℂ × E) (D_t ×ˢ Ω) V₁ r)
    (fun Kt Kμ KW _ _ _ _ _ _ => hGen_gev (ℂ × E) (Kt ×ˢ Kμ) KW)
  have hM1202_gen := hM1202_fam 0 (fun _ => g1ModGen)
    (fun _ _ => hGen_ana V₂ hV₂)
    (fun r => by
      have hEq : (fun p : E × G1ModPt => g1ModGen r p.2.1 p.2.2) = fun _ => g1ModGen r 0 1 := by
        funext p; unfold g1ModGen; rfl
      rw [hEq]; exact hGen_hol E Ω V₂ r)
    (fun Kμ KW _ _ _ _ => hGen_gev E Kμ KW)
  have hS01_gen_hol := (hG2_01_ext.2.2.1 0 (fun x => M₀₁ x.2 0 g1ModGen)
    (fun x hx => (hCentral x.2 hx.2).2.1 0 g1ModGen (hGen_ana V₁ hV₁))
    hM01_gen.1
    (fun Kx KW hKx hKxs hKW hKWs => by
      obtain ⟨M, A, hG⟩ := hM01_gen.2 (Prod.fst '' Kx) (Prod.snd '' Kx) KW
        (hKx.image continuous_fst) (Set.image_subset_iff.mpr fun z hz => (hKxs hz).1)
        (hKx.image continuous_snd) (Set.image_subset_iff.mpr fun z hz => (hKxs hz).2) hKW hKWs
      exact ⟨M, A, hG.1, hG.2.1, fun x hx => hG.2.2 x ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩⟩)).1 0
  have hS12_gen_hol := (hG2_12.2.2.1 0 (fun μ => M₁₂ μ 0 g1ModGen)
    (fun μ hμ => (hCentral μ hμ).2.2.2.2.2.2.1 0 g1ModGen (hGen_ana V₂ hV₂))
    hM1202_gen.1 hM1202_gen.2.1).1 0
  have hS02_gen_hol := (hG2_02.2.2.1 0 (fun μ => M₀₂ μ 0 g1ModGen)
    (fun μ hμ => (hCentral μ hμ).2.2.2.2.2.2.2.2.2.2.2.1 0 g1ModGen (hGen_ana V₂ hV₂))
    hM1202_gen.2.2.1 hM1202_gen.2.2.2).1 0
  have he₀₁_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => e₀₁ x.1 x.2) (D_t ×ˢ Ω) := by
    intro x hx
    have hp0 : pt₀ x.1 x.2 ∈ g1ConeDom V₀ :=
      ⟨hVₘ₀ (hV₀'m (hCal x.1 hx.1 x.2 hx.2).1.1), (hCal x.1 hx.1 x.2 hx.2).1.2⟩
    exact (hS01_gen_hol ((x, x.1), pt₀ x.1 x.2) ⟨⟨hx, hx.1⟩, hp0⟩).comp
      (f := fun z : ℂ × E => ((z, z.1), pt₀ z.1 z.2))
      ((analyticAt_id.prod ((ContinuousLinearMap.fst ℂ ℂ E).analyticAt x)).prod (hpt₀_ana x hx))
  have he₁₂_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => e₁₂ x.1 x.2) (D_t ×ˢ Ω) := by
    intro x hx
    have hq1 : (q₁ x.1 x.2, (1 : ℂ)) ∈ g1ConeDom V₁ := ⟨(hCal x.1 hx.1 x.2 hx.2).2.1, one_ne_zero⟩
    exact (hS12_gen_hol ((x.2, x.1), (q₁ x.1 x.2, (1 : ℂ))) ⟨⟨hx.2, hx.1⟩, hq1⟩).comp
      (f := fun z : ℂ × E => ((z.2, z.1), (q₁ z.1 z.2, (1 : ℂ))))
      ((((ContinuousLinearMap.snd ℂ ℂ E).analyticAt x).prod ((ContinuousLinearMap.fst ℂ ℂ E).analyticAt x)).prod
        ((hq₁_ana x hx).prod analyticAt_const))
  have he₀₂_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => e₀₂ x.1 x.2) (D_t ×ˢ Ω) := by
    intro x hx
    have hp0 : pt₀ x.1 x.2 ∈ g1ConeDom V₀ :=
      ⟨hVₘ₀ (hV₀'m (hCal x.1 hx.1 x.2 hx.2).1.1), (hCal x.1 hx.1 x.2 hx.2).1.2⟩
    exact (hS02_gen_hol ((x.2, x.1), pt₀ x.1 x.2) ⟨⟨hx.2, hx.1⟩, hp0⟩).comp
      (f := fun z : ℂ × E => ((z.2, z.1), pt₀ z.1 z.2))
      ((((ContinuousLinearMap.snd ℂ ℂ E).analyticAt x).prod ((ContinuousLinearMap.fst ℂ ℂ E).analyticAt x)).prod
        (hpt₀_ana x hx))
  have hc₀₁_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => s₀₁ x.1 x.2 / e₀₁ x.1 x.2) (D_t ×ˢ Ω) :=
    fun x hx => (hs₀₁_ana x hx).div (he₀₁_ana x hx) (hCal x.1 hx.1 x.2 hx.2).2.2.2.2.2.2.2.1
  have hc₁₂_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => s₁₂ x.1 x.2 / e₁₂ x.1 x.2) (D_t ×ˢ Ω) :=
    fun x hx => (hs₁₂_ana x hx).div (he₁₂_ana x hx) (hCal x.1 hx.1 x.2 hx.2).2.2.2.2.2.2.2.2.1
  have hc₀₂_ana : AnalyticOnNhd ℂ (fun x : ℂ × E => s₀₂ x.1 x.2 / e₀₂ x.1 x.2) (D_t ×ˢ Ω) :=
    fun x hx => (hs₀₂_ana x hx).div (he₀₂_ana x hx) (hCal x.1 hx.1 x.2 hx.2).2.2.2.2.2.2.2.2.2
  refine ⟨hTriple, he₀₁_ana, he₁₂_ana, he₀₂_ana, ?_⟩
  -- (2c) Moving module family: joint holomorphy, compact-uniform Gevrey-1 bounds, and finite jets
  intro d f hf_pt hf_hol hf_gev
  let LHS : ℂ × E → G1ModForm := fun x => τ₀₁ x.1 x.2 d (τ₁₂ x.1 x.2 d (f x.2))
  let RHS : ℂ × E → G1ModForm := fun x => g3ActDeg0 (C x.1 x.2) (τ₀₂ x.1 x.2 d (f x.2))
  obtain ⟨hM12_hol, hM12_gev, hM02_hol, hM02_gev⟩ := hM1202_fam d f hf_pt hf_hol hf_gev
  -- Step A: `T₁₂(t, μ, d, f μ)` and `τ₁₂(t, μ, d, f μ)` on `W₁`
  obtain ⟨hS12_hol, hS12_gev⟩ := hG2_12.2.2.1 d (fun μ => M₁₂ μ d (f μ))
    (fun μ hμ => (hCentral μ hμ).2.2.2.2.2.2.1 d (f μ) (hf_pt μ hμ)) hM12_hol hM12_gev
  have hT12_hol : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (ℂ × E) × G1ModPt => T₁₂ p.1.1 p.1.2 d (f p.1.2) r p.2.1 p.2.2) ((D_t ×ˢ Ω) ×ˢ g1ConeDom V₁) := by
    intro r p hp
    exact (hS12_hol r ((p.1.2, p.1.1), p.2) ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩).comp
      (f := fun z : (ℂ × E) × G1ModPt => ((z.1.2, z.1.1), z.2))
      (((((ContinuousLinearMap.snd ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) G1ModPt)).analyticAt p).prod
        (((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) G1ModPt)).analyticAt p)).prod
        ((ContinuousLinearMap.snd ℂ (ℂ × E) G1ModPt).analyticAt p))
  have hT12_gev : ∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
      IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ g1ConeDom V₁ →
      ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW (fun x => T₁₂ x.1 x.2 d (f x.2)) M A := by
    intro Kt Kμ KW hKt hKts hKμ hKμs hKW hKWs
    obtain ⟨Ct, hCt, hKtCt, hCts, hRad⟩ := jCompact_radial_hull hKt hKts
    obtain ⟨M, A, hM, hA, hB⟩ := hS12_gev Kμ Ct KW hKμ hKμs hCt hCts hRad hKW hKWs
    exact ⟨M, A, hM, hA, fun x hx => hB (x.2, x.1) ⟨hx.2, hKtCt hx.1⟩⟩
  have hτ12_joint := jMod_smul_joint hc₁₂_ana hT12_hol
    (fun Kx KW hKx hKxs hKW hKWs => by
      obtain ⟨M, A, hM, hA, hB⟩ := hT12_gev (Prod.fst '' Kx) (Prod.snd '' Kx) KW
        (hKx.image continuous_fst) (Set.image_subset_iff.mpr fun z hz => (hKxs hz).1)
        (hKx.image continuous_snd) (Set.image_subset_iff.mpr fun z hz => (hKxs hz).2) hKW hKWs
      exact ⟨M, A, hM, hA, fun x hx => hB x ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩⟩)
  have hτ12_pt : ∀ x ∈ D_t ×ˢ Ω, g1ModIsAnalytic d (g1ConeDom V₁) (τ₁₂ x.1 x.2 d (f x.2)) := fun x hx =>
    jG1Mod_smul_analytic _ ((hG2_12.1 x.2 hx.2 d _ ((hCentral x.2 hx.2).2.2.2.2.2.2.1 d (f x.2) (hf_pt x.2 hx.2))).2.1 x.1 hx.1).1
  -- Step B: Push `τ₁₂` through `M₀₁` and `S₀₁` via `ℂ × E` dummy passive extension, then restrict to diagonal
  obtain ⟨hM01_hol, hM01_gev⟩ := hM01_fam d (fun x => τ₁₂ x.1 x.2 d (f x.2))
    hτ12_pt hτ12_joint.1
    (fun Kt Kμ KW hKt hKts hKμ hKμs hKW hKWs =>
      hτ12_joint.2 (Kt ×ˢ Kμ) KW (hKt.prod hKμ) (Set.prod_mono hKts hKμs) hKW hKWs)
  obtain ⟨hS01_hol, hS01_gev⟩ := hG2_01_ext.2.2.1 d (fun x => M₀₁ x.2 d (τ₁₂ x.1 x.2 d (f x.2)))
    (fun x hx => (hCentral x.2 hx.2).2.1 d _ (hτ12_pt x hx))
    hM01_hol
    (fun Kx KW hKx hKxs hKW hKWs => by
      obtain ⟨M, A, hM, hA, hB⟩ := hM01_gev (Prod.fst '' Kx) (Prod.snd '' Kx) KW
        (hKx.image continuous_fst) (Set.image_subset_iff.mpr fun z hz => (hKxs hz).1)
        (hKx.image continuous_snd) (Set.image_subset_iff.mpr fun z hz => (hKxs hz).2) hKW hKWs
      exact ⟨M, A, hM, hA, fun x hx => hB x ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩⟩)
  have hT01_comp_hol : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (ℂ × E) × G1ModPt => T₀₁ p.1.1 p.1.2 d (τ₁₂ p.1.1 p.1.2 d (f p.1.2)) r p.2.1 p.2.2)
      ((D_t ×ˢ Ω) ×ˢ g1ConeDom V₀') := by
    intro r p hp
    have hp0 : p.2 ∈ g1ConeDom V₀ := ⟨hVₘ₀ (hV₀'m hp.2.1), hp.2.2⟩
    exact (hS01_hol r ((p.1, p.1.1), p.2) ⟨⟨hp.1, hp.1.1⟩, hp0⟩).comp
      (f := fun z : (ℂ × E) × G1ModPt => ((z.1, z.1.1), z.2))
      ((((ContinuousLinearMap.fst ℂ (ℂ × E) G1ModPt).analyticAt p).prod
        (((ContinuousLinearMap.fst ℂ ℂ E).comp (ContinuousLinearMap.fst ℂ (ℂ × E) G1ModPt)).analyticAt p)).prod
        ((ContinuousLinearMap.snd ℂ (ℂ × E) G1ModPt).analyticAt p))
  have hT01_comp_gev : ∀ (Kx : Set (ℂ × E)) (KW : Set G1ModPt),
      IsCompact Kx → Kx ⊆ D_t ×ˢ Ω → IsCompact KW → KW ⊆ g1ConeDom V₀' →
      ∃ M A : ℝ, g1ModHasUniformGevrey Kx KW (fun x => T₀₁ x.1 x.2 d (τ₁₂ x.1 x.2 d (f x.2))) M A := by
    intro Kx KW hKx hKxs hKW hKWs
    have hKt : IsCompact (Prod.fst '' Kx) := hKx.image continuous_fst
    obtain ⟨Ct, hCt, hKtCt, hCts, hRad⟩ :=
      jCompact_radial_hull hKt (Set.image_subset_iff.mpr fun z hz => (hKxs hz).1)
    have hKW0 : KW ⊆ g1ConeDom V₀ := fun qt hqt => ⟨hVₘ₀ (hV₀'m (hKWs hqt).1), (hKWs hqt).2⟩
    obtain ⟨M, A, hM, hA, hB⟩ := hS01_gev Kx Ct KW hKx hKxs hCt hCts hRad hKW hKW0
    exact ⟨M, A, hM, hA, fun x hx => hB (x, x.1) ⟨hx, hKtCt ⟨x, hx, rfl⟩⟩⟩
  have hLHS_joint := jMod_smul_joint hc₀₁_ana hT01_comp_hol hT01_comp_gev
  -- Step C: `RHS` joint holomorphy via pointwise equality on open `(D_t ×ˢ Ω) ×ˢ W₀'`,
  --         and `RHS` uniform Gevrey via `T_g_1_family_act_uniform_v1`!
  have hEqMod : ∀ (r : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω) ×ˢ g1ConeDom V₀' →
      LHS p.1 r p.2.1 p.2.2 = RHS p.1 r p.2.1 p.2.2 := fun r p hp =>
    hTriple p.1.1 hp.1.1 p.1.2 hp.1.2 d (f p.1.2) (hf_pt p.1.2 hp.1.2) r p.2 hp.2
  have hQopen : IsOpen ((D_t ×ˢ Ω) ×ˢ g1ConeDom V₀') := (hD.prod hΩ).prod (jIsOpen_coneDom hV₀')
  have hRHS_hol : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (ℂ × E) × G1ModPt => RHS p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω) ×ˢ g1ConeDom V₀') :=
    fun r p hp => (hLHS_joint.1 r p hp).congr
      (Filter.eventually_of_mem (hQopen.mem_nhds hp) fun z hz => hEqMod r z hz)
  -- Uniform Gevrey bound on `τ₀₂` + `T_g_1_family_act_uniform_v1` for `RHS`
  obtain ⟨_, hS02_gev⟩ := hG2_02.2.2.1 d (fun μ => M₀₂ μ d (f μ))
    (fun μ hμ => (hCentral μ hμ).2.2.2.2.2.2.2.2.2.2.2.1 d (f μ) (hf_pt μ hμ)) hM02_hol hM02_gev
  have hRHS_gev : ∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
      IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ g1ConeDom V₀' →
      ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW RHS M A := by
    intro Kt Kμ KW hKt hKts hKμ hKμs hKW hKWs
    have hSubU0 : g1Tube V₀' r₀ s₀ ⊆ N₀ :=
      (jTube_mono (hV₀'m.trans hVₘ₀) le_rfl le_rfl).trans hU₀N₀
    have hτ02_gev : ∀ K : Set G1ModPt, IsCompact K → K ⊆ g1ConeDom V₀' →
        ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) K (fun x => τ₀₂ x.1 x.2 d (f x.2)) M A := by
      intro K hK hKs
      obtain ⟨Ct, hCt, hKtCt, hCts, hRad⟩ := jCompact_radial_hull hKt hKts
      have hK0 : K ⊆ g1ConeDom V₀ := fun qt hqt => ⟨hVₘ₀ (hV₀'m (hKs hqt).1), (hKs hqt).2⟩
      obtain ⟨M, A, hM, hA, hB⟩ := hS02_gev Kμ Ct K hKμ hKμs hCt hCts hRad hK hK0
      have hcCont : ContinuousOn (fun x : ℂ × E => s₀₂ x.1 x.2 / e₀₂ x.1 x.2) (Kt ×ˢ Kμ) :=
        fun x hx => (hc₀₂_ana x ⟨hKts hx.1, hKμs hx.2⟩).continuousAt.continuousWithinAt
      obtain ⟨Mc, hMc⟩ := (hKt.prod hKμ).exists_bound_of_continuousOn hcCont
      let Mc' := max Mc 0
      refine ⟨Mc' * M, A, mul_nonneg (le_max_right _ _) hM, hA, fun x hx =>
        ⟨mul_nonneg (le_max_right _ _) hM, hA, fun r qt hqt => ?_⟩⟩
      change ‖(s₀₂ x.1 x.2 / e₀₂ x.1 x.2) * S₀₂ x.2 x.1 (M₀₂ x.2 d (f x.2)) r qt.1 qt.2‖ ≤ _
      rw [norm_mul]
      calc
        ‖s₀₂ x.1 x.2 / e₀₂ x.1 x.2‖ * ‖S₀₂ x.2 x.1 (M₀₂ x.2 d (f x.2)) r qt.1 qt.2‖
            ≤ Mc' * (M * A ^ r * (r.factorial : ℝ)) :=
              mul_le_mul ((hMc x hx).trans (le_max_left _ _))
                ((hB (x.2, x.1) ⟨hx.2, hKtCt hx.1⟩).2.2 r qt hqt) (norm_nonneg _) (le_max_right _ _)
        _ = Mc' * M * A ^ r * (r.factorial : ℝ) := by ring
    exact hG1u (ℂ × E) (Kt ×ˢ Kμ) V₀' r₀ s₀ 0 d (fun x => C x.1 x.2) (fun x => τ₀₂ x.1 x.2 d (f x.2))
      hV₀' hr₀ hs₀
      (fun x hx => jFamily_eval (jFamily_restrict hC_fam (hD.prod hΩ) Subset.rfl
        (jIsOpen_tube hV₀') (jIsConic_tube V₀' r₀ s₀) hSubU0) ⟨hKts hx.1, hKμs hx.2⟩)
      (fun x hx => by
        have h0 := (hG2_02.1 x.2 (hKμs hx.2) d _ ((hCentral x.2 (hKμs hx.2)).2.2.2.2.2.2.2.2.2.2.2.1 d (f x.2) (hf_pt x.2 (hKμs hx.2)))).2.1 x.1 (hKts hx.1)
        have hSubW : g1ConeDom V₀' ⊆ g1ConeDom V₀ := fun qt hqt => ⟨hVₘ₀ (hV₀'m hqt.1), hqt.2⟩
        have hT02' : g1ModIsAnalytic d (g1ConeDom V₀') (T₀₂ x.1 x.2 d (f x.2)) :=
          ⟨jIsOpen_coneDom hV₀', fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩, fun qt hqt => hqt.2,
           fun r => ⟨(h0.1.2.2.2.1 r).1.mono hSubW, fun qt hqt => (h0.1.2.2.2.1 r).2 qt (hSubW hqt)⟩,
           fun K hK hKs => h0.1.2.2.2.2 K hK (hKs.trans hSubW)⟩
        exact jG1Mod_smul_analytic _ hT02')
      (fun K hK hKs => hC_fam.2 (Kt ×ˢ Kμ) K (hKt.prod hKμ) (Set.prod_mono hKts hKμs) hK (hKs.trans hSubU0))
      hτ02_gev KW hKW hKWs
  refine ⟨hLHS_joint.1, hRHS_hol, fun Kt Kμ KW hKt hKts hKμ hKμs hKW hKWs =>
    ⟨hLHS_joint.2 (Kt ×ˢ Kμ) KW (hKt.prod hKμ) (Set.prod_mono hKts hKμs) hKW hKWs,
     hRHS_gev Kt Kμ KW hKt hKts hKμ hKμs hKW hKWs⟩, fun r N p hp => ?_⟩
  exact jEq_jets hH5 hQopen (hLHS_joint.1 r) (hEqMod r) N hp

/-! ### Section 4: Clause (3) — Retained Compact Parameter Cover & Uniform Gevrey / Finite-Jet Gluing -/

private theorem jCompact_subcover_balls {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {Ω_chart : ι → Set E} {K : Set E}
    (hK : IsCompact K) (hOpen : ∀ α : ι, IsOpen (Ω_chart α)) (hCov : K ⊆ ⋃ α : ι, Ω_chart α) :
    ∃ (t : Finset K),
      ∃ (r : K → ℝ) (α : K → ι),
        (∀ x, 0 < r x ∧ Metric.closedBall x.1 (r x) ⊆ Ω_chart (α x)) ∧
        K ⊆ ⋃ x ∈ t, Metric.closedBall x.1 (r x) := by
  have hex : ∀ x : K, ∃ r : ℝ, ∃ α : ι, 0 < r ∧ Metric.closedBall x.1 r ⊆ Ω_chart α := by
    intro x
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp (hCov x.2)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hOpen α) x.1 hα
    exact ⟨ε / 2, α, by linarith, fun z hz => hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))⟩
  choose r α hr_pos hsub using hex
  have hcovB : K ⊆ ⋃ x : K, Metric.ball x.1 (r x) :=
    fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) hcovB
  refine ⟨t, r, α, fun x => ⟨hr_pos x, hsub x⟩, fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht hy)
  exact Set.mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_closedBall hyx⟩

private theorem u3Clause3
    (hH5 : T_h_5_finite_analytic_jets_v1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (K_param : Set E)
    (W_op : Set F1PhasePt) (W_mod : Set G1ModPt)
    (m : ℤ) (F_op G_op : ℂ × E → F1ZSym) (F_mod G_mod : ℂ × E → G1ModForm)
    (ι : Type) (Ω_chart : ι → Set E)
    (hD : IsOpen D_t) (hKp : IsCompact K_param)
    (hWop : IsOpen W_op) (hWopc : f1IsConic W_op) (hWmod : IsOpen W_mod)
    (hOpen : ∀ α : ι, IsOpen (Ω_chart α)) (hCov : K_param ⊆ ⋃ α : ι, Ω_chart α)
    (hChart : ∀ α : ι,
      f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op F_op ∧
      f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op G_op ∧
      (∀ x ∈ D_t ×ˢ Ω_chart α, f1ZEqOn W_op (F_op x) (G_op x)) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2)
        ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2)
        ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
      (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω_chart α → IsCompact KW → KW ⊆ W_mod →
        (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW F_mod M A) ∧
        (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW G_mod M A)) ∧
      (∀ x ∈ D_t ×ˢ Ω_chart α, g1ModEqOn W_mod (F_mod x) (G_mod x))) :
    ∃ (s : Finset ι),
      let Ω_cov : Set E := ⋃ α ∈ s, Ω_chart α
      IsOpen Ω_cov ∧ K_param ⊆ Ω_cov ∧
      f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op F_op ∧
      f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op G_op ∧
      (∀ x ∈ D_t ×ˢ Ω_cov, f1ZEqOn W_op (F_op x) (G_op x)) ∧
      (∀ (Kt : Set ℂ) (KW : Set F1PhasePt),
        IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_op →
        (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (F_op x)) M A) ∧
        (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (G_op x)) M A)) ∧
      (∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_op →
        let fL : (ℂ × E) × F1PhasePt → ℂ := fun z => F_op z.1 d z.2.1 z.2.2
        let fR : (ℂ × E) × F1PhasePt → ℂ := fun z => G_op z.1 d z.2.1 z.2.2
        h5JetEq N p fL fR ∧
        ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
          iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2)
        ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
      (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2)
        ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
      (∀ x ∈ D_t ×ˢ Ω_cov, g1ModEqOn W_mod (F_mod x) (G_mod x)) ∧
      (∀ (Kt : Set ℂ) (KW : Set G1ModPt),
        IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_mod →
        (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW F_mod M A) ∧
        (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW G_mod M A)) ∧
      (∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_mod →
        let fL : (ℂ × E) × G1ModPt → ℂ := fun z => F_mod z.1 r z.2.1 z.2.2
        let fR : (ℂ × E) × G1ModPt → ℂ := fun z => G_mod z.1 r z.2.1 z.2.2
        h5JetEq N p fL fR ∧
        ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
          iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) := by
  obtain ⟨s, hs⟩ := hKp.elim_finite_subcover Ω_chart hOpen hCov
  let Ω_cov : Set E := ⋃ α ∈ s, Ω_chart α
  have hΩ_open : IsOpen Ω_cov := isOpen_biUnion fun α _ => hOpen α
  have hOp_glue : ∀ (H : ℂ × E → F1ZSym),
      (∀ α : ι, f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op H) →
      f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op H := by
    intro H hH
    refine ⟨⟨hD.prod hΩ_open, hWop, hWopc, ?_, ?_⟩, ?_⟩
    · intro x hx d hd q hq
      obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp hx.2
      exact (hH α).1.2.2.2.1 x ⟨hx.1, hα⟩ d hd q hq
    · intro r
      refine ⟨fun p hp => ?_, fun x hx q hq c hc => ?_⟩
      · obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp hp.1.2
        exact ((hH α).1.2.2.2.2 r).1 p ⟨⟨hp.1.1, hα⟩, hp.2⟩
      · obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp hx.2
        exact ((hH α).1.2.2.2.2 r).2 x ⟨hx.1, hα⟩ q hq c hc
    · intro S KW hS hSsub hKW hKWsub
      have hS1 : IsCompact (Prod.fst '' S) := hS.image continuous_fst
      have hS2 : IsCompact (Prod.snd '' S) := hS.image continuous_snd
      have hS1D : Prod.fst '' S ⊆ D_t := Set.image_subset_iff.mpr fun z hz => (hSsub hz).1
      have hS2Cov : Prod.snd '' S ⊆ ⋃ α : ι, Ω_chart α := by
        rintro μ ⟨z, hz, rfl⟩
        obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp (hSsub hz).2
        exact Set.mem_iUnion.mpr ⟨α, hα⟩
      obtain ⟨t, rad, idx, hrad, htCov⟩ := jCompact_subcover_balls hS2 hOpen hS2Cov
      have hexB : ∀ x : Prod.snd '' S, ∃ M A : ℝ,
          f1DropHasUniformGevrey ((Prod.fst '' S) ×ˢ ((Prod.snd '' S) ∩ Metric.closedBall x.1 (rad x))) KW
            (fun y => f1ToDrop m (H y)) M A := fun x =>
        (hH (idx x)).2 ((Prod.fst '' S) ×ˢ ((Prod.snd '' S) ∩ Metric.closedBall x.1 (rad x))) KW
          (hS1.prod (hS2.inter_right Metric.isClosed_closedBall))
          (Set.prod_mono hS1D (Set.inter_subset_right.trans (hrad x).2)) hKW hKWsub
      choose Mof Aof hBof using hexB
      let M : ℝ := ∑ x ∈ t, Mof x
      let A : ℝ := 1 + ∑ x ∈ t, Aof x
      have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => (hBof x).1
      have hA : 0 < A := by
        have hsum : 0 ≤ ∑ x ∈ t, Aof x := Finset.sum_nonneg fun x _ => (hBof x).2.1.le
        linarith
      refine ⟨M, A, hM, hA, fun z hz => ⟨hM, hA, fun r q hq => ?_⟩⟩
      obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (htCov ⟨z, hz, rfl⟩)
      have h1 := ((hBof x).2.2 z ⟨⟨z, hz, rfl⟩, ⟨⟨z, hz, rfl⟩, hzx⟩⟩).2.2 r q hq
      have hMle : Mof x ≤ M := Finset.single_le_sum (fun y _ => (hBof y).1) hxt
      have hAle : Aof x ≤ A := by
        have h2 : Aof x ≤ ∑ y ∈ t, Aof y := Finset.single_le_sum (fun y _ => (hBof y).2.1.le) hxt
        linarith
      calc
        ‖f1ToDrop m (H z) r q.1 q.2‖ ≤ Mof x * (Aof x) ^ r * (r.factorial : ℝ) := h1
        _ ≤ M * A ^ r * (r.factorial : ℝ) := by
          have hMx := (hBof x).1; have hAx := (hBof x).2.1.le; gcongr
  have hFop_fam := hOp_glue F_op fun α => (hChart α).1
  have hGop_fam := hOp_glue G_op fun α => (hChart α).2.1
  have hOp_eq : ∀ x ∈ D_t ×ˢ Ω_cov, f1ZEqOn W_op (F_op x) (G_op x) := by
    intro x hx
    obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp hx.2
    exact (hChart α).2.2.1 x ⟨hx.1, hα⟩
  have hFmod_hol : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_cov) ×ˢ W_mod) := by
    intro r p hp
    obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp hp.1.2
    exact (hChart α).2.2.2.1 r p ⟨⟨hp.1.1, hα⟩, hp.2⟩
  have hGmod_hol : ∀ r : ℕ, AnalyticOnNhd ℂ
      (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω_cov) ×ˢ W_mod) := by
    intro r p hp
    obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp hp.1.2
    exact (hChart α).2.2.2.2.1 r p ⟨⟨hp.1.1, hα⟩, hp.2⟩
  have hMod_eq : ∀ x ∈ D_t ×ˢ Ω_cov, g1ModEqOn W_mod (F_mod x) (G_mod x) := by
    intro x hx
    obtain ⟨α, _, hα⟩ := Set.mem_iUnion₂.mp hx.2
    exact (hChart α).2.2.2.2.2.2 x ⟨hx.1, hα⟩
  have hMod_glue : ∀ (H : ℂ × E → G1ModForm),
      (∀ α : ι, ∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
        IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω_chart α → IsCompact KW → KW ⊆ W_mod →
        ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW H M A) →
      ∀ (Kt : Set ℂ) (KW : Set G1ModPt),
        IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_mod →
        ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW H M A := by
    intro H hH Kt KW hKt hKts hKW hKWs
    obtain ⟨t, rad, idx, hrad, htCov⟩ := jCompact_subcover_balls hKp hOpen hCov
    have hexB : ∀ x : K_param, ∃ M A : ℝ,
        g1ModHasUniformGevrey (Kt ×ˢ (K_param ∩ Metric.closedBall x.1 (rad x))) KW H M A := fun x =>
      hH (idx x) Kt (K_param ∩ Metric.closedBall x.1 (rad x)) KW hKt hKts
        (hKp.inter_right Metric.isClosed_closedBall) (Set.inter_subset_right.trans (hrad x).2) hKW hKWs
    choose Mof Aof hBof using hexB
    let M : ℝ := ∑ x ∈ t, Mof x
    let A : ℝ := 1 + ∑ x ∈ t, Aof x
    have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => (hBof x).1
    have hA : 0 < A := by
      have hsum : 0 ≤ ∑ x ∈ t, Aof x := Finset.sum_nonneg fun x _ => (hBof x).2.1.le
      linarith
    refine ⟨M, A, hM, hA, fun z hz => ⟨hM, hA, fun r qt hqt => ?_⟩⟩
    obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.mp (htCov hz.2)
    have h1 := ((hBof x).2.2 z ⟨hz.1, ⟨hz.2, hzx⟩⟩).2.2 r qt hqt
    have hMle : Mof x ≤ M := Finset.single_le_sum (fun y _ => (hBof y).1) hxt
    have hAle : Aof x ≤ A := by
      have h2 : Aof x ≤ ∑ y ∈ t, Aof y := Finset.single_le_sum (fun y _ => (hBof y).2.1.le) hxt
      linarith
    calc
      ‖H z r qt.1 qt.2‖ ≤ Mof x * (Aof x) ^ r * (r.factorial : ℝ) := h1
      _ ≤ M * A ^ r * (r.factorial : ℝ) := by
        have hMx := (hBof x).1; have hAx := (hBof x).2.1.le; gcongr
  refine ⟨s, hΩ_open, hs, hFop_fam, hGop_fam, hOp_eq,
    fun Kt KW hKt hKts hKW hKWs =>
      ⟨hFop_fam.2 (Kt ×ˢ K_param) KW (hKt.prod hKp) (Set.prod_mono hKts hs) hKW hKWs,
       hGop_fam.2 (Kt ×ˢ K_param) KW (hKt.prod hKp) (Set.prod_mono hKts hs) hKW hKWs⟩,
    fun d N p hp => jEq_jets hH5 ((hD.prod hΩ_open).prod hWop)
      (jFamily_coeff_analytic hFop_fam d) (fun z hz => hOp_eq z.1 hz.1 d z.2 hz.2) N hp,
    hFmod_hol, hGmod_hol, hMod_eq,
    fun Kt KW hKt hKts hKW hKWs =>
      ⟨hMod_glue F_mod (fun α Kt' Kμ' KW' h1 h2 h3 h4 h5 h6 => ((hChart α).2.2.2.2.2.1 Kt' Kμ' KW' h1 h2 h3 h4 h5 h6).1)
        Kt KW hKt hKts hKW hKWs,
       hMod_glue G_mod (fun α Kt' Kμ' KW' h1 h2 h3 h4 h5 h6 => ((hChart α).2.2.2.2.2.1 Kt' Kμ' KW' h1 h2 h3 h4 h5 h6).2)
        Kt KW hKt hKts hKW hKWs⟩,
    fun r N p hp => jEq_jets hH5 ((hD.prod hΩ_open).prod hWmod)
      (hFmod_hol r) (fun z hz => hMod_eq z.1 hz.1 r z.2 hz.2) N hp⟩

/-! ### Section 5: Main Theorem Assembly -/

theorem S_h_3_family_moving_three_edges_jets_v1_v1
    (hU1 : T_h_3_variable_edge_h2_derivative_v1)
    (hU2 : T_h_3_parameter_triple_associator_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG1u : T_g_1_family_act_uniform_v1)
    (hG2 : T_g_2_tangent_transport_v1)
    (hNorm : T_h_3_normalized_fixed_volterra_on_parents_v1)
    (hBuf : T_h_3_fixed_volterra_and_g1_buffers_v1)
    (hH5 : T_h_5_finite_analytic_jets_v1) :
    T_h_3_family_moving_three_edges_jets_v1 :=
  ⟨u3Clause1 hU1 hU2 hH5,
   u3Clause2 hG1 hG1u hG2 hNorm hBuf hH5,
   u3Clause3 hH5⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
