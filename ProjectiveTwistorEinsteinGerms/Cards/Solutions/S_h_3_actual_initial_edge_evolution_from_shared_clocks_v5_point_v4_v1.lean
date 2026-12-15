module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_initial_edge_evolution_from_shared_clocks_v5_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_edge_from_shared_clocks_v3_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_physical_tangent_cone_from_clock_axis_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_initial_module_edge_evolution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2c_evol_properties_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ProjectiveTwistorEinsteinGerms.Cards

private def h3AnalyticG1SemiOn (U_src : Set F1PhasePt) (W_src W_tgt : Set G1ModPt)
    (φ : F1ZSym → F1ZSym) (τ : ℤ → G1ModForm → G1ModForm) : Prop :=
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ d f) (τ d g)) ∧
  (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ d f)) ∧
  (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
    g1ModEqOn W_tgt (τ d (g1ModAdd f g)) (g1ModAdd (τ d f) (τ d g))) ∧
  (∀ d c f, g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f))) ∧
  (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
    g1ModEqOn W_tgt (τ (m+d) (g1Act m P f)) (g1Act m (φ P) (τ d f)))

section AxisTransport
open Set
private def T_h_3_axis_transport_of_given_clock_edge_v1 : Prop :=
  ∀ (R : ℝ) (Ω : Set MPt) (Yj W : Set F1PhasePt)
    (Γ : ℂ → MPt → F1PhasePt → F1PhasePt)
    (ψ : ℂ → MPt → F1ZSym → F1ZSym) (Δ : ℂ → MPt → F1ZSym),
    let A := Metric.ball (0 : ℂ) R
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    IsOpen Ω → IsOpen Yj → f1IsConic Yj → IsOpen W → f1IsConic W → p₀ ∈ W →
    (∀ a ∈ A, ∀ μ ∈ Ω,
      f1IsLocalOpMap Yj W (ψ a μ) (fun f p => f (Γ a μ p)) ∧ h3IsTangentSkewOp W (Δ a μ)) →
    (∀ a ∈ A, ∀ μ ∈ Ω, ∀ q : G1Q, h4ReferenceSkyPhaseV1 q 1 ∈ W →
      ∃ q' : G1Q, ∃ d : ℂ, d ≠ 0 ∧
        ∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) = h4ReferenceSkyPhaseV1 q' (d*t)) →
    (∀ m (P : ℂ × MPt → F1ZSym), f4FamilyIsAnalytic m (A ×ˢ Ω) Yj P →
      f4FamilyIsAnalytic m (A ×ˢ Ω) W (fun p => ψ p.1 p.2 (P p))) →
    (∀ μ ∈ Ω, ∀ m P, f1ZIsAnalytic m Yj P →
      f4FamilyIsAnalytic m A W (fun a => ψ a μ P) ∧
      ∀ a ∈ A, ∀ p ∈ W, ∀ d : ℤ,
        HasDerivAt (fun s => ψ s μ P d p.1 p.2)
          (f1ZComm 1 m (Δ a μ) (ψ a μ P) d p.1 p.2) a) →
    ∃ V_axis : Set G1Q, IsOpen V_axis ∧ 0 ∈ V_axis ∧
      let h := fun a μ q => h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1))
      let k := fun a μ q => (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0
      (∀ q ∈ V_axis, ∀ t : ℂ, t ≠ 0 → h4ReferenceSkyPhaseV1 q t ∈ W) ∧
      (∀ i : Fin 2, AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => h x.1.1 x.1.2 x.2 i)
        ((A ×ˢ Ω) ×ˢ V_axis)) ∧
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => k x.1.1 x.1.2 x.2)
        ((A ×ˢ Ω) ×ˢ V_axis) ∧
      ∀ a ∈ A, ∀ μ ∈ Ω, ∀ q ∈ V_axis,
        k a μ q ≠ 0 ∧
        (∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
          h4ReferenceSkyPhaseV1 (h a μ q) (k a μ q * t)) ∧
        (∀ c : Fin 2, HasDerivAt (fun s => h s μ q c)
          (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 0 1) +
           g2CoeffV (Δ a μ) 1 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 1 1)) a) ∧
        HasDerivAt (fun s => k s μ q)
          (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (k a μ) q (Pi.single 0 1) +
           g2CoeffV (Δ a μ) 1 q * fderiv ℂ (k a μ) q (Pi.single 1 1) -
           g2CoeffB (Δ a μ) q * k a μ q) a
open Set Filter Metric
open scoped Topology

private theorem axis_form (q : G1Q) (t : ℂ) :
    h4ReferenceSkyPhaseV1 q t = (![0,q 0,q 1], ![t,0,0]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · change t * 0 = 0; exact mul_zero _
    · change t * 0 = 0; exact mul_zero _

private theorem axis_angle (q : G1Q) (t : ℂ) : h3BaseQ (h4ReferenceSkyPhaseV1 q t) = q := by
  funext i
  fin_cases i <;> rfl

private theorem axis_normal (q : G1Q) {t : ℂ} (ht : t ≠ 0) :
    h4ReferenceSkyPhaseV1 q t ∈ h3Lambda0Set := by
  rw [axis_form]
  exact ⟨rfl,rfl,rfl,ht⟩

private theorem axis_q_add (q : G1Q) (j : Fin 2) (s : ℂ) :
    h4ReferenceSkyPhaseV1 q 1 + s • (Pi.single j.succ 1,(0 : F1Coord)) =
      h4ReferenceSkyPhaseV1 (q + s • Pi.single j 1) 1 := by
  simp only [axis_form]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases j <;> fin_cases i <;> simp [Matrix.vecHead,Matrix.vecTail]
  · fin_cases i <;> simp

private theorem axis_t_add (q : G1Q) (s : ℂ) :
    h4ReferenceSkyPhaseV1 q 1 + s • ((0 : F1Coord),Pi.single 0 1) =
      h4ReferenceSkyPhaseV1 q (1+s) := by
  simp only [axis_form]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp
  · fin_cases i <;> simp [Matrix.vecHead,Matrix.vecTail]

private theorem axis_analytic (q : G1Q) : AnalyticAt ℂ (fun x : G1Q => h4ReferenceSkyPhaseV1 x 1) q := by
  let L : G1Q →L[ℂ] F1Coord := ContinuousLinearMap.pi (fun i : Fin 3 =>
    Fin.cases 0 (fun j : Fin 2 => ContinuousLinearMap.proj (R := ℂ) j) i)
  have he : (fun x : G1Q => h4ReferenceSkyPhaseV1 x 1) = fun x => (L x, (![1,0,0] : F1Coord)) := by
    funext x
    rw [axis_form]
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  rw [he]
  exact (L.analyticAt q).prod analyticAt_const

private theorem axis_scaled {W : Set F1PhasePt} (hW : f1IsConic W)
    {q : G1Q} {t : ℂ} (hq : h4ReferenceSkyPhaseV1 q 1 ∈ W) (ht : t ≠ 0) :
    h4ReferenceSkyPhaseV1 q t ∈ W := by
  have hs := hW _ hq t ht
  have hEq : h4ReferenceSkyPhaseV1 q t =
      ((h4ReferenceSkyPhaseV1 q 1).1,t • (h4ReferenceSkyPhaseV1 q 1).2) := by
    simp only [axis_form]
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp
  rwa [hEq]

private theorem line_derive {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {x : E} (hF : DifferentiableAt ℂ F x) (v : E) :
    HasDerivAt (fun s : ℂ => F (x + s • v)) (fderiv ℂ F x v) 0 := by
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • v) := by
    simpa only [zero_smul,add_zero] using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hl

private theorem axis_read_derivatives {V : Set G1Q} (hV : IsOpen V) {q : G1Q} (hq : q ∈ V)
    {F : F1PhasePt → ℂ} {f c : G1Q → ℂ}
    (hF : DifferentiableAt ℂ F (h4ReferenceSkyPhaseV1 q 1)) (hf : DifferentiableAt ℂ f q)
    (hRead : ∀ x ∈ V, ∀ t : ℂ, t ≠ 0 → F (h4ReferenceSkyPhaseV1 x t) = f x + (t-1)*c x) :
    (∀ j : Fin 2, f1DY j.succ F (h4ReferenceSkyPhaseV1 q 1) = fderiv ℂ f q (Pi.single j 1)) ∧
    f1DP 0 F (h4ReferenceSkyPhaseV1 q 1) = c q := by
  constructor
  · intro j
    have hAng : ContinuousAt (fun s : ℂ => q + s • (Pi.single j 1 : G1Q)) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hEq : (fun s : ℂ => F (h4ReferenceSkyPhaseV1 q 1 + s • (Pi.single j.succ 1, (0 : F1Coord))))
        =ᶠ[𝓝 (0 : ℂ)] fun s => f (q + s • Pi.single j 1) := by
      filter_upwards [hAng.preimage_mem_nhds (by simpa using hV.mem_nhds hq)] with s hs
      rw [axis_q_add,hRead _ hs 1 one_ne_zero]
      simp
    exact (line_derive hF (Pi.single j.succ 1,0)).unique
      ((line_derive hf (Pi.single j 1)).congr_of_eventuallyEq hEq)
  · have hEq : (fun s : ℂ => F (h4ReferenceSkyPhaseV1 q 1 + s • ((0 : F1Coord),Pi.single 0 1)))
        =ᶠ[𝓝 (0 : ℂ)] fun s => f q + s * c q := by
      filter_upwards [(isOpen_ne.preimage (continuous_const.add continuous_id)).mem_nhds
        (by norm_num : (1 : ℂ) + 0 ≠ 0)] with s hs
      rw [axis_t_add,hRead q hq (1+s) hs]
      ring
    have hlin : HasDerivAt (fun s : ℂ => f q + s * c q) (c q) 0 := by
      simpa only [one_mul,id_eq] using (((hasDerivAt_id (0 : ℂ)).mul_const (c q)).const_add (f q))
    exact (line_derive hF (0,Pi.single 0 1)).unique (hlin.congr_of_eventuallyEq hEq)

private theorem coeff_b (B : F1ZSym) (q : G1Q) :
    g2CoeffB B q = f1DY 0 (f1Principal 1 B) (h4ReferenceSkyPhaseV1 q 1) := by
  rw [axis_form]
  simp [g2CoeffB,g1SymTaylorCoeff]
  rfl

private theorem coeff_v (B : F1ZSym) (q : G1Q) (j : Fin 2) :
    g2CoeffV B j q = f1DP j.succ (f1Principal 1 B) (h4ReferenceSkyPhaseV1 q 1) := by
  rw [axis_form]
  fin_cases j <;> simp [g2CoeffV,g1SymTaylorCoeff] <;> rfl

private theorem axis_poisson {V : Set G1Q} (hV : IsOpen V) {q : G1Q} (hq : q ∈ V)
    {B : F1ZSym} {F : F1PhasePt → ℂ} {f c : G1Q → ℂ}
    (hB : DifferentiableAt ℂ (f1Principal 1 B) (h4ReferenceSkyPhaseV1 q 1))
    (hZero : ∀ x ∈ V, ∀ t : ℂ, t ≠ 0 → f1Principal 1 B (h4ReferenceSkyPhaseV1 x t) = 0)
    (hF : DifferentiableAt ℂ F (h4ReferenceSkyPhaseV1 q 1)) (hf : DifferentiableAt ℂ f q)
    (hRead : ∀ x ∈ V, ∀ t : ℂ, t ≠ 0 → F (h4ReferenceSkyPhaseV1 x t) = f x + (t-1)*c x) :
    f1Poisson (f1Principal 1 B) F (h4ReferenceSkyPhaseV1 q 1) =
      g2CoeffV B 0 q * fderiv ℂ f q (Pi.single 0 1) +
      g2CoeffV B 1 q * fderiv ℂ f q (Pi.single 1 1) - g2CoeffB B q * c q := by
  have hZ := axis_read_derivatives hV hq hB (f := fun _ => 0) (c := fun _ => 0)
    (differentiableAt_const (0 : ℂ)) (fun x hx t ht => by simpa using hZero x hx t ht)
  have hR := axis_read_derivatives hV hq hF hf hRead
  have hZ0 := hZ.1 0
  have hZ1 := hZ.1 1
  simp only [fderiv_const_apply] at hZ0 hZ1
  change f1DY 1 (f1Principal 1 B) _ = 0 at hZ0
  change f1DY 2 (f1Principal 1 B) _ = 0 at hZ1
  have hR0 := hR.1 0
  have hR1 := hR.1 1
  change f1DY 1 F _ = _ at hR0
  change f1DY 2 F _ = _ at hR1
  have hv0 := coeff_v B q 0
  have hv1 := coeff_v B q 1
  change _ = f1DP 1 _ _ at hv0
  change _ = f1DP 2 _ _ at hv1
  rw [f1Poisson,Fin.sum_univ_three,hZ.2,hZ0,hZ1,hR.2,hR0,hR1,← coeff_b,← hv0,← hv1]
  ring

private lemma coordY_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordY, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q => q.1 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt q.1).comp analyticAt_fst,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_fst)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.1 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity


private lemma coordP_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 1 U (f1ZCoordP i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordP, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0 = fun q => q.2 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt q.2).comp analyticAt_snd,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) r = fun _ => (0 : ℂ) := by
        ext q
        have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
        simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_snd)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.2 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
      have hto : ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hto, hr, norm_zero]
      positivity


private theorem constant_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem principal_analytic {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : AnalyticOnNhd ℂ (f1Principal m P) U := by
  have h0 := (hP.2.2.2.1 0).1
  have he : f1Piece (f1ToDrop m P) 0 = f1Principal m P := by
    funext q
    simp [f1Piece,f1ToDrop,f1Principal]
  rwa [he] at h0

set_option maxHeartbeats 1000000 in
private theorem axis_transport_of_given_clock_edge_v1
    (hF1 : T_f_1_local_model_v1) : T_h_3_axis_transport_of_given_clock_edge_v1 := by
  intro R Ω Yj W Γ ψ Δ A p₀ hΩ hYj hYjc hW hWc hp₀ hPsi hReadActual hψE hDeriv
  let Va := (fun q : G1Q => h4ReferenceSkyPhaseV1 q 1) ⁻¹' W
  let h := fun a μ q => h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1))
  let k := fun a μ q => (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0
  have hVa : IsOpen Va := hW.preimage (continuous_iff_continuousAt.mpr fun q =>
    (axis_analytic q).continuousAt)
  have hAxis : ∀ q ∈ Va, ∀ t : ℂ, t ≠ 0 → h4ReferenceSkyPhaseV1 q t ∈ W :=
    fun _ hq _ ht => axis_scaled hWc hq ht
  have hOut : ∀ a ∈ A, ∀ μ ∈ Ω, ∀ q ∈ Va, k a μ q ≠ 0 ∧
      ∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) =
        h4ReferenceSkyPhaseV1 (h a μ q) (k a μ q * t) := by
    intro a ha μ hμ q hq
    obtain ⟨w,d,hd,hLaw⟩ := hReadActual a ha μ hμ q hq
    have hRead (t : ℂ) (ht : t ≠ 0) :
        d*t ≠ 0 ∧ Γ a μ (h4ReferenceSkyPhaseV1 q t) = h4ReferenceSkyPhaseV1 w (d*t) :=
      ⟨mul_ne_zero hd ht,hLaw t ht⟩
    have hUnit : Γ a μ (h4ReferenceSkyPhaseV1 q 1) = h4ReferenceSkyPhaseV1 w d := by
      simpa only [mul_one] using (hRead 1 one_ne_zero).2
    have hh : h a μ q = w := by
      change h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1)) = w
      rw [hUnit,axis_angle]
    have hk : k a μ q = d := by
      change (Γ a μ (h4ReferenceSkyPhaseV1 q 1)).2 0 = d
      rw [hUnit]; rfl
    refine ⟨by rw [hk]; simpa only [mul_one] using (hRead 1 one_ne_zero).1,?_⟩
    intro t ht
    rw [hh,hk]
    exact (hRead t ht).2
  have hAy (c : Fin 2) := coordY_analytic hYj hYjc c.succ
  have hAp := coordP_analytic hYj hYjc (0 : Fin 3)
  have hy (c : Fin 2) (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω)
      (q : G1Q) (hq : q ∈ Va) (t : ℂ) (ht : t ≠ 0) :
      f1Principal 0 (ψ a μ (f1ZCoordY c.succ)) (h4ReferenceSkyPhaseV1 q t) = h a μ q c := by
    have H := ((hPsi a ha μ hμ).1.2.2.2.2.1 0 _ (hAy c)).2 _ (hAxis q hq t ht)
    change f1Principal 0 (ψ a μ (f1ZCoordY c.succ)) (h4ReferenceSkyPhaseV1 q t) =
      f1Principal 0 (f1ZCoordY c.succ) (Γ a μ (h4ReferenceSkyPhaseV1 q t)) at H
    rw [H,(hOut a ha μ hμ q hq).2 t ht]
    fin_cases c <;> rfl
  have hp (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω)
      (q : G1Q) (hq : q ∈ Va) (t : ℂ) (ht : t ≠ 0) :
      f1Principal 1 (ψ a μ (f1ZCoordP 0)) (h4ReferenceSkyPhaseV1 q t) = k a μ q * t := by
    have H := ((hPsi a ha μ hμ).1.2.2.2.2.1 1 _ hAp).2 _ (hAxis q hq t ht)
    change f1Principal 1 (ψ a μ (f1ZCoordP 0)) (h4ReferenceSkyPhaseV1 q t) =
      f1Principal 1 (f1ZCoordP 0) (Γ a μ (h4ReferenceSkyPhaseV1 q t)) at H
    rw [H,(hOut a ha μ hμ q hq).2 t ht]
    rfl
  have hJointRead (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m Yj P) :
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q =>
        f1Principal m (ψ x.1.1 x.1.2 P) (h4ReferenceSkyPhaseV1 x.2 1)) ((A ×ˢ Ω) ×ˢ Va) := by
    have hFam : f4FamilyIsAnalytic m (A ×ˢ Ω) W (fun x : ℂ × MPt => ψ x.1 x.2 P) :=
      hψE m (fun _ => P) (constant_family (isOpen_ball.prod hΩ) hP)
    intro x hx
    have h₁ := (hFam.1.2.2.2.2 0).1
      (x.1,h4ReferenceSkyPhaseV1 x.2 1) ⟨hx.1,hAxis _ hx.2 1 one_ne_zero⟩
    have h₂ : AnalyticAt ℂ (fun y : (ℂ × MPt) × G1Q => (y.1,h4ReferenceSkyPhaseV1 y.2 1)) x :=
      analyticAt_fst.prod ((axis_analytic x.2).comp analyticAt_snd)
    simpa only [Nat.cast_zero,sub_zero,f1Principal,Function.comp_def] using AnalyticAt.comp
      (f := fun y : (ℂ × MPt) × G1Q => (y.1,h4ReferenceSkyPhaseV1 y.2 1)) h₁ h₂
  have hha : ∀ c : Fin 2, AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => h x.1.1 x.1.2 x.2 c)
      ((A ×ˢ Ω) ×ˢ Va) := by
    intro c x hx
    apply (hJointRead 0 (f1ZCoordY c.succ) (hAy c) x hx).congr
    exact Filter.eventually_of_mem (((isOpen_ball.prod hΩ).prod hVa).mem_nhds hx)
      (fun y hy₀ => hy c y.1.1 hy₀.1.1 y.1.2 hy₀.1.2 y.2 hy₀.2 1 one_ne_zero)
  have hka : AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => k x.1.1 x.1.2 x.2)
      ((A ×ˢ Ω) ×ˢ Va) := by
    intro x hx
    apply (hJointRead 1 (f1ZCoordP 0) hAp x hx).congr
    exact Filter.eventually_of_mem (((isOpen_ball.prod hΩ).prod hVa).mem_nhds hx)
      (fun y hy₀ => by simpa only [mul_one] using hp y.1.1 hy₀.1.1 y.1.2 hy₀.1.2 y.2 hy₀.2 1 one_ne_zero)
  refine ⟨Va,hVa,hp₀,hAxis,hha,hka,?_⟩
  intro a ha μ hμ q hq
  have hB := (hPsi a ha μ hμ).2
  have hZ : ∀ x ∈ Va, ∀ t : ℂ, t ≠ 0 → f1Principal 1 (Δ a μ) (h4ReferenceSkyPhaseV1 x t) = 0 :=
    fun _ hx _ ht => hB.2.2 _ ⟨hAxis _ hx _ ht,axis_normal _ ht⟩
  let pt := h4ReferenceSkyPhaseV1 q 1
  have hpt : pt ∈ W := hAxis q hq 1 one_ne_zero
  have hBD := (principal_analytic hB.1 pt hpt).differentiableAt
  have hSolve (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m Yj P)
      (f c : G1Q → ℂ) (hf : DifferentiableAt ℂ f q)
      (hRead : ∀ x ∈ Va, ∀ t : ℂ, t ≠ 0 →
        f1Principal m (ψ a μ P) (h4ReferenceSkyPhaseV1 x t) = f x + (t-1)*c x) :
      HasDerivAt (fun s => f1Principal m (ψ s μ P) pt)
        (g2CoeffV (Δ a μ) 0 q * fderiv ℂ f q (Pi.single 0 1) +
         g2CoeffV (Δ a μ) 1 q * fderiv ℂ f q (Pi.single 1 1) -
         g2CoeffB (Δ a μ) q * c q) a := by
    have hS := ((hPsi a ha μ hμ).1.2.2.2.2.1 m P hP).1
    have hComm := (hF1.2.1 W 1 1 m m (Δ a μ) (ψ a μ P) le_rfl le_rfl hB.1 hS).2.2.2 pt hpt
    have he : (1 : ℤ) + m - 1 = m := by omega
    rw [he] at hComm
    have hPoisson := axis_poisson hVa hq hBD hZ (principal_analytic hS pt hpt).differentiableAt hf hRead
    have hD := (hDeriv μ hμ m P hP).2 a ha pt hpt m
    change HasDerivAt (fun s => f1Principal m (ψ s μ P) pt)
      (f1Principal m (f1ZComm 1 m (Δ a μ) (ψ a μ P)) pt) a at hD
    rw [hComm,hPoisson] at hD
    exact hD
  refine ⟨(hOut a ha μ hμ q hq).1,(hOut a ha μ hμ q hq).2,?_,?_⟩
  · intro c
    have hf := ((hha c ((a,μ),q) ⟨⟨ha,hμ⟩,hq⟩).comp
      (f := fun x : G1Q => ((a,μ),x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hSol := hSolve 0 (f1ZCoordY c.succ) (hAy c) (fun x => h a μ x c) (fun _ => 0) hf
      (fun x hx t ht => by simpa only [mul_zero,add_zero] using hy c a ha μ hμ x hx t ht)
    have hEq : (fun s => f1Principal 0 (ψ s μ (f1ZCoordY c.succ)) pt) =ᶠ[𝓝 a] fun s => h s μ q c :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ha) fun s hs => hy c s hs μ hμ q hq 1 one_ne_zero
    rw [mul_zero,sub_zero] at hSol
    change HasDerivAt (fun s => h s μ q c)
      (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 0 1) +
       g2CoeffV (Δ a μ) 1 q * fderiv ℂ (fun x => h a μ x c) q (Pi.single 1 1)) a
    exact hSol.congr_of_eventuallyEq hEq.symm
  · have hf := ((hka ((a,μ),q) ⟨⟨ha,hμ⟩,hq⟩).comp
      (f := fun x : G1Q => ((a,μ),x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hSol := hSolve 1 (f1ZCoordP 0) hAp (k a μ) (k a μ) hf
      (fun x hx t ht => by rw [hp a ha μ hμ x hx t ht]; ring)
    have hEq : (fun s => f1Principal 1 (ψ s μ (f1ZCoordP 0)) pt) =ᶠ[𝓝 a] fun s => k s μ q :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds ha) fun s hs => by
        simpa only [mul_one] using hp s hs μ hμ q hq 1 one_ne_zero
    change HasDerivAt (fun s => k s μ q)
      (g2CoeffV (Δ a μ) 0 q * fderiv ℂ (k a μ) q (Pi.single 0 1) +
       g2CoeffV (Δ a μ) 1 q * fderiv ℂ (k a μ) q (Pi.single 1 1) -
       g2CoeffB (Δ a μ) q * k a μ q) a
    exact hSol.congr_of_eventuallyEq hEq.symm
end AxisTransport

section GuardedActualEdge
open Set
open scoped Matrix

private lemma ga_angular_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma ga_model_cone (V : Set G1Q) (p : G1ModPt) :
    ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V ↔ p ∈ g1ConeDom V := by
  simp [h1SymbolCone,g1ConeDom,ga_angular_eta]

private lemma ga_from_form_eq {d : ℤ} {V : Set G1Q} {m n : G1ModForm}
    (h : g1ModEqOn (g1ConeDom V) m n) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d m) (opModOfH3Form d n) := by
  intro k p hp
  by_cases hk : k ≤ d
  · simp only [opModOfH3Form,ite_eq_left hk]
    exact h (d-k).toNat (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
  · simp [opModOfH3Form,hk]

private lemma ga_h4b2b_opModToH3Set_eq (V : Set H3ModQ) :
    opModToH3Set {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} = h3ConeDom V := by
  ext ⟨q, t⟩
  simp [opModToH3Set, h3ConeDom,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma ga_to_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
  have h' := h.2
  change h3ModIsAnalytic d
    (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}) _ at h'
  rw [ga_h4b2b_opModToH3Set_eq] at h'
  exact h'

private theorem ga_to_form_eq {d : ℤ} {V : Set G1Q} {m n : OpModSec}
    (h : opModEqOn (h1SymbolCone V) m n) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d m) (opModToH3Form d n) :=
  fun r p hp => h (d - r) _ ((ga_model_cone V p).2 hp)

private theorem ga_present_add (d : ℤ) (f g : G1ModForm) :
    opModOfH3Form d (g1ModAdd f g) = opModAdd (opModOfH3Form d f) (opModOfH3Form d g) := by
  funext k q t
  by_cases hk : k ≤ d <;> simp [opModOfH3Form, opModAdd, g1ModAdd, hk]

private theorem ga_present_smul (d : ℤ) (c : ℂ) (f : G1ModForm) :
    opModOfH3Form d (g1ModSmul c f) = opModSmul c (opModOfH3Form d f) := by
  funext k q t
  by_cases hk : k ≤ d <;> simp [opModOfH3Form, opModSmul, g1ModSmul, hk]

private theorem form_add_analytic {d : ℤ} : ∀ (V : Set G1Q) {f₁ f₂ : G1ModForm},
      g1ModIsAnalytic d (g1ConeDom V) f₁ → g1ModIsAnalytic d (g1ConeDom V) f₂ →
      g1ModIsAnalytic d (g1ConeDom V) (g1ModAdd f₁ f₂) := by
    intro V f₁ f₂ hf₁ hf₂
    refine ⟨hf₁.1, hf₁.2.1, hf₁.2.2.1, fun r => ⟨fun qt hqt => ((hf₁.2.2.2.1 r).1 qt hqt).add ((hf₂.2.2.2.1 r).1 qt hqt),
      fun qt hqt u hu => by
        change f₁ r qt.1 (u * qt.2) + f₂ r qt.1 (u * qt.2) = u ^ (d - (r : ℤ)) * (f₁ r qt.1 qt.2 + f₂ r qt.1 qt.2)
        have h1 := (hf₁.2.2.2.1 r).2 qt hqt u hu
        have h2 := (hf₂.2.2.2.1 r).2 qt hqt u hu
        unfold g1ModPiece at h1 h2; dsimp only at h1 h2
        rw [h1, h2]; ring⟩,
      fun K hK hKW => by
        obtain ⟨M1, A1, hM1, hA1, h1⟩ := hf₁.2.2.2.2 K hK hKW
        obtain ⟨M2, A2, hM2, hA2, h2⟩ := hf₂.2.2.2.2 K hK hKW
        refine ⟨M1 + M2, max A1 A2, by positivity, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
        unfold g1ModAdd
        calc ‖f₁ r qt.1 qt.2 + f₂ r qt.1 qt.2‖ ≤ ‖f₁ r qt.1 qt.2‖ + ‖f₂ r qt.1 qt.2‖ := norm_add_le _ _
          _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add (h1 r qt hqt) (h2 r qt hqt)
          _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) := by
                have hA1m := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r
                have hA2m := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r
                gcongr
          _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private theorem form_smul_analytic {d : ℤ} (c : ℂ) : ∀ (V : Set G1Q) {f₁ : G1ModForm},
      g1ModIsAnalytic d (g1ConeDom V) f₁ →
      g1ModIsAnalytic d (g1ConeDom V) (g1ModSmul c f₁) := by
    intro V f₁ hf₁
    refine ⟨hf₁.1, hf₁.2.1, hf₁.2.2.1, fun r => ⟨fun qt hqt => analyticAt_const.mul ((hf₁.2.2.2.1 r).1 qt hqt),
      fun qt hqt u hu => by
        change c * f₁ r qt.1 (u * qt.2) = u ^ (d - (r : ℤ)) * (c * f₁ r qt.1 qt.2)
        have h1 := (hf₁.2.2.2.1 r).2 qt hqt u hu
        unfold g1ModPiece at h1; dsimp only at h1
        rw [h1]; ring⟩,
      fun K hK hKW => by
        obtain ⟨M1, A1, hM1, hA1, h1⟩ := hf₁.2.2.2.2 K hK hKW
        refine ⟨‖c‖ * M1, A1, by positivity, hA1, fun r qt hqt => ?_⟩
        unfold g1ModSmul; rw [norm_mul]
        calc ‖c‖ * ‖f₁ r qt.1 qt.2‖ ≤ ‖c‖ * (M1 * A1 ^ r * (r.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (h1 r qt hqt) (norm_nonneg _)
          _ = ‖c‖ * M1 * A1 ^ r * (r.factorial : ℝ) := by ring⟩

private theorem op_add_analytic {d : ℤ} {V : Set G1Q} {v w : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V) v) (hw : opModIsAnalytic d (h1SymbolCone V) w) :
    opModIsAnalytic d (h1SymbolCone V) (opModAdd v w) := by
  refine ⟨fun k hk p hp => by simp [opModAdd,hv.1 k hk p hp,hw.1 k hk p hp],?_⟩
  change g1ModIsAnalytic d (opModToH3Set (h1SymbolCone V))
    (g1ModAdd (opModToH3Form d v) (opModToH3Form d w))
  have hCone : opModToH3Set (h1SymbolCone V) = g1ConeDom V := ga_h4b2b_opModToH3Set_eq V
  rw [hCone]
  exact form_add_analytic V (ga_to_analytic hv) (ga_to_analytic hw)

private theorem op_smul_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModIsAnalytic d (h1SymbolCone V) (opModSmul c v) := by
  refine ⟨fun k hk p hp => by simp [opModSmul,hv.1 k hk p hp],?_⟩
  change g1ModIsAnalytic d (opModToH3Set (h1SymbolCone V)) (g1ModSmul c (opModToH3Form d v))
  have hCone : opModToH3Set (h1SymbolCone V) = g1ConeDom V := ga_h4b2b_opModToH3Set_eq V
  rw [hCone]
  exact form_smul_analytic c V (ga_to_analytic hv)

/-- Recover the guarded laws of the actual integer-indexed edge from
its equality with the Volterra evolution applied to the same central
module comparison. -/
private theorem guarded_actual_edge_from_presented_volterra
    {N : Set F1PhasePt} {V_s V_t : Set G1Q} {φ ψ : F1ZSym → F1ZSym}
    {M τ : OpModSec → OpModSec} {S : G1ModForm → G1ModForm} :
    let W_s := h1SymbolCone V_s
    let W_t := h1SymbolCone V_t
    h4IsOpModSemiOn N W_s W_s h4GermStdModAct h4GermStdModAct φ M →
    (∀ d v, opModIsAnalytic d W_s v → opModIsAnalytic d W_t (τ v) ∧
      opModEqOn W_t (τ v) (opModOfH3Form d (S (opModToH3Form d (M v))))) →
    (∀ f g, g1ModEqOn (g1ConeDom V_s) f g → g1ModEqOn (g1ConeDom V_t) (S f) (S g)) →
    (∀ d (c : ℂ) f g, g1ModIsAnalytic d (g1ConeDom V_s) f →
      g1ModIsAnalytic d (g1ConeDom V_s) g →
      g1ModEqOn (g1ConeDom V_t) (S (g1ModAdd f g)) (g1ModAdd (S f) (S g)) ∧
      g1ModEqOn (g1ConeDom V_t) (S (g1ModSmul c f)) (g1ModSmul c (S f))) →
    (∀ m d P v, f1ZIsAnalytic m N P → opModIsAnalytic d W_s v →
      opModEqOn W_t (τ (h4GermStdModAct P v)) (h4GermStdModAct (ψ P) (τ v))) →
    h4IsOpModSemiOn N W_s W_t h4GermStdModAct h4GermStdModAct ψ τ := by
  intro W_s W_t hM hτ hLoc hLin hSemi
  refine ⟨?_,?_,?_,fun d v hv => (hτ d v hv).1,hSemi⟩
  · intro d v w hv hw he k p hp
    have h := ga_from_form_eq (d := d) (hLoc _ _ (ga_to_form_eq (d := d) (hM.1 d v w hv hw he)))
    exact ((hτ d v hv).2 k p hp).trans ((h k p hp).trans ((hτ d w hw).2 k p hp).symm)
  · intro d v w hv hw k p hp
    have hMv := ga_to_analytic (hM.2.2.2.1 d v hv)
    have hMw := ga_to_analytic (hM.2.2.2.1 d w hw)
    have h1 := ga_from_form_eq (d := d) (hLoc _ _ (ga_to_form_eq (d := d) (hM.2.1 d v w hv hw)))
    have h2 := ga_from_form_eq (d := d) (hLin d (1 : ℂ) _ _ hMv hMw).1
    rw [ga_present_add] at h2
    refine ((hτ d (opModAdd v w) (op_add_analytic hv hw)).2 k p hp).trans
      ((h1 k p hp).trans ((h2 k p hp).trans ?_))
    simp only [opModAdd, (hτ d v hv).2 k p hp, (hτ d w hw).2 k p hp]
  · intro d c v hv k p hp
    have hMv := ga_to_analytic (hM.2.2.2.1 d v hv)
    have h1 := ga_from_form_eq (d := d) (hLoc _ _ (ga_to_form_eq (d := d) (hM.2.2.1 d c v hv)))
    have h2 := ga_from_form_eq (d := d) (hLin d c _ _ hMv hMv).2
    rw [ga_present_smul] at h2
    refine ((hτ d (opModSmul c v) (op_smul_analytic c hv)).2 k p hp).trans
      ((h1 k p hp).trans ((h2 k p hp).trans ?_))
    simp only [opModSmul, (hτ d v hv).2 k p hp]
end GuardedActualEdge

section EvolvedModuleGuard
/-- Combine the locality and linearity of the same Volterra evolution with
those of the given central comparison. The remaining action law is the
semilinearity of their literal composite along the operator path. -/
private theorem evolved_module_guard
    {U : Set F1PhasePt} {V_s V_t : Set G1Q}
    {φ ψ : F1ZSym → F1ZSym} {M : ℤ → G1ModForm → G1ModForm} {S : G1ModForm → G1ModForm} :
    let W_s := g1ConeDom V_s
    let W_t := g1ConeDom V_t
    h3AnalyticG1SemiOn U W_s W_s φ M →
    (∀ f g, g1ModEqOn W_s f g → g1ModEqOn W_t (S f) (S g)) →
    (∀ d f, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_t (S f)) →
    (∀ d (c : ℂ) f g, g1ModIsAnalytic d W_s f → g1ModIsAnalytic d W_s g →
      g1ModEqOn W_t (S (g1ModAdd f g)) (g1ModAdd (S f) (S g)) ∧
      g1ModEqOn W_t (S (g1ModSmul c f)) (g1ModSmul c (S f))) →
    (∀ m d P f, f1ZIsAnalytic m U P → g1ModIsAnalytic d W_s f →
      g1ModEqOn W_t (S (M (m+d) (g1Act m P f))) (g1Act m (ψ P) (S (M d f)))) →
    h3AnalyticG1SemiOn U W_s W_t ψ (fun d f => S (M d f)) := by
  intro W_s W_t hM hLoc hAn hLin hSemi
  refine ⟨?_,fun d f hf => hAn d (M d f) (hM.2.1 d f hf),?_,?_,hSemi⟩
  · intro d f g hf hg he
    exact hLoc _ _ (hM.1 d f g hf hg he)
  · intro d f g hf hg r q hq
    have h1 := hLoc _ _ (hM.2.2.1 d f g hf hg) r q hq
    have h2 := hLin d (1 : ℂ) _ _ (hM.2.1 d f hf) (hM.2.1 d g hg)
    exact h1.trans (h2.1 r q hq)
  · intro d c f hf r q hq
    have h1 := hLoc _ _ (hM.2.2.2.1 d c f hf) r q hq
    have hMf := hM.2.1 d f hf
    have h2 := hLin d c _ _ hMf hMf
    exact h1.trans (h2.2 r q hq)
end EvolvedModuleGuard

section G1OnFixedVolterraFlow
open Set

/-- Restrict the actual G.2 formula for one fixed tangent generator
and one fixed coordinate flow. The initial G.1 comparison is composed
with that formula at its stated integer order. -/
private theorem g1_on_fixed_volterra_flow
    (hG2 : T_g_2c_evol_properties_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {Ω : Set E} {D : Set ℂ} {V₀ V₁ V₂ V_B : Set G1Q} {rZ rΘ : ℝ}
    {B : E → ℂ → F1ZSym} {χ η : E → ℂ → G1Q → G1Q} {lam J : E → ℂ → G1Q → ℂ}
    {N : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {ψ : ℂ → E → F1ZSym → F1ZSym}
    {M : ℤ → G1ModForm → G1ModForm}
    (hΩ : IsOpen Ω) (hD : Convex ℝ D) (hrZ : 0 < rZ) (hrΘ : 0 < rΘ) :
    let U_B := g1Tube V_B rZ rΘ
    let U₁ := g1Tube V₁ rZ rΘ
    let U₂ := g1Tube V₂ rZ rΘ
    let W₁ := g1ConeDom V₁
    let W₂ := g1ConeDom V₂
    (∀ μ ∈ Ω, ∀ a ∈ D, g2IsTangentSkewOp U_B (B μ a)) →
    (∀ l : ℕ, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1-(l : ℤ)) p.2.1 p.2.2)
      ((Ω ×ˢ D) ×ˢ U_B)) →
    (∀ (K_μ : Set E) (K_a : Set ℂ) (K_U : Set F1PhasePt),
      IsCompact K_μ → K_μ ⊆ Ω → IsCompact K_a → K_a ⊆ D → IsCompact K_U → K_U ⊆ U_B →
      ∃ C A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
        (fun p => f1ToDrop 1 (B p.1 p.2)) C A) →
    (∀ μ ∈ Ω, g2IsTangentConeFlow D V₀ V₁ V₂ V_B (B μ) (χ μ) (η μ) (lam μ) (J μ)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    (∀ i : Fin 2, AnalyticOnNhd ℂ
      (fun p : (E × ℂ) × G1Q => η p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D) ×ˢ V_B)) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((Ω ×ˢ D) ×ˢ V_B) →
    h3AnalyticG1SemiOn N W₂ W₂ φ M →
    (∀ μ ∈ Ω, ∀ m P, f1ZIsAnalytic m N P →
      f1ZIsAnalytic m U₂ (φ P) ∧
      (∀ a ∈ D, f1ZIsAnalytic m U₁ (ψ a μ P)) ∧
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => ψ p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (D ×ˢ U₁)) ∧
      f1ZEqOn U₁ (ψ 0 μ P) (φ P) ∧
      (∀ a ∈ D, ∀ l : ℕ, ∀ pt ∈ U₁,
        deriv (fun u => ψ u μ P (m - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 m (B μ a) (ψ a μ P) (m - (l : ℤ)) pt.1 pt.2)) →
    let S := fun μ a f => g2TangentEvol (B μ) (χ μ) (η μ) (lam μ) (J μ) f a
    ∀ μ ∈ Ω, ∀ a ∈ D, h3AnalyticG1SemiOn N W₂ W₁ (ψ a μ) (fun d f => S μ a (M d f)) := by
  intro U_B U₁ U₂ W₁ W₂ hSkew hBHol hBGe hFlow hχ hη hLam hJ hM hRun S μ hμ a ha
  obtain ⟨hAn,hLin,_,_,_,hSemi,hLoc⟩ :=
    hG2 E Ω D V₀ V₁ V₂ V_B rZ rΘ B χ η lam J hΩ hD hrZ hrΘ
      hSkew hBHol hBGe hFlow hχ hη hLam hJ
  have hF := hFlow μ hμ
  obtain ⟨_,_,_,_,_,hO₂,_,_,_,_,_,_,_,_,_,hMap,_,_,_,_⟩ := hF
  have hEq (f g : G1ModForm) (he : g1ModEqOn W₂ f g) :
      g1ModEqOn W₁ (S μ a f) (S μ a g) :=
    fun r pt hp => hLoc μ hμ a ha V₂ f g hO₂ Subset.rfl he pt hp (hMap a ha pt.1 hp.1).1 r
  refine evolved_module_guard hM hEq
    (fun d f hf => ((hAn μ hμ d f hf).2.1 a ha).1) (hLin μ hμ a ha) ?_
  intro m d P f hP hf
  obtain ⟨hφP,hψP,hψFam,hZero,hDiff⟩ := hRun μ hμ m P hP
  have h1 := hEq _ _ (hM.2.2.2.2 m d P f hP hf)
  have h2 := hSemi μ hμ m d (φ P) (fun u _ => ψ u μ P) (M d f)
    hφP (hM.2.1 d f hf) hψP hψFam hZero hDiff a ha
  exact fun r pt hp => (h1 r pt hp).trans (h2 r pt hp)
end G1OnFixedVolterraFlow

section PresentedGuardedModule
open Set
open scoped Matrix
private lemma angular_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma model_cone (V : Set G1Q) (p : G1ModPt) :
    ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V ↔ p ∈ g1ConeDom V := by
  simp [h1SymbolCone,g1ConeDom,angular_eta]

private lemma from_form_eq {d : ℤ} {V : Set G1Q} {m n : G1ModForm}
    (h : g1ModEqOn (g1ConeDom V) m n) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d m) (opModOfH3Form d n) := by
  intro k p hp
  by_cases hk : k ≤ d
  · simp only [opModOfH3Form,ite_eq_left hk]
    exact h (d-k).toNat (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
  · simp [opModOfH3Form,hk]

private lemma h4b2b_opModToH3Set_eq (V : Set H3ModQ) :
    opModToH3Set {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} = h3ConeDom V := by
  ext ⟨q, t⟩
  simp [opModToH3Set, h3ConeDom,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModToH3Form_ofH3Form (d : ℤ) (f : H3ModForm) :
    opModToH3Form d (opModOfH3Form d f) = f := by
  funext r q t
  simp [opModToH3Form, opModOfH3Form, show d - (r : ℤ) ≤ d by omega,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModOfH3Form_analytic (d : ℤ) (V : Set H3ModQ) (f : H3ModForm)
    (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      (opModOfH3Form d f) := by
  refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ d by omega], ?_⟩
  rw [h4b2b_opModToH3Set_eq, h4b2b_opModToH3Form_ofH3Form]; exact hf

private lemma section_analytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec}
    (hv : opModIsAnalytic d W v) (hEq : opModEqOn W v w) :
    opModIsAnalytic d W w := by
  have hEqH : ∀ r, Set.EqOn (h3ModPiece (opModToH3Form d v) r) (h3ModPiece (opModToH3Form d w) r)
      (opModToH3Set W) := fun r qt hqt => hEq (d - r) _ hqt
  refine ⟨fun k hk pt hpt => by rw [← hEq k pt hpt]; exact hv.1 k hk pt hpt,
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨(hv.2.2.2.2.1 r).1.congr hv.2.1 (fun qt hqt => hEqH r hqt),
      fun qt hqt c hc => by
        rw [← hEqH r (hv.2.2.1 qt hqt c hc), ← hEqH r hqt]
        exact (hv.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hK hKW
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      change ‖h3ModPiece (opModToH3Form d w) r qt‖ ≤ _
      rw [← hEqH r (hKW hqt)]
      exact hbd r qt hqt⟩

private lemma to_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
  have h' := h.2
  change h3ModIsAnalytic d
    (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}) _ at h'
  rw [h4b2b_opModToH3Set_eq] at h'
  exact h'

private theorem to_form_eq {d : ℤ} {V : Set G1Q} {m n : OpModSec}
    (h : opModEqOn (h1SymbolCone V) m n) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d m) (opModToH3Form d n) :=
  fun r p hp => h (d - r) _ ((model_cone V p).2 hp)

private theorem present_add (d : ℤ) (f g : G1ModForm) :
    opModOfH3Form d (g1ModAdd f g) = opModAdd (opModOfH3Form d f) (opModOfH3Form d g) := by
  funext k q t
  by_cases hk : k ≤ d <;> simp [opModOfH3Form, opModAdd, g1ModAdd, hk]

private theorem present_smul (d : ℤ) (c : ℂ) (f : G1ModForm) :
    opModOfH3Form d (g1ModSmul c f) = opModSmul c (opModOfH3Form d f) := by
  funext k q t
  by_cases hk : k ≤ d <;> simp [opModOfH3Form, opModSmul, g1ModSmul, hk]

private theorem op_cone_open {V : Set G1Q} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd)).inter (isOpen_ne.preimage continuous_snd)

private theorem project_action (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set G1Q} {r s : ℝ} (hV : IsOpen V) (hr : 0 < r) (hs : 0 < s)
    (m d : ℤ) (P : F1ZSym) (v : OpModSec)
    (hP : f1ZIsAnalytic m (g1Tube V r s) P) (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModEqOn (h1SymbolCone V) (h4GermStdModAct P v)
      (opModOfH3Form (m + d) (g1Act m P (opModToH3Form d v))) :=
  hH4.1.2.2 V r s (h1SymbolCone V) m d P v hV hr hs (op_cone_open hV)
    (fun _ hp => ⟨hp.2,hp.1⟩) hP hv

/-- The integer presentation of a comparison induces the guarded G.1
semilinearity used for G.3, at precisely the same analytic orders. -/
private theorem presented_guarded_module
    (hG1 : T_g_1_local_model_v1) (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {Vsrc Vtgt : Set G1Q} {rs ss rt st : ℝ}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {F : OpModSec → OpModSec}
    (hsrc : IsOpen Vsrc) (htgt : IsOpen Vtgt)
    (hrs : 0 < rs) (hss : 0 < ss) (hrt : 0 < rt) (hst : 0 < st)
    (hφ : f1IsLocalOpMap (g1Tube Vsrc rs ss) (g1Tube Vtgt rt st) φ E)
    (hF : h4IsOpModSemiOn (g1Tube Vsrc rs ss) (h1SymbolCone Vsrc) (h1SymbolCone Vtgt)
      h4GermStdModAct h4GermStdModAct φ F) :
    h3AnalyticG1SemiOn (g1Tube Vsrc rs ss) (g1ConeDom Vsrc) (g1ConeDom Vtgt) φ
      (fun d f => opModToH3Form d (F (opModOfH3Form d f))) := by
  have hAn := fun d f hf => h4b2b_opModOfH3Form_analytic d Vsrc f hf
  refine ⟨?_,fun d f hf => to_analytic (hF.2.2.2.1 d _ (hAn d f hf)),?_,?_,?_⟩
  · intro d f g hf hg hfg
    exact to_form_eq (hF.1 d _ _ (hAn d f hf) (hAn d g hg) (from_form_eq hfg))
  · intro d f g hf hg
    dsimp only
    rw [present_add]
    exact to_form_eq (hF.2.1 d _ _ (hAn d f hf) (hAn d g hg))
  · intro d c f hf
    dsimp only
    rw [present_smul]
    exact to_form_eq (hF.2.2.1 d c _ (hAn d f hf))
  · intro m d P f hP hf
    let v := opModOfH3Form d f
    have hv := hAn d f hf
    have hvc := (hG1.2.2.2.1 Vsrc rs ss hsrc hrs hss).1 m d P f hP hf
    have hP' := (hφ.2.2.2.2.1 m P hP).1
    have hLeft := project_action hH4 hsrc hrs hss m d P v hP hv
    have hRight := project_action hH4 htgt hrt hst m d (φ P) (F v) hP' (hF.2.2.2.1 d v hv)
    rw [h4b2b_opModToH3Form_ofH3Form] at hLeft
    have hActAn := h4b2b_opModOfH3Form_analytic (m+d) Vsrc (g1Act m P f) hvc
    have hAct' : opModIsAnalytic (m+d) (h1SymbolCone Vsrc) (h4GermStdModAct P v) := by
      -- Analyticity transfers under equality of all local coefficients.
      exact section_analytic_congr hActAn (fun k p hp => (hLeft k p hp).symm)
    have hEq := hF.1 (m+d) _ _ hAct' hActAn hLeft
    have hSemi := hF.2.2.2.2 m d P v hP hv
    have hOut := to_form_eq (d := m+d)
      (fun k p hp => (hEq k p hp).symm.trans ((hSemi k p hp).trans (hRight k p hp)))
    simpa only [h4b2b_opModToH3Form_ofH3Form] using hOut

/-- Read the same guarded edge from a source operator domain containing the input cone tube. -/
private theorem presented_guarded_module_on_larger_symbol_source
    (hG1 : T_g_1_local_model_v1) (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {N : Set F1PhasePt} {Vsrc Vtgt : Set G1Q} {rs ss rt st : ℝ}
    {φ : F1ZSym → F1ZSym} {F : OpModSec → OpModSec}
    (hsrc : IsOpen Vsrc) (htgt : IsOpen Vtgt)
    (hrs : 0 < rs) (hss : 0 < ss) (hrt : 0 < rt) (hst : 0 < st)
    (hTube : IsOpen (g1Tube Vsrc rs ss) ∧ f1IsConic (g1Tube Vsrc rs ss))
    (hIn : g1Tube Vsrc rs ss ⊆ N)
    (hφ : ∀ m P, f1ZIsAnalytic m N P → f1ZIsAnalytic m (g1Tube Vtgt rt st) (φ P))
    (hF : h4IsOpModSemiOn N (h1SymbolCone Vsrc) (h1SymbolCone Vtgt)
      h4GermStdModAct h4GermStdModAct φ F) :
    h3AnalyticG1SemiOn N (g1ConeDom Vsrc) (g1ConeDom Vtgt) φ
      (fun d f => opModToH3Form d (F (opModOfH3Form d f))) := by
  have hAn := fun d f hf => h4b2b_opModOfH3Form_analytic d Vsrc f hf
  refine ⟨?_,fun d f hf => to_analytic (hF.2.2.2.1 d _ (hAn d f hf)),?_,?_,?_⟩
  · intro d f g hf hg hfg
    exact to_form_eq (hF.1 d _ _ (hAn d f hf) (hAn d g hg) (from_form_eq hfg))
  · intro d f g hf hg
    dsimp only
    rw [present_add]
    exact to_form_eq (hF.2.1 d _ _ (hAn d f hf) (hAn d g hg))
  · intro d c f hf
    dsimp only
    rw [present_smul]
    exact to_form_eq (hF.2.2.1 d c _ (hAn d f hf))
  · intro m d P f hP hf
    let v := opModOfH3Form d f
    have hv := hAn d f hf
    have hPsrc : f1ZIsAnalytic m (g1Tube Vsrc rs ss) P :=
      ⟨fun k hk p hp => hP.1 k hk p (hIn hp),hTube.1,hTube.2,
        fun r => ⟨(hP.2.2.2.1 r).1.mono hIn,fun p hp => (hP.2.2.2.1 r).2 p (hIn hp)⟩,
        fun K hK hKU => hP.2.2.2.2 K hK (hKU.trans hIn)⟩
    have hvc := (hG1.2.2.2.1 Vsrc rs ss hsrc hrs hss).1 m d P f hPsrc hf
    have hP' := hφ m P hP
    have hLeft := project_action hH4 hsrc hrs hss m d P v hPsrc hv
    have hRight := project_action hH4 htgt hrt hst m d (φ P) (F v) hP' (hF.2.2.2.1 d v hv)
    rw [h4b2b_opModToH3Form_ofH3Form] at hLeft
    have hActAn := h4b2b_opModOfH3Form_analytic (m+d) Vsrc (g1Act m P f) hvc
    have hAct' : opModIsAnalytic (m+d) (h1SymbolCone Vsrc) (h4GermStdModAct P v) := by
      -- Analyticity transfers under equality of all local coefficients.
      exact section_analytic_congr hActAn (fun k p hp => (hLeft k p hp).symm)
    have hEq := hF.1 (m+d) _ _ hAct' hActAn hLeft
    have hSemi := hF.2.2.2.2 m d P v hP hv
    have hOut := to_form_eq (d := m+d)
      (fun k p hp => (hEq k p hp).symm.trans ((hSemi k p hp).trans (hRight k p hp)))
    simpa only [h4b2b_opModToH3Form_ofH3Form] using hOut


/-- Read the exact coefficients of a certified presentation on its
analytic cone. The integer order is the one used in the presentation. -/
private theorem read_presented_g1_section {V : Set G1Q} {d : ℤ} {v : OpModSec} {f : G1ModForm}
    (h : opModEqOn (h1SymbolCone V) v (opModOfH3Form d f)) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d v) f := by
  simpa only [h4b2b_opModToH3Form_ofH3Form] using to_form_eq (d := d) h

/-- Convert a G.1 form on its cone to the corresponding integer section. -/
private theorem presented_g1_analytic {V : Set G1Q} {d : ℤ} {f : G1ModForm}
    (h : g1ModIsAnalytic d (g1ConeDom V) f) :
    opModIsAnalytic d (h1SymbolCone V) (opModOfH3Form d f) :=
  h4b2b_opModOfH3Form_analytic d V f h
end PresentedGuardedModule

section EvolutionV5Main
open Set Metric Filter
open scoped Topology

private theorem reference_angle (q : G1Q) (t : ℂ) :
    h3BaseQ (h4ReferenceSkyPhaseV1 q t) = q := by
  funext i
  fin_cases i <;> rfl

private theorem reference_radial (q : G1Q) (t : ℂ) :
    (h4ReferenceSkyPhaseV1 q t).2 0 = t := rfl

private theorem reference_normal (q : G1Q) (t : ℂ) (ht : t ≠ 0) :
    h4ReferenceSkyPhaseV1 q t ∈ h3Lambda0Set := by
  change (0 : ℂ) = 0 ∧ t * 0 = 0 ∧ t * 0 = 0 ∧ t ≠ 0
  simp [ht]

private theorem reference_smul (q : G1Q) (t : ℂ) :
    h4ReferenceSkyPhaseV1 q t = ((h4ReferenceSkyPhaseV1 q 1).1,
      t • (h4ReferenceSkyPhaseV1 q 1).2) := by
  refine Prod.ext rfl (funext fun k => ?_)
  fin_cases k <;> simp [h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt,Pi.smul_apply,smul_eq_mul]

private lemma isOpen_tube {V : Set G1Q} {rZ rTh : ℝ} (hOV : IsOpen V) :
    IsOpen (g1Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} :=
    hOV.preimage (continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
      · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply (0 : Fin 3)).comp continuous_fst).norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    refine isOpen_iff_mem_nhds.mpr fun pt hpt => ?_
    have hc1 : ContinuousAt (fun w : F1PhasePt => ‖w.2 1 / w.2 0‖) pt :=
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    have hc2 : ContinuousAt (fun w : F1PhasePt => ‖w.2 2 / w.2 0‖) pt :=
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    filter_upwards [h1.mem_nhds hpt.1, hc1.preimage_mem_nhds (Iio_mem_nhds hpt.2.1),
      hc2.preimage_mem_nhds (Iio_mem_nhds hpt.2.2)] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have heq : g1Tube V rZ rTh = {pt | g1BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ} ∩
      {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    ext pt; simp [g1Tube]; tauto
  rw [heq]; exact (h2.inter h3).inter h4

private lemma isConic_tube (V : Set G1Q) (rZ rTh : ℝ) :
    f1IsConic (g1Tube V rZ rTh) := fun pt hpt c hc =>
  ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.2⟩

private theorem restrict_symbol {U V : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hVU hq),hV,hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU,fun q hq => (hP.2.2.2.1 r).2 q (hVU hq)⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem swap_time_and_parameter {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : (ℂ × MPt) × Z → ℂ} {A D : Set ℂ} {Ω Ω' : Set MPt} {W W' : Set Z}
    (hF : AnalyticOnNhd ℂ F ((A ×ˢ Ω) ×ˢ W)) (hDA : D ⊆ A) (hΩ' : Ω' ⊆ Ω) (hWW : W' ⊆ W) :
    AnalyticOnNhd ℂ (fun x : (MPt × ℂ) × Z => F ((x.1.2,x.1.1),x.2)) ((Ω' ×ˢ D) ×ˢ W') := by
  intro x hx
  let swap := fun y : (MPt × ℂ) × Z => ((y.1.2,y.1.1),y.2)
  have hSwap : AnalyticAt ℂ swap x :=
    ((analyticAt_snd.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_snd
  exact AnalyticAt.comp (f := swap) (g := F) (hF _ ⟨⟨hDA hx.1.2,hΩ' hx.1.1⟩,hWW hx.2⟩) hSwap


private theorem eval_symbol_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

theorem S_h_3_actual_initial_edge_evolution_from_shared_clocks_v5_point_v4_v1
    (hPair : T_h_3_actual_edge_from_shared_clocks_v3_point_v4)
    (hF1 : T_f_1_local_model_v1)
    (hCone : T_h_3_physical_tangent_cone_from_clock_axis_v2)
    (hEvolve : T_g_2_initial_module_edge_evolution_v1)
    (hG2 : T_g_2c_evol_properties_v1)
    (hG1 : T_g_1_local_model_v1) (hH4 : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_3_actual_initial_edge_evolution_from_shared_clocks_v5_point_v4 := by
  intro ι Lam O x β u i j G K R U V X Y Uc Vc Qi Qj F KClock Θ₀ E₀ N A₀ M MI
    A p₀ ai aiInv ajInv P φ Φi Ψj Γ Bi Bj ψ Δ
    hO hLocal hR hUc hVc hUs hVs hXo hXc hYo hYc hYs
    hAi hAiInv hAjInv hNew hΘ₀ hΘ₀0 hEo hEc hE₀ hNo hNc hN0 hNI hEN hAngle hM
  obtain ⟨Ω,W,hΩ,hΩ₀,hΩS,hWo,hWc,hW₀,hWE,hWT,hWS,hFam,hΔ,hDer,hPhi0,hInit,hPhys⟩ :=
    hPair G K R U V X Y Uc Vc Qi Qj F KClock Θ₀ E₀ N hO hLocal hR hUc hVc hUs hVs
      hXo hXc hYo hYc hYs hAi hAiInv hAjInv hNew hΘ₀ hΘ₀0 hEo hEc hE₀ hNo hNc hN0 hNI
  have hPsi (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω) :
      f1IsLocalOpMap N W (ψ a μ) (fun f p => f (Γ a μ p)) ∧
        h3IsTangentSkewOp W (Δ a μ) :=
    ⟨(hPhys a ha μ hμ).1,(hPhys a ha μ hμ).2.1⟩
  have hRead (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω) (q : G1Q)
      (hq : h4ReferenceSkyPhaseV1 q 1 ∈ W) :
      ∃ q' : G1Q, ∃ d : ℂ, d ≠ 0 ∧
        ∀ t : ℂ, t ≠ 0 → Γ a μ (h4ReferenceSkyPhaseV1 q t) = h4ReferenceSkyPhaseV1 q' (d*t) := by
    let z := x + a • μ
    let w := G.U (z,q)
    let y := G.point z w
    let q' := (K.point z w).2.1
    let c' := O.cY i j (h2ToP9Pt (G.J y)) * G.d y /
      K.d ((K.JInv ∘ (fun v => p9ToH2Pt (O.phiY i j (h2ToP9Pt v))) ∘ G.J) y)
    refine ⟨q',c'⁻¹,?_,?_⟩
    · have h := (hPhys a ha μ hμ).2.2 _ ⟨hq,reference_normal q 1 one_ne_zero⟩
      simpa only [reference_angle,reference_radial,mul_one] using h.2.2.1
    · intro t ht
      have hqt : h4ReferenceSkyPhaseV1 q t ∈ W := by
        rw [reference_smul q t]
        exact hWc _ hq t ht
      have h := (hPhys a ha μ hμ).2.2 _ ⟨hqt,reference_normal q t ht⟩
      simpa only [reference_angle,reference_radial] using h.2.2.2
  obtain ⟨Va,hVa,hVa₀,hVaW,hha,hka,hPde⟩ :=
    axis_transport_of_given_clock_edge_v1 hF1 R Ω N W Γ ψ Δ
      hΩ hNo hNc hWo hWc hW₀
    hPsi hRead hFam hDer
  have hGeom (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Ω) (q : G1Q) (hq : q ∈ Va) :
      h3BaseQ (Γ a μ (h4ReferenceSkyPhaseV1 q 1)) =
        (K.point (x + a • μ) (G.U (x + a • μ,q))).2.1 := by
    have h := (hPhys a ha μ hμ).2.2 _ ⟨hVaW q hq 1 one_ne_zero,reference_normal q 1 one_ne_zero⟩
    have he := h.2.2.2
    change Γ a μ (h4ReferenceSkyPhaseV1 q 1) = _ at he
    simp only [he,reference_angle]
  obtain ⟨r,Ω',r₀,r₁,r₂,rB,s₀,s₁,s₂,χ,η,lam,J,hr,hrR,hΩ'o,hΩ'₀,hΩ'S,h₀,h₀₁,h₁₂,h₂B,
    hs₀,hs₀₁,hs₁₂,hs₂₀,hTube,hAng,hLam,hJ,hWide,hNarrow,hCollar,hActual⟩ :=
    hCone G K R Ω W Va Γ Δ hR hΩ hΩ₀ hWo hWc hW₀ hVa hVa₀
      (fun a ha μ hμ => (hPsi a ha μ hμ).2) hGeom hVaW hha hka hPde
  let D := Metric.ball (0 : ℂ) r
  let V₀ := Metric.ball (0 : G1Q) r₀
  let V₁ := Metric.ball (0 : G1Q) r₁
  let V₂ := Metric.ball (0 : G1Q) r₂
  let V_B := Metric.ball (0 : G1Q) rB
  let L₀ := Metric.ball (0 : G1Q) s₀
  let L₁ := Metric.ball (0 : G1Q) s₁
  let L₂ := Metric.ball (0 : G1Q) s₂
  let U_B := g1Tube V_B rB rB
  let U₁ := g1Tube L₁ rB rB
  let U₂ := g1Tube L₂ rB rB
  let B' := fun μ a => Δ a μ
  have hDR : D ⊆ A := ball_subset_ball hrR.le
  have hRB : 0 < rB := h₀.trans (h₀₁.trans (h₁₂.trans h₂B))
  have hs₂₂ : s₂ ≤ r₂ := (hs₂₀.trans (h₀₁.trans h₁₂)).le
  have hInnerSub : L₂ ⊆ V_B := ball_subset_ball (hs₂₂.trans h₂B.le)
  have h₁₂' : L₁ ⊆ L₂ := ball_subset_ball hs₁₂.le
  have h₀₁' : L₀ ⊆ L₁ := ball_subset_ball hs₀₁.le
  have hU₂W : U₂ ⊆ W := fun p hp => hTube ⟨hp.1,hInnerSub hp.2.1,hp.2.2⟩
  have hU₁W : U₁ ⊆ W := fun p hp => hU₂W ⟨hp.1,h₁₂' hp.2.1,hp.2.2⟩
  have hU₂N : U₂ ⊆ N := hU₂W.trans (hWE.trans hEN)
  have hVBA : V_B ⊆ A₀ := by
    intro q hq
    have hAxis : h4ReferenceSkyPhaseV1 q 1 ∈ U_B := by
      refine ⟨by simp only [reference_radial]; exact one_ne_zero, ?_, ?_, ?_, ?_⟩
      · change h3BaseQ (h4ReferenceSkyPhaseV1 q 1) ∈ V_B
        rwa [reference_angle]
      · simpa [h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt] using hRB
      · simp [h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt,hRB]
      · simp [h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt,hRB]
    exact hAngle q (hWE (hTube hAxis))
  have hSkew (μ : MPt) (hμ : μ ∈ Ω') (a : ℂ) (ha : a ∈ D) : g2IsTangentSkewOp U_B (B' μ a) := by
    have h := (hPsi a (hDR ha) μ (hΩ'S hμ)).2
    exact ⟨restrict_symbol h.1 (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hTube,
      fun d q hq => h.2.1 d q (hTube hq),fun q hq => h.2.2 q ⟨hTube hq.1,hq.2⟩⟩
  have hBHol (l : ℕ) : AnalyticOnNhd ℂ
      (fun p : (MPt × ℂ) × F1PhasePt => B' p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ω' ×ˢ D) ×ˢ U_B) :=
    swap_time_and_parameter ((hΔ.1.2.2.2.2 l).1) hDR hΩ'S hTube
  have hBGe (Kμ : Set MPt) (Ka : Set ℂ) (KU : Set F1PhasePt)
      (hKμ : IsCompact Kμ) (hKμ' : Kμ ⊆ Ω') (hKa : IsCompact Ka) (hKa' : Ka ⊆ D)
      (hKU : IsCompact KU) (hKU' : KU ⊆ U_B) :
      ∃ C A' : ℝ, f1DropHasUniformGevrey (Kμ ×ˢ Ka) KU (fun p => f1ToDrop 1 (B' p.1 p.2)) C A' := by
    let swap := fun p : MPt × ℂ => (p.2,p.1)
    have hC : IsCompact (swap '' (Kμ ×ˢ Ka)) :=
      (hKμ.prod hKa).image (continuous_snd.prodMk continuous_fst)
    have hC' : swap '' (Kμ ×ˢ Ka) ⊆ A ×ˢ Ω := by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨hDR (hKa' hp.2),hΩ'S (hKμ' hp.1)⟩
    obtain ⟨C,A',hM',hA',hG⟩ := hΔ.2 _ KU hC hC' hKU (hKU'.trans hTube)
    exact ⟨C,A',hM',hA',fun p hp => hG (swap p) (mem_image_of_mem swap hp)⟩
  have hMR (L : Set G1Q) (hL : L ∈ ({L₀,L₁,L₂} : Set (Set G1Q))) : IsOpen L ∧ L ⊆ A₀ := by
    simp only [mem_insert_iff,mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    · exact ⟨isOpen_ball,h₀₁'.trans (h₁₂'.trans (hInnerSub.trans hVBA))⟩
    · exact ⟨isOpen_ball,h₁₂'.trans (hInnerSub.trans hVBA)⟩
    · exact ⟨isOpen_ball,hInnerSub.trans hVBA⟩
  have hRun (μ : MPt) (hμ : μ ∈ Ω') (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m N P) :
      f1ZIsAnalytic m U₂ (φ P) ∧ f1ZIsAnalytic m U₂ (ψ 0 μ P) ∧
      f1ZEqOn U₂ (ψ 0 μ P) (φ P) ∧
      (∀ a ∈ D, f1ZIsAnalytic m U₁ (ψ a μ P)) ∧
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => ψ p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (D ×ˢ U₁)) ∧
      (∀ a ∈ D, ∀ l : ℕ, ∀ pt ∈ U₁,
        deriv (fun u => ψ u μ P (m - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 m (B' μ a) (ψ a μ P) (m - (l : ℤ)) pt.1 pt.2) := by
    obtain ⟨hFam,hDiff⟩ := hDer μ (hΩ'S hμ) m P hP
    have h0 : (0 : ℂ) ∈ A := mem_ball_self (zero_lt_one.trans hR)
    exact ⟨restrict_symbol (hPhi0.2.2.2.2.1 m P hP).1 (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hU₂W,
      restrict_symbol (eval_symbol_family hFam h0) (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hU₂W,
      fun d p hp => hInit μ (hΩ'S hμ) m P hP d p (hU₂W hp),
      fun a ha => restrict_symbol (eval_symbol_family hFam (hDR ha))
        (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hU₁W,
      fun l => ((hFam.1.2.2.2.2 l).1).mono (prod_mono hDR hU₁W),
      fun a ha l p hp => (hDiff a (hDR ha) p (hU₁W hp) (m-(l : ℤ))).deriv⟩
  obtain ⟨E,EI,hEvol⟩ := hEvolve MPt Ω' D L₀ L₁ L₂ V₀ V₁ V₂ V_B rB rB B'
    (fun μ a => χ a μ) (fun μ a => η a μ) (fun μ a => lam a μ) (fun μ a => J a μ)
    hΩ'o (convex_ball (0 : ℂ) r) hRB hRB hSkew hBHol hBGe hNarrow
    (fun c => swap_time_and_parameter (hAng c).1 Subset.rfl Subset.rfl Subset.rfl)
    (fun c => swap_time_and_parameter (hAng c).2 Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hLam Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hJ Subset.rfl Subset.rfl Subset.rfl)
    hWide (ball_subset_ball hs₂₂) (fun μ hμ a ha => hCollar a ha μ hμ) N φ ψ M MI
    hU₂N (hM L₂ isOpen_ball (hInnerSub.trans hVBA)).1
    (fun L hL => (hM L (hMR L hL).1 (hMR L hL).2).2) hRun
  let S := fun μ a f => g2TangentEvol (B' μ) (fun t => χ t μ) (fun t => η t μ)
    (fun t => lam t μ) (fun t => J t μ) f a
  obtain ⟨_,hLin,_,_,_,_,hLoc⟩ :=
    hG2 MPt Ω' D L₀ L₁ L₂ V_B rB rB B'
      (fun μ a => χ a μ) (fun μ a => η a μ) (fun μ a => lam a μ) (fun μ a => J a μ)
      hΩ'o (convex_ball (0 : ℂ) r) hRB hRB hSkew hBHol hBGe hNarrow
      (fun c => swap_time_and_parameter (hAng c).1 Subset.rfl Subset.rfl Subset.rfl)
      (fun c => swap_time_and_parameter (hAng c).2 Subset.rfl Subset.rfl Subset.rfl)
      (swap_time_and_parameter hLam Subset.rfl Subset.rfl Subset.rfl)
      (swap_time_and_parameter hJ Subset.rfl Subset.rfl Subset.rfl)
  have hM₂ := (hM L₂ isOpen_ball (hInnerSub.trans hVBA)).1
  have hGuard (μ : MPt) (hμ : μ ∈ Ω') (a : ℂ) (ha : a ∈ D) :
      h4IsOpModSemiOn N (h1SymbolCone L₂) (h1SymbolCone L₁)
        h4GermStdModAct h4GermStdModAct (ψ a μ) (E μ a ∘ M) := by
    refine guarded_actual_edge_from_presented_volterra (S := S μ a) hM₂ ?_ ?_
      (hLin μ hμ a ha) ?_
    · intro d v hv
      have h := hEvol.1 μ hμ a ha d v hv
      exact ⟨h.1,h.2.2.1⟩
    · intro f g he n qt hqt
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hMaps,_,_,_,_⟩ := hNarrow μ hμ
      exact hLoc μ hμ a ha L₂ f g isOpen_ball Subset.rfl he qt hqt
        (hMaps a ha qt.1 hqt.1).1 n
    · intro m d P v hP hv
      exact (hEvol.2.2.2 μ hμ a ha m d P v hP hv).2.2
  let MForm := fun d f => opModToH3Form d (M (opModOfH3Form d f))
  have hMForm : h3AnalyticG1SemiOn N (g1ConeDom L₂) (g1ConeDom L₂) φ MForm :=
    presented_guarded_module_on_larger_symbol_source hG1 hH4
      isOpen_ball isOpen_ball hRB hRB hRB hRB
      ⟨isOpen_tube isOpen_ball,isConic_tube _ _ _⟩ hU₂N
      (fun m P hP => (hRun 0 hΩ'₀ m P hP).1) hM₂
  have hG1Run (μ : MPt) (hμ : μ ∈ Ω') (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m N P) :
      f1ZIsAnalytic m U₂ (φ P) ∧
      (∀ a ∈ D, f1ZIsAnalytic m U₁ (ψ a μ P)) ∧
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => ψ p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (D ×ˢ U₁)) ∧
      f1ZEqOn U₁ (ψ 0 μ P) (φ P) ∧
      (∀ a ∈ D, ∀ l : ℕ, ∀ pt ∈ U₁,
        deriv (fun u => ψ u μ P (m - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 m (B' μ a) (ψ a μ P) (m - (l : ℤ)) pt.1 pt.2) := by
    obtain ⟨hφP,_,hZero,hψP,hHol,hDer'⟩ := hRun μ hμ m P hP
    exact ⟨hφP,hψP,hHol,fun k p hp => hZero k p ⟨hp.1,h₁₂' hp.2.1,hp.2.2⟩,hDer'⟩
  have hG1Guard := g1_on_fixed_volterra_flow hG2
    (B := B') (χ := fun μ a => χ a μ) (η := fun μ a => η a μ)
    (lam := fun μ a => lam a μ) (J := fun μ a => J a μ)
    (V₀ := L₀) (V₁ := L₁) (V₂ := L₂) (V_B := V_B)
    hΩ'o (convex_ball (0 : ℂ) r) hRB hRB hSkew hBHol hBGe hNarrow
    (fun c => swap_time_and_parameter (hAng c).1 Subset.rfl Subset.rfl Subset.rfl)
    (fun c => swap_time_and_parameter (hAng c).2 Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hLam Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hJ Subset.rfl Subset.rfl Subset.rfl) hMForm hG1Run
  exact ⟨Ω,W,hΩ,hΩ₀,hΩS,hWo,hWc,hW₀,hWE,hWT,hWS,hM,hΔ,hDer,hPhi0,hInit,hPsi,r,Ω',r₀,r₁,r₂,rB,s₀,s₁,s₂,χ,η,lam,J,
    hr,hrR,hΩ'o,hΩ'₀,hΩ'S,h₀,h₀₁,h₁₂,h₂B,hs₀,hs₀₁,hs₁₂,hs₂₀,
    hTube,hVBA,hAng,hLam,hJ,hWide,hNarrow,hCollar,hActual,E,EI,hEvol.1,hEvol.2.1,hEvol.2.2.1,
    (fun μ hμ a ha => hGuard μ hμ a ha),hG1Guard,hEvol.2.2.2⟩
end EvolutionV5Main

end ProjectiveTwistorEinsteinGerms.Cards
