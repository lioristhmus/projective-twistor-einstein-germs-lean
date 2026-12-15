module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_shared_central_edge_constant_leading_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_3_moving_modules_and_framing_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology Matrix BigOperators
private lemma chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem chosen_small_tube {D : Set F1PhasePt} {V : Set H3ModQ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) {q : H3ModQ}
    (hVq : q ∈ V) (hq : h1ChosenStraighteningAxisV1 q 1 ∈ D) :
    ∃ r > 0, Metric.ball q r ⊆ V ∧ h3Tube (Metric.ball q r) r r ⊆ D := by
  obtain ⟨rD, hrD, hD⟩ := Metric.isOpen_iff.mp hDo _ hq
  obtain ⟨rV, hrV, hV⟩ := Metric.isOpen_iff.mp hVo _ hVq
  let r := min rD rV
  have hr : 0 < r := lt_min hrD hrV
  refine ⟨r, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hV, ?_⟩
  intro p hp
  have hdist : dist (p.1, (p.2 0)⁻¹ • p.2) (h1ChosenStraighteningAxisV1 q 1) < rD := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simpa [h1ChosenStraighteningAxisV1] using hp.2.2.1.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 0).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 1).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simp [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.1, hrD]
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.1.trans_le (min_le_left _ _)
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.2.trans_le (min_le_left _ _)
  have hnorm := hD hdist
  have hscaled := hDc _ hnorm (p.2 0) hp.1
  change (p.1, p.2 0 • ((p.2 0)⁻¹ • p.2)) ∈ D at hscaled
  rwa [smul_smul, mul_inv_cancel₀ hp.1, one_smul] at hscaled

private lemma opMod_toModel_open {W : Set ((ℂ × ℂ) × ℂ)} (hW : IsOpen W) :
    IsOpen (opModToH3Set W) := by
  exact hW.preimage (((continuous_apply 0).comp continuous_fst).prodMk
    ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)

private lemma analytic_of_local_cone_cover {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hW : IsOpen (opModToH3Set W))
    (hC : h3ModIsConic (opModToH3Set W))
    (hLoc : ∀ p ∈ W, ∃ U, IsOpen U ∧ p ∈ U ∧ opModIsAnalytic d U v) :
    opModIsAnalytic d W v := by
  refine ⟨fun n hn p hp => ?_,hW,hC,fun p hp => ?_,fun r => ⟨?_,?_⟩,?_⟩
  · obtain ⟨U,_,hpU,hU⟩ := hLoc p hp
    exact hU.1 n hn p hpU
  · obtain ⟨U,_,hpU,hU⟩ := hLoc _ hp
    exact hU.2.2.2.1 p hpU
  · intro p hp
    obtain ⟨U,_,hpU,hU⟩ := hLoc _ hp
    exact (hU.2.2.2.2.1 r).1 p hpU
  · intro p hp c hc
    obtain ⟨U,_,hpU,hU⟩ := hLoc _ hp
    exact (hU.2.2.2.2.1 r).2 p hpU c hc
  · intro K hK hKW
    classical
    have hLocalBall (p : K) : ∃ ρ > 0, ∃ U : Set ((ℂ × ℂ) × ℂ),
        Metric.closedBall p.1 ρ ⊆ opModToH3Set U ∧ opModIsAnalytic d U v := by
      obtain ⟨U,hU,hp,hu⟩ := hLoc _ (hKW p.2)
      obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp (opMod_toModel_open hU) p.1 hp
      exact ⟨r / 2,half_pos hr,U,(closedBall_subset_ball (half_lt_self hr)).trans hball,hu⟩
    choose ρ hρ U hU han using hLocalBall
    have hCover : K ⊆ ⋃ p : K, Metric.ball p.1 (ρ p) :=
      fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,mem_ball_self (hρ ⟨p,hp⟩)⟩
    obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.1 (ρ p))
      (fun _ => isOpen_ball) hCover
    have hLocalBound (p : K) : ∃ M A : ℝ,
        h3ModHasGevrey (K ∩ Metric.closedBall p.1 (ρ p)) (opModToH3Form d v) M A :=
      (han p).2.2.2.2.2 _ (hK.inter_right isClosed_closedBall) (fun _ h => hU p h.2)
    choose M A hBd using hLocalBound
    let M' := ∑ p ∈ s, M p
    let A' := 1 + ∑ p ∈ s, A p
    have hM' : 0 ≤ M' := Finset.sum_nonneg fun p _ => (hBd p).1
    have hA' : 0 < A' := by
      have hn : 0 ≤ ∑ p ∈ s, A p := Finset.sum_nonneg fun p _ => (hBd p).2.1.le
      exact add_pos_of_pos_of_nonneg zero_lt_one hn
    refine ⟨M',A',hM',hA',fun r p hp => ?_⟩
    have hmem := hs hp
    simp only [mem_iUnion,exists_prop] at hmem
    obtain ⟨x,hxs,hpx⟩ := hmem
    have hMx : M x ≤ M' := Finset.single_le_sum (fun y _ => (hBd y).1) hxs
    have hAx : A x ≤ A' :=
      (Finset.single_le_sum (fun y _ => (hBd y).2.1.le) hxs).trans
        (le_add_of_nonneg_left (zero_le_one' ℝ))
    exact ((hBd x).2.2 r p ⟨hp,ball_subset_closedBall hpx⟩).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hMx (pow_le_pow_left₀ (hBd x).2.1.le hAx r)
          (pow_nonneg (hBd x).2.1.le r) hM') (by positivity))

private lemma central_cone_open {A : Set H3ModQ} (hA : IsOpen A) :
    IsOpen (h1SymbolCone A) := by
  refine (hA.preimage ?_).inter (isOpen_ne.preimage continuous_snd)
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst

private lemma central_opCone_conic (A : Set H3ModQ) :
    h3ModIsConic (opModToH3Set (h1SymbolCone A)) :=
  fun _ hp _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩

private theorem same_angle_semilinear_from_collars {A : Set H3ModQ} {U : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {T : OpModSec → OpModSec} (hA : IsOpen A)
    (hLocal : ∀ q ∈ A, ∃ B : Set H3ModQ, IsOpen B ∧ q ∈ B ∧
      h4IsOpModSemiOn U (h1SymbolCone A) (h1SymbolCone B)
        h4GermStdModAct h4GermStdModAct φ T) :
    h4IsOpModSemiOn U (h1SymbolCone A) (h1SymbolCone A)
      h4GermStdModAct h4GermStdModAct φ T := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d v w hv hw hEq k p hp
    obtain ⟨B,_,hq,hB⟩ := hLocal _ hp.1
    exact hB.1 d v w hv hw hEq k p ⟨hq,hp.2⟩
  · intro d v w hv hw k p hp
    obtain ⟨B,_,hq,hB⟩ := hLocal _ hp.1
    exact hB.2.1 d v w hv hw k p ⟨hq,hp.2⟩
  · intro d c v hv k p hp
    obtain ⟨B,_,hq,hB⟩ := hLocal _ hp.1
    exact hB.2.2.1 d c v hv k p ⟨hq,hp.2⟩
  · intro d v hv
    refine analytic_of_local_cone_cover (opMod_toModel_open (central_cone_open hA))
      (central_opCone_conic A) ?_
    intro p hp
    obtain ⟨B,hBo,hq,hB⟩ := hLocal _ hp.1
    exact ⟨h1SymbolCone B,central_cone_open hBo,⟨hq,hp.2⟩,hB.2.2.2.1 d v hv⟩
  · intro m d P v hP hv k p hp
    obtain ⟨B,_,hq,hB⟩ := hLocal _ hp.1
    exact hB.2.2.2.2 m d P v hP hv k p ⟨hq,hp.2⟩

private lemma central_axis_angle (q : H3ModQ) (t : ℂ) :
    h3BaseQ (h1ChosenStraighteningAxisV1 q t) = q := by
  funext j
  fin_cases j <;> rfl

private lemma central_tube_mono {A B : Set H3ModQ} {r s r' s' : ℝ}
    (hAB : A ⊆ B) (hr : r ≤ r') (hs : s ≤ s') :
    h3Tube A r s ⊆ h3Tube B r' s' :=
  fun _ hp => ⟨hp.1,hAB hp.2.1,hp.2.2.1.trans_le hr,
    hp.2.2.2.1.trans_le hs,hp.2.2.2.2.trans_le hs⟩

private lemma central_phase_preimage {U V : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (hUo : IsOpen U) (hUc : f1IsConic U) (hVo : IsOpen V) (hVc : f1IsConic V)
    (hfa : AnalyticOnNhd ℂ f V)
    (hf : ∀ p ∈ V, ∀ c : ℂ, c ≠ 0 → f (p.1,c • p.2) = ((f p).1,c • (f p).2)) :
    IsOpen (V ∩ f ⁻¹' U) ∧ f1IsConic (V ∩ f ⁻¹' U) :=
  ⟨hfa.continuousOn.isOpen_inter_preimage hVo hUo,
    fun p hp c hc => ⟨hVc p hp.1 c hc,by
      change f (p.1,c • p.2) ∈ U
      rw [hf p hp.1 c hc]
      exact hUc _ hp.2 c hc⟩⟩

private lemma central_cap_tube {D : Set F1PhasePt} {A : Set H3ModQ} {q : H3ModQ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hA : IsOpen A) (hq : q ∈ A)
    (hAxis : h1ChosenStraighteningAxisV1 q 1 ∈ D) {cap : ℝ} (hcap : 0 < cap) :
    ∃ ρ > 0, ρ ≤ cap ∧ Metric.ball q ρ ⊆ A ∧ h3Tube (Metric.ball q ρ) ρ ρ ⊆ D := by
  obtain ⟨δ,hδ,hAδ,hDδ⟩ := chosen_small_tube hDo hDc hA hq hAxis
  have hle : min δ cap ≤ δ := min_le_left _ _
  have hball := Metric.ball_subset_ball (x := q) hle
  exact ⟨min δ cap,lt_min hδ hcap,min_le_right _ _,hball.trans hAδ,
    (central_tube_mono hball hle hle).trans hDδ⟩

private theorem central_reference (hB : T_h_4b2b_universal_intertwiner_v1)
    {S T : Set F1PhasePt} {A₀ : Set H3ModQ} {Φ Ψ : F1PhasePt → F1PhasePt}
    {φ φInv : F1ZSym → F1ZSym} {k : H3ModQ → ℂ}
    (hSo : IsOpen S) (hSc : f1IsConic S) (hTo : IsOpen T) (hTc : f1IsConic T)
    (hA₀o : IsOpen A₀) (h₀ : (0 : H3ModQ) ∈ A₀)
    (hp : h1ChosenStraighteningAxisV1 0 1 ∈ T)
    (hΦ : MapsTo Φ T S) (hLeft : LeftInvOn Ψ Φ T)
    (han : AnalyticOnNhd ℂ Φ T) (hai : AnalyticOnNhd ℂ Ψ S)
    (hΦs : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → Φ (p.1,c • p.2) = ((Φ p).1,c • (Φ p).2))
    (hΨs : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → Ψ (p.1,c • p.2) = ((Ψ p).1,c • (Ψ p).2))
    (hL : h1ChosenStraighteningLiouvilleV1 Φ T)
    (hka : AnalyticOnNhd ℂ k A₀)
    (hAxis : ∀ q ∈ A₀, k q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
      Φ (h1ChosenStraighteningAxisV1 q t) = h1ChosenStraighteningAxisV1 q (k q * t))
    (hφ : f1IsSheafLocalOpMap S T φ Φ) (hφi : f1IsSheafLocalOpMap T S φInv Ψ)
    (hLR : ∀ U, IsOpen U → f1IsConic U → U ⊆ S → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φInv (φ P)) P)
    (hRL : ∀ U, IsOpen U → f1IsConic U → U ⊆ T → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φ (φInv P)) P)
    (hFwd : ∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Φ V U →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D U P → h2FamilyIsAnalytic m D V (fun a => φ (P a)))
    (hBack : ∀ U V, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen V → f1IsConic V → V ⊆ T → MapsTo Ψ U V →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D V P → h2FamilyIsAnalytic m D U (fun a => φInv (P a))) :
    ∃ (A : Set H3ModQ) (r : ℝ) (V : Set F1PhasePt) (R RI : OpModSec → OpModSec),
      IsOpen A ∧ IsPreconnected A ∧ 0 ∈ A ∧ A ⊆ A₀ ∧ 0 < r ∧ h3Tube A r r ⊆ S ∧
      IsOpen V ∧ f1IsConic V ∧ V ⊆ T ∧ MapsTo Φ V (h3Tube A r r) ∧
      (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ V) ∧
      h4IsOpModSemiOn (h3Tube A r r) (h1SymbolCone A) (h1SymbolCone A)
        h4GermStdModAct h4GermStdModAct φ R ∧
      (∃ r' > 0, ∃ VR : Set F1PhasePt, IsOpen VR ∧ f1IsConic VR ∧ VR ⊆ S ∧ h3Tube A r' r' ⊆ T ∧
        MapsTo Ψ VR (h3Tube A r' r') ∧
        (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ VR) ∧
        h4IsOpModSemiOn (h3Tube A r' r') (h1SymbolCone A) (h1SymbolCone A)
          h4GermStdModAct h4GermStdModAct φInv RI) ∧
      (∀ d v, opModIsAnalytic d (h1SymbolCone A) v →
        opModEqOn (h1SymbolCone A) (RI (R v)) v ∧ opModEqOn (h1SymbolCone A) (R (RI v)) v) ∧
      ∀ p ∈ h1SymbolCone A, R opModGen0 0 p.1 p.2 = 1 := by
  let axis := h1ChosenStraighteningAxisV1
  have hcen := hΦ hp
  have hk₀ := (hAxis 0 h₀).1
  have hcenEq : Φ (axis 0 1) = axis 0 (k 0) := by
    simpa [axis] using (hAxis 0 h₀).2 1 one_ne_zero
  have hScent : axis 0 1 ∈ S := by
    have hh := hSc _ hcen (k 0)⁻¹ (inv_ne_zero hk₀)
    change ((Φ (axis 0 1)).1,(k 0)⁻¹ • (Φ (axis 0 1)).2) ∈ S at hh
    rw [hcenEq] at hh
    have he : ((axis 0 (k 0)).1,(k 0)⁻¹ • (axis 0 (k 0)).2) = axis 0 1 := by
      apply Prod.ext
      · rfl
      · funext j
        fin_cases j <;> simp [axis,h1ChosenStraighteningAxisV1,Pi.smul_apply,smul_eq_mul,hk₀]
    exact he ▸ hh
  obtain ⟨rS,hrS,hAS,hTS⟩ := chosen_small_tube hSo hSc hA₀o h₀ hScent
  let AS := Metric.ball (0 : H3ModQ) rS
  let TS := h3Tube AS rS rS
  have hAso : IsOpen AS := isOpen_ball
  have hTSo : IsOpen TS := chosen_isOpen_h3Tube hAso rS rS
  have hTSc : f1IsConic TS := chosen_isConic_h3Tube AS rS rS
  obtain ⟨hDo,hDc⟩ := central_phase_preimage hTSo hTSc hTo hTc han hΦs
  have hPc : axis 0 1 ∈ T ∩ Φ ⁻¹' TS :=
    ⟨hp,by
      change Φ (axis 0 1) ∈ TS
      rw [hcenEq]
      exact (chosen_axis_mem (mem_ball_self hrS) hrS hrS hk₀).1⟩
  obtain ⟨rT,hrT,hAT,hTT⟩ := chosen_small_tube hDo hDc hA₀o h₀ hPc
  let AT := Metric.ball (0 : H3ModQ) rT
  let TT := h3Tube AT rT rT
  have hAto : IsOpen AT := isOpen_ball
  have hTTT : TT ⊆ T := fun p hp => (hTT hp).1
  have hTTmap : MapsTo Φ TT TS := fun p hp => (hTT hp).2
  have hATAS : AT ⊆ AS := by
    intro q hq
    have h := hTTmap (chosen_axis_mem hq hrT hrT one_ne_zero).1
    rw [(hAxis q (hAT hq)).2 1 one_ne_zero] at h
    simpa only [central_axis_angle] using h.2.1
  have const_analytic {D F : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
      [NormedAddCommGroup F] [NormedSpace ℂ F] {f : D → F} {U : Set D}
      (hf : AnalyticOnNhd ℂ f U) :
      AnalyticOnNhd ℂ (fun p : ℂ × D => f p.2) (univ ×ˢ U) := by
    intro p hp
    exact (hf p.2 hp.2).comp analyticAt_snd
  have hD (q : H3ModQ) (i : Fin 2) :
      fderiv ℂ (fun w : H3ModQ => w i) q = ContinuousLinearMap.proj i := by
    let L : H3ModQ →L[ℂ] ℂ := ContinuousLinearMap.proj i
    change fderiv ℂ (⇑L) q = L
    exact L.fderiv
  have hDet (q : H3ModQ) :
      (1 : ℂ) ^ 2 = fderiv ℂ (fun w : H3ModQ => w 0) q ![1,0] *
        fderiv ℂ (fun w : H3ModQ => w 1) q ![0,1] -
        fderiv ℂ (fun w : H3ModQ => w 0) q ![0,1] *
          fderiv ℂ (fun w : H3ModQ => w 1) q ![1,0] := by
    rw [hD,hD]
    simp
  obtain ⟨Ω,Vt,Vs,zT,thT,τ,τi,_,h0Ω,_,hVto,_,hVt₀,hVtAT,hVso,_,hVs₀,hVsAS,
    hzT,hzTr,hthT,hthTr,_,_,hTau,_⟩ :=
    hB ℂ univ 0 AS AT 0 rS rS rT rT (fun _ => Φ) (fun _ => Ψ)
      (fun _ q => q) (fun _ q => q) (fun _ => k) (fun _ _ => 1) (fun _ => φ) (fun _ => φInv)
      isOpen_univ (mem_univ _) hAso (convex_ball _ _).isPreconnected
      hAto (convex_ball _ _).isPreconnected (mem_ball_self hrT) hrS hrS hrT hrT
      (const_analytic (han.mono hTTT)) (const_analytic (hai.mono hTS))
      (const_analytic (analyticOnNhd_id : AnalyticOnNhd ℂ (id : H3ModQ → H3ModQ) AT))
      (const_analytic (analyticOnNhd_id : AnalyticOnNhd ℂ (id : H3ModQ → H3ModQ) AS))
      (const_analytic (hka.mono hAT)) analyticOnNhd_const
      (fun _ _ q hq => ⟨hATAS hq,rfl,(hAxis q (hAT hq)).1,one_ne_zero,hDet q⟩)
      (fun _ _ => ⟨hTTmap,fun p hp => hLeft (hTTT hp),fun p hp => hΦs p (hTTT hp),
        fun p hp => hL p (hTTT hp),fun q hq => (hAxis q (hAT hq)).2⟩)
      (fun _ _ A B ha hc hs hb hd ht hm => hφ A B ha hc (hs.trans hTS) hb hd (ht.trans hTTT) hm)
      (fun _ _ B A hb hd ht ha hc hs hm => hφi B A hb hd (ht.trans hTTT) ha hc (hs.trans hTS) hm)
      (fun _ _ A B ha hc hs hb hd ht _ _ =>
        ⟨hLR A ha hc (hs.trans hTS),hRL B hb hd (ht.trans hTTT)⟩)
      (fun A B m P ha hc hs hb hd ht hm hP =>
        hFwd A B ha hc (hs.trans hTS) hb hd (ht.trans hTTT) (hm 0 (mem_univ _)) univ m P hP)
      (fun A B m P ha hc hs hb hd ht hm hP =>
        hBack A B ha hc (hs.trans hTS) hb hd (ht.trans hTTT) (hm 0 (mem_univ _)) univ m P hP)
  obtain ⟨hLead,hFor,hRev,hInv⟩ := hTau 0 h0Ω
  obtain ⟨a,ha,hAball⟩ := Metric.isOpen_iff.mp (hVto.inter hVso) 0 ⟨hVt₀,hVs₀⟩
  let A := Metric.ball (0 : H3ModQ) a
  have hAo : IsOpen A := isOpen_ball
  have hAVt : A ⊆ Vt := fun q hq => (hAball hq).1
  have hAVs : A ⊆ Vs := fun q hq => (hAball hq).2
  have hAAT := hAVt.trans hVtAT
  have hAAS := hAVs.trans hVsAS
  let U := h3Tube A rS rS
  let V := TT ∩ Φ ⁻¹' U
  have hUo : IsOpen U := chosen_isOpen_h3Tube hAo rS rS
  have hUc : f1IsConic U := chosen_isConic_h3Tube A rS rS
  have hUsub : U ⊆ S := (central_tube_mono hAAS le_rfl le_rfl).trans hTS
  obtain ⟨hVo,hVc⟩ := central_phase_preimage hUo hUc (chosen_isOpen_h3Tube hAto rT rT)
    (chosen_isConic_h3Tube AT rT rT) (han.mono hTTT) (fun p hp => hΦs p (hTTT hp))
  have hAxisV (q : H3ModQ) (hq : q ∈ A) (t : ℂ) (ht : t ≠ 0) : axis q t ∈ V := by
    refine ⟨(chosen_axis_mem (hAAT hq) hrT hrT ht).1,?_⟩
    change Φ (axis q t) ∈ U
    rw [(hAxis q (hAT (hAAT hq))).2 t ht]
    exact (chosen_axis_mem hq hrS hrS (mul_ne_zero (hAxis q (hAT (hAAT hq))).1 ht)).1
  have hτ : h4IsOpModSemiOn U (h1SymbolCone A) (h1SymbolCone A)
      h4GermStdModAct h4GermStdModAct φ (τ 0) := by
    refine same_angle_semilinear_from_collars hAo ?_
    intro q hq
    obtain ⟨ρ,hρ,hρcap,hBA,hBV⟩ := central_cap_tube hVo hVc hAo hq (hAxisV q hq 1 one_ne_zero)
      (lt_min hzT hthT)
    exact ⟨_,isOpen_ball,mem_ball_self hρ,
      hFor A _ rS rS ρ ρ hAo hAVs isOpen_ball (hBA.trans hAVt)
        hrS le_rfl hrS le_rfl hρ (hρcap.trans (min_le_left _ _))
        hρ (hρcap.trans (min_le_right _ _)) hBA (fun p hp => (hBV hp).2)⟩
  let r' := min zT thT
  have hr' : 0 < r' := lt_min hzT hthT
  let UT := h3Tube A r' r'
  let DS := TS ∩ Ψ ⁻¹' UT
  obtain ⟨hDSo,hDSc⟩ := central_phase_preimage (chosen_isOpen_h3Tube hAo r' r')
    (chosen_isConic_h3Tube A r' r') hTSo hTSc (hai.mono hTS) (fun p hp => hΨs p (hTS hp))
  have hAxisDS (q : H3ModQ) (hq : q ∈ A) : axis q 1 ∈ DS := by
    have hk := (hAxis q (hAT (hAAT hq))).1
    have hpT : axis q (k q)⁻¹ ∈ TT :=
      (chosen_axis_mem (hAAT hq) hrT hrT (inv_ne_zero hk)).1
    have he : Φ (axis q (k q)⁻¹) = axis q 1 := by
      rw [(hAxis q (hAT (hAAT hq))).2 _ (inv_ne_zero hk),mul_inv_cancel₀ hk]
    have hInvAxis : Ψ (axis q 1) = axis q (k q)⁻¹ :=
      (congrArg Ψ he).symm.trans (hLeft (hTTT hpT))
    refine ⟨(chosen_axis_mem (hAAS hq) hrS hrS one_ne_zero).1,?_⟩
    change Ψ (axis q 1) ∈ UT
    rw [hInvAxis]
    exact (chosen_axis_mem hq hr' hr' (inv_ne_zero hk)).1
  have hτi : h4IsOpModSemiOn UT (h1SymbolCone A) (h1SymbolCone A)
      h4GermStdModAct h4GermStdModAct φInv (τi 0) := by
    refine same_angle_semilinear_from_collars hAo ?_
    intro q hq
    obtain ⟨ρ,hρ,hρr,hBA,hBD⟩ := central_cap_tube hDSo hDSc hAo hq (hAxisDS q hq) hrS
    exact ⟨_,isOpen_ball,mem_ball_self hρ,
      hRev _ A ρ ρ r' r' isOpen_ball (hBA.trans hAVs) hAo hAVt
        hρ hρr hρ hρr hr' (min_le_left _ _) hr' (min_le_right _ _) hBA
        (fun p hp => (hBD hp).2)⟩
  have hBoth := hInv A A hAo hAVs hAo hAVt (fun _ h => h) (fun _ h => h)
  have hUTT : UT ⊆ T := (central_tube_mono hAAT
    ((min_le_left _ _).trans hzTr) ((min_le_right _ _).trans hthTr)).trans hTTT
  have hAxisDSall (q : H3ModQ) (hq : q ∈ A) (t : ℂ) (ht : t ≠ 0) : axis q t ∈ DS := by
    have h := hDSc _ (hAxisDS q hq) t ht
    have he : ((axis q 1).1,t • (axis q 1).2) = axis q t := by
      refine Prod.ext rfl (funext fun j => ?_)
      fin_cases j <;> simp [axis,h1ChosenStraighteningAxisV1,Pi.smul_apply,smul_eq_mul]
    rwa [he] at h
  exact ⟨A,rS,V,τ 0,τi 0,hAo,(convex_ball _ _).isPreconnected,mem_ball_self ha,hAAT.trans hAT,
    hrS,hUsub,hVo,hVc,(fun p hp => hTTT hp.1),(fun _ h => h.2),hAxisV,hτ,
    ⟨r',hr',DS,hDSo,hDSc,(fun p hp => hTS hp.1),hUTT,(fun _ h => h.2),hAxisDSall,hτi⟩,
    (fun d v hv => ⟨hBoth.1 d v hv,hBoth.2 d v hv⟩),
    fun p hp => hLead p ⟨hAVt hp.1,hp.2⟩⟩

private lemma central_leading_continue {A B : Set H3ModQ} {M : OpModSec → OpModSec}
    (hAo : IsOpen A) (hA₀ : (0 : H3ModQ) ∈ A)
    (hBc : IsPreconnected B) (hB₀ : (0 : H3ModQ) ∈ B)
    (hMB : opModIsAnalytic 0 (h1SymbolCone B) (M opModGen0))
    (hCenter : ∀ p ∈ h1SymbolCone A, M opModGen0 0 p.1 p.2 = M opModGen0 0 (0,0) 1) :
    ∀ q ∈ B, M opModGen0 0 (q 0,q 1) 1 = M opModGen0 0 (0,0) 1 := by
  let lead := fun q : H3ModQ => M opModGen0 0 (q 0,q 1) 1
  have hη (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by funext j; fin_cases j <;> rfl
  have hLeadA : AnalyticOnNhd ℂ lead B := by
    intro q hq
    have hbase : AnalyticAt ℂ (fun v : H3ModQ => (v,(1 : ℂ))) q := analyticAt_id.prod analyticAt_const
    have hmem : (q,(1 : ℂ)) ∈ opModToH3Set (h1SymbolCone B) := ⟨hη q ▸ hq,one_ne_zero⟩
    simpa only [lead,Function.comp_def,h3ModPiece,opModToH3Form,Nat.cast_zero,sub_zero] using
      ((hMB.2.2.2.2.1 0).1 (q,1) hmem).comp (f := fun v : H3ModQ => (v,(1 : ℂ))) hbase
  have hEq : lead =ᶠ[𝓝 (0 : H3ModQ)] fun _ => M opModGen0 0 (0,0) 1 :=
    Filter.eventually_of_mem (hAo.mem_nhds hA₀) fun q hq => hCenter ((q 0,q 1),1) ⟨hη q ▸ hq,one_ne_zero⟩
  exact hLeadA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hBc hB₀ hEq

private theorem central_smul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩



private lemma central_cone_hom (A : Set H3ModQ) {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone A) :
    p.2 ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 → (p.1,t * p.2) ∈ h1SymbolCone A :=
  ⟨hp.2,fun _ ht => ⟨hp.1,mul_ne_zero ht hp.2⟩⟩

private lemma central_vec_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext i
  fin_cases i <;> rfl

private lemma central_symbol_axis {A : Set H3ModQ} {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone A) :
    ((![0,p.1.1,p.1.2],![p.2,0,0]) : F1PhasePt) ∈ h3Tube A r θ :=
  (chosen_axis_mem hp.1 hr hθ hp.2).1

private lemma central_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act,g1Act,h1,h2,h3,h4]

private theorem central_germ_action_form (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {A : Set H3ModQ} (hAo : IsOpen A) {m d : ℤ} {P : F1ZSym} {v : OpModSec}
    (hP : f1ZIsAnalytic m f1ConicSector P) (hv : opModIsAnalytic d (h1SymbolCone A) v) :
    g1ModEqOn (g1ConeDom A) (opModToH3Form (m+d) (h4GermStdModAct P v))
      (g1Act m P (opModToH3Form d v)) ∧
    opModIsAnalytic (m+d) (h1SymbolCone A) (h4GermStdModAct P v) := by
  let W := h1SymbolCone A
  let U := h3Tube A 1 1
  have hUo : IsOpen U := chosen_isOpen_h3Tube hAo 1 1
  have hUc : f1IsConic U := chosen_isConic_h3Tube A 1 1
  rcases hA.2.2.2.2 with ⟨_,_,_,_,_,_,hRestrict,_,_,_,_,_,_,_,_,_⟩
  have hPU : f1ZIsAnalytic m U P := hRestrict m _ U P hUo hUc (fun _ hp => hp.1) hP
  have hWo := central_cone_open hAo
  have hActs := hA.2.2.1 U W hUo hUc hWo (fun _ h => central_cone_hom A h)
    (central_symbol_axis one_pos one_pos)
  refine ⟨?_,hActs.2.1 m d P v hPU hv⟩
  intro r qt hqt
  have hWqt : ((qt.1 0,qt.1 1),qt.2) ∈ W :=
    ⟨central_vec_eta qt.1 ▸ hqt.1,hqt.2⟩
  have ee := hA.1.2.2 A 1 1 W m d P v hAo one_pos one_pos hWo
    (fun _ hp => ⟨hp.2,hp.1⟩) hPU hv (m+d-(r : ℤ)) _ hWqt
  have hle : m+d-(r : ℤ) ≤ m+d := by omega
  have hr : (m+d-(m+d-(r : ℤ))).toNat = r := by omega
  simpa only [opModToH3Form,opStdModAct,opModOfH3Form,hle,hr,central_vec_eta,↓reduceIte,central_h3Act_eq_g1Act] using ee

private lemma central_model_gen : opModToH3Form 0 opModGen0 = g1ModGen := by
  funext r q t
  by_cases h : r = 0
  · subst r
    simp [opModToH3Form,opModGen0,g1ModGen]
  · simp [opModToH3Form,opModGen0,g1ModGen,h]

private theorem central_actual_generator_scalar (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hG1 : T_g_1_local_model_v1) (hG3 : T_g_3_moving_modules_and_framing_v1)
    {A Aold : Set H3ModQ} {Uold Uref Uback Vrev : Set F1PhasePt}
    {φ φInv : F1ZSym → F1ZSym} {M MI R RI : OpModSec → OpModSec}
    (hAo : IsOpen A) (hAc : IsPreconnected A) (h₀ : (0 : H3ModQ) ∈ A)
    (hAold : IsOpen Aold) (hAoldS : A ⊆ Aold)
    (hUoldo : IsOpen Uold) (hUoldc : f1IsConic Uold) (hUoldS : Uold ⊆ f1ConicSector)
    (hUbo : IsOpen Uback) (hUbc : f1IsConic Uback)
    (hVro : IsOpen Vrev) (hVrc : f1IsConic Vrev) (hVrS : Vrev ⊆ f1ConicSector)
    (hUbAxis : ∀ p ∈ h1SymbolCone A, ((![0,p.1.1,p.1.2],![p.2,0,0]) : F1PhasePt) ∈ Uback)
    (hVrAxis : ∀ p ∈ h1SymbolCone A, ((![0,p.1.1,p.1.2],![p.2,0,0]) : F1PhasePt) ∈ Vrev)
    (hFwd : ∀ m P, f1ZIsAnalytic m f1ConicSector P → f1ZIsAnalytic m Uback (φ P))
    (hBack : ∀ m P, f1ZIsAnalytic m Uback P → f1ZIsAnalytic m Vrev (φInv P))
    (hφInvφ : ∀ m P, f1ZIsAnalytic m Vrev P → f1ZEqOn Vrev (φInv (φ P)) P)
    (hM : h4IsOpModSemiOn Uold (h1SymbolCone Aold) (h1SymbolCone Aold)
      h4GermStdModAct h4GermStdModAct φ M)
    (hMAn : ∀ d v, opModIsAnalytic d (h1SymbolCone A) v → opModIsAnalytic d (h1SymbolCone A) (M v))
    (hMILeft : ∀ d v, opModIsAnalytic d (h1SymbolCone A) v → opModEqOn (h1SymbolCone A) (MI (M v)) v)
    (hMILocal : ∀ d v w, opModIsAnalytic d (h1SymbolCone A) v → opModIsAnalytic d (h1SymbolCone A) w →
      opModEqOn (h1SymbolCone A) v w → opModEqOn (h1SymbolCone A) (MI v) (MI w))
    (hR : h4IsOpModSemiOn Uref (h1SymbolCone A) (h1SymbolCone A) h4GermStdModAct h4GermStdModAct φ R)
    (hRI : h4IsOpModSemiOn Uback (h1SymbolCone A) (h1SymbolCone A) h4GermStdModAct h4GermStdModAct φInv RI)
    (hRRight : ∀ d v, opModIsAnalytic d (h1SymbolCone A) v → opModEqOn (h1SymbolCone A) (R (RI v)) v)
    (hRLead : ∀ p ∈ h1SymbolCone A, R opModGen0 0 p.1 p.2 = 1) :
    let c := M opModGen0 0 (0,0) 1
    c ≠ 0 ∧ ∀ p ∈ h1SymbolCone A, M opModGen0 0 p.1 p.2 = c := by
  let W := h1SymbolCone A
  let Wold := h1SymbolCone Aold
  let h := RI (M opModGen0)
  have hWo := central_cone_open hAo
  rcases hA.2.2.2.2 with ⟨_,_,_,_,_,_,hRestrict,_,_,_,_,_,_,_,_,hGen⟩
  have hGenW := hGen W hWo (fun _ h => central_cone_hom A h)
  have hGenOld := hGen Wold (central_cone_open hAold) (fun _ h => central_cone_hom Aold h)
  have hMGen := hMAn 0 opModGen0 hGenW
  have hh := hRI.2.2.2.1 0 _ hMGen
  have hToH3 : opModToH3Set W = g1ConeDom A := by
    ext qt
    simp [W,opModToH3Set,h1SymbolCone,g1ConeDom,central_vec_eta]
  have hhG : g1ModIsAnalytic 0 (g1ConeDom A) (opModToH3Form 0 h) := hToH3 ▸ hh.2
  have hUbAct := hA.2.2.1 Uback W hUbo hUbc hWo (fun _ h => central_cone_hom A h) hUbAxis
  have hVrAct := hA.2.2.1 Vrev W hVro hVrc hWo (fun _ h => central_cone_hom A h) hVrAxis
  have hAnnih (P : F1ZSym) (hP : f1ZIsAnalytic 1 f1ConicSector P)
      (hAnn : g1ModEqOn (g1ConeDom Aold) (g1Act 1 P g1ModGen) g1ModZero) :
      g1ModEqOn (g1ConeDom A) (g1Act 1 P (opModToH3Form 0 h)) g1ModZero := by
    let L := h4GermStdModAct P opModGen0
    have hL := central_germ_action_form hA hAold hP hGenOld
    let zero := opModSmul 0 L
    have hZeroOld : opModIsAnalytic 1 Wold zero := central_smul_analytic 0 hL.2
    have hL0 : opModEqOn Wold L zero := by
      intro d p hp
      change L d p.1 p.2 = 0 * L d p.1 p.2
      rw [zero_mul]
      by_cases hd : d ≤ 1
      · let r := (1-d).toNat
        have hr : (1 : ℤ) - (r : ℤ) = d := by omega
        have he := hL.1 r (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
        have hz := hAnn r (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
        rw [central_model_gen] at he
        simpa only [L,opModToH3Form,add_zero,hr,Matrix.cons_val_zero,Matrix.cons_val_one,g1ModZero] using he.trans hz
      · exact hL.2.1 d (lt_of_not_ge hd) p hp
    have hPold := hRestrict 1 _ Uold P hUoldo hUoldc hUoldS hP
    have hΦP := hFwd 1 P hP
    have hActMP := hUbAct.2.1 1 0 (φ P) _ hΦP hMGen
    have hEqMAct : opModEqOn W (h4GermStdModAct (φ P) (M opModGen0)) (opModSmul 0 (M L)) := by
      intro d p hp
      have hp' : p ∈ Wold := ⟨hAoldS hp.1,hp.2⟩
      exact (hM.2.2.2.2 1 0 P opModGen0 hPold hGenOld d p hp').symm.trans
        ((hM.1 1 _ _ hL.2 hZeroOld hL0 d p hp').trans
          (hM.2.2.1 1 0 L hL.2 d p hp'))
    have hZero : opModIsAnalytic 1 W (opModSmul 0 (h4GermStdModAct (φ P) (M opModGen0))) :=
      central_smul_analytic 0 hActMP
    have hEqZero : opModEqOn W (h4GermStdModAct (φ P) (M opModGen0))
        (opModSmul 0 (h4GermStdModAct (φ P) (M opModGen0))) := by
      intro d p hp
      simpa only [opModSmul,zero_mul] using hEqMAct d p hp
    have hPRev := hRestrict 1 _ Vrev P hVro hVrc hVrS hP
    have hActEq := hVrAct.1 1 0 (φInv (φ P)) P h h (hBack 1 (φ P) hΦP) hPRev hh hh
      (hφInvφ 1 P hPRev) (fun _ _ _ => rfl)
    have hK : opModEqOn W (h4GermStdModAct P h) (fun _ _ _ => 0) := by
      intro d p hp
      have hstep := (hActEq d p hp).symm.trans
        ((hRI.2.2.2.2 1 0 (φ P) _ hΦP hMGen d p hp).symm.trans
          ((hRI.1 1 _ _ hActMP hZero hEqZero d p hp).trans
            (hRI.2.2.1 1 0 _ hActMP d p hp)))
      simpa only [opModSmul,zero_mul] using hstep
    intro r qt hqt
    have hpt : ((qt.1 0,qt.1 1),qt.2) ∈ W := ⟨central_vec_eta qt.1 ▸ hqt.1,hqt.2⟩
    have hmodel := (central_germ_action_form hA hAo hP hh).1 r qt hqt
    exact hmodel.symm.trans (hK (1-(r : ℤ)) _ hpt)
  have hP0 := hAnnih g1OpP0 hG1.1.2.2.1 (hG1.1.2.1 Aold hAold).2.1
  have hDq (j : Fin 2) := hAnnih (g1OpDq j) (hG1.1.2.2.2.1 j) ((hG1.1.2.1 Aold hAold).2.2.1 j)
  obtain ⟨c,hc⟩ := hG3.2.2.1.2.2.2.1 A (opModToH3Form 0 h) hAo hAc ⟨0,h₀⟩ hhG hP0 hDq
  have hSmulGen : opModIsAnalytic 0 W (opModSmul c opModGen0) := central_smul_analytic c hGenW
  have hhe : opModEqOn W h (opModSmul c opModGen0) := by
    intro d p hp
    by_cases hd : d ≤ 0
    · let r := (0-d).toNat
      have hr : (0 : ℤ) - (r : ℤ) = d := by omega
      have he := hc r (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
      rw [← central_model_gen] at he
      simpa only [opModToH3Form, g1ModSmul, hr, Matrix.cons_val_zero, Matrix.cons_val_one, opModSmul] using he
    · have hd' : 0 < d := lt_of_not_ge hd
      have hzero : h d p.1 p.2 = 0 := hh.1 d hd' p hp
      simp [hzero,opModSmul,opModGen0,ne_of_gt hd']
  have hMScalar : opModEqOn W (M opModGen0) (opModSmul c (R opModGen0)) := fun d p hp =>
    (hRRight 0 _ hMGen d p hp).symm.trans
      ((hR.1 0 _ _ hh hSmulGen hhe d p hp).trans (hR.2.2.1 0 c opModGen0 hGenW d p hp))
  let p₀ : (ℂ × ℂ) × ℂ := ((0,0),1)
  have hp₀ : p₀ ∈ W := ⟨central_vec_eta (0 : H3ModQ) ▸ h₀,one_ne_zero⟩
  have hConst (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W) : M opModGen0 0 p.1 p.2 = c := by
    simpa only [opModSmul,hRLead p hp,mul_one] using hMScalar 0 p hp
  have hcNe : c ≠ 0 := by
    intro hz
    have hZeroOld := central_smul_analytic 0 hGenOld
    have hZeroW := central_smul_analytic 0 hGenW
    have he : opModEqOn W (M opModGen0) (M (opModSmul 0 opModGen0)) := by
      intro d p hp
      have h1 := hMScalar d p hp
      have h2 := hM.2.2.1 0 0 opModGen0 hGenOld d p ⟨hAoldS hp.1,hp.2⟩
      simp only [opModSmul,hz,zero_mul] at h1 h2
      exact h1.trans h2.symm
    have ht := hMILocal 0 _ _ hMGen (hMAn 0 _ hZeroW) he 0 p₀ hp₀
    have hh := (hMILeft 0 _ hGenW 0 p₀ hp₀).symm.trans (ht.trans (hMILeft 0 _ hZeroW 0 p₀ hp₀))
    simp [opModSmul,opModGen0] at hh
  rw [hConst p₀ hp₀]
  exact ⟨hcNe,hConst⟩

theorem S_h_3_shared_central_edge_constant_leading_v1_v1
    (hB : T_h_4b2b_universal_intertwiner_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hG1 : T_g_1_local_model_v1) (hG3 : T_g_3_moving_modules_and_framing_v1) :
    T_h_3_shared_central_edge_constant_leading_v1 := by
  intro S T Uold A₀ Φ Ψ φ φInv k M MI Z hSo hSc hSs hTo hTc hUoldo hUoldc hUoldS hA₀o hA₀c
    h₀ hp hΦ hLeft han hai hΦs hΨs hL hka hAxis hφ hφi hLR hRL hFwd hBack hM hLocal
  obtain ⟨A,r,V,R,RI,hAo,hAc,hA₀,hAS,_,_,_,_,_,_,_,hRef,
    ⟨r',hr',Vr,hVro,hVrc,hVrS,hUT,hVrMap,hVrAxis,hRev⟩,hRefInv,hLead⟩ :=
    central_reference hB hSo hSc hTo hTc hA₀o h₀ hp hΦ hLeft han hai hΦs hΨs hL hka hAxis
      hφ hφi hLR hRL hFwd hBack
  let Ub := h3Tube A r' r'
  have hUbo : IsOpen Ub := chosen_isOpen_h3Tube hAo r' r'
  have hUbc : f1IsConic Ub := chosen_isConic_h3Tube A r' r'
  rcases hA.2.2.2.2 with ⟨_,_,_,_,_,_,hRestrict,_,_,_,_,_,_,_,_,hGen⟩
  have hForward (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m f1ConicSector P) :
      f1ZIsAnalytic m Ub (φ P) :=
    ((hφ S Ub hSo hSc Subset.rfl hUbo hUbc hUT (hΦ.mono_left hUT)).2.2.2.2.1 m P
      (hRestrict m _ _ P hSo hSc hSs hP)).1
  have hBackward (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m Ub P) :
      f1ZIsAnalytic m Vr (φInv P) :=
    ((hφi Ub Vr hUbo hUbc hUT hVro hVrc hVrS hVrMap).2.2.2.2.1 m P hP).1
  have hAxes (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone A) :
      ((![0,p.1.1,p.1.2],![p.2,0,0]) : F1PhasePt) ∈ Vr :=
    hVrAxis _ hp.1 p.2 hp.2
  have hMA := hLocal A hAo hAS
  obtain ⟨hc,hConst⟩ := central_actual_generator_scalar hA hG1 hG3 hAo hAc hA₀ hA₀o hAS
    hUoldo hUoldc hUoldS hUbo hUbc hVro hVrc (hVrS.trans hSs) (central_symbol_axis hr' hr') hAxes
    hForward hBackward (hLR Vr hVro hVrc hVrS) hM (fun d v hv => (hMA.1 d v hv).1)
    (fun d v hv => (hMA.1 d v hv).2) hMA.2 hRef hRev (fun d v hv => (hRefInv d v hv).2) hLead
  have hGenZ : opModIsAnalytic 0 Z opModGen0 :=
    hGen _ (central_cone_open hA₀o) (fun _ h => central_cone_hom A₀ h)
  exact ⟨hc,central_leading_continue hAo hA₀ hA₀c h₀ (hM.2.2.2.1 0 opModGen0 hGenZ) hConst⟩

end ProjectiveTwistorEinsteinGerms.Cards
