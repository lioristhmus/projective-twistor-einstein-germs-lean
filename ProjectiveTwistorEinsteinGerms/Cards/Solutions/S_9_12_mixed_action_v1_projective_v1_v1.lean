module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_action_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_moving_sky_straightening_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_subchart_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_short_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_standard_action_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_module_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_moving_module_chart_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- On an actual retained root chart there is a common phase and operator
straightening in the full moving parameters. Its module isomorphisms agree
with the prescribed symbols, also for the inverse, on every smaller open
angular domain. -/
private def T_9_12_moving_module_chart_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (c : α) (p₀ : H1PassivePointV1 k) (q₀ : H3ModQ)
    (Ω_in : Set (H1PassivePointV1 k)) (U_parent : Set F1PhasePt),
    let i := F.base.rootAtlas.index c
    let σ₀ := (O p₀.1.1 p₀.1.2).modPatch i
    p₀ ∈ F.base.pointCore →
    ∀ W : Set MPt, Thm912OperatorParentV1 (O p₀.1.1 p₀.1.2) W → p₀.2 ∈ W →
    ∀ _M : Thm912OriginalMarkV1 (L p₀.1.1 p₀.1.2) (O p₀.1.1 p₀.1.2) p₀.2,
    p₀ ∈ F.base.rootAtlas.X c →
    q₀ ∈ F.base.rootAtlas.V c →
    IsOpen Ω_in → p₀ ∈ Ω_in → Ω_in ⊆ F.skyParent →
    IsOpen U_parent → f1IsConic U_parent →
    (∀ p ∈ Ω_in, U_parent ⊆ (O p.1.1 p.1.2).UOp i) →
    f1ContactToPhase
      (atlasCoord (O p₀.1.1 p₀.1.2).phiY ((O p₀.1.1 p₀.1.2).Q p₀.2 σ₀.1 σ₀.2 (q₀ 0, q₀ 1)) i) 1 ∈ U_parent →
    Nonempty (Thm912MovingModuleChartV1Projective F c p₀ q₀ Ω_in U_parent)
end

-- Proof adapted from S_9_12_moving_module_chart_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/- Adapt the tube restrictions and coordinate estimates of H.4c2d to the
full parameter space and arbitrary centres in smaller angular windows. -/
private lemma m912_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hZ : rZ₁ ≤ rZ₂) (hTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hZ, h1.trans_le hTh, h2.trans_le hTh⟩

private lemma m912_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hO0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hOz : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    (isOpen_Iio (a := rZ)).preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hOv : IsOpen {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ V} :=
    hVo.preimage (continuous_pi fun l => by
      fin_cases l
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have hC1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hC2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hO1 := hC1.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  have hO2 := hC2.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  convert (((hO0.inter hOv).inter hOz).inter hO1).inter hO2 using 1
  ext q; simp only [h3Tube, h3BaseQ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
  tauto

private lemma m912_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q ⟨h0, hv, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc h0, hv, hz, ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hc] using h1
  · simpa [mul_div_mul_left _ _ hc] using h2

private lemma m912_sheaf_restrict {U1 U2 V1 V2 : Set F1PhasePt} {op : F1ZSym → F1ZSym}
    {φ : F1PhasePt → F1PhasePt} (hS : f1IsSheafLocalOpMap U1 U2 op φ)
    (hV1sub : V1 ⊆ U1) (hV2sub : V2 ⊆ U2) :
    f1IsSheafLocalOpMap V1 V2 op φ :=
  fun W1 W2 hW1o hW1c hW1s hW2o hW2c hW2s hWM =>
    hS W1 W2 hW1o hW1c (hW1s.trans hV1sub) hW2o hW2c (hW2s.trans hV2sub) hWM

private lemma m912_f4Family_coordY {k : ℕ} (Ω : Set (H1PassivePointV1 k)) (U : Set F1PhasePt)
    (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ : H1PassivePointV1 k => f1ZCoordY l) := by
  let projQ : (H1PassivePointV1 k × F1PhasePt) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (H1PassivePointV1 k) F1PhasePt)
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ m hm _ _ => by simp [f1ZCoordY, f1OfDrop, show ¬(m ≤ 0) by omega], fun r => ⟨?_, ?_⟩⟩,
    fun S K _ _ hKq _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr; intro x _
      convert projQ.analyticAt x using 1
      ext u; simp [projQ, f1ZCoordY, f1OfDrop, f1DropQ0]
    · intro x _; convert analyticAt_const (v := (0 : ℂ)) using 1
      ext u; simp [f1ZCoordY, f1OfDrop, f1DropQ0, hr]
  · intro _ _ q _ c _
    by_cases hr : r = 0
    · subst hr; simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    · simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
  · obtain ⟨M, hM⟩ := (hKq.image (continuous_norm.comp ((continuous_apply l).comp continuous_fst))).bddAbove
    refine ⟨max M 1, 1, by positivity, one_pos, fun _ _ => ⟨by positivity, one_pos, fun r q hq => ?_⟩⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.1 l‖ ≤ M := hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using le_trans hle (le_max_left M 1)
    · simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]

private lemma m912_h1ChosenStraightening_shrink {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {qBase q0 : ℂ × ℂ} {V0 V : Set H3ModQ} {rZ0 rTh0 rZ rTh : ℝ}
    {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (hSt : H1ChosenStraighteningV1 O x i qBase V0 rZ0 rTh0 phi_st straight iso isoInv)
    (hVo : IsOpen V) (hVpc : IsPreconnected V) (hq0 : (![q0.1, q0.2] : H3ModQ) ∈ V)
    (hVsub : V ⊆ V0) (hrZ : 0 < rZ) (hrZle : rZ ≤ rZ0) (hrTh : 0 < rTh) (hrThle : rTh ≤ rTh0) :
    H1ChosenStraighteningV1 O x i q0 V rZ rTh phi_st straight iso isoInv := by
  have hTsub := m912_h3Tube_mono hVsub hrZle hrThle
  refine ⟨hVo, hVpc, hq0, hrZ, hrTh,
    fun q hq t ht => hSt.2.2.2.2.2.1 q (hVsub hq) t ht,
    hSt.2.2.2.2.2.2.1.mono hTsub,
    fun pt hpt => hSt.2.2.2.2.2.2.2.1 (hTsub hpt),
    fun pt hpt c hc => hSt.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) c hc,
    fun pt hpt v => hSt.2.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) v,
    fun pt ⟨hpt, hlam⟩ => hSt.2.2.2.2.2.2.2.2.2.2.1 pt ⟨hTsub hpt, hlam⟩,
    m912_sheaf_restrict hSt.2.2.2.2.2.2.2.2.2.2.2.1 Subset.rfl hTsub,
    fun V' hV'o hV's => ?_⟩
  have hLoc := hSt.2.2.2.2.2.2.2.2.2.2.2.2 V' hV'o (hV's.trans hVsub)
  exact ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, hLoc.2.2.2.2.1,
    fun U' rZ' rTh' hrZ' hrZ'le hrTh' hrTh'le =>
      hLoc.2.2.2.2.2 U' rZ' rTh' hrZ' (hrZ'le.trans hrZle) hrTh' (hrTh'le.trans hrThle)⟩

set_option maxHeartbeats 800000 in
/-- Straighten the given fibres using the same original graded frame on
every subchart. Only the fixed coordinate images are needed to obtain
joint transport of all operator families on the smaller domains. -/
private theorem S_9_12_moving_module_chart_v1_projective_v1_v1
    (hGeom : T_9_12_moving_sky_straightening_v1_projective_v1)
    (hStM : T_h_4c2d_lorentz_family_sky_straight_mod_v1)
    (hSub : T_h_4c2d_lorentz_family_subchart_quant_v1) :
    T_9_12_moving_module_chart_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F c p₀ q₀ Ω_in U_parent
    i σ₀ hCore Wold hWold hxold M hp0X hq0V hΩo hp0Ω hΩSky hUpo hUpc hUpSub hUpMem
  obtain ⟨Ω, rV, rZ, rTh, U_src, U_rev, phi_st, phiInv_st, straight, straightInv,
    hΩO, hΩ0, hΩin, hXmem, hrV, hVsub, hrZ, hrTh, _, _, hSrc, hUrevO, hUrevC, hRev,
    hPhiAn, hPhiInvAn, hFib, hFam, _⟩ :=
    hGeom F c p₀ q₀ Ω_in U_parent hCore Wold hWold hxold M hp0X hq0V
      hΩo hp0Ω hΩSky hUpo hUpc hUpSub hUpMem
  have hUrevSub : ∀ p ∈ Ω, U_rev ⊆ (O p.1.1 p.1.2).UOp i :=
    fun p hp => hRev.trans (hSrc.trans (hUpSub p (hΩin hp)))
  have hFibre : ∀ p ∈ Ω, IsIndependentOperatorObjectV2 (L p.1.1 p.1.2) (O p.1.1 p.1.2) :=
    fun p hp => F.base.fibre p.1 (F.param_subset (F.skyParent_subset (hΩSky (hΩin hp))).2.1)
  -- Match both module directions against the prescribed standard on the original angle.
  have hPerP : ∀ p : H1PassivePointV1 k, ∃ iso_p isoInv_p : OpModSec → OpModSec,
      p ∈ Ω →
        H1ChosenStraighteningV1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) (q₀ 0, q₀ 1)
          (Metric.ball q₀ rV) rZ rTh (phi_st p) (straight p) iso_p isoInv_p ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
          ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (iso_p v) pt.1 pt.2 =
                opModPrincipal 0 (F.base.rootAtlas.standard c p v) pt.1 pt.2) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
          ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (F.base.rootAtlas.standard c p (isoInv_p w)) pt.1 pt.2 =
                opModPrincipal 0 w pt.1 pt.2) := fun p => by
    by_cases hp : p ∈ Ω
    · have hFp := hFib p hp
      have hT0o := m912_h3Tube_open (Metric.isOpen_ball (x := q₀) (ε := rV)) rZ rTh
      let T0 := h3Tube (Metric.ball q₀ rV) rZ rTh
      let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T0
      have hPhiP : AnalyticOnNhd ℂ (phi_st p) T0 := fun q hq =>
        AnalyticAt.comp (g := fun x : H1PassivePointV1 k × F1PhasePt => phi_st x.1 x.2)
          (f := fun q : F1PhasePt => (p, q)) (hPhiAn (p, q) ⟨hp, hq⟩) (analyticAt_const.prod analyticAt_id)
      have hPhiInvP : AnalyticOnNhd ℂ (phiInv_st p) U_rev := fun z hz =>
        AnalyticAt.comp (g := fun x : H1PassivePointV1 k × F1PhasePt => phiInv_st x.1 x.2)
          (f := fun z : F1PhasePt => (p, z)) (hPhiInvAn (p, z) ⟨hp, hz⟩) (analyticAt_const.prod analyticAt_id)
      have hUstO : IsOpen U_st_p := hPhiInvP.continuousOn.isOpen_inter_preimage hUrevO hT0o
      have hUstC : f1IsConic U_st_p := fun z ⟨hz1, hz2⟩ c' hc' =>
        ⟨hUrevC z hz1 c' hc', by
          simp only [Set.mem_preimage, hFp.2.2.2.2.1 z hz1 c' hc']
          exact m912_h3Tube_conic _ _ _ _ hz2 c' hc'⟩
      obtain ⟨q_c, rZ_c, rTh_c, phi_c, st_c, inv_c, hStC⟩ := F.base.atlas_standard c p (hXmem p hp)
      have hOp := hFibre p hp
      have hq0Eq : (![q₀ 0, q₀ 1] : H3ModQ) = q₀ := funext fun l => by fin_cases l <;> rfl
      obtain ⟨iso_p, isoInv_p, hSt0, hM1, hM2⟩ := hStM.1 (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c)
        (fun j => (hOp.2.2.2.2.1 j).1)
        (F.base.locally_standard p (F.base.rootParent_inside c (hXmem p hp)))
        q_c (F.base.rootAtlas.V c) rZ_c rTh_c phi_c st_c (F.base.rootAtlas.standard c p) inv_c hStC
        (q₀ 0, q₀ 1) (Metric.ball q₀ rV) rZ rTh U_st_p (phi_st p) (phiInv_st p) (straight p) (straightInv p)
        Metric.isOpen_ball (convex_ball q₀ rV).isPreconnected (hq0Eq.symm ▸ Metric.mem_ball_self hrV) hVsub
        hrZ hrTh hUstO hUstC (Set.inter_subset_left.trans (hUrevSub p hp)) hPhiP
        (hPhiInvP.mono Set.inter_subset_left)
        (fun q hq => ⟨hFp.1 hq, by simp only [Set.mem_preimage, hFp.2.1 q hq]; exact hq⟩)
        (fun z hz => hz.2) hFp.2.1 (fun z hz => hFp.2.2.1 z hz.1) hFp.2.2.2.1
        (fun z hz => hFp.2.2.2.2.1 z hz.1) hFp.2.2.2.2.2.1 hFp.2.2.2.2.2.2.1
        hFp.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.2.2
      exact ⟨iso_p, isoInv_p, fun _ => ⟨hSt0, hM1, hM2⟩⟩
    · exact ⟨id, id, fun h => (hp h).elim⟩
  choose iso isoInv hRes using hPerP
  -- Joint operator transport in both directions on arbitrary open subdomains.
  let T0 := h3Tube (Metric.ball q₀ rV) rZ rTh
  have hTo : IsOpen T0 := m912_h3Tube_open Metric.isOpen_ball rZ rTh
  have hTc : f1IsConic T0 := m912_h3Tube_conic _ _ _
  have hUrevSector : U_rev ⊆ f1ConicSector :=
    (hUrevSub p₀ hΩ0).trans ((hFibre p₀ hΩ0).2.2.2.2.1 i).1
  have hSubQ := hSub Ω U_rev T0 phi_st phiInv_st straight straightInv
    hΩO hUrevO hUrevC hUrevSector hTo hTc (fun _ h => h.1) hPhiAn hPhiInvAn
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h11⟩ := hFib p hp
      exact ⟨h1, h2, h3, h4, h5, h6, m912_sheaf_restrict h8 (hUrevSub p hp) Subset.rfl,
        h9, h10, h11⟩)
    (fun l => hFam U_rev T0 0 (fun _ => f1ZCoordY l) hUrevO hUrevC hUrevSub
      hTo hTc Subset.rfl (fun p hp => (hFib p hp).1)
      (m912_f4Family_coordY Ω U_rev hΩO hUrevO hUrevC l))
  refine ⟨⟨Ω, rV, rZ, rTh, U_rev, phi_st, phiInv_st, straight, straightInv, iso, isoInv,
    hΩO, hΩ0, hΩin, hΩin.trans hΩSky, fun {_} hp => hXmem _ hp,
    hrV, hVsub, hrZ, hrTh, hUrevO, hUrevC, hRev.trans hSrc, hUrevSub, hPhiAn, hPhiInvAn,
    fun p hp => (hFib p hp).1, fun p hp => (hFib p hp).2.2.1,
    fun p hp => (hFib p hp).2.2.2.2.1, fun p hp => (hRes p hp).1, ?_, ?_,
    fun p hp => (hRes p hp).2.1, fun p hp => (hRes p hp).2.2, hSubQ.1, hSubQ.2⟩⟩
  · intro p hp W q z h hWo hWp hq hWs hz hzle hh hhle
    have hqEq : (![q 0,q 1] : H3ModQ) = q := funext fun l => by fin_cases l <;> rfl
    exact m912_h1ChosenStraightening_shrink (hRes p hp).1 hWo hWp
      (hqEq.symm ▸ hq) hWs hz hzle hh hhle
  · intro p hp W z h hWo hWs _ hzle _ hhle
    obtain ⟨h1, h2, h3, _, h5, _, _, h8, h9, h10, h11⟩ := hFib p hp
    let T := h3Tube W z h
    let R := U_rev ∩ phiInv_st p ⁻¹' T
    have hTs : T ⊆ T0 := m912_h3Tube_mono hWs hzle hhle
    have hRs : R ⊆ U_rev ∩ phiInv_st p ⁻¹' T0 := fun _ hu => ⟨hu.1, hTs hu.2⟩
    have hInvP : AnalyticOnNhd ℂ (phiInv_st p) U_rev := fun w hw =>
      AnalyticAt.comp (g := fun x : H1PassivePointV1 k × F1PhasePt => phiInv_st x.1 x.2)
        (f := fun w : F1PhasePt => (p, w)) (hPhiInvAn (p, w) ⟨hp, hw⟩)
        (analyticAt_const.prod analyticAt_id)
    have hRo : IsOpen R :=
      hInvP.continuousOn.isOpen_inter_preimage hUrevO (m912_h3Tube_open hWo z h)
    have hRc : f1IsConic R := fun u ⟨hu, huT⟩ t ht =>
      ⟨hUrevC u hu t ht, by
        rw [Set.mem_preimage, h5 u hu t ht]
        exact m912_h3Tube_conic _ _ _ _ huT t ht⟩
    let P : H1ChosenStraighteningPhaseInverseV1 W z h (phi_st p) :=
      ⟨R, phiInv_st p, hRo, hRc, hInvP.mono Set.inter_subset_left,
       fun u hu => ⟨h1 (hTs hu), by rw [Set.mem_preimage, h2 u (hTs hu)]; exact hu⟩,
       fun _ hu => hu.2, fun u hu => h2 u (hTs hu), fun u hu => h3 u hu.1,
       fun u hu => h5 u hu.1⟩
    let A : H1ChosenStraighteningOperatorInverseV1 P (straight p) :=
      ⟨straightInv p, m912_sheaf_restrict h8 (Set.inter_subset_left.trans (hUrevSub p hp)) hTs,
       m912_sheaf_restrict h9 hTs hRs,
       fun U' hUo hUc hUs => h10 U' hUo hUc (hUs.trans hRs),
       fun W' hWo' hWc' hWs' => h11 W' hWo' hWc' (hWs'.trans hTs)⟩
    exact ⟨P, rfl, rfl, A, rfl⟩


end ProjectiveStep0
end

-- Proof adapted from S_9_12_mixed_action_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Restrictions of the two inputs need not start on the same parent.
private lemma pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r => ⟨?_, (hP.1.2.2.2.2 r).2 μ hμ⟩,
    fun K hK hKU => ?_⟩
  · intro q hq
    exact AnalyticAt.comp (f := fun x : F1PhasePt => (μ, x))
      ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
    exact ⟨M, A, hG μ rfl⟩

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

private lemma symRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Δ : Set E} {U N : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (hΔ : IsOpen Δ) (hb : Δ ⊆ Ω) (ho : IsOpen N) (hc : f1IsConic N) (hn : N ⊆ U)
    (hP : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Δ N P :=
  ⟨⟨hΔ,ho,hc,fun p hp a ha x hx => hP.1.2.2.2.1 p (hb hp) a ha x (hn hx),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (prod_mono hb hn),
      fun p hp x hx => (hP.1.2.2.2.2 r).2 p (hb hp) x (hn hx)⟩⟩,
    fun K W hK hk hW hw => hP.2 K W hK (hk.trans hb) hW (hw.trans hn)⟩

private lemma fibreRestrict {V Z : Set H3ModQ} {d : ℤ} {v : OpModSec}
    (ho : IsOpen Z) (hz : Z ⊆ V) (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    opModIsAnalytic d (h1SymbolCone Z) v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  obtain ⟨hf,ha⟩ := hv
  refine ⟨fun k hk p hp => hf k hk p ⟨hz hp.1,hp.2⟩,?_⟩
  rw [cone_eq] at ha ⊢
  exact ⟨ho.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(ha.2.2.2.1 r).1.mono hs,fun p hp => (ha.2.2.2.1 r).2 p (hs hp)⟩,
    fun K hK hk => ha.2.2.2.2 K hK (hk.trans hs)⟩

private lemma jointRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Δ : Set E} {V Z : Set H3ModQ} {d : ℤ} {v : E → OpModSec}
    (hΔ : Δ ⊆ Ω) (hZ : IsOpen Z) (hz : Z ⊆ V) (hv : h4JointModuleFamilyV1 Ω V d v) :
    h4JointModuleFamilyV1 Δ Z d v := by
  have hs : h3ConeDom Z ⊆ h3ConeDom V := fun _ hp => ⟨hz hp.1,hp.2⟩
  exact ⟨fun p hp => fibreRestrict hZ hz (hv.1 p (hΔ hp)),
    fun r x hx => hv.2.1 r x ⟨hΔ hx.1,hs hx.2⟩,
    fun K W hK hk hW hw => hv.2.2 K W hK (hk.trans hΔ) hW (hw.trans hs)⟩

-- The old phase above the standard axis may have a different nonzero scale.
private lemma contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

private lemma conicInter {U V : Set F1PhasePt} (hu : f1IsConic U) (hv : f1IsConic V) :
    f1IsConic (U ∩ V) := fun z hz t ht => ⟨hu z hz.1 t ht,hv z hz.2 t ht⟩

section
variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui) {p : H1PassivePointV1 k}
    {V1 : Set H3ModQ}

private theorem chartAction (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    let W := h1SymbolCone V1
    ∀ (A : Set F1PhasePt) (z h : ℝ), 0 < z → z ≤ I.rZ → 0 < h → h ≤ I.rTh →
      IsOpen A → f1IsConic A → A ⊆ (O p.1.1 p.1.2).UOp (F.base.rootAtlas.index c) →
      MapsTo (I.phi p) (h3Tube V1 z h) A →
      ∀ (m d : ℤ) P v, f1ZIsAnalytic m A P → opModIsAnalytic d W v →
        opModEqOn W (I.iso p ((O p.1.1 p.1.2).modAct p.2 (F.base.rootAtlas.index c) P v))
          (opStdModAct m d (I.straight p P) (I.iso p v)) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have hc := I.chosen p hp
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 V1 ho hs
  have hw : {pt ∈ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) |
      (![pt.1.1,pt.1.2] : H3ModQ) ∈ V1} = h1SymbolCone V1 := by
    ext pt
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hstd.1 _).2 pt hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hv) pt.2 hn,hv⟩
  rw [hw] at hl
  exact hl.2.2.2.2.2

-- At an axis point, one nonzero scale suffices by conicity.
private theorem chartLift (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV)
    {A : Set F1PhasePt} (ha : IsOpen A) (hc : f1IsConic A) (hu : A ⊆ I.U_rev)
    (hm : ∀ z ∈ V1, I.phi p (h1ChosenStraighteningAxisV1 z 1) ∈ A) :
    OpModDomLiftsInto (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) A (h1SymbolCone V1) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have h := I.chosen p hp
  have hd : h1SymbolCone V1 ⊆ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) :=
    fun pt hpt => by simpa using h.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hpt.1) pt.2 hpt.2
  refine ⟨ha,hc,hu.trans (I.rev_op p hp),h1SymbolCone_open ho,h1SymbolCone_conic,hd,?_⟩
  intro pt hpt
  have hmem : h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1 ∈
      h3Tube (Metric.ball q I.rV) I.rZ I.rTh ∩ h3Lambda0Set :=
    ⟨h3Tube_lam0_mem (hs hpt.1) I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  obtain ⟨t,ht,he⟩ := h.2.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hmem' := hm _ hpt.1
  rw [he] at hmem'
  have hs' := hc _ hmem' (pt.2 / t) (div_ne_zero hpt.2 ht)
  rw [contactToPhase_scale _ _ _ ht] at hs'
  exact ⟨((hstd.2.1 _ _ _).mp (hd hpt)).2,hs'⟩

private lemma axisRay {s' : H1PassiveParameterV1 k}
    (hp : (s', (0 : MPt)) ∈ I.Ω) {u : H3ModQ} (hu : u ∈ Metric.ball q I.rV) :
    ∃ b, b ≠ 0 ∧ I.phi (s',0) (h1ChosenStraighteningAxisV1 u 1) =
      f1ContactToPhase (h912LegCoordV1 (O s'.1 s'.2) (F.base.rootAtlas.index c) (u 0,u 1)) b :=
  (I.chosen _ hp).2.2.2.2.2.2.2.2.2.2.1 (h1ChosenStraighteningAxisV1 u 1)
    ⟨h3Tube_lam0_mem hu I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩

private lemma scaleMem {M : Set F1PhasePt} (hc : f1IsConic M) {y : P9Pt}
    {b t : ℂ} (hb : b ≠ 0) (ht : t ≠ 0) (hm : f1ContactToPhase y b ∈ M) :
    f1ContactToPhase y t ∈ M := by
  have h := hc _ hm (t/b) (div_ne_zero ht hb)
  rwa [contactToPhase_scale _ _ _ hb] at h

end

-- A relative open conic set admits a conic product at each given point.
private lemma coneProduct {E : Type} [TopologicalSpace E] {W : Set (E × F1PhasePt)}
    (ho : IsOpen W) (hc : ∀ s, f1IsConic {q | (s,q) ∈ W})
    {p : E} {q : F1PhasePt} (h : (p,q) ∈ W) :
    ∃ (B : Set E) (U : Set F1PhasePt), IsOpen B ∧ p ∈ B ∧
      IsOpen U ∧ f1IsConic U ∧ q ∈ U ∧ B ×ˢ U ⊆ W := by
  obtain ⟨B,U,hB,hU,hp,hq,sub⟩ := isOpen_prod_iff.mp ho p q h
  let scale : ℂ → F1PhasePt → F1PhasePt := fun c z => (z.1,c • z.2)
  let A : Set F1PhasePt := ⋃ c : {c : ℂ // c ≠ 0}, scale c ⁻¹' U
  have mem : ∀ z : F1PhasePt, z ∈ A ↔ ∃ c : ℂ, c ≠ 0 ∧ scale c z ∈ U := by
    intro z
    constructor
    · intro hz
      obtain ⟨c,hc'⟩ := mem_iUnion.mp hz
      exact ⟨c,c.property,hc'⟩
    · rintro ⟨c,hc',hz⟩
      exact mem_iUnion.mpr ⟨⟨c,hc'⟩,hz⟩
  refine ⟨B,A,hB,hp,?_,?_,(mem q).mpr ⟨1,one_ne_zero,by
    simpa only [scale,one_smul,Prod.eta] using hq⟩,?_⟩
  · refine isOpen_iUnion (fun c => hU.preimage ?_)
    change Continuous (fun z : F1PhasePt => (z.1,(c : ℂ) • z.2))
    have hscal : Continuous (fun _ : F1PhasePt => (c : ℂ)) := continuous_const
    exact continuous_fst.prodMk (hscal.smul continuous_snd)
  · intro z hz b hb
    obtain ⟨c,hc',hcz⟩ := (mem z).mp hz
    refine (mem (z.1,b • z.2)).mpr ⟨c * b⁻¹,mul_ne_zero hc' (inv_ne_zero hb),?_⟩
    simpa only [scale,smul_smul,mul_assoc,inv_mul_cancel₀ hb,mul_one] using hcz
  · rintro ⟨s,z⟩ ⟨hs,hz⟩
    obtain ⟨c,hc',hcz⟩ := (mem z).mp hz
    have hsz : (s,scale c z) ∈ W := sub ⟨hs,hcz⟩
    have h' := hc s (scale c z) hsz c⁻¹ (inv_ne_zero hc')
    simpa only [mem_ofPred_eq,scale,smul_smul,inv_mul_cancel₀ hc',one_smul,Prod.eta] using h'

-- Use the diagonal torsor parent for the original label. Membership in
-- a smaller compact labelled core is unnecessary.
private lemma originalChart (short : T_9_12_original_short_chart_v1_projective_v1)
    (moving : T_9_12_moving_module_chart_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (c : α) (s₀ : H1PassiveParameterV1 k) (q₀ : H3ModQ)
    (hs : s₀ ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R)
    (hx : (s₀,0) ∈ F.base.rootAtlas.X c) (hq : q₀ ∈ F.base.rootAtlas.V c) :
    let Q := fun s : H1PassiveParameterV1 k => O s.1 s.2
    let j := F.base.rootAtlas.index c
    let y := h912LegCoordV1 (Q s₀) j (q₀ 0,q₀ 1)
    ∃ (B₀ : Set (H1PassivePointV1 k)) (U₀ : Set F1PhasePt),
      IsOpen B₀ ∧ (s₀,0) ∈ B₀ ∧ B₀ ⊆ F.skyParent ∧
      IsOpen U₀ ∧ f1IsConic U₀ ∧ f1ContactToPhase y 1 ∈ U₀ ∧
      (∀ u ∈ B₀, U₀ ⊆ (Q u.1).UOp j) ∧
      Nonempty (Thm912MovingModuleChartV1Projective F c (s₀,0) q₀ B₀ U₀) := by
  intro Q j y
  have core := F.base.pointCore_center s₀ hs
  have hp := F.param_retained hs
  have obj := F.base.fibre s₀ (F.param_subset hp)
  obtain ⟨W,H,hW,hHW,hH⟩ := (short.1 obj).1
  have h0 := mem_of_mem_nhds hH
  have hW0 : (0 : MPt) ∈ W := hHW (H.covers.image_subset h0)
  obtain ⟨M,_⟩ := short.2 F s₀ 0 core W hW hW0 H h0
  obtain ⟨_,_,_,_,_,_,hchart⟩ := F.base.atlas_standard c (s₀,0) hx
  have dom : ((q₀ 0,q₀ 1), (1 : ℂ)) ∈ (Q s₀).modDom 0 j :=
    hchart.2.2.2.2.2.1 q₀ hq 1 one_ne_zero
  have law := F.base.locally_standard (s₀,0) (F.base.rootParent_inside c hx)
  have hj := ((law.2.1 j _ _).mp dom).2
  have hd : f1ContactToPhase y 1 ∈ (Q s₀).OOp j j :=
    (hW.2.1 0 hW0 ((Q s₀).modPatch j).1 ((Q s₀).modPatch j).2
      (q₀ 0,q₀ 1) 1 one_ne_zero).2.1 j j hj hj
  have hy : y ∈ (Q s₀).OY j j := by
    have h := ((obj.2.2.2.2.2.1 j j).1 hd)
    have e : f1PhaseToContact (f1ContactToPhase y 1) = y := by
      funext l
      fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase]
    rwa [e] at h
  obtain ⟨t,ht,hphase⟩ := F.torsorParent_covers j j (s₀,y) ⟨hp,hy⟩
  have hpt : (s₀,f1ContactToPhase y 1) ∈ F.torsorParent j j :=
    scaleMem (F.torsorParent_conic j j s₀) ht one_ne_zero hphase
  obtain ⟨B,U₀,oB,sB,oU,cU,xU,inside⟩ :=
    coneProduct (F.torsorParent_open j j) (F.torsorParent_conic j j) hpt
  let B₀ := F.skyParent ∩ Prod.fst ⁻¹' B
  have oB₀ : IsOpen B₀ := F.skyParent_open.inter (oB.preimage continuous_fst)
  have sB₀ : (s₀, (0 : MPt)) ∈ B₀ := ⟨F.skyParent_core core,sB⟩
  have op : ∀ u ∈ B₀, U₀ ⊆ (Q u.1).UOp j := by
    intro u hu z hz
    obtain ⟨hparam,hz'⟩ := F.torsorParent_actual j j (u.1,z) (inside ⟨hu.2,hz⟩)
    exact ((F.base.fibre u.1 (F.param_subset hparam)).1.2.1 j j).2.2 hz'
  exact ⟨B₀,U₀,oB₀,sB₀,inter_subset_left,oU,cU,xU,op,
    moving F c (s₀,0) q₀ B₀ U₀ core W hW hW0 M hx hq oB₀ sB₀ inter_subset_left oU cU op xU⟩

set_option maxHeartbeats 1800000 in
/-- Take the old chart independently of the mixed quantizer. Use the
quantizer in its original parameter space, then extend only the resulting
symbol by projection to the moving chart. Restriction to the zero section
recovers its full standard formula on the original parameter space. -/
private theorem S_9_12_mixed_action_v1_projective_v1_v1
    (short : T_9_12_original_short_chart_v1_projective_v1)
    (moving : T_9_12_moving_module_chart_v1_projective_v1)
    (standard : T_9_12_joint_standard_action_v1)
    (modules : T_9_12_recharted_module_v1)
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tube : T_h_4c2d_lorentz_family_std_phase_tube_v1) :
    T_9_12_mixed_action_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F c s₀ q₀ p Q j ray x₀ hs hx hq
  obtain ⟨B₀,U₀,oB₀,sB₀,bSky,oU₀,cU₀,xU₀,op,⟨I⟩⟩ := originalChart short moving F c s₀ q₀ hs hx hq
  refine ⟨B₀,U₀,I,oB₀,sB₀,bSky,oU₀,cU₀,xU₀,op,?_⟩
  intro Ω S₀ T₀ V₀ D₀ G H A K edge sΩ xD act read B Z X S oB sB oZ qZ oX cX xX oS cS xS
  have hqI := Metric.mem_ball_self (x := q₀) I.pos_V
  obtain ⟨b,hb,ax⟩ := axisRay I I.mem_base hqI
  have xI : x₀ ∈ I.U_rev := by
    have ha := I.maps (p s₀) I.mem_base (h3Tube_lam0_mem hqI I.pos_Z I.pos_Th one_ne_zero)
    change I.phi (s₀,0) (h1ChosenStraighteningAxisV1 q₀ 1) ∈ I.U_rev at ha
    rw [ax] at ha
    exact scaleMem I.conic_rev hb one_ne_zero ha
  let N := S ∩ V₀
  have oN : IsOpen N := oS.inter edge.rev.tgtOpen
  have cN : f1IsConic N := conicInter cS edge.rev.tgtConic
  have xN : G s₀ x₀ ∈ N := ⟨xS,edge.innerMaps s₀ sΩ xD⟩
  let T := (X ∩ I.U_rev) ∩ D₀
  have oT : IsOpen T := (oX.inter I.open_rev).inter edge.innerOpen
  have cT : f1IsConic T := conicInter (conicInter cX I.conic_rev) edge.innerConic
  have tw : T ⊆ T₀ := fun _ h => edge.innerSub h.2
  obtain ⟨Γ,M,oΓ,sΓ,γΩ,oM,cM,xM,mT,send⟩ := rect Ω T N G edge.fwd.paramOpen oT cT oN cN
    (edge.fwd.cont.mono (prod_mono Subset.rfl tw))
    (fun s hs' u hu => edge.fwd.homog s hs' u (tw hu)) s₀ sΩ x₀ ⟨⟨xX,xI⟩,xD⟩ xN
  have aM : I.phi (s₀,0) (h1ChosenStraighteningAxisV1 q₀ 1) ∈ M := by
    rw [ax]
    exact scaleMem cM one_ne_zero hb xM
  let Z' := Z ∩ Metric.ball q₀ I.rV
  have oZ' : IsOpen Z' := oZ.inter Metric.isOpen_ball
  have qZ' : q₀ ∈ Z' := ⟨qZ,hqI⟩
  have zI : Z' ⊆ Metric.ball q₀ I.rV := inter_subset_right
  have sub := tubeMono zI (le_refl I.rZ) (le_refl I.rTh)
  -- W is open in the full moving parameter space, with uniform radii.
  obtain ⟨W,r,z,h,oW,sW,wI,hr,yZ',hz,lz,hh,lh,into⟩ :=
    tube.1.2 (f := I.phi) I.open_base oZ' I.pos_Z I.pos_Th oM cM
      (I.phase_an.continuousOn.mono (prod_mono Subset.rfl sub))
      (fun u hu v hv => (I.chosen u hu).2.2.2.2.2.2.2.2.1 v (sub hv)) I.mem_base qZ' aM
  let Δ := (B ∩ Γ) ∩ p ⁻¹' W
  let Y := Metric.ball q₀ r
  have cp : Continuous p := continuous_id.prodMk continuous_const
  have oΔ : IsOpen Δ := (oB.inter oΓ).inter (oW.preimage cp)
  have sΔ : s₀ ∈ Δ := ⟨⟨sB,sΓ⟩,sW⟩
  have dΓ : Δ ⊆ Γ := fun _ hd => hd.1.2
  have dΩ := dΓ.trans γΩ
  have dI : Δ ⊆ p ⁻¹' I.Ω := fun _ hd => wI hd.2
  have yI := yZ'.trans zI
  have mI : M ⊆ I.U_rev := fun _ hu => (mT hu).1.2
  have send' : ∀ s ∈ Δ, MapsTo (G s) M N := fun s hδ => send s (dΓ hδ)
  have into' : ∀ s ∈ Δ, MapsTo (I.phi (p s)) (h3Tube Y z h) M := fun s hδ => into _ hδ.2
  have laws : ∀ Δ' Y' z' h', IsOpen Δ' → Δ' ⊆ Δ → IsOpen Y' → Y' ⊆ Y →
      0 < z' → z' ≤ z → 0 < h' → h' ≤ h → read Δ' Y' z' h' M N := by
    intro Δ' Y' z' h' oΔ' dΔ oY' yY hz' zz hh' hH
    have dI' := dΔ.trans dI
    have yI' := yY.trans yI
    have narrow := tubeMono yY zz hH
    have im : ∀ s ∈ Δ', MapsTo (I.phi (p s)) (h3Tube Y' z' h') M :=
      fun s hs' _ hu => into' s (dΔ hs') (narrow hu)
    have nS : N ⊆ S₀ := inter_subset_right.trans edge.revSub
    constructor
    · intro s hs'
      have law := F.base.locally_standard (p s) (F.base.rootParent_inside c (I.root (dI' hs')))
      have lift := chartLift I (p := p s) (dI' hs') oY' yI' oM cM mI
        (fun u hu => im s hs' (h3Tube_lam0_mem hu hz' hh' one_ne_zero))
      exact (((modules Q s 0 j law).2 edge (dΩ (dΔ hs'))).1 M N (h1SymbolCone Y')
        lift (mT.trans tw) oN cN nS (send' s (dΔ hs'))).1
    · intro m d P v B₁ B₂ S' Z₁ old st input actual model d₁ nS' d₂ yZ hP hv hin
      have hOld : f4FamilyIsAnalytic m Δ' M old :=
        edge.fwd.transport Δ' N M oΔ' (dΔ.trans dΩ) oN cN nS oM cM (mT.trans tw)
          (fun s hs' => send' s (dΔ hs')) m P (symRestrict oΔ' d₁ oN cN nS' hP)
      -- Extend the transported family to an open neighbourhood of the
      -- whole zero section over Δ', then apply the moving straightening.
      let W' := W ∩ Prod.fst ⁻¹' Δ'
      have oW' : IsOpen W' := oW.inter (oΔ'.preimage continuous_fst)
      have hExt := pull.1 Prod.fst W' Δ' M m old oW' (fun _ _ => analyticAt_fst)
        (fun _ hu => hu.2) hOld
      have hFull := I.forward W' M (h3Tube Y' z' h') m (fun u => old u.1) oW'
        (inter_subset_left.trans wI) oM cM mI (h3Tube_open oY' z' h') (h3Tube_conic Y' z' h')
        (tubeMono yI' (zz.trans lz) (hH.trans lh))
        (fun u hu _ hv' => into u hu.1 (narrow hv')) hExt
      have hSt : f4FamilyIsAnalytic m Δ' (h3Tube Y' z' h') st :=
        pull.1 p Δ' W' _ m (fun u => I.straight u (old u.1)) oΔ'
          (fun _ _ => analyticAt_id.prod analyticAt_const)
          (fun _ hu => ⟨(dΔ hu).2,hu⟩) hFull
      have same : ∀ s ∈ Δ', opModEqOn (h1SymbolCone Y') (actual s) (model s) :=
        fun s hs' => chartAction I (p := p s) (dI' hs') oY' yI' M z' h'
          hz' (zz.trans lz) hh' (hH.trans lh) oM cM
          (mI.trans (I.rev_op (p s) (dI' hs'))) (im s hs') m d (old s) (v s)
          (pointwise hOld hs') (fibreRestrict oY' yZ (hv s (d₂ hs')))
      obtain ⟨hm,_,_,transfer⟩ := standard Δ' Y' z' h' m d st input oY' hz' hh' hSt
        (jointRestrict d₂ oY' yZ hin)
      obtain ⟨ha,jets⟩ := transfer actual same
      exact ⟨hOld,hSt,same,ha,hm,jets⟩
  refine ⟨Δ,r,z,h,M,N,oΔ,sΔ,fun _ hu => hu.1.1,dI,dΩ,hr,yZ'.trans inter_subset_left,
    yI,hz,lz,hh,lh,oM,cM,xM,fun _ hu => (mT hu).1.1,mI,fun _ hu => (mT hu).2,
    oN,cN,xN,inter_subset_left,inter_subset_right,into',send',?_,
    laws Δ Y z h oΔ Subset.rfl Metric.isOpen_ball Subset.rfl hz le_rfl hh le_rfl,laws⟩
  intro s hs' q hq' t ht y
  obtain ⟨b',hb',eq⟩ := axisRay I (s' := s) (dI hs') (yI hq')
  have mem : I.phi (s,0) (h1ChosenStraighteningAxisV1 q 1) ∈ M :=
    into' s hs' (h3Tube_lam0_mem hq' hz hh one_ne_zero)
  rw [eq] at mem
  have ym : y ∈ M := scaleMem cM hb' ht mem
  exact ⟨ym,send' s hs' ym,edge.left s (dΩ hs') y (tw (mT ym))⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_mixed_action_v1_projective_v1_v1
    (arg0 : T_9_12_moving_sky_straightening_v1_projective_v1)
    (arg1 : T_h_4c2d_lorentz_family_sky_straight_mod_v1)
    (arg2 : T_h_4c2d_lorentz_family_subchart_quant_v1)
    (arg3 : T_9_12_original_short_chart_v1_projective_v1)
    (arg4 : T_9_12_joint_standard_action_v1)
    (arg5 : T_9_12_recharted_module_v1)
    (arg6 : T_9_12_coordinate_to_family_transport_v1)
    (arg7 : T_h_4c2d_joint_conic_rectangle_v1)
    (arg8 : T_h_4c2d_lorentz_family_std_phase_tube_v1) :
    T_9_12_mixed_action_v1_projective_v1 := by
  have aux0 : T_9_12_moving_module_chart_v1_projective_v1 := @ProjectiveStep0.S_9_12_moving_module_chart_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2)
  exact @ProjectiveStep1.S_9_12_mixed_action_v1_projective_v1_v1 (@arg3) (@aux0) (@arg4) (@arg5) (@arg6) (@arg7) (@arg8)

end ProjectiveTwistorEinsteinGerms.Cards
end
