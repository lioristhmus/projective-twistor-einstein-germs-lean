module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_material_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_physical_position_fixed_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology BigOperators

private theorem componentAt {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Set (GenerationParam k)} {Tc : ℝ} {V : Set E}
    {f : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn I Tc V f)
    (u : (GenerationParam k × ℂ) × E) (hp : u.1.1 ∈ I)
    (hε : u.1.2 ∈ closedBall (0 : ℂ) Tc) (hz : u.2 ∈ V) :
    AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × E => f v.1.1 v.1.2 v.2) u := by
  let r : (GenerationParam k × ℂ) × E → GenerationParam k × ℂ × E :=
    fun v => (v.1.1,v.1.2,v.2)
  have hr : AnalyticAt ℂ r u :=
    analyticAt_fst.comp analyticAt_fst |>.prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  exact (h (r u) ⟨hp,hε,hz⟩).comp hr


private theorem atlasSame_symm_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]
    exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]
    exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private theorem atlasSame_trans_p81 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2

private theorem normalized_incidence
    (hAtlasSame : T_6_2_moser_overlap_atlas_same)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (R T : ℝ)
    (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i) :
    let S₀ := generationRayTupleWithFrame P Λ g F γ A R T
    IsRayObjectT Λ S₀ → IsRayObjectT Λ S →
    IsPushedForwardSkies D Y S₀ S → IsConjugateNormalizedOverlaps D Y S₀ S →
    IsLaunchChartNormalization P D Y S₀ S →
    (∀ l z, z ∈ D.chart l → storedMoser Y l true (storedMoser Y l false z) = z) →
    ∀ (x : MPt) (q : ℂ × ℂ), x ∈ ball (0 : MPt) D.pointRadius →
    (let f := skyFamily F γ T R P.physicalChart (storedEval Y true x)
      (P.physicalChart i).1 (P.physicalChart i).2 (-q.1,-q.2)
     AtlasInChart S₀.2.1 f i ∧ atlasCoord S₀.2.2.1 f i = storedMoser Y i false z) →
    AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 x i.2 i.1 q) (i,z) := by
  intro S₀ hObj₀ hObj hPush hConj hN hMos x q hx hPhys
  let e := P.physicalChart
  let φ₀ := hitTransition F γ T R e
  let O₀ := fun j l => hitOverlap F γ T R (e j) (e l)
  let Q₀ := skyFamily F γ T R e
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Ysec,Tr⟩
  obtain ⟨hIn,hCoord⟩ := hPhys
  have hIdx : e i = (!i.2,!i.1) := hP.2.2.2.1 i
  obtain ⟨j,y,hy,hrep,hval,hQ⟩ := hPush x hx i.2 i.1 q
  let old := Q₀ (storedEval Y true x) (e i).1 (e i).2 (-q.1,-q.2)
  have hOld : Q₀ (storedEval Y true x) (!i.2) (!i.1) (-q.1,-q.2) = old := by
    simp only [old,hIdx]
  change AtlasInChart O₀ (Q₀ (storedEval Y true x) (!i.2) (!i.1) (-q.1,-q.2)) j at hrep
  change atlasCoord φ₀ (Q₀ (storedEval Y true x) (!i.2) (!i.1) (-q.1,-q.2)) j =
    storedMoser Y j false y at hval
  rw [hOld] at hrep hval
  have ha₀ : IsHoloAtlas 5 S₀.1 O₀ φ₀ := hObj₀.1.1.1
  have hpi : AtlasSame O₀ φ₀ old (i,storedMoser Y i false z) := ⟨hIn,hCoord⟩
  have hpj : AtlasSame O₀ φ₀ old (j,storedMoser Y j false y) := ⟨hrep,hval⟩
  have hphys := atlasSame_trans_p81 ha₀ (atlasSame_symm_p81 ha₀ hpj) hpi
  have hRaw := (hAtlasSame K5Chart D.chart O₀ φ₀ (fun l => storedMoser Y l false)
    (fun l => storedMoser Y l true) hMos (j,y) (i,z) hy hz).mpr hphys
  have hmem : y ∈ O j i := by
    rw [hConj]
    exact hRaw.1
  have hEq : φ j i y = z := (hN.2.1 j i y hmem).2.2.1.trans hRaw.2
  have ha : IsHoloAtlas 5 U O φ := hObj.1.1.1
  exact atlasSame_trans_p81 ha hQ (show AtlasSame O φ (j,y) (i,z) from ⟨hmem,hEq⟩)

theorem S_h_5_an49_joint_position_readout_v1_v1
    (hJoint : T_6_2_joint_material_sky_branch) (hBranch : T_4_2_sky_branch)
    (hInverse : T_6_3_analytic_local_right_of_left)
    (hPosition : T_h_5_physical_position_fixed_chart_v1)
    (hAtlasSame : T_6_2_moser_overlap_atlas_same) :
    T_h_5_an49_joint_position_readout_v1 := by
  intro k P a W B Tb Tin ha hP h61 hB Ω hΩ hret hsub R _h1R hRT i
  obtain ⟨_,hTbTin,hTb,_,hW,_,hWgeo,_⟩ := h61
  obtain ⟨hbase,hBuf,_,hTcW,_,hAn,_,_,hAt⟩ := hB
  obtain ⟨hDp,hDir,_,hCharts,⟨δ,hδ,hTube⟩,hMosCore,hMulCore,hGraphCore,_,_,hCore⟩ := hBuf
  obtain ⟨hTb1,hTin,_,_,hFrames,hWAt⟩ := hW
  let μ := Ω ×ˢ ball (0 : ℂ) B.Tc
  let μphys := a.base ×ˢ ball (0 : ℂ) W.Tb
  let Dp := ball (0 : MPt) B.D.pointRadius
  have oμ : IsOpen μ := hΩ.prod isOpen_ball
  have hμP : μ ⊆ μphys := prod_mono (hsub.trans hbase.2.2) (ball_subset_ball hTcW.le)
  have hμB (v : GenerationParam k × ℂ) (hv : v ∈ μ) :
      v.1 ∈ B.nearby ∧ v.2 ∈ closedBall (0 : ℂ) B.Tc :=
    ⟨hsub hv.1,ball_subset_closedBall hv.2⟩
  have hWf (v : GenerationParam k × ℂ) (hv : v ∈ μphys) :=
    hWAt v.1 hv.1 v.2 (ball_subset_closedBall hv.2)
  have hFlow (v : GenerationParam k × ℂ) (hv : v ∈ μphys) :=
    (hWf v hv).2.2.2.1
  obtain ⟨p,hp⟩ := ha.2.2.1
  have h0Tb : (0 : ℂ) ∈ ball (0 : ℂ) W.Tb := mem_ball_self (zero_lt_one.trans hTb1)
  have hflow₀ := hFlow (p,0) ⟨ha.2.2.2.1 hp,h0Tb⟩
  have hR0 := hflow₀.1
  have h3R := hflow₀.2.1
  have hRρ := hflow₀.2.2.1
  let F := fun u : (GenerationParam k × ℂ) × Point => W.frame u.1.1 u.1.2 u.2
  let Γ := fun u : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
    W.geodesic u.1.1 u.1.2 u.2.1 u.2.2.1 u.2.2.2
  have hF : ∀ l m, AnalyticOnNhd ℂ (fun u => F u l m) (μphys ×ˢ ball 0 W.chartRadius) := by
    intro l m u hu
    have he : u.1.2 ∈ ball 0 W.Tin := ball_subset_ball hTin.le hu.1.2
    have hn : u.2 ∈ ball 0 W.radius := ball_subset_ball hRρ.le hu.2
    exact (hFrames l m (u.1.1,u.1.2,u.2) ⟨hu.1.1,he,hn⟩).comp
      (f := fun v : (GenerationParam k × ℂ) × Point => (v.1.1,v.1.2,v.2))
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd))
  have hG : AnalyticOnNhd ℂ Γ (μphys ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius) := by
    intro u hu
    have he : u.1.2 ∈ ball 0 Tin := ball_subset_ball (by simpa only [hTb] using hTbTin.le) hu.1.2
    exact hWgeo u ⟨⟨hu.1.1,he⟩,hu.2⟩
  have hβ := hJoint (ha.1.prod isOpen_ball) (fun v => W.metric v.1 v.2) F Γ
    hFlow hF hG hR0 le_rfl h3R le_rfl (P.physicalChart i)
  let X := fun u : H5PositionArg k => storedEval (B.Y u.1.1 u.1.2) true u.2.1
  let β := h5AN49PhysicalPositionHit P W B i
  let y := h5AN49PositionPoint P W B i
  let τ := h5AN49PositionClock P W B i
  let src : Set (H5PositionArg k) := μ ×ˢ (Dp ×ˢ ball (0 : ℂ × ℂ) (5/4))
  have hXA (u : H5PositionArg k) (hu : u ∈ src) : AnalyticAt ℂ X u := by
    apply analyticAt_pi_iff.mpr
    intro l
    have h : componentAnalyticOn (E := MPt) B.nearby B.Tc (B.D.parent (.evaluation true l))
        (fun p ε => B.Y p ε (.evaluation true l)) := hAn (.evaluation true l)
    exact (componentAt h (u.1,u.2.1) (hμB u.1 hu.1).1 (hμB u.1 hu.1).2
      ((hCore _).2.2.1 ((hGraphCore u.2.1 hu.2.1).1 true l))).comp
      (f := fun v : H5PositionArg k => (v.1,v.2.1)) (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd))
  let Dom : Set (H5PositionArg k) := {u | u ∈ src ∧ ‖X u‖ < W.chartRadius / 5}
  have hDom : IsOpen Dom := isOpen_iff_mem_nhds.mpr fun u hu => by
    filter_upwards [(oμ.prod (isOpen_ball.prod isOpen_ball)).mem_nhds hu.1,
      (hXA u hu.1).continuousAt.norm.eventually_lt continuousAt_const hu.2]
      with v hv hx
    exact ⟨hv,hx⟩
  have hβA (u : H5PositionArg k) (hu : u ∈ Dom) : AnalyticAt ℂ β u := by
    let f : H5PositionArg k → MaterialSkyParameter (GenerationParam k × ℂ) :=
      fun v => (v.1,X v,(-v.2.2.1,-v.2.2.2))
    have hf : AnalyticAt ℂ f u := analyticAt_fst.prod <|
      (hXA u hu.1).prod ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).neg.prod
        (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)).neg)
    have hq : ‖u.2.2‖ < 5/4 := mem_ball_zero_iff.mp hu.1.2.2
    have h1 := (norm_fst_le u.2.2).trans_lt hq
    have h2 := (norm_snd_le u.2.2).trans_lt hq
    exact (hβ (f u) ⟨hμP hu.1.1,hu.2,by simpa only [f,norm_neg] using h1,
      by simpa only [f,norm_neg] using h2⟩).comp hf
  have hβ1 (u : H5PositionArg k) (hu : u ∈ Dom) :
      AnalyticAt ℂ (fun v : H5PositionArg k => (β v).1) u := analyticAt_fst.comp (hβA u hu)
  have hβ2 (u : H5PositionArg k) (hu : u ∈ Dom) :
      AnalyticAt ℂ (fun v : H5PositionArg k => (β v).2) u := analyticAt_snd.comp (hβA u hu)
  let M := fun inv (v : (GenerationParam k × ℂ) × P9Pt) =>
    storedMoser (B.Y v.1.1 v.1.2) i inv v.2
  let invParent := ⋂ l : Fin 5, B.D.parent (.moser i true l)
  have oInvParent : IsOpen invParent := isOpen_iInter_of_finite fun l => (hCore (.moser i true l)).1
  have hMa (v : (GenerationParam k × ℂ) × P9Pt) (hv : v ∈ μ ×ˢ B.D.chart i) :
      AnalyticAt ℂ (M false) v := by
    apply analyticAt_pi_iff.mpr
    intro l
    have h : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser i false l))
        (fun p ε => B.Y p ε (.moser i false l)) := hAn (.moser i false l)
    exact componentAt h v (hμB v.1 hv.1).1 (hμB v.1 hv.1).2
      ((hCore _).2.2.1 (hMosCore i l hv.2))
  have hJa (v : (GenerationParam k × ℂ) × P9Pt) (hv : v ∈ μ ×ˢ invParent) :
      AnalyticAt ℂ (M true) v := by
    apply analyticAt_pi_iff.mpr
    intro l
    have h : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser i true l))
        (fun p ε => B.Y p ε (.moser i true l)) := hAn (.moser i true l)
    exact componentAt h v (hμB v.1 hv.1).1 (hμB v.1 hv.1).2 (mem_iInter.mp hv.2 l)
  let wide := fun inv (v : (GenerationParam k × ℂ) × P9Pt) => (v.1,M inv v)
  have hLeft (v : (GenerationParam k × ℂ) × P9Pt) (hv : v ∈ μ ×ˢ B.D.chart i) :
      wide true (wide false v) = v := by
    have hin := hμB v.1 hv.1
    obtain ⟨_,_,hMos⟩ := (hAt v.1.1 hin.1 v.1.2 hin.2).2.1
    exact Prod.ext rfl (hMos i v.2 hv.2).2.2.1
  let Right : Set ((GenerationParam k × ℂ) × P9Pt) :=
    interior {v | v ∈ μ ×ˢ invParent ∧ M true v ∈ B.D.chart i ∧ wide false (wide true v) = v}
  have hRight (v : (GenerationParam k × ℂ) × P9Pt) (hv : v ∈ μ ×ˢ B.D.chart i)
      (hw : M false v ∈ invParent) : wide false v ∈ Right := by
    have hw' : wide false v ∈ μ ×ˢ invParent := ⟨hv.1, hw⟩
    have hA : AnalyticAt ℂ (wide false) v := analyticAt_fst.prod (hMa v hv)
    have hJ : AnalyticAt ℂ (wide true) (wide false v) :=
      analyticAt_fst.prod (hJa (wide false v) hw')
    have ht := hInverse (wide false) (wide true) v hA hJ
      (eventually_of_mem ((oμ.prod (hCharts i)).mem_nhds hv) hLeft)
    have hQ : M true (wide false v) ∈ B.D.chart i := by
      rw [show M true (wide false v) = v.2 from congrArg Prod.snd (hLeft v hv)]
      exact hv.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(oμ.prod oInvParent).mem_nhds hw',
      (hJa (wide false v) hw').continuousAt.eventually_mem ((hCharts i).mem_nhds hQ),ht]
      with v hv hJv heq
    exact ⟨hv,hJv,heq⟩
  let U : Set (H5PositionArg k) := {u ∈ Dom | (u.1,(β u).1) ∈ Right}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun u hu => by
    have hC : ContinuousAt (fun v : H5PositionArg k => (v.1,(β v).1)) u :=
      (analyticAt_fst.prod (hβ1 u hu.1)).continuousAt
    filter_upwards [hDom.mem_nhds hu.1,hC.eventually_mem (isOpen_interior.mem_nhds hu.2)]
      with v hv hβv
    exact ⟨hv,hβv⟩
  have hCoreU : ((a.retained ×ˢ closedBall (0 : ℂ) R) ×ˢ
      (({0} : Set MPt) ×ˢ closedBall (0 : ℂ × ℂ) 1)) ⊆ U := by
    rintro ⟨v,x,q⟩ ⟨hv,hx,hq⟩
    rcases mem_singleton_iff.mp hx with rfl
    have hvμ : v ∈ μ := ⟨hret hv.1,closedBall_subset_ball hRT hv.2⟩
    have hb := hμB v hvμ
    have hf := hFlow v (hμP hvμ)
    have hData := hAt v.1 hb.1 v.2 hb.2
    have hC := hData.2.2.2.2.2.2.1
    have hGeom := hData.2.2.2.2.1
    let z : P9Pt := ![0,0,q.1,0,q.2]
    let w := generationFlatToPhysical z
    have hq₀ : ‖q‖ ≤ 1 := mem_closedBall_zero_iff.mp hq
    have hq₁ : ‖q.1‖ ≤ 1 := (norm_fst_le q).trans hq₀
    have hq₂ : ‖q.2‖ ≤ 1 := (norm_snd_le q).trans hq₀
    have hz : z ∈ B.D.chart i := hTube i ⟨by simpa [z] using hδ, by simpa [z] using hδ,
      by simpa [z] using hδ,hq₁.trans_lt hDir,hq₂.trans_lt hDir⟩
    have hz' : ModelSkyIn B.D z := ⟨⟨rfl,rfl,rfl⟩,hq₁.trans_lt hDir,hq₂.trans_lt hDir⟩
    have hM0 := hC.2.2.2.2.2.1 i z (hGeom.1.symm ▸ hz) hz'
    have hX0 : X (v,0,q) = 0 := hC.2.1
    have hDom0 : (v,0,q) ∈ Dom :=
      ⟨⟨hvμ,mem_ball_self hDp,mem_ball_zero_iff.mpr (hq₀.trans_lt (by norm_num))⟩,
       by rw [hX0,norm_zero]; linarith⟩
    have hwBase : hitBase (P.physicalChart i) w = 0 := by
      ext l
      simp [w,z,hitBase,generationFlatToPhysical]
    have hwDir : hitDir w = (-q.1,-q.2) := by simp [w,z,hitDir,generationFlatToPhysical]
    have hF0 : ‖(W.frame v.1 v.2 0).mulVec (nullDir (P.physicalChart i) (-q.1,-q.2))‖ < W.velocityBound :=
      hf.2.2.2.2.2.2.2.1 (P.physicalChart i) 0 (-q.1,-q.2)
        (by simpa using hR0) (by simpa using hq₁.trans_lt (by norm_num : (1:ℝ) < 2))
        (by simpa using hq₂.trans_lt (by norm_num : (1:ℝ) < 2))
    have hInit := hf.2.2.2.2.2.2.1.2 0 _ (by simpa using hR0) hF0
    have hHit : skyHits (W.frame v.1 v.2) (W.geodesic v.1 v.2) W.timeRadius W.chartRadius
        0 (P.physicalChart i) (-q.1,-q.2) w 1 0 := by
      refine ⟨⟨by rw [hwBase,norm_zero]; exact hR0,?_,?_⟩,one_ne_zero, ?_, ?_, ?_⟩
      · simpa [w,z,generationFlatToPhysical] using hq₁.trans_lt (by norm_num : (1:ℝ) < 2)
      · simpa [w,z,generationFlatToPhysical] using hq₂.trans_lt (by norm_num : (1:ℝ) < 2)
      · rw [norm_zero]; linarith
      · exact hInit.1.trans hwBase.symm
      · simpa only [one_smul,canonDir,hwBase,hwDir] using hInit.2.1
    have heqβ : (β (v,0,q)).1 = w := by
      change (skyBranch (W.frame v.1 v.2) (W.geodesic v.1 v.2) W.timeRadius W.chartRadius
        (X (v,0,q)) (P.physicalChart i) (-q.1,-q.2)).1 = w
      rw [hX0]
      exact (((hBranch (W.metric v.1 v.2) (W.frame v.1 v.2) (W.geodesic v.1 v.2)
        W.radius W.chartRadius W.velocityBound W.timeRadius W.chartRadius W.timeRadius
        hf hR0 le_rfl h3R le_rfl).1 0 (P.physicalChart i) (-q.1,-q.2)
        (by rw [norm_zero]; linarith)
        (by simpa using hq₁.trans_lt (by norm_num : (1:ℝ) < 5/4))
        (by simpa using hq₂.trans_lt (by norm_num : (1:ℝ) < 5/4))).2 w 1 0 hHit).1.symm
    have hInv : M false (v,z) ∈ invParent := by
      change storedMoser (B.Y v.1 v.2) i false z ∈ invParent
      rw [hM0.1]
      exact mem_iInter.mpr (fun l => (hCore _).2.2.1 (hM0.2.2.2 l))
    refine ⟨hDom0,?_⟩
    change (v,(β (v,0,q)).1) ∈ Right
    rw [heqβ, show w = M false (v,z) from hM0.1.symm]
    exact hRight (v,z) ⟨hvμ,hz⟩ hInv
  have hyA (u : H5PositionArg k) (hu : u ∈ U) : AnalyticAt ℂ y u :=
    (hJa (u.1,(β u).1) (interior_subset hu.2).1).comp
      (f := fun v : H5PositionArg k => (v.1,(β v).1))
      (analyticAt_fst.prod (hβ1 u hu.1))
  have hmA (u : H5PositionArg k) (hu : u ∈ U) :
      AnalyticAt ℂ (fun v : H5PositionArg k => an20ChartUnit (B.Y v.1.1 v.1.2) i (y v)) u := by
    have hh := interior_subset hu.2
    have hj : componentAnalyticOn (E := P9Pt) B.nearby B.Tc
        (B.D.parent (.moserMultiplier i false)) (fun p ε => B.Y p ε (.moserMultiplier i false)) :=
      hAn (.moserMultiplier i false)
    have h := componentAt hj (u.1,y u) (hμB u.1 hu.1.1.1).1 (hμB u.1 hu.1.1.1).2
      ((hCore _).2.2.1 (hMulCore i false hh.2.1))
    exact analyticAt_const.fun_mul
      (h.comp (f := fun v : H5PositionArg k => (v.1,y v)) (analyticAt_fst.prod (hyA u hu)))
  refine ⟨U,hU,hCoreU,hyA,?_,?_⟩
  · intro u hu
    exact (hmA u hu).mul (((analyticAt_snd.comp (hβ2 u hu.1)).mul (analyticAt_fst.comp (hβ2 u hu.1))).neg)
  · intro u hu Y S x z w e F' γ A φ Q X'
    have hv := hu.1.1.1
    have hb := hμB u.1 hv
    have hData := hAt u.1.1 hb.1 u.1.2 hb.2
    have hN := hData.2.2.1
    have hObj := hData.2.2.2.2.2.2.2.2.1
    have hPush := hData.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hConj := hData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hC := interior_subset hu.2
    have hz : z ∈ B.D.chart i := hC.2.1
    have hw : w = storedMoser Y i false z := (congrArg Prod.snd hC.2.2).symm
    have hWdata := hWf u.1 (hμP hv)
    obtain ⟨_,_,_,hFlow',hTr',hHit',hRay',_,hObj',_⟩ := hWdata
    rw [hRay'] at hN hPush hConj hObj' ⊢
    have hqx : ‖u.2.2‖ < 5/4 := mem_ball_zero_iff.mp hu.1.1.2.2
    have hq1 : ‖-u.2.2.1‖ < 5/4 := by rw [norm_neg]; exact (norm_fst_le _).trans_lt hqx
    have hq2 : ‖-u.2.2.2‖ < 5/4 := by rw [norm_neg]; exact (norm_snd_le _).trans_lt hqx
    have hPos := hPosition (u.1.2 * a.label u.1.1) (W.metric u.1.1 u.1.2) F' γ A
      W.radius W.chartRadius W.velocityBound W.timeRadius W.chartRadius W.timeRadius K5Chart e φ
      hFlow' hTr' hR0 le_rfl h3R le_rfl hHit' X' i (-u.2.2.1,-u.2.2.2) hu.1.2 hq1 hq2
    obtain ⟨_,_,hMos⟩ := hData.2.1
    refine ⟨hv.1,hv.2,hu.1.1.2.1,hu.1.2,hz,?_,hw,⟨hPos.1,hPos.2.1⟩,?_⟩
    · apply normalized_incidence hAtlasSame P hP B.D Y S _ _ F' γ A W.chartRadius W.timeRadius i z hz
        hObj' hObj hPush hConj hN (fun j q hq => (hMos j q hq).2.2.1) x u.2.2 hu.1.1.2.1
      exact ⟨hPos.1,hPos.2.1.trans hw⟩
    · have hSign : generationHilbertFrameSign i ≠ 0 := by
        rcases i with ⟨a,b⟩
        cases a <;> cases b <;> norm_num [generationHilbertFrameSign]
      have hMul : Y (.moserMultiplier i false) z * Y (.moserMultiplier i true) z = 1 :=
        (hMos i z hz).2.2.2.2.1
      have hμne : Y (.moserMultiplier i false) z ≠ 0 := by
        intro h0
        simp only [h0,zero_mul,zero_ne_one] at hMul
      have hne : an20ChartUnit Y i z ≠ 0 := mul_ne_zero hSign hμne
      have hc : h5AN49PositionClock P W B i u * (an20ChartUnit Y i z)⁻¹ = -( (β u).2.2 * (β u).2.1) := by
        change (an20ChartUnit Y i z * _) * (an20ChartUnit Y i z)⁻¹ = _
        rw [mul_comm (an20ChartUnit Y i z),mul_assoc,mul_inv_cancel₀ hne,mul_one]
      change _ = trX + h5AN49PositionClock P W B i u •
        ((an20ChartUnit Y i z)⁻¹ • tractorT e i (β u).1)
      rw [smul_smul,hc]
      exact hPos.2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
