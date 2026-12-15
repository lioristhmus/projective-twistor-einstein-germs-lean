module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_join_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_split_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_stored_affine_shift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_local_right_of_left
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_sky_family_hit_base_hit_dir
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

/- The local argument for the H.5 joint incidence section, before the
compact restriction. This version applies at any nearby parameter. -/
private theorem componentAt {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Set (GenerationParam k)} {Tc : ℝ} {V : Set E}
    {f : GenerationParam k → ℂ → E → ℂ} (h : componentAnalyticOn I Tc V f)
    (u : GenerationParam k × E) (hp : u.1 ∈ I)
    (hε : (1 : ℂ) ∈ closedBall 0 Tc) (hz : u.2 ∈ V) :
    AnalyticAt ℂ (fun v : GenerationParam k × E => f v.1 1 v.2) u := by
  let r : GenerationParam k × E → GenerationParam k × ℂ × E := fun v => (v.1,1,v.2)
  have hr : AnalyticAt ℂ r u := analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  exact (h (r u) ⟨hp,hε,hz⟩).comp hr

private theorem hitBaseAt (c : Bool × Bool) (z : P9Pt) : AnalyticAt ℂ (hitBase c) z := by
  apply analyticAt_pi_iff.mpr
  intro j
  unfold hitBase
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_pi_iff.mp analyticAt_id (0 : Fin 5)
  · exact analyticAt_pi_iff.mp analyticAt_id (1 : Fin 5)
  · exact analyticAt_pi_iff.mp analyticAt_id (2 : Fin 5)

private theorem applyLaunchIncidence
    (hsymm : T_holo_atlas_same_symm) (htrans : T_holo_atlas_same_trans)
    (hHitSelf : T_6_3_to6_sky_family_hit_base_hit_dir)
    (hAtlasSame : T_6_2_moser_overlap_atlas_same)
    (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T : ℝ) (hFlow : IsHitFlowData g F γ ρ₀ R K T)
    (hHit : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (i : K5Chart) (z : P9Pt) (hz : z ∈ D.chart i) :
    let S₀ := generationRayTupleWithFrame P Λ g F γ A R T
    IsRayObjectT Λ S₀ → IsRayObjectT Λ S →
    IsPushedForwardSkies D Y S₀ S → IsConjugateNormalizedOverlaps D Y S₀ S →
    IsLaunchChartNormalization P D Y S₀ S →
    (∀ l z, z ∈ D.chart l → storedMoser Y l true (storedMoser Y l false z) = z) →
    let w := storedMoser Y i false z
    let x := launchRayStart P Y i z
    x ∈ ball (0 : MPt) D.pointRadius →
    storedEval Y true x = hitBase (P.physicalChart i) w →
    ‖hitBase (P.physicalChart i) w‖ < R / 5 →
    ‖w 3‖ < 5 / 4 → ‖w 4‖ < 5 / 4 →
    AtlasSame S.2.1 S.2.2.1 (S.2.2.2.2.2.1 x i.2 i.1 (-w 3,-w 4)) (i,z) := by
  intro S₀ hObj₀ hObj hPush hConj hN hMos w x hx hxe hBase h3 h4
  let e := P.physicalChart
  let φ₀ := hitTransition F γ T R e
  let O₀ := fun j l => hitOverlap F γ T R (e j) (e l)
  let Q₀ := skyFamily F γ T R e
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Ysec,Tr⟩
  obtain ⟨hIn,hCoord⟩ := hHitSelf hFlow hFlow.1 le_rfl hFlow.2.1 le_rfl hHit i hBase h3 h4
  have hIdx : e i = (!i.2,!i.1) := hP.2.2.2.1 i
  obtain ⟨j,y,hy,hrep,hval,hQ⟩ := hPush x hx i.2 i.1 (-w 3,-w 4)
  let old := Q₀ (hitBase (e i) w) (e i).1 (e i).2 (hitDir w)
  have hOld : Q₀ (storedEval Y true x) (!i.2) (!i.1) (-(-w 3),-(-w 4)) = old := by
    rw [hxe,neg_neg,neg_neg]
    simp only [old, hitDir, e, hP.2.2.2.1 i]
  change AtlasInChart O₀ (Q₀ (storedEval Y true x) (!i.2) (!i.1) (-(-w 3),-(-w 4))) j at hrep
  change atlasCoord φ₀ (Q₀ (storedEval Y true x) (!i.2) (!i.1) (-(-w 3),-(-w 4))) j =
    storedMoser Y j false y at hval
  rw [hOld] at hrep hval
  have ha₀ : IsHoloAtlas 5 S₀.1 O₀ φ₀ := hObj₀.1.1.1
  have hpi : AtlasSame O₀ φ₀ old (i,storedMoser Y i false z) := ⟨hIn,hCoord⟩
  have hpj : AtlasSame O₀ φ₀ old (j,storedMoser Y j false y) := ⟨hrep,hval⟩
  have hphys := htrans ha₀ (hsymm ha₀ hpj) hpi
  have hRaw := (hAtlasSame K5Chart D.chart O₀ φ₀ (fun l => storedMoser Y l false)
    (fun l => storedMoser Y l true) hMos (j,y) (i,z) hy hz).mpr hphys
  have hmem : y ∈ O j i := by
    rw [hConj]
    exact hRaw.1
  have hEq : φ j i y = z := (hN.2.1 j i y hmem).2.2.1.trans hRaw.2
  have ha : IsHoloAtlas 5 U O φ := hObj.1.1.1
  exact htrans ha hQ (show AtlasSame O φ (j,y) (i,z) from ⟨hmem,hEq⟩)

private theorem clockLaunch
    (hInv : T_6_3_analytic_local_right_of_left)
    (hSelf : T_6_3_to6_sky_family_hit_base_hit_dir)
    (hMos : T_6_2_moser_overlap_atlas_same)
    (hsymm : T_holo_atlas_same_symm) (htrans : T_holo_atlas_same_trans)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hP : IsGenerationPresentation P) (hW : IsCartanGenerationWitness P a W)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (I : K5Chart) (p : GenerationParam k) (hp : p ∈ B.nearby)
    (z₀ : P9Pt) (hz₀ : CompactModelSky z₀) :
    let S := B.ray p 1
    let M := fun u : GenerationParam k × P9Pt => storedMoser (B.Y u.1 1) I false u.2
    let X := fun u : GenerationParam k × P9Pt => launchRayStart P (B.Y u.1 1) I u.2
    let F := fun u : GenerationParam k × P9Pt => ((u.1,X u,M u 3),M u 4)
    AnalyticAt ℂ F (p,z₀) ∧ F (p,z₀) = ((p,0,-z₀ 2),-z₀ 4) ∧
    Tendsto (fun z => X (p,z)) (𝓝 z₀) (𝓝 0) ∧
    ∀ᶠ z in 𝓝 z₀, AtlasSame S.2.1 S.2.2.1
      (S.2.2.2.2.2.1 (X (p,z)) I.2 I.1 (-M (p,z) 3,-M (p,z) 4)) (I,z) := by
  intro S M X F
  have hOne : (1 : ℂ) ∈ ball 0 B.Tc := mem_ball_zero_iff.mpr (by simpa using hB.2.2.1)
  have hε := ball_subset_closedBall hOne
  obtain ⟨hbase,hBuf,_,hTc,_,hAn,_,_,hAt⟩ := hB
  obtain ⟨hDp,hDir,_,hOpen,⟨d,hd,hTube⟩,hMosCore,_,hGraphCore,_,_,hCore⟩ := hBuf
  have hData := hAt p hp 1 hε
  have hN := hData.2.2.1
  have hG := hData.2.2.2.2.1
  have hCent := hData.2.2.2.2.2.2.1
  have hPush := hData.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hConj := hData.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hObj := hData.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,hm⟩ := hData.2.1
  have hWε := hW.2.2.2.2.2 p (hbase.2.2 hp) 1 (closedBall_subset_closedBall hTc.le hε)
  obtain ⟨-,-,-,hFlow,-,hHit,hRay,-,hR₀,-⟩ := hWε
  let c := P.physicalChart I
  have hz : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0 := hz₀.1
  have hsky : ModelSkyIn B.D z₀ := ⟨hz₀.1,hz₀.2.1.trans_lt hDir,hz₀.2.2.trans_lt hDir⟩
  have h0 : z₀ ∈ B.D.chart I := hTube I
    ⟨by simpa [hz.1] using hd,by simpa [hz.2.1] using hd,
      by simpa [hz.2.2] using hd,hsky.2.1,hsky.2.2⟩
  have hM0 : M (p,z₀) = generationFlatToPhysical z₀ :=
    (hCent.2.2.2.2.2.1 I z₀ (by simpa only [hG.1] using h0) hsky).1
  have hZ : hitBase c (M (p,z₀)) = 0 := by
    rw [hM0]
    ext j
    simp [hitBase,generationFlatToPhysical,hz.1,hz.2.1,hz.2.2]
  have hX0 : X (p,z₀) = 0 := by
    change storedEval (B.Y p 1) false (hitBase c (M (p,z₀))) = 0
    rw [hZ]
    exact hCent.1
  let E := fun (inv : Bool) (v : GenerationParam k × MPt) => storedEval (B.Y v.1 1) inv v.2
  have hE (inv : Bool) : AnalyticAt ℂ (E inv) (p,0) := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hr := (hCore (.evaluation inv j)).2.2.1
      ((hGraphCore 0 (mem_ball_self hDp)).1 inv j)
    have hA : componentAnalyticOn (E := MPt) B.nearby B.Tc (B.D.parent (.evaluation inv j))
        (fun p ε => B.Y p ε (.evaluation inv j)) := hAn (.evaluation inv j)
    exact componentAt hA (p,0) hp hε hr
  have hM : AnalyticAt ℂ M (p,z₀) := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hA : componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.moser I false j))
        (fun p ε => B.Y p ε (.moser I false j)) := hAn (.moser I false j)
    exact componentAt hA (p,z₀) hp hε ((hCore _).2.2.1 (hMosCore I j h0))
  have hY : AnalyticAt ℂ (fun u : GenerationParam k × P9Pt => (u.1,hitBase c (M u))) (p,z₀) :=
    analyticAt_fst.prod ((hitBaseAt c _).comp hM)
  have hX : AnalyticAt ℂ X (p,z₀) :=
    (hE false).comp_of_eq hY (Prod.ext rfl hZ)
  have hFt : AnalyticAt ℂ F (p,z₀) :=
    (analyticAt_fst.prod (hX.prod (analyticAt_pi_iff.mp hM 3))).prod (analyticAt_pi_iff.mp hM 4)
  have hXt : Tendsto (fun z => X (p,z)) (𝓝 z₀) (𝓝 0) := by
    rw [← hX0]
    exact (hX.comp (f := fun z => (p,z)) (analyticAt_const.prod analyticAt_id)).continuousAt.tendsto
  refine ⟨hFt,?_,hXt,?_⟩
  · change ((p,X (p,z₀),M (p,z₀) 3),M (p,z₀) 4) = _
    rw [hX0,hM0]
    simp [generationFlatToPhysical]
  let J := fun b x => E b (p,x)
  have hJ (b) : AnalyticAt ℂ (J b) 0 :=
    (hE b).comp (f := fun x => (p,x)) (analyticAt_const.prod analyticAt_id)
  have hR : ∀ᶠ x in 𝓝 (0 : MPt), J true (J false x) = x := by
    have hzE : J true 0 = 0 := hCent.2.1
    have h := hInv (J true) (J false) 0 (hJ true) (by rw [hzE]; exact hJ false)
      (eventually_of_mem (ball_mem_nhds _ hDp) (fun x hx => (hN.2.2 x hx).1))
    rwa [hzE] at h
  have hMa := (hM.comp (f := fun z => (p,z)) (analyticAt_const.prod analyticAt_id)).continuousAt
  have hT : Tendsto (fun z => hitBase c (M (p,z))) (𝓝 z₀) (𝓝 0) := by
    rw [← hZ]
    exact ((hitBaseAt c _).continuousAt.comp hMa).tendsto
  have hSmall : ∀ᶠ z in 𝓝 z₀, ‖hitBase c (M (p,z))‖ < W.chartRadius / 5 := by
    simpa only [mem_ball,dist_zero_right] using hT.eventually
      (ball_mem_nhds _ (div_pos hFlow.1 (show (0:ℝ) < 5 by norm_num)))
  have h3 : ∀ᶠ z in 𝓝 z₀, ‖M (p,z) 3‖ < 5/4 :=
    ((continuous_apply (3 : Fin 5)).continuousAt.comp hMa).norm.eventually_lt
      continuousAt_const (by
        change ‖M (p,z₀) 3‖ < 5/4
        rw [hM0]
        simpa [generationFlatToPhysical] using hz₀.2.1.trans_lt (show (1:ℝ) < 5/4 by norm_num))
  have h4 : ∀ᶠ z in 𝓝 z₀, ‖M (p,z) 4‖ < 5/4 :=
    ((continuous_apply (4 : Fin 5)).continuousAt.comp hMa).norm.eventually_lt
      continuousAt_const (by
        change ‖M (p,z₀) 4‖ < 5/4
        rw [hM0]
        simpa [generationFlatToPhysical] using hz₀.2.2.trans_lt (show (1:ℝ) < 5/4 by norm_num))
  rw [hRay] at hR₀ hN hPush hConj
  filter_upwards [hXt.eventually (ball_mem_nhds _ hDp),hT.eventually hR,hSmall,h3,h4,
    (hOpen I).mem_nhds h0] with z hx he ht h3z h4z hz'
  exact applyLaunchIncidence hsymm htrans hSelf hMos P hP B.D (B.Y p 1) S
    (1 * a.label p) (W.metric p 1) (W.frame p 1) (W.geodesic p 1) (W.parallelTractor p 1)
    W.radius W.chartRadius W.velocityBound W.timeRadius hFlow hHit I z hz' hR₀ hObj hPush hConj hN
    (fun l w hw => (hm l w hw).2.2.1) hx he ht h3z h4z

/-- Divide the unique joint splitting by the two nonzero units. The
competing clocks are required to be analytic only in the second angle. -/
private theorem splitClock (hSplit : T_9_12_mixed_clock_split_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (V : Set E) (R : ℝ) (μ : Bool → E × ℂ → ℂ) (c a : E × ℂ → ℂ) :
    let U := {v : ℂ | ‖v‖ < R}
    let A := {v : ℂ | v ≠ 0 ∧ v ∈ U ∧ v⁻¹ ∈ U}
    IsOpen V → 1 < R →
    (∀ b, AnalyticOnNhd ℂ (μ b) (V ×ˢ U) ∧ ∀ w ∈ V ×ˢ U, μ b w ≠ 0) →
    (∀ t ∈ V, ∀ v ∈ A, c (t,v) ≠ 0 ∧ v⁻¹ * μ true (t,v⁻¹) = c (t,v) * μ false (t,v)) →
    AnalyticOnNhd ℂ (fun w : E × ℂ => w.2⁻¹ * μ true (w.1,w.2⁻¹) * a w) (V ×ˢ A) →
    ∃ T : Bool → E × ℂ → ℂ,
      (∀ b, AnalyticOnNhd ℂ (T b) (V ×ˢ U)) ∧
      ∀ t ∈ V, ∀ f : Bool → ℂ → ℂ, (∀ b, AnalyticOnNhd ℂ (f b) U) →
        (∀ v ∈ A, f true v⁻¹ = (c (t,v))⁻¹ * f false v + a (t,v)) →
        ∀ b, ∀ v ∈ U, T b (t,v) = f b v := by
  intro U A hV hR hμ hc ha
  let F := fun w : E × ℂ => w.2⁻¹ * μ true (w.1,w.2⁻¹) * a w
  obtain ⟨g,hg,_,hu⟩ := hSplit E V R F hV hR ha.differentiableOn
  refine ⟨fun b w => g b w / μ b w,?_,?_⟩
  · intro b w hw
    exact (hg b w hw).div ((hμ b).1 w hw) ((hμ b).2 w hw)
  intro t ht f hf he b v hv
  let h := fun i x => μ i (t,x) * f i x
  have dh (i) : DifferentiableOn ℂ (h i) U := by
    intro x hx
    have hm : AnalyticAt ℂ (fun z => μ i (t,z)) x :=
      ((hμ i).1 (t,x) ⟨ht,hx⟩).comp (f := fun z => (t,z))
        (analyticAt_const.prod analyticAt_id)
    exact (hm.mul (hf i x hx)).differentiableAt.differentiableWithinAt
  have eh (x) (hx : x ∈ A) : x⁻¹ * h true x⁻¹ - h false x = F (t,x) := by
    obtain ⟨hn,hm⟩ := hc t ht x hx
    change x⁻¹ * (μ true (t,x⁻¹) * f true x⁻¹) - μ false (t,x) * f false x =
      x⁻¹ * μ true (t,x⁻¹) * a (t,x)
    rw [← mul_assoc,he x hx, mul_add,hm, mul_comm (c (t,x)) (μ false (t,x)),
      mul_assoc (μ false (t,x)) (c (t,x)) ((c (t,x))⁻¹ * f false x),mul_inv_cancel_left₀ hn]
    ring
  exact (div_eq_iff ((hμ b).2 (t,v) ⟨ht,hv⟩)).mpr
    ((hu t ht h dh eh b v hv).symm.trans (mul_comm _ _))

/-- Two representatives of the same sky in the same chart have equal
coordinates. This uses the ambient atlas throughout. -/
private theorem clockPosition (hsymm : T_holo_atlas_same_symm)
    (htrans : T_holo_atlas_same_trans) {U O φ} (ha : IsHoloAtlas (ι := K5Chart) 5 U O φ)
    {q : K5Chart × P9Pt} {i : K5Chart} {z w : P9Pt}
    (hz : AtlasSame O φ q (i,z)) (hw : AtlasSame O φ q (i,w)) : z = w := by
  have h := htrans ha (hsymm ha hz) hw
  exact ((ha.2.2.1 i).2 z ((ha.2.1 i i).2 h.1)).symm.trans h.2

/-- Transport back from a native chart using the affine cocycle. -/
private theorem clockBack (hsymm : T_holo_atlas_same_symm)
    {U O φ c a} (ha : IsHoloAtlas (ι := K5Chart) 5 U O φ)
    (hc : IsHoloLineBundle U O φ c) (ht : IsCalibratedAffineTorsor U O φ c a)
    {l i : K5Chart} {y z : P9Pt} (h : AtlasSame O φ (l,y) (i,z))
    {s t : ℂ} (he : t = (c l i y)⁻¹ * s + a l i y) :
    z ∈ O i l ∧ φ i l z = y ∧ s = (c i l z)⁻¹ * t + a i l z := by
  have h' := hsymm ha h
  have hy : y ∈ U l := (ha.2.1 l i).2 h.1
  have hz : φ l i y = z := h.2
  have hji : φ l i y ∈ O i l := hz.symm ▸ h'.1
  have ea := ht.2.2 l i l y h.1 hji
  have ec := hc.2.2 l i l y h.1 hji
  rw [hz,ht.2.1 l y hy] at ea
  rw [hz,hc.2.1 l y hy] at ec
  refine ⟨h'.1,h'.2,?_⟩
  rw [he]
  calc
    s = (c i l z * c l i y)⁻¹ * s + (a i l z + (c i l z)⁻¹ * a l i y) := by
      rw [ec, ← ea, inv_one, one_mul, add_zero]
    _ = _ := by rw [mul_inv_rev]; ring

/-- Solve the second-ruling equation for all parameters at once, then
identify its reading for each restricted lift separately. Composing with
the incidence section precedes any choice of that lift. -/
theorem S_9_12_mixed_clock_join_v1_v1
    (hGeo : T_9_12_mixed_clock_geometry_v1)
    (hSplit : T_9_12_mixed_clock_split_v1)
    (hTr : T_9_12_mixed_clock_transport_v1)
    (hShift : T_h_1_stored_affine_shift_v1)
    (hInv : T_6_3_analytic_local_right_of_left)
    (hSelf : T_6_3_to6_sky_family_hit_base_hit_dir)
    (hMos : T_6_2_moser_overlap_atlas_same)
    (hsymm : T_holo_atlas_same_symm) (htrans : T_holo_atlas_same_trans) :
    T_9_12_mixed_clock_join_v1 := by
  intro k P a W B Tb Tin ha hP h61 hB p₀ hp₀ I z₀ hz₀
  let a₀ := !I.2
  let b₀ := !I.1
  let J := fun b => P.physicalChart.symm (a₀,b)
  have hJ : J b₀ = I := by
    change P.physicalChart.symm (!I.2,!I.1) = I
    rw [← hP.2.2.2.1 I,Equiv.symm_apply_apply]
  have ha₀ : (!a₀) = I.2 := by simp only [a₀,Bool.not_not]
  have hb₀ : (!b₀) = I.1 := by simp only [b₀,Bool.not_not]
  let Y := fun t : GenerationParam k × MPt × ℂ => B.Y t.1 1
  let S := fun t : GenerationParam k × MPt × ℂ => B.ray t.1 1
  let X := fun t : GenerationParam k × MPt × ℂ => storedEval (Y t) true t.2.1
  let β := fun b (w : (GenerationParam k × MPt × ℂ) × ℂ) =>
    skyBranch (W.frame w.1.1 1) (W.geodesic w.1.1 1)
      W.timeRadius W.chartRadius (X w.1) (a₀,b) (w.1.2.2,w.2)
  let Z := fun b (w : (GenerationParam k × MPt × ℂ) × ℂ) =>
    storedMoser (Y w.1) (J b) true (β b w).1
  let μ := fun b w => ((β b w).2.1 * an20ChartUnit (Y w.1) (J b) (Z b w))⁻¹
  let a₀₁ := fun (w : (GenerationParam k × MPt × ℂ) × ℂ) =>
    h1StoredAffineShiftV1 (Y w.1) (J false) (J true) (Z false w)
  let c₀₁ := fun (w : (GenerationParam k × MPt × ℂ) × ℂ) =>
    (S w.1).2.2.2.2.1 (J false) (J true) (Z false w)
  have hu : ‖-z₀ 2‖ ≤ 1 := by simpa only [norm_neg] using hz₀.2.1
  obtain ⟨V,R,hV,hbase,hR,hnear,hgeom,hglue,_,_,hterm⟩ :=
    hGeo ha hP h61 hB p₀ hp₀ a₀ (-z₀ 2) hu
  let U := {v : ℂ | ‖v‖ < R}
  obtain ⟨T,hTa,hTu⟩ := splitClock hSplit V R μ c₀₁ a₀₁ hV hR
    (fun b => ⟨(hgeom b).2.1,fun w hw => ((hgeom b).2.2 w hw).2.2.2.2.2⟩)
    (fun u hu v hv => (hglue u hu v hv).2) hterm
  let M := fun u : GenerationParam k × P9Pt => storedMoser (B.Y u.1 1) I false u.2
  let L := fun u : GenerationParam k × P9Pt => launchRayStart P (B.Y u.1 1) I u.2
  let F := fun u : GenerationParam k × P9Pt => ((u.1,L u,M u 3),M u 4)
  have hSec := clockLaunch hInv hSelf hMos hsymm htrans hP h61.2.2.2.2.1 hB I
  have hF : AnalyticAt ℂ F (p₀,z₀) := (hSec p₀ hp₀ z₀ hz₀).1
  have hF0 : F (p₀,z₀) ∈ V ×ˢ U := by
    have he : F (p₀,z₀) = ((p₀,0,-z₀ 2),-z₀ 4) := (hSec p₀ hp₀ z₀ hz₀).2.1
    rw [he]
    refine ⟨hbase,?_⟩
    change ‖-z₀ 4‖ < R
    rw [norm_neg]
    exact hz₀.2.2.trans_lt hR
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hFmem : ∀ᶠ w in 𝓝 (p₀,z₀), F w ∈ V ×ˢ U :=
    hF.continuousAt.eventually_mem ((hV.prod hU).mem_nhds hF0)
  obtain ⟨Ω,D,oΩ,hpΩ,oD,hzD,hsub⟩ :=
    mem_nhds_prod_iff'.mp (hFmem.and hF.eventually_analyticAt)
  have hΩ : Ω ⊆ B.nearby := by
    intro p hp
    exact (hnear (F (p,z₀)).1 (hsub (show (p,z₀) ∈ Ω ×ˢ D from ⟨hp,hzD⟩)).1.1).1
  refine ⟨Ω,D,T b₀ ∘ F,oΩ,hpΩ,hΩ,oD,hzD,?_,?_⟩
  · intro w hw
    exact (hTa b₀ (F w) (hsub hw).1).comp (hsub hw).2
  intro p hp S' Y' C hC hRes hO hc ha' z₁ hz₁ hmodel
  have hOne : (1 : ℂ) ∈ ball 0 B.Tc := mem_ball_zero_iff.mpr (by simpa using hB.2.2.1)
  have hAt := hB.2.2.2.2.2.2.2.2 p (hΩ hp) 1 (ball_subset_closedBall hOne)
  have hObj := hAt.2.2.2.2.2.2.2.2.1
  have hat : IsHoloAtlas 5 S'.1 S'.2.1 S'.2.2.1 := hObj.1.1.1
  have hct : IsHoloContact S'.1 S'.2.1 S'.2.2.1 S'.2.2.2.1 S'.2.2.2.2.1 := hObj.1.1.2.1
  have htor := ((hShift P a W B ha hB).2 p (hΩ hp) 1 (ball_subset_closedBall hOne)).1
  have hstored (i j : K5Chart) (y : P9Pt) (hy : y ∈ S'.2.1 i j) :
      S'.2.2.1 i j y = storedPoint Y' i j y ∧
      S'.2.2.2.2.1 i j y = Y' (.multiplier i j false) y := by
    have h := hAt.2.2.2.2.1.2.2.2.2.2.2.2.2.2 i j y hy
    exact ⟨h.1,h.2.1⟩
  have htransport := hTr C S' (h1StoredAffineShiftV1 Y') hC.1 hC.2.2.2.2.1
    hat hct htor hO (fun i j y hy =>
      ⟨(hc i j y hy).1.trans (hstored i j y (hO i j hy)).1.symm,
       (hc i j y hy).2.trans (hstored i j y (hO i j hy)).2.symm,ha' i j y hy⟩)
  have hsec := (hSec p (hΩ hp) z₁ hmodel).2.2
  filter_upwards [oD.mem_nhds hz₁,hsec.2,hsec.1.eventually hRes.2.2,
    hsec.1.eventually htransport] with z hz hinc hr ht
  let x := L (p,z)
  let u := M (p,z) 3
  let v := M (p,z) 4
  let r := (p,x,u)
  have hw : (r,v) ∈ V ×ˢ U := (hsub (show (p,z) ∈ Ω ×ˢ D from ⟨hp,hz⟩)).1
  have hBz (b : Bool) (w : ℂ) (hw' : w ∈ U) :
      AtlasSame S'.2.1 S'.2.2.1 (S'.2.2.2.2.2.1 x (!a₀) (!b) (-u,-w)) (J b,Z b (r,w)) :=
    ((hgeom b).2.2 (r,w) ⟨hw.1,hw'⟩).2.1
  have hZ : Z b₀ (r,v) = z := by
    have h := hBz b₀ v hw.2
    rw [ha₀,hb₀,hJ] at h
    exact clockPosition hsymm htrans hat h hinc
  obtain ⟨f,hf,hread,hchange⟩ := ht a₀ u R J (fun b w => Z b (r,w)) fun b w hw' =>
    htrans hat (hr (!a₀) (!b) (-u,-w)) (hBz b w hw')
  have htf : T b₀ (r,v) = f b₀ v :=
    hTu r hw.1 f hf (fun w hw' => (hchange w hw').2) b₀ v hw.2
  have hread' := hread b₀ v hw.2
  change ∀ l, AtlasInChart C.O (C.Q x (!a₀) (!b₀) (-u,-v)) l →
    let y := atlasCoord C.phi (C.Q x (!a₀) (!b₀) (-u,-v)) l
    y ∈ S'.2.1 l (J b₀) ∧ S'.2.2.1 l (J b₀) y = Z b₀ (r,v) ∧
      f b₀ v = (S'.2.2.2.2.1 l (J b₀) y)⁻¹ * C.tau x (!a₀) (!b₀) (-u,-v) l +
        h1StoredAffineShiftV1 Y' l (J b₀) y at hread'
  rw [ha₀,hb₀,hJ,hZ] at hread'
  intro X' w' q Q l hl
  have h := hread' l hl
  have hy : AtlasSame S'.2.1 S'.2.2.1 (l,atlasCoord C.phi Q l) (I,z) := ⟨h.1,h.2.1⟩
  have hb := clockBack hsymm hat hct.1 htor hy (htf.trans h.2.2)
  refine ⟨hb.1,hb.2.1.symm.trans (hstored I l z hb.1).1,?_⟩
  rw [← (hstored I l z hb.1).2]
  exact hb.2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
