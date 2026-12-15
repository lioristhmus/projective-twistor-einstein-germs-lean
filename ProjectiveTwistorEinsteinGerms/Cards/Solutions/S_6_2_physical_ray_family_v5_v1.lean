module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_physical_ray_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_joint_hit_and_tractor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_material_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology
variable {ι : Type} {k : ℕ}

private theorem v5phys_normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

/-- The normalized representative is the same point as the coordinate in any chart. -/
private theorem v5phys_nsame (a c1 : Bool) (ζ : ℂ) (h : c1 = a ∨ ζ ≠ 0) :
    P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 c1 (if c1 = a then ζ else ζ⁻¹) := by
  unfold p1Normal
  by_cases hn : ‖ζ‖ ≤ 1 <;> by_cases hc : c1 = a
  · subst hc
    simp only [hn, ↓reduceIte]
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inr ⟨fun h' => hc h'.symm, h.resolve_left hc, rfl⟩
  · subst hc
    have hz : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    simp only [hn, ↓reduceIte]
    exact Or.inr ⟨by cases c1 <;> simp, inv_ne_zero hz, (inv_inv ζ).symm⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inl ⟨by cases a <;> cases c1 <;> simp_all, rfl⟩

private theorem v5phys_cv (a : Bool) (ζ0 : ℂ) :
    (if (p1Normal a ζ0).1 = a then ζ0 else ζ0⁻¹) = (p1Normal a ζ0).2 := by
  unfold p1Normal
  by_cases hn : ‖ζ0‖ ≤ 1 <;> simp [hn]

private theorem v5phys_cev (a : Bool) (ζ0 : ℂ) :
    ∀ᶠ ζ in 𝓝 ζ0, ‖(if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹)‖ < 5 / 4 ∧
      P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 (p1Normal a ζ0).1
        (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    have key : ∀ ζ : ℂ, (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = ζ := fun ζ => by
      simp [h1]
    simp only [key]
    rw [h1]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖ζ0‖ < 5 / 4 by linarith)] with ζ hζ
    refine ⟨hζ, ?_⟩
    have := v5phys_nsame a a ζ (Or.inl rfl)
    simpa using this
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    have h1 : (p1Normal a ζ0).1 = !a := by simp [p1Normal, hn]
    have key : ∀ ζ : ℂ, (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = ζ⁻¹ := fun ζ => by
      cases a <;> simp [h1]
    simp only [key]
    rw [h1]
    have hlt : ‖ζ0⁻¹‖ < 5 / 4 := by
      rw [norm_inv]
      have := inv_lt_one_of_one_lt₀ (lt_of_not_ge hn)
      linarith
    have hev1 : ∀ᶠ ζ in 𝓝 ζ0, ‖ζ⁻¹‖ < 5 / 4 :=
      ContinuousAt.eventually_lt (f := fun ζ : ℂ => ‖ζ⁻¹‖) (g := fun _ => (5 / 4 : ℝ))
        (continuousAt_inv₀ hz0).norm continuousAt_const hlt
    have hev2 : ∀ᶠ ζ in 𝓝 ζ0, ζ ≠ 0 := continuousAt_id.eventually_ne hz0
    filter_upwards [hev1, hev2] with ζ hζ hne
    refine ⟨hζ, ?_⟩
    have := v5phys_nsame a (!a) ζ (Or.inr hne)
    cases a <;> simpa using this

private lemma v5phys_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma v5phys_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {j : ι}
    (hs : AtlasSame O φ p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := v5phys_atlasSame_symm hA hs
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 (hqp.2.symm ▸ hj)
  exact ⟨hm, hc.symm.trans (by simp only [atlasCoord, hqp.2])⟩

private abbrev rAtlas (S : RayTuple ι) :=
  IsHoloAtlas 5 (r4U S) (r4O S) (r4Phi S)
private theorem rOverlap {S : RayTuple ι} (h : rAtlas S)
    {q : ι × R4Y} {i j} (hi : AtlasInChart (r4O S) q i) (hj : AtlasInChart (r4O S) q j) :
    atlasCoord (r4Phi S) q i ∈ r4O S i j ∧
    r4Phi S i j (atlasCoord (r4Phi S) q i) = atlasCoord (r4Phi S) q j := by
  obtain ⟨_,_,_,_,map,inv,tri,_⟩ := h
  have m := map _ _ hi
  have e := inv _ _ _ hi
  have l := tri i q.1 j _ m (by rw [e]; exact hj)
  rw [e] at l
  exact ⟨l.1,l.2.symm⟩

private theorem v5phys_null : ∀ (e : Bool × Bool) (w : Fin 5 → ℂ) (q : Index),
      AnalyticAt ℂ (fun u : Fin 5 → ℂ => nullDir e (hitDir u) q) w := by
    intro e w q
    have hsp : ∀ (a : Bool) (idx : Fin 5) (s : SpinIndex),
        AnalyticAt ℂ (fun u : Fin 5 → ℂ => p1Spinor a (u idx) s) w := by
      intro a idx s; unfold p1Spinor; split_ifs
      · exact analyticAt_const
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) idx).analyticAt w
    exact (hsp e.1 3 q.1).mul (hsp e.2 4 q.2)

private theorem v5phys_spin (a : Bool) (z : ℂ) :
    AnalyticAt ℂ (fun ζ : ℂ => if (p1Normal a z).1 = a then ζ else ζ⁻¹) z := by
  split_ifs with h
  · exact analyticAt_id
  · have hz : z ≠ 0 := by
      intro he
      subst z
      simp [p1Normal] at h
    exact analyticAt_id.inv hz

/-- Fix the chart selected at the centre while varying all incidence variables.
The actual choice of chart elsewhere may jump across the unit circle. -/
private theorem v5phys_branch (hG : T_4_2_sky_glue)
    (hB : T_6_2_joint_material_sky_branch)
    {Ω : Set (GenerationParam k)} {ρ R K T : ℝ}
    (g : GenerationParam k → MetricField)
    (F : GenerationParam k × Point → Matrix Index Index ℂ)
    (γ : GenerationParam k × (Point × Point × ℂ) → Point)
    (e : K5Chart ≃ Bool × Bool)
    (hop : IsOpen Ω)
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun q => F q i j) (Ω ×ˢ ball 0 R))
    (hγ : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T))
    (hH : ∀ p ∈ Ω, IsHitFlowData (g p) (fun x => F (p,x))
      (fun x v t => γ (p,x,v,t)) ρ R K T)
    (p : GenerationParam k) (hp : p ∈ Ω) (a b : Bool) (z : R4Z) :
    let E := fun q x => F (q,x)
    let G := fun q x v t => γ (q,x,v,t)
    let O := fun q i j => hitOverlap (E q) (G q) T R (e i) (e j)
    let φ := fun q => hitTransition (E q) (G q) T R e
    let Q := fun q => skyFamily (E q) (G q) T R e
    (∀ q ∈ Ω, IsHitTransition (E q) (G q) T R e (φ q)) →
    ∃ (m : K5Chart) (y : R4Base k × R4Z → R4Y),
      AnalyticAt ℂ y ((p,0),z) ∧
      ∀ᶠ t : R4Base k × R4Z in 𝓝 ((p,0),z),
        AtlasSame (O t.1.1) (φ t.1.1) (Q t.1.1 t.1.2 a b t.2) (m,y t) := by
  intro E G O φ Q hφ
  let c := skyChart a b z
  let t₀ : R4Base k × R4Z := ((p,0),z)
  let ξ : R4Base k × R4Z → R4Z := fun t =>
    (if (p1Normal a z.1).1 = a then t.2.1 else t.2.1⁻¹,
     if (p1Normal b z.2).1 = b then t.2.2 else t.2.2⁻¹)
  let u : R4Base k × R4Z → MaterialSkyParameter (GenerationParam k) :=
    fun t => (t.1.1,t.1.2,ξ t)
  let y := fun t => (materialSkyBranch F γ T R c (u t)).1
  have h0 := hH p hp
  have hx : ‖(0 : Point)‖ < R / 5 := by rw [norm_zero]; exact div_pos h0.1 (by norm_num)
  have t1 := (analyticAt_fst (𝕜 := ℂ) (p := z)).comp (analyticAt_snd (p := t₀))
  have t2 := (analyticAt_snd (𝕜 := ℂ) (p := z)).comp (analyticAt_snd (p := t₀))
  have tx := (analyticAt_snd (𝕜 := ℂ) (p := t₀.1)).comp (analyticAt_fst (p := t₀))
  have tp := (analyticAt_fst (𝕜 := ℂ) (p := t₀.1)).comp (analyticAt_fst (p := t₀))
  have hu : AnalyticAt ℂ u t₀ := tp.prod (tx.prod
    (((v5phys_spin a z.1).comp_of_eq t1 rfl).prod ((v5phys_spin b z.2).comp_of_eq t2 rfl)))
  have hdom : u t₀ ∈ materialSkyDomain Ω R :=
    ⟨hp,hx,(v5phys_cev a z.1).self_of_nhds.1,(v5phys_cev b z.2).self_of_nhds.1⟩
  have hy := (hB hop g F γ hH hF hγ h0.1 le_rfl h0.2.1 le_rfl c _ hdom).comp hu
  refine ⟨e.symm c,y,(analyticAt_fst (p := materialSkyBranch F γ T R c (u t₀))).comp_of_eq hy rfl,?_⟩
  have hx' : ∀ᶠ t : R4Base k × R4Z in 𝓝 t₀, ‖t.1.2‖ < R/5 :=
    tx.continuousAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hx)
  filter_upwards [tp.continuousAt.preimage_mem_nhds (hop.mem_nhds hp), hx',
    t1.continuousAt.eventually (v5phys_cev a z.1), t2.continuousAt.eventually (v5phys_cev b z.2)]
      with t ht hx' h1 h2
  exact hG _ _ _ ρ R K T R T _ e _ (hH _ ht) h0.1 le_rfl h0.2.1 le_rfl (hφ _ ht)
    t.1.2 (skyChart a b t.2) c (skyCoord a b t.2) (ξ t) hx'
    (lt_of_le_of_lt (v5phys_normal_le a t.2.1) (by norm_num))
    (lt_of_le_of_lt (v5phys_normal_le b t.2.2) (by norm_num)) h1.1 h2.1 ⟨h1.2,h2.2⟩

private theorem v5phys_tractor (e : K5Chart ≃ Bool × Bool) (i : K5Chart)
    (w : R4Y) : AnalyticAt ℂ (tractorT e i) w := by
  refine AnalyticAt.pi fun l => ?_
  simp only [tractorT, trTheta, trVec]
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_const
  · exact v5phys_null _ _ _

private theorem v5phys_numerical (l : ℂ) : AnalyticAt ℂ trI l := by
  refine AnalyticAt.pi fun m => ?_
  simp only [trI, trVec]
  split_ifs
  · exact analyticAt_const
  · exact analyticAt_id.neg.div analyticAt_const (by norm_num)
  · exact analyticAt_const

private theorem v5phys_atlas {l : ℂ} {U : RayTuple K5Chart} (ho : IsRayObjectT l U) :
    rAtlas U := by
  rcases U with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  change IsRayObject l U O φ α c Q G H I Y T at ho
  exact ho.1.1.1

/-- Restrict the Cartan flow to amplitude one. Follow one moving material
branch through its actual hit, then read the five tractor fields there. -/
theorem S_6_2_physical_ray_family_v5_v1
    (hJoint : T_4_2_joint_hit_and_tractor_v5)
    (hMat : T_6_2_joint_material_sky_branch)
    (hGlue : T_4_2_sky_glue)
    (hSky : T_4_2_sky_basic) : T_6_2_physical_ray_family_v5 := by
  intro k P a Tb Tin W hop hL hW
  obtain ⟨hTb,hTin,_,hWTin,hw,_,hGeo,hPar⟩ := hW
  let R := W.chartRadius
  let T := W.timeRadius
  let K := W.velocityBound
  let e := P.physicalChart
  let S := fun p => W.ray p 1
  let F := fun q : GenerationParam k × Point => W.frame q.1 1 q.2
  let γ := fun q : GenerationParam k × (Point × Point × ℂ) =>
    W.geodesic q.1 1 q.2.1 q.2.2.1 q.2.2.2
  let A := fun q : GenerationParam k × (Point × Point × ℂ) =>
    W.parallelTractor q.1 1 q.2.1 q.2.2.1 q.2.2.2
  let E := fun q x => F (q,x)
  let G := fun q x v t => γ (q,x,v,t)
  let g := fun q => W.metric q 1
  let O := fun q i j => hitOverlap (E q) (G q) T R (e i) (e j)
  let φ := fun q => hitTransition (E q) (G q) T R e
  let Q := fun q => skyFamily (E q) (G q) T R e
  have h1 : (1 : ℂ) ∈ closedBall 0 W.Tb := by
    rw [mem_closedBall, dist_zero_right, norm_one]; exact hw.1.le
  have h2 : (1 : ℂ) ∈ ball 0 Tin := by
    rw [mem_ball, dist_zero_right, norm_one]; exact hTb.trans hTin
  have hpt := fun p hp => hw.2.2.2.2.2 p hp 1 h1
  have hH : ∀ p ∈ a.base, IsHitFlowData (g p) (E p) (G p) W.radius R K T :=
    fun p hp => (hpt p hp).2.2.2.1
  have hφ : ∀ p ∈ a.base, IsHitTransition (E p) (G p) T R e (φ p) :=
    fun p hp => (hpt p hp).2.2.2.2.2.1
  have heq : ∀ p ∈ a.base, S p = generationRayTupleWithFrame P (a.label p) (g p)
      (E p) (G p) (W.parallelTractor p 1) R T := by
    intro p hp
    simpa only [one_mul] using (hpt p hp).2.2.2.2.2.2.1
  have hobj : ∀ p ∈ a.base, IsRayObjectT (a.label p) (S p) := by
    intro p hp
    simpa only [one_mul] using (hpt p hp).2.2.2.2.2.2.2.2.1
  have hat : ∀ p ∈ a.base, IsHoloAtlas 5 (fun i => canonChart R (e i)) (O p) (φ p) := by
    intro p hp
    have h := v5phys_atlas (hobj p hp)
    rw [heq p hp] at h
    exact h
  have hF : ∀ i j, AnalyticOnNhd ℂ (fun q => F q i j) (a.base ×ˢ ball 0 R) := by
    intro i j q hq
    have hx : q.2 ∈ ball (0 : Point) W.radius :=
      ball_subset_ball ((hH q.1 hq.1).2.2.1.le) hq.2
    have hi : (1 : ℂ) ∈ ball 0 W.Tin := by rwa [hWTin]
    exact (hw.2.2.2.2.1 i j (q.1,1,q.2) ⟨hq.1,hi,hx⟩).comp_of_eq
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)) rfl
  have hγ : AnalyticOnNhd ℂ γ (a.base ×ˢ flowDom R K T) := fun q hq =>
    (hGeo ((q.1,1),q.2) ⟨⟨hq.1,h2⟩,hq.2⟩).comp_of_eq
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd) rfl
  have hA : ∀ i j, AnalyticOnNhd ℂ (fun q => A q i j) (a.base ×ˢ flowDom R K T) :=
    fun i j q hq => (hPar i j ((q.1,1),q.2) ⟨⟨hq.1,h2⟩,hq.2⟩).comp_of_eq
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd) rfl
  refine ⟨hop,hL,hobj,?_⟩
  intro p hp
  have hJ := hJoint (fun q => g q.1 q.2) F γ A hop hF hγ hA hH e
  have h0 := hH p hp
  have hx : ‖(0 : Point)‖ < R / 5 := by rw [norm_zero]; exact div_pos h0.1 (by norm_num)
  constructor
  · have hy : ∀ᶠ t : R4Base k in 𝓝 (p,0), ‖t.2‖ < R/5 :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hx
    have hv : ∀ᶠ t : R4Base k in 𝓝 (p,0), t.1 ∈ a.base :=
      continuous_fst.continuousAt.preimage_mem_nhds (hop.mem_nhds hp)
    filter_upwards [hy,hv] with t ht hq
    change IsSkyChartCompatible (r4O (S t.1)) (r4Phi (S t.1)) (r4Q (S t.1) t.2)
    rw [heq _ hq]
    exact ((hSky _ _ _ _ _ _ _ R T _ e _ (hH _ hq) h0.1 le_rfl h0.2.1 le_rfl
      (hφ _ hq)).2 t.2 ht).2.2.1
  intro b c z i hi
  change r4Sees (S p) 0 b c z i at hi
  let t₀ : R4Base k × R4Z := ((p,0),z)
  have tp : AnalyticAt ℂ (fun t : R4Base k × R4Z => t.1.1) t₀ :=
    (analyticAt_fst (p := t₀.1)).comp (analyticAt_fst (p := t₀))
  have hv : ∀ᶠ t : R4Base k × R4Z in 𝓝 t₀, t.1.1 ∈ a.base :=
    tp.continuousAt.preimage_mem_nhds (hop.mem_nhds hp)
  obtain ⟨m,y,hy,hs⟩ := v5phys_branch hGlue hMat g F γ e hop hF hγ hH p hp b c z hφ
  have hi' : AtlasInChart (O p) (Q p 0 b c z) i := by rw [heq _ hp] at hi; exact hi
  have hm : y t₀ ∈ O p m i :=
    (v5phys_atlasInChart_of_same (hat _ hp) hs.self_of_nhds hi').1
  have hstep := hJ m i p hp (y t₀) hm
  have ev : ∀ᶠ t : R4Base k × R4Z in 𝓝 t₀,
      r4Sees (S t.1.1) t.1.2 b c t.2 i ∧
      r4Chart S b c i t = φ t.1.1 m i (y t) := by
    filter_upwards [hv,hs,(tp.prod hy).continuousAt.eventually hstep.1] with t ht hq hy'
    have h := v5phys_atlasInChart_of_same (hat _ ht)
      (v5phys_atlasSame_symm (hat _ ht) hq) hy'
    unfold r4Chart
    rw [heq _ ht]
    exact h
  have hcoord : AnalyticAt ℂ (r4Chart S b c i) t₀ :=
    (hstep.2.1.comp_of_eq (tp.prod hy) rfl).congr (ev.mono fun _ h => h.2.symm)
  refine ⟨ev.mono fun _ h => h.1,hcoord,?_,?_,?_,?_,?_⟩
  · intro j hj l n
    have hov : r4Chart S b c i t₀ ∈ O p i j := by
      have h : r4Chart S b c i t₀ ∈ r4O (S p) i j :=
        (rOverlap (v5phys_atlas (hobj _ hp)) hi hj).1
      have hO : r4O (S p) = O p := by rw [heq _ hp]; rfl
      rwa [hO] at h
    have h := (hJ i j p hp _ hov).2.2.2 l n
    refine (h.comp_of_eq (tp.prod hcoord) rfl).congr ?_
    filter_upwards [hv] with t ht
    symm
    change r4G (S t.1.1) i j (r4Chart S b c i t) l n = _
    rw [heq _ ht]
    rfl
  · intro l n
    refine (analyticAt_const (v := trFormMatAt FixedTangent.metric l n)).congr ?_
    filter_upwards [hv] with t ht
    symm
    change r4H (S t.1.1) i (r4Chart S b c i t) l n = _
    rw [heq _ ht]
    rfl
  · refine ((v5phys_numerical _).comp ((hL p hp).comp_of_eq tp rfl)).congr ?_
    filter_upwards [hv] with t ht
    symm
    change r4I (S t.1.1) i (r4Chart S b c i t) = _
    rw [heq _ ht]
    rfl
  · refine (analyticAt_const (v := trX)).congr ?_
    filter_upwards [hv] with t ht
    symm
    change r4Y (S t.1.1) i (r4Chart S b c i t) = _
    rw [heq _ ht]
    rfl
  · refine ((v5phys_tractor e i _).comp hcoord).congr ?_
    filter_upwards [hv] with t ht
    symm
    change r4T (S t.1.1) i (r4Chart S b c i t) = _
    rw [heq _ ht]
    rfl

end ProjectiveTwistorEinsteinGerms.Cards
