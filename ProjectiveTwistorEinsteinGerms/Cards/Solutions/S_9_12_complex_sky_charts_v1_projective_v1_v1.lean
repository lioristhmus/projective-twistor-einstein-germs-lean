module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_complex_sky_charts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_literal_cap_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_faithful_separated_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_hit_flow_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_physical_radial_frame_eq_of_same_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_h1_retained_center_b2_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- A separated germ containing the original central sky for every retained
parameter gives sequential B2 for any original chart representatives of those
same rays. Only the canonical Q representatives need to be supplied as kept. -/
private def T_h_4c2d_h1_retained_center_b2_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    ∀ {P : Set (H1PassivePointV1 k)},
    H1RelativeContactSkyCoordinatesV1 F.param P
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
    ∀ (Ω : Set (H1PassiveParameterV1 k)), IsOpen Ω → Ω ⊆ F.param →
    let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
    ∃ (r : Setoid (Sigma A)), IsOpenMap (Quotient.mk r) ∧
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧
          x.val.2 ∈ (O x.val.1.1 x.val.1.2).OY i j ∧
          (O x.val.1.1 x.val.1.2).phiY i j x.val.2 = y.val.2) ∧
      ∀ (W : Set (Quotient r)), IsOpen W → T2Space ↥W →
        ∀ (K : Set (H1PassiveParameterV1 k)), K ⊆ Ω →
        (∀ p ∈ K, ∀ (a b : Bool) (z : ℂ × ℂ),
          let q := (O p.1 p.2).Q 0 a b z
          (p, q.2) ∈ h4c2dActualGermCapV1 O Ω r W q.1) →
        ∀ p ∈ K, ∀ i j (y z : P9Pt),
          (∃ (a b : Bool) (w : ℂ × ℂ),
            AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i, y) ((O p.1 p.2).Q 0 a b w)) →
          (∃ (a b : Bool) (w : ℂ × ℂ),
            AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (j, z) ((O p.1 p.2).Q 0 a b w)) →
          (∃ (ps : ℕ → H1PassiveParameterV1 k) (ys : ℕ → P9Pt),
            (∀ n, ps n ∈ Ω ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
            Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
            Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
          y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z
end

-- Proof adapted from S_h_4c2d_h1_retained_center_b2_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

private theorem S_h_4c2d_h1_retained_center_b2_v1_projective_v1_v1
    (hCap : T_h_4c2d_h1_literal_cap_b2_v1_projective_v1) :
    T_h_4c2d_h1_retained_center_b2_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P hRel Ω hΩ hSub
  obtain ⟨r, hOpen, hExact, hB2⟩ := hCap F hRel Ω hΩ hSub
  refine ⟨r, hOpen, hExact, ?_⟩
  intro W hW hT2 K hK hKeep p hp i j y z hy hz hseq
  have hAt : IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
    (F.base.fibre p (F.param_subset (hSub (hK hp)))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have keep (l : ι) (x : P9Pt)
      (hx : ∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (l, x) ((O p.1 p.2).Q 0 b c w)) :
      (p, x) ∈ h4c2dActualGermCapV1 O Ω r W l := by
    obtain ⟨b, c, w, hxq⟩ := hx
    let q := (O p.1 p.2).Q 0 b c w
    have hq : (p, q.2) ∈ h4c2dActualGermCapV1 O Ω r W q.1 := hKeep p hp b c w
    obtain ⟨hqChart, hqW⟩ := hq
    have hxChart : (p, x) ∈ h4c2dActualGermChartV1 O Ω l :=
      ⟨hK hp, (hAt.2.1 l q.1).2 hxq.1⟩
    refine ⟨hxChart, ?_⟩
    have hr := (hExact l q.1 ⟨(p, x), hxChart⟩ ⟨(p, q.2), hqChart⟩).2
      ⟨rfl, hxq.1, hxq.2⟩
    have hEq : h4c2dGermQuotientChartV1 r l ⟨(p, x), hxChart⟩ =
        h4c2dGermQuotientChartV1 r q.1 ⟨(p, q.2), hqChart⟩ :=
      Quotient.sound hr
    exact hEq.symm ▸ hqW
  exact hB2 W hW hT2 i j p y z (keep i y hy) (keep j z hz) hseq


end ProjectiveStep0
end

-- Proof adapted from S_9_12_complex_sky_charts_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Work in the full original parameter domain to compare the quotient
relations. Every central complex angular input lies over the point core.
Only at the end restrict the parameters of the approaching sequence. -/
private lemma csCentral
    (hCent : T_h_4c2d_h1_retained_center_b2_v1_projective_v1)
    (hFaithful : T_h_4c2d_h1_faithful_separated_representative_v1)
    {k : ℕ} {ι V E U C α γ₀ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ₀]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ₀) a Tin Rrad D L O sites)
    (hSep : HasH1FaithfulSeparatedGermAtV3Projective F) {P : Set (H1PassivePointV1 k)}
    (hRel : H1RelativeContactSkyCoordinatesV1 F.param P
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O))
    {Ω : Set (H1PassiveParameterV1 k)} (hΩ : Ω ⊆ F.param) :
    ∀ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad, ∀ i j (y z : P9Pt),
      (∃ (b c : Bool) (u : ℂ × ℂ),
        AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i,y) ((O p.1 p.2).Q 0 b c u)) →
      (∃ (b c : Bool) (u : ℂ × ℂ),
        AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (j,z) ((O p.1 p.2).Q 0 b c u)) →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (ys : ℕ → P9Pt),
        (∀ n, ps n ∈ Ω ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
        Tendsto ps atTop (𝓝 p) ∧ Tendsto ys atTop (𝓝 y) ∧
        Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (𝓝 z)) →
      y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z := by
  let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
  let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
  obtain ⟨r, q, hr, hQ, Z, tZ, hT, ⟨hRep⟩⟩ := hSep
  obtain ⟨r', hOpen, hr', hB2⟩ := hCent F hRel F.param F.param_open (Set.Subset.refl _)
  have hre : r' = r := by
    apply Setoid.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    exact (hr' i j x y).trans (hr i j x y).symm
  subst r'
  let W : Set (Quotient r) := ⋃ i, Set.range
    (fun x : ↥(hRep.cap i) => h4c2dGermQuotientChartV1 r i x.val)
  obtain ⟨hW, hKeep, hT2, -⟩ := hFaithful r hOpen (Set.range q) hRep
  have hCap (p : H1PassiveParameterV1 k) (hp : p ∈ K) (b c : Bool) (w : ℂ × ℂ) :
      let u := (O p.1 p.2).Q 0 b c w
      (p,u.2) ∈ h4c2dActualGermCapV1 O F.param r W u.1 := by
    let s : ↥S := ⟨((p,(0 : MPt)), b,c,w), Or.inl (F.base.pointCore_center p hp)⟩
    obtain ⟨hs, he⟩ := hQ s
    have hsW : q s ∈ W := hKeep ⟨s,rfl⟩
    exact ⟨hs, he ▸ hsW⟩
  rintro p hp i j y z hy hz ⟨ps,ys,hseq,hp',hy',hz'⟩
  exact hB2 W hW hT2 K F.param_retained hCap p hp i j y z hy hz
    ⟨ps,ys, fun n => ⟨hΩ (hseq n).1, (hseq n).2⟩, hp', hy', hz'⟩

/-- Extract a product inside a prescribed set around the entire zero section. -/
private lemma csTube {A : Type} [TopologicalSpace A] {K : Set A} (hK : IsCompact K)
    {S : Set (A × Point)} (h : ∀ p ∈ K, S ∈ 𝓝 (p, (0 : Point))) :
    ∃ (U : Set A) (r : ℝ), IsOpen U ∧ K ⊆ U ∧ 0 < r ∧
      U ×ˢ Metric.ball (0 : Point) r ⊆ S := by
  have hsub : K ×ˢ {(0 : Point)} ⊆ interior S := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    have hx0 : x = 0 := hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (h p hp)
  obtain ⟨U,V,hU,hV,hKU,h0,hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior hsub
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton _))
  exact ⟨U,r,hU,hKU,hr,fun _ hq => interior_subset (hUV ⟨hq.1,hb hq.2⟩)⟩

private lemma csMarked {Λ : ℂ} {g : MetricField} {d : ℝ}
    (h : IsMarkedNormalEinsteinOn Λ g d) : IsMarkedEinsteinGerm Λ g :=
  ⟨(h.2.2 0 (Metric.mem_ball_self h.1)).1,
    eventually_of_mem (Metric.ball_mem_nhds 0 h.1) fun x hx => (h.2.2 x hx).2.2.1,
    h.2.1, eventually_of_mem (Metric.ball_mem_nhds 0 h.1) fun x hx => (h.2.2 x hx).2.2.2.1⟩

/-- The initialized radial solutions agree on the whole smaller ball. -/
private lemma csFrame (hUnique : T_4_2_physical_radial_frame_eq_of_same_metric)
    {Λ : ℂ} {g A E : MetricField} {d R : ℝ}
    (hN : IsMarkedNormalEinsteinOn Λ g d)
    (hA : IsRadialFrameOn g R A) (hE : IsRadialFrameOn g d E) (hRd : R ≤ d) :
    Set.EqOn A E (Metric.ball (0 : Point) R) := by
  have hE' : IsRadialFrameOn g R E :=
    ⟨hE.1, fun x hx => hE.2 x (Metric.ball_subset_ball hRd hx)⟩
  have hReg : ∀ y : Point, ‖y‖ < R →
      (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) ∧ (g y).det ≠ 0 := by
    intro y hy
    have hy' : y ∈ Metric.ball (0 : Point) d := by
      simpa only [Metric.mem_ball, dist_zero_right] using hy.trans_le hRd
    have h := hN.2.2 y hy'
    exact ⟨h.1,h.2.1⟩
  intro x hx
  exact hUnique hA hE' hReg hReg (fun _ _ => rfl) x
    (by simpa only [Metric.mem_ball,dist_zero_right] using hx)

/-- Only the finitely many open chart radii enter this bound. -/
private lemma csLower {A : Type} (J : Finset A) (f : A → ℝ) (h : ∀ p, 0 < f p) :
    ∃ b : ℝ, 0 < b ∧ ∀ p ∈ J, b ≤ f p := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert p J _ ih =>
    obtain ⟨b,hb,hle⟩ := ih
    refine ⟨min (f p) b,lt_min (h p) hb,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle q hq')

/-- Compactness is applied to parameter balls on which all four angular
charts and both overlap laws already hold, before using any local
identification radius at the individual fibres. -/
private lemma csFinite {k : ℕ} {ι : Type} {K Ω : Set (H1PassiveParameterV1 k)}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {R T : ℝ}
    {G A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    (hK : IsCompact K)
    (h : ∀ p : ↥K, ∃ δ r H τH, Thm912ComplexSkyChartV1 O Ω R T G A φ γ p.val δ r H τH) :
    ∃ (m : ℕ) (center : Fin m → H1PassiveParameterV1 k) (δ r_e : Fin m → ℝ)
      (H : Fin m → H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
      (τH : Fin m → H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ)
      (b : ℝ),
      0 < b ∧ K ⊆ ⋃ i, Metric.ball (center i) (δ i) ∧
      ∀ i, center i ∈ K ∧ b ≤ r_e i ∧
        Thm912ComplexSkyChartV1 O Ω R T G A φ γ (center i) (δ i) (r_e i) (H i) (τH i) := by
  choose δ r H τH hc using h
  have hcov : K ⊆ ⋃ p : ↥K, Metric.ball p.val (δ p) := by
    intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩, Metric.mem_ball_self (hc ⟨p,hp⟩).1⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover (fun p : ↥K => Metric.ball p.val (δ p))
    (fun _ => Metric.isOpen_ball) hcov
  obtain ⟨b,hb,hle⟩ := csLower J r (fun p => (hc p).2.2.1)
  let e := J.equivFin
  let u : Fin J.card → ↥K := fun i => (e.symm i).val
  refine ⟨J.card,fun i => (u i).val,δ ∘ u,r ∘ u,H ∘ u,τH ∘ u,b,hb,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,hbq⟩ := Set.mem_iUnion₂.mp (hJ hp)
    refine Set.mem_iUnion.mpr ⟨e ⟨q,hq⟩,?_⟩
    simpa only [Function.comp_apply,u,Equiv.symm_apply_apply] using hbq
  · exact fun i => ⟨(u i).property,hle (u i) (e.symm i).property,hc (u i)⟩

/-- Keep the input metric, normal coordinates and frame. Shrink twice
over the compact zero section to fit the original relative contact
domain and its preimage. Use the bounded normal metric to build one
joint hit flow, then apply the central separated embedding and take
a finite subcover. -/
private theorem S_9_12_complex_sky_charts_v1_projective_v1_v1
    (hBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hCent : T_h_4c2d_h1_retained_center_b2_v1_projective_v1)
    (hFaithful : T_h_4c2d_h1_faithful_separated_representative_v1)
    (hFlow : T_4_2_family_hit_flow_data)
    (hUnique : T_4_2_physical_radial_frame_eq_of_same_metric)
    (hEmbed : T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1) :
    T_9_12_complex_sky_charts_v1_projective_v1 := by
  intro k ι V E U C α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω r d s w G N E₀ φ ψ
    hSep hΩ hKΩ hpar hr hG hdet hrec hNorm
  refine ⟨hNorm,?_⟩
  let K := a.retained ×ˢ Metric.closedBall (0 : ℂ) Rrad
  let Λ := fun p : H1PassiveParameterV1 k => L p.1 p.2
  have hK : IsCompact K := F.base.parameter_compact.prod (isCompact_closedBall _ _)
  obtain ⟨P,hP,hCore,hPS,hRel,-⟩ := hBridge a Tin Rrad D L O sites F
  obtain ⟨Ω₁,r₁,hΩ₁,hK₁,hr₁,hBox⟩ :=
    csTube hK (S := P) (fun p hp => hP.mem_nhds (hCore (F.base.pointCore_center p hp)))
  let r' := min r₁ r
  have hr' : 0 < r' := lt_min hr₁ hr
  obtain ⟨hd,-,-,-,hw,hwd,hEntries,hφ,-,⟨B,-,hBound⟩,hData⟩ := hNorm
  have hN (p : H1PassiveParameterV1 k) (hp : p ∈ Ω) :
      IsMarkedNormalEinsteinOn (Λ p) (fun x => N (p,x)) d := (hData p hp).1
  have hφ0 (p : H1PassiveParameterV1 k) (hp : p ∈ Ω) : φ (p,0) = 0 :=
    (hData p hp).2.2.1.2.2.2.1
  have hsmall (p : H1PassiveParameterV1 k) (hp : p ∈ K) :
      φ ⁻¹' Metric.ball (0 : Point) r' ∈ 𝓝 (p,(0 : Point)) :=
    (hφ.1 (p,0) ⟨hKΩ hp, Metric.mem_ball_self hd⟩).continuousAt.preimage_mem_nhds
      (by rw [hφ0 p (hKΩ hp)]; exact Metric.ball_mem_nhds 0 hr')
  obtain ⟨Ω₂,d₂,hΩ₂,hK₂,hd₂,hpre⟩ := csTube hK hsmall
  let Ω' := Ω ∩ Ω₁ ∩ Ω₂
  let ρ := min d₂ w
  have hΩ' : IsOpen Ω' := (hΩ.inter hΩ₁).inter hΩ₂
  have hK' : K ⊆ Ω' := fun _ hp => ⟨⟨hKΩ hp,hK₁ hp⟩,hK₂ hp⟩
  have hsub : Ω' ⊆ Ω := fun _ hp => hp.1.1
  have hpar' : Ω' ⊆ F.param := hsub.trans hpar
  have hρ : 0 < ρ := lt_min hd₂ hw
  have hρd : ρ ≤ d := (min_le_right d₂ w).trans hwd
  have hProd : Ω' ×ˢ Metric.ball (0 : Point) r' ⊆ P :=
    fun _ hq => hBox ⟨hq.1.1.2,Metric.ball_subset_ball (min_le_left r₁ r) hq.2⟩
  have hOld : Ω' ×ˢ Metric.ball (0 : Point) r' ⊆ Ω ×ˢ Metric.ball (0 : Point) r :=
    fun _ hq => ⟨hsub hq.1,Metric.ball_subset_ball (min_le_right r₁ r) hq.2⟩
  have hNew : Ω' ×ˢ Metric.ball (0 : Point) ρ ⊆ Ω ×ˢ Metric.ball (0 : Point) d :=
    fun _ hq => ⟨hsub hq.1,Metric.ball_subset_ball hρd hq.2⟩
  have hInto : ∀ q ∈ Ω' ×ˢ Metric.ball (0 : Point) ρ, φ q ∈ Metric.ball (0 : Point) r' :=
    fun _ hq => hpre ⟨hq.1.2,Metric.ball_subset_ball (min_le_left d₂ w) hq.2⟩
  have hAn := fun i j => (hEntries i j).1.1.mono hNew
  obtain ⟨R,T,hR,hRT,hRρ,hBuild⟩ := hFlow ρ B hρ
  obtain ⟨A,γ,hA,hγ,hHit⟩ := hBuild (H1PassiveParameterV1 k) Ω' N hΩ' hAn
    (fun q hq => by
      have h := (hN q.1 (hNew hq).1).2.2 q.2 (hNew hq).2
      exact ⟨h.2.2.1,h.2.1,hBound q (hNew hq)⟩)
    (fun p hp => (hN p (hsub hp)).2.1)
  refine ⟨P,Ω',r',ρ,R,T,A,γ,hP,hCore,hPS,hRel,hΩ',hK',hsub,hr',min_le_right _ _,hProd,hρ,
    min_le_right _ _,hInto,hR,hRT,hRρ,hA,?_,hγ,hHit,?_⟩
  · rintro ⟨p,x⟩ ⟨hp,hx⟩
    exact csFrame hUnique (hN p (hsub hp)) (hHit p hp).2.2.2.2.2.1
      (hData p (hsub hp)).2.1 (hRρ.le.trans hρd) hx
  · apply csFinite hK
    intro p
    refine hEmbed F.param Ω' P L O r' ρ R T G N A φ γ
      F.param_open hΩ' hpar' hRel (fun q hq => F.base.fibre q (F.param_subset (hpar' hq)))
      hr' hρ hR hRT hRρ hProd (fun i j => (hG i j).mono hOld)
      (fun q hq => hdet q (hOld hq)) hAn hA (hφ.1.mono hNew) hInto hγ ?_
      p.val (hK' p.property) (csCentral hCent hFaithful F hSep hRel hpar' p.val p.property)
    intro q hq
    have hq' := hsub hq
    obtain ⟨-, -, hf, hf0, hfD, -, -, -, -, -, hlo⟩ := (hData q hq').2.2.1
    exact ⟨hrec q hq',csMarked (hN q hq'),hf0,hfD,
      ⟨hf,hf0,hfD,(hlo 0 (Metric.mem_ball_self hw)).2.2.2.1⟩,hHit q hq⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_complex_sky_charts_v1_projective_v1_v1
    (arg0 : T_h_4c2d_h1_literal_cap_b2_v1_projective_v1)
    (arg1 : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (arg2 : T_h_4c2d_h1_faithful_separated_representative_v1)
    (arg3 : T_4_2_family_hit_flow_data)
    (arg4 : T_4_2_physical_radial_frame_eq_of_same_metric)
    (arg5 : T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1) :
    T_9_12_complex_sky_charts_v1_projective_v1 := by
  have aux0 : T_h_4c2d_h1_retained_center_b2_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_h1_retained_center_b2_v1_projective_v1_v1 (@arg0)
  exact @ProjectiveStep1.S_9_12_complex_sky_charts_v1_projective_v1_v1 (@arg1) (@aux0) (@arg2) (@arg3) (@arg4) (@arg5)

end ProjectiveTwistorEinsteinGerms.Cards
end
