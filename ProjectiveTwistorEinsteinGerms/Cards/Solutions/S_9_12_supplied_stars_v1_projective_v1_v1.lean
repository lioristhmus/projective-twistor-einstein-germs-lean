module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_supplied_stars_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_active_overlaps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_zero_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_standards_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_overlaps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_module_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open scoped Matrix

-- A standard spin patch is open even at points missing from another patch.
private theorem openSpin (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) : IsOpenMap (skySpinChart a b) := by
  intro U hU c d
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w,hw,he⟩
  obtain ⟨hconv,hcont,hev⟩ := conv ((charts.1 _ _ _ _ _ _).mp he.symm)
  have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
  filter_upwards [hm,hev] with t ht ht'
  exact ⟨_,ht,((charts.1 _ _ _ _ _ _).mpr ht').symm⟩

private theorem unpack (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem openRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) (V : Set H3ModQ) (ho : IsOpen V) :
    IsOpen ((fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V) := by
  let f := fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have eq : (fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V =
      skySpinChart a b '' (f ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q 0,q 1),show (![q 0,q 1] : H3ModQ) ∈ V by rw [unpack]; exact hq,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨f p,hp,rfl⟩
  rw [eq]
  exact openSpin charts conv a b _ (ho.preimage hf)

-- Scale calculation of the original standard module chart. In particular
-- the specified momentum need not be one on any of the three charts.
private lemma allScales {A : Set F1PhasePt} (hc : f1IsConic A)
    {y : P9Pt} {t : ℂ} (ht : t ≠ 0) (ha : f1ContactToPhase y t ∈ A)
    (u : ℂ) (hu : u ≠ 0) : f1ContactToPhase y u ∈ A := by
  have he : ((f1ContactToPhase y t).1, (u / t) • (f1ContactToPhase y t).2) =
      f1ContactToPhase y u := by
    refine Prod.ext rfl (funext ?_)
    intro l
    fin_cases l
    · change (u / t) * t = u
      exact div_mul_cancel₀ u ht
    · change (u / t) * (t * y 2) = u * y 2
      rw [← mul_assoc, div_mul_cancel₀ u ht]
    · change (u / t) * (t * y 3) = u * y 3
      rw [← mul_assoc, div_mul_cancel₀ u ht]
  rw [← he]
  exact hc _ ha _ (div_ne_zero hu ht)

-- The parameter and sky vary together. An actual diagonal overlap supplies
-- the open patch, its locally constant index and the analytic old lift.
private lemma localRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (actual : T_9_12_actual_module_pair_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {x : H1PassiveParameterV1 k × SkySpinPoint} {q : H3ModQ}
    (hr : ((x.1,0),q) ∈ F.base.rootCore c) :
    let P := H1PassiveParameterV1 k
    let Q := fun p : P => O p.1 p.2
    let i := F.base.rootAtlas.index c
    let old := fun p (r : H3ModQ) =>
      let σ := (Q p).modPatch i
      (p,skySpinChart σ.1 σ.2 (r 0,r 1))
    old x.1 q = x →
    (∀ (A : P → H3ModQ → Prop), (∀ᶠ z in 𝓝 (x.1,q), A z.1 z.2) →
      ∀ᶠ y in 𝓝 x, ∃ u, old y.1 u = y ∧ A y.1 u) ∧
    ContinuousAt (fun z : P × H3ModQ =>
      f1ContactToPhase (h912LegCoordV1 (Q z.1) i (z.2 0,z.2 1)) 1) (x.1,q) := by
  intro P Q i old hx
  let s : H1PassivePointV1 k := (x.1,0)
  let σ := (Q x.1).modPatch i
  have eq : h912OldAngleV1 σ σ q = q := by
    funext l
    fin_cases l <;> simp [h912OldAngleV1,p1p1Coord,p1FactorCoord]
  obtain ⟨_,Ω,W,_,H,hs,_,hq,_,_,_,_,_,_,_,_,_,an,_⟩ :=
    actual F c c s q hr (eq.symm ▸ hr) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      univ univ_mem univ univ_mem univ univ_mem
  have hc : Continuous (fun p : P => (p,(0 : MPt))) := continuous_id.prodMk continuous_const
  constructor
  · intro A hA
    obtain ⟨B,hB,Y,hY,hBY⟩ := mem_nhds_prod_iff.mp hA
    have h₁ : ∀ᶠ y in 𝓝 x, (y.1, (0 : MPt)) ∈ Ω :=
      (hc.comp continuous_fst).continuousAt.eventually (H.open_base.mem_nhds hs)
    have h₂ : ∀ᶠ y in 𝓝 x, y.1 ∈ B := continuous_fst.continuousAt.eventually hB
    let chart := fun r : H3ModQ => skySpinChart σ.1 σ.2 (r 0,r 1)
    have h₃ : ∀ᶠ y in 𝓝 x, y.2 ∈ chart '' interior Y :=
      continuous_snd.continuousAt.eventually ((openRead charts conv _ _ _ isOpen_interior).mem_nhds
        ⟨q,mem_interior_iff_mem_nhds.mpr hY,congrArg Prod.snd hx⟩)
    filter_upwards [h₁,h₂,h₃] with y hy hb hv
    obtain ⟨u,hu,he⟩ := hv
    refine ⟨u,?_,hBY (show (y.1,u) ∈ B ×ˢ Y from ⟨hb,interior_subset hu⟩)⟩
    have hp : (Q y.1).modPatch i = σ := H.patch_i _ hy
    unfold old
    rw [hp]
    exact Prod.ext rfl he
  have hlift : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      fin_cases j <;> exact continuous_apply _
    · apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_const
      · exact continuous_const.mul (continuous_apply _)
      · exact continuous_const.mul (continuous_apply _)
  have ct : Continuous (fun z : P × H3ModQ => ((z.1,(0 : MPt)),z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have ht := (an (s,q) ⟨hs,hq⟩).continuousAt.comp
    (f := fun z : P × H3ModQ => ((z.1,(0 : MPt)),z.2)) (x := (x.1,q)) ct.continuousAt
  exact hlift.continuousAt.comp ht

private lemma shrink {X : Type} [TopologicalSpace X] {x : X} {A : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, A y) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, A y :=
  ⟨interior {y | A y},isOpen_interior,mem_interior_iff_mem_nhds.mpr h,fun _ hy => interior_subset hy⟩

private lemma gather {X I : Type} [TopologicalSpace X] [Finite I] (x : X)
    (A : I → Set X → Prop) (h : ∀ i, ∃ U, IsOpen U ∧ x ∈ U ∧ A i U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ i, ∃ U, IsOpen U ∧ V ⊆ U ∧ A i U := by
  choose U ho hx ha using h
  exact ⟨⋂ i, U i,isOpen_iInter_of_finite ho,mem_iInter.mpr hx,
    fun i => ⟨U i,ho i,iInter_subset U i,ha i⟩⟩

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [unpack]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [unpack] using hq,ht⟩

-- Fibrewise equality on an open cone transfers all parts of the
-- definition, including analyticity of the new representative itself.
private lemma fibre_congr {V : Set H3ModQ} {d : ℤ} {v w : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (he : opModEqOn (h1SymbolCone V) w v) :
    opModIsAnalytic d (h1SymbolCone V) w := by
  have h := hv.2
  rw [cone_eq] at h
  have eq (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      h3ModPiece (opModToH3Form d w) r p = h3ModPiece (opModToH3Form d v) r p :=
    he _ _ (conePt hp.1 hp.2)
  refine ⟨fun a ha p hp => (he a p hp).trans (hv.1 a ha p hp),?_⟩
  rw [cone_eq]
  refine ⟨h.1,h.2.1,h.2.2.1,fun r => ⟨?_,?_⟩,?_⟩
  · intro p hp
    exact ((h.2.2.2.1 r).1 p hp).congr
      (Filter.eventually_of_mem (h.1.mem_nhds hp) fun x hx => (eq r x hx).symm)
  · intro p hp c hc
    rw [eq r _ (h.2.1 p hp c hc),eq r _ hp]
    exact (h.2.2.2.1 r).2 p hp c hc
  · intro K hK hs
    obtain ⟨M,A,hM,hA,hf⟩ := h.2.2.2.2 K hK hs
    refine ⟨M,A,hM,hA,fun r p hp => ?_⟩
    change ‖h3ModPiece (opModToH3Form d w) r p‖ ≤ _
    rw [eq r p (hs hp)]
    exact hf r p hp

private theorem composeMap {X Y Z : Set H3ModQ} {A B : OpModSec → OpModSec}
    (a : h912JoinedMapV1 X Y A) (b : h912JoinedMapV1 Y Z B) :
    h912JoinedMapV1 X Z (A ∘ B) :=
  ⟨fun d v h => a.1 d _ (b.1 d v h),
    fun d v w hv hw e => a.2 d _ _ (b.1 _ v hv) (b.1 _ w hw) (b.2 _ v w hv hw e)⟩

private theorem oldMap {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι} {X Y : Set H3ModQ}
    (h : OpIsLocallyStandardModuleAtV2 O 0)
    (hxy : OpModOvPair O 0 i j (h1SymbolCone Y) (h1SymbolCone X)) :
    h912JoinedMapV1 X Y (O.tauMod 0 i j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := h
  have t := hF _ _ _ _ hxy
  exact ⟨t.2.2.2,t.1⟩

private theorem mapAngle {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι} {X Y : Set H3ModQ}
    (hxy : OpModOvPair O 0 i j (h1SymbolCone Y) (h1SymbolCone X)) :
    MapsTo (h912OldAngleV1 (O.modPatch i) (O.modPatch j)) X Y := by
  intro q hq
  exact (hxy.2.2.2.2.2.2 _ (conePt hq one_ne_zero)).1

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

private theorem chartMap (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    h912JoinedMapV1 V1 V1 (I.iso p) ∧ h912JoinedMapV1 V1 V1 (I.isoInv p) ∧
    h912JoinedInverseV1 V1 (I.iso p) (I.isoInv p) := by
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
  obtain ⟨eq,_,_,an,inv,_⟩ := hl
  exact ⟨⟨fun d v hv => (an d v hv).1,fun d v w hv hw e => (eq d v w hv hw e).1⟩,
    ⟨fun d v hv => (an d v hv).2,fun d v w hv hw e => (eq d v w hv hw e).2⟩,
    fun d v hv => (inv d v hv).1⟩
end

/-- Use the original inverse and the given charts on every pair.
For higher tests, pull the old fourfold neighbourhood along the
actual retained incidence, then restrict the three module products
to one zero section. Intersect all tests before the star refinement. -/
theorem S_9_12_supplied_stars_v1_projective_v1_v1
    (higher : T_9_12_active_overlaps_v1_projective_v1)
    (calcW : T_9_12_joined_calculus_v1)
    (zero : T_9_12_joined_zero_v1_projective_v1)
    (joined : T_9_12_joined_standards_v1_projective_v1)
    (mixed : T_9_12_mixed_overlaps_v1_projective_v1)
    (rechart : T_9_12_recharted_edge_v1)
    (actual : T_9_12_actual_module_pair_v1_projective_v1)
    (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) : T_9_12_supplied_stars_v1_projective_v1 := by
  classical
  intro k ι V E U C α γ Tag _ _ _ _ _ _ _ _ a Tin R D L O sites Can β F N W cover
    P Q z X Sky label core parent read s r B M I Ω T S χ f g Δ D₀ D₁ D₂ D₃ G H A K
    idx old ray active chart edge reads valid stars Φ φ op phase assoc tr std word dom angle cone
    arm pair triple four U₀ h₀
  have localTests (x : ↥Sky) :
      ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ U ⊆ U₀ x ∧
        (∀ i j : active x, ∃ V, IsOpen V ∧ U ⊆ V ∧ pair i.val j.val V) ∧
        (∀ i j l : active x, ∃ V, IsOpen V ∧ U ⊆ V ∧ triple i.val j.val l.val V) ∧
        ∀ i j l n : active x, ∃ V, IsOpen V ∧ U ⊆ V ∧ four i.val j.val l.val n.val V := by
    let p := x.val.1
    choose q hq using fun i : active x => reads x i.val i.property
    have root (i : active x) := (hq i).1
    have here (i : active x) := (hq i).2.1
    have same (i j : active x) := (here i).trans (here j).symm
    have ip (i : active x) := (hq i).2.2.1
    have iq (i : active x) := (hq i).2.2.2.1
    have jp (i : active x) := (hq i).2.2.2.2.1
    have jq (i : active x) := (hq i).2.2.2.2.2.1
    have ep (i : active x) := (hq i).2.2.2.2.2.2.1
    have eq (i : active x) := (hq i).2.2.2.2.2.2.2
    have tests (i : active x) := localRead charts conv actual (F := F) (c := label i.val)
      (x := x.val) (q := q i) (root i) (here i)
    have base (B : Set P) (ho : IsOpen B) (hp : p ∈ B) :
        ∀ᶠ y in 𝓝 x.val, y.1 ∈ B := continuous_fst.continuousAt.eventually (ho.mem_nhds hp)
    have angles (i : active x) (Λ : Set P) (Y : Set H3ModQ)
        (oΛ : IsOpen Λ) (hp : p ∈ Λ) (oy : IsOpen Y) (hy : q i ∈ Y)
        (h : h912JoinedOpenV1 Λ (T i.val) (χ i.val) Y) :
        ∀ᶠ y in 𝓝 x.val, angle i.val Y y := by
      have hY := (tests i).1 (fun _ u => u ∈ Y)
        (continuous_snd.continuousAt.eventually (oy.mem_nhds hy))
      filter_upwards [base Λ oΛ hp,hY] with y hy' hu
      obtain ⟨u,e,hu⟩ := hu
      have him := (h.2 y.1 hy').2.1
      exact ⟨u,hu,e,him.symm.subset hu⟩
    have cones (i : active x) (D : Set F1PhasePt) (o : IsOpen D) (c : f1IsConic D)
        (hd : ray i.val p (q i) 1 ∈ D) : ∀ᶠ y in 𝓝 x.val, cone i.val D y := by
      have h := (tests i).1 (fun b v => ray i.val b v 1 ∈ D)
        ((tests i).2.eventually (o.mem_nhds hd))
      filter_upwards [h] with y hy
      obtain ⟨u,e,hu⟩ := hy
      exact ⟨u,e,allScales c one_ne_zero hu⟩
    have standard (i j : active x) :=
      joined cover (I i.val) (I j.val) p (q i) (q j)
        (root i) (root j) (same i j) (ip i) (ip j) (iq i) (iq j)
        (chart i.val) (chart j.val) (jp i) (jp j) (jq i) (jq j)
    have oldPair (i j : active x) :=
      (mixed F p (label i.val) (q i) (root i)).2 (edge i.val) (ep i) (eq i)
        (label j.val) (q j) ⟨root j,same i j⟩
    have both (i j : active x) :=
      (oldPair i j).2.2.2.2 (edge j.val) (ep j) (eq j) 1 one_ne_zero
    have pairs (i j : active x) : ∃ V, IsOpen V ∧ x.val ∈ V ∧ pair i.val j.val V := by
      obtain ⟨Λ,Y,Z,R',oΛ,pΛ,_,_,_,_,oY,qY,_,_,oZ,qZ,_,_,_,_,hinv,hY,hZ,hf,hg,hgf,hfg⟩ :=
        (standard i j).1 univ univ_mem univ univ_mem
      obtain ⟨B,hB,⟨_,S₀,T₀,V₀,W₀,ψ,hw,hv,_,he⟩,
        B₁,D,J,M,Z₁,N₁,X₁,o₁,p₁,_,_,_,oD,cD,d,dM,_,_,_,_,hm,ha⟩ := (both i j).2.2.1
      have e := he B hB.1 (Subset.rfl)
      let u := ray i.val p (q i) 1
      let v := Φ i.val j.val p u
      have hv' : Φ j.val i.val p v ∈ D₃ i.val := by
        have h : Φ j.val i.val p v = u := e.left p hB.2.1 u (e.innerSub hw)
        rw [h]
        exact eq i
      obtain ⟨B₂,D',J',M',Z₂,N₂,o₂,p₂,_,_,_,oD',cD',d',dm',_,_,_,_,_,hm',ha'⟩ :=
        rechart e.rev (edge j.val) (edge i.val) p hB.2.1 (ep j) (ep i) v hv (both i j).2.1 hv'
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,scale⟩ := (oldPair i j).2.2.2.1
      obtain ⟨ht,et,_,_⟩ := scale 1 one_ne_zero
      have hvl : ray j.val p (q j) 1 ∈ D' ∩ V₀ :=
        allScales (A := D' ∩ V₀) (fun w hw c hc => ⟨cD' w hw.1 c hc,e.rev.tgtConic w hw.2 c hc⟩)
          ht (et ▸ (show v ∈ D' ∩ V₀ from ⟨d',hv⟩)) 1 one_ne_zero
      have hh := cones i (D ∩ W₀) (oD.inter e.innerOpen)
        (fun w hw c hc => ⟨cD w hw.1 c hc,e.innerConic w hw.2 c hc⟩) ⟨d,hw⟩
      have hh' := cones j (D' ∩ V₀) (oD'.inter e.rev.tgtOpen)
        (fun w hw c hc => ⟨cD' w hw.1 c hc,e.rev.tgtConic w hw.2 c hc⟩) hvl
      obtain ⟨U,ho,hx,hu⟩ := shrink (((base Λ oΛ pΛ).and
        ((angles i Λ Y oΛ pΛ oY qY hY).and (angles j Λ Z oΛ pΛ oZ qZ hZ))).and
          ((base B hB.1 hB.2.1).and ((base B₁ o₁ p₁).and ((base B₂ o₂ p₂).and (hh.and hh')))))
      exact ⟨U,ho,hx,Λ,Y,Z,R',oΛ,oY,oZ,fun y h => (hu y h).1,fun b hb => (hinv b hb).2.2,
        hY,hZ,hf,hg,hgf,hfg,B,B₁,B₂,S₀,T₀,V₀,W₀,D,D',ψ,e,⟨J,M,Z₁,N₁,X₁,oD,cD,dM,hm,ha⟩,
        ⟨J',M',Z₂,N₂,T₀ ∩ D₁ i.val,oD',cD',dm',hm',ha'⟩,fun y h => (hu y h).2⟩
    -- Take a product neighbourhood inside the supplied total-space
    -- parent for this ordered tuple. The triangle repeats its last tag.
    have test (i j l n : active x) :
        (p,ray i.val p (q i) 1) ∈ interior
          {w : P × F1PhasePt | w.2 ∈ (Q w.1).O4Op (idx i.val) (idx j.val) (idx l.val) (idx n.val)} := by
      obtain ⟨W,ho,hp,hw⟩ := valid x i j l n (q i) (root i) (here i)
      obtain ⟨B,hB,V,hV,hBV⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hp)
      exact mem_interior_iff_mem_nhds.mpr (mem_nhds_prod_iff.mpr ⟨B,hB,V,hV,hBV.trans hw⟩)
    have faces (i j l : active x) :=
      higher F p (label i.val) (q i) (root i) (edge i.val) (ep i) (eq i)
        (label j.val) (q j) ⟨root j,same i j⟩ (edge j.val) (ep j) (eq j) 1 one_ne_zero
        (label l.val) (q l) ⟨root l,same i l⟩ (edge l.val) (ep l) (eq l)
    -- Each old transition remains regular on the smaller angular
    -- windows supplied by a triple, even if those are not inverse images.
    have regular (i j : active x) :
        ∃ (B : Set P) (U V : Set H3ModQ),
          IsOpen B ∧ p ∈ B ∧ MapsTo z B (I i.val).Ω ∧ MapsTo z B (I j.val).Ω ∧
          IsOpen U ∧ q i ∈ U ∧ U ⊆ Metric.ball (r i.val) (I i.val).rV ∧
          IsOpen V ∧ q j ∈ V ∧ V ⊆ Metric.ball (r j.val) (I j.val).rV ∧
          ∀ Γ Y Z, Γ ⊆ B → IsOpen Y → Y ⊆ U → IsOpen Z → Z ⊆ V →
            (∀ b ∈ Γ, OpModOvPair (Q b) 0 (idx i.val) (idx j.val) (h1SymbolCone Z) (h1SymbolCone Y)) →
            p ∈ Γ → h912JoinedOldV1 Γ Y Z (std i.val j.val) := by
      have same' := ((mixed F p (label i.val) (q i) (root i)).1 (label j.val) (q j)).mp (same i j)
      obtain ⟨_,B,U,V,_,o,pB,mi,mj,ou,qu,su,ov,rv,sv,_,_,_,_,reg⟩ :=
        zero cover (I i.val) (I j.val) p (q i) (q j) (root i) (root j) same' (ip i) (ip j) (iq i) (iq j)
      refine ⟨B,U,V,o,pB,mi,mj,ou,qu,su,ov,rv,sv,?_⟩
      intro Γ Y Z sb oy sy oz sz pairs hp
      constructor
      · intro b hb
        have law := F.base.locally_standard (z b)
          (F.base.rootParent_inside (label i.val) ((I i.val).root (mi (sb hb))))
        exact composeMap (chartMap (I i.val) (mi (sb hb)) oy (sy.trans su)).1
          (composeMap (oldMap law (pairs b hb))
            (chartMap (I j.val) (mj (sb hb)) oz (sz.trans sv)).2.1)
      · exact fun Γ' oΓ' sΓ' =>
          ((reg Y Z oy sy oz sz (mapAngle (pairs p hp))).2 Γ' oΓ' (sΓ'.trans sb)).1
    have triples (i j l : active x) : ∃ V, IsOpen V ∧ x.val ∈ V ∧ triple i.val j.val l.val V := by
      obtain ⟨_,_,_,B,_,M,_,_,_,Z',_,T',oB,pB,_,_,_,_,_,_,xd,dm,_,_,_,_,_,_,_,maps,
        _,_,_,_,_,_,_,_,_,_,ht,ha,windows⟩ := (faces i j l).2.1 (test i j l l)
      have gz := (maps p pB _ xd).1
      obtain ⟨B₁,U₁,V₁,o₁,p₁,mi,mj,ou₁,qu₁,su₁,ov₁,qv₁,sv₁,reg₁⟩ := regular i j
      obtain ⟨B₂,U₂,V₂,o₂,p₂,_,ml,ou₂,qu₂,_,ov₂,qv₂,sv₂,reg₂⟩ := regular j l
      obtain ⟨B₃,U₃,V₃,o₃,p₃,_,_,ou₃,qu₃,_,ov₃,qv₃,_,reg₃⟩ := regular i l
      have hi := chart i.val
      have hj := chart j.val
      have hl := chart l.val
      obtain ⟨Γ,Y,Z,W,N',_,_,oΓ,pΓ,_,sub,oY,qY,dY,oZ,qZ,dZ,oW,qW,dW,nm,_,_,hN,_,_,fib⟩ :=
        windows (S i.val ∩ U₁ ∩ U₃) (inter_mem (inter_mem (hi.source.mem_nhds (jq i))
            (ou₁.mem_nhds qu₁)) (ou₃.mem_nhds qu₃))
          (S j.val ∩ V₁ ∩ U₂) (inter_mem (inter_mem (hj.source.mem_nhds (jq j))
            (ov₁.mem_nhds qv₁)) (ou₂.mem_nhds qu₂))
          (S l.val ∩ V₂ ∩ V₃) (inter_mem (inter_mem (hl.source.mem_nhds (jq l))
            (ov₂.mem_nhds qv₂)) (ov₃.mem_nhds qv₃))
      let Λ := z ⁻¹' Γ ∩ (B₁ ∩ B₂ ∩ B₃) ∩ (Ω i.val ∩ Ω j.val ∩ Ω l.val)
      have oΛ : IsOpen Λ :=
        ((oΓ.preimage (continuous_id.prodMk continuous_const)).inter ((o₁.inter o₂).inter o₃)).inter
          ((hi.base.inter hj.base).inter hl.base)
      have pΛ : p ∈ Λ := ⟨⟨pΓ,⟨p₁,p₂⟩,p₃⟩,⟨jp i,jp j⟩,jp l⟩
      have subI : Λ ⊆ Ω i.val := fun _ h => h.2.1.1
      have subJ : Λ ⊆ Ω j.val := fun _ h => h.2.1.2
      have subL : Λ ⊆ Ω l.val := fun _ h => h.2.2
      have ys : Y ⊆ S i.val := fun _ h => (dY h).1.1
      have zs : Z ⊆ S j.val := fun _ h => (dZ h).1.1
      have ws : W ⊆ S l.val := fun _ h => (dW h).1.1
      have yu : Y ⊆ U₁ := fun _ h => (dY h).1.2
      have zv : Z ⊆ V₁ := fun _ h => (dZ h).1.2
      have wv : W ⊆ V₂ := fun _ h => (dW h).1.2
      have law (b) (hb : b ∈ Λ) := fib (z b) hb.1.1
      have ij := reg₁ Λ Y Z (fun _ h => h.1.2.1.1) oY yu oZ zv (fun b hb => (law b hb).1) pΛ
      have jl := reg₂ Λ Z W (fun _ h => h.1.2.1.2) oZ (fun _ h => (dZ h).2) oW wv
        (fun b hb => (law b hb).2.1) pΛ
      have il := reg₃ Λ Y W (fun _ h => h.1.2.2) oY (fun _ h => (dY h).2) oW (fun _ h => (dW h).2)
        (fun b hb => (law b hb).2.2.1) pΛ
      have fst := (calcW (E := P)).2 hi hj oΛ subI subJ oY ys oZ zs ij
      have snd := (calcW (E := P)).2 hj hl oΛ subJ subL oZ zs oW ws jl
      have dir := (calcW (E := P)).2 hi hl oΛ subI subL oY ys oW ws il
      have chain := fst.2.2.2.2 hl subL oW ws jl
      have act (b : P) (hb : b ∈ Λ) := (law b hb).2.2.2.2.1
      have lift := (act p pΛ).lift
      have hcone := cones i N' lift.1 lift.2.1 hN
      have hG : ∀ᶠ y in 𝓝 x.val, ∃ u, old i.val y.1 u = y ∧
          ∀ t : ℂ, t ≠ 0 → G i.val y.1 (ray i.val y.1 u t) ∈ Z' := by
        have a := (edge i.val).fwd
        have hz := (edge i.val).innerSub (eq i)
        have ctx : ContinuousAt (fun w : P × F1PhasePt => G i.val w.1 w.2) (p,ray i.val p (q i) 1) :=
          a.cont.continuousAt ((a.paramOpen.prod a.tgtOpen).mem_nhds ⟨ep i,hz⟩)
        have h₁ : ContinuousAt (fun w : P × H3ModQ => (w.1,ray i.val w.1 w.2 1)) (p,q i) :=
          continuous_fst.continuousAt.prodMk (tests i).2
        have h₂ := (tests i).1 (fun b u => b ∈ Δ i.val ∧ ray i.val b u 1 ∈ D₁ i.val ∧
          G i.val b (ray i.val b u 1) ∈ Z')
          ((h₁.eventually ((a.paramOpen.prod a.tgtOpen).mem_nhds ⟨ep i,hz⟩)).and
            ((ctx.comp (f := fun w : P × H3ModQ => (w.1,ray i.val w.1 w.2 1))
              (x := (p,q i)) h₁).eventually ((act p pΛ).newOpen.mem_nhds gz)) |>.mono
            fun _ h => ⟨h.1.1,h.1.2,h.2⟩)
        filter_upwards [h₂] with y hy
        obtain ⟨u,e,hb,hu,hw⟩ := hy
        refine ⟨u,e,?_⟩
        intro t ht
        have scale : ray i.val y.1 u t =
            ((ray i.val y.1 u 1).1,t • (ray i.val y.1 u 1).2) := by
          refine Prod.ext rfl (funext ?_)
          intro m
          fin_cases m <;> simp [ray,f1ContactToPhase]
        rw [scale,a.homog _ hb _ hu _ ht]
        exact (act p pΛ).newConic _ hw t ht
      obtain ⟨U,ho,hx,hu⟩ := shrink ((base Λ oΛ pΛ).and
        ((angles i Λ Y oΛ pΛ oY qY fst.1).and ((angles j Λ Z oΛ pΛ oZ qZ fst.2.1).and
          ((angles l Λ W oΛ pΛ oW qW snd.2.1).and (hcone.and hG)))))
      let m := fun p v => tr i.val l.val p ((I l.val).isoInv (z p) v)
      let C₀ := assoc i.val j.val l.val
      let left := fun p v => (I i.val).iso (z p) ((Q p).modAct 0 (idx i.val) (C₀ p) (m p v))
      let right := fun p v => (I i.val).iso (z p)
        (h912RechartActV1 (Q p) 0 (idx i.val) (A i.val p) (K i.val p (C₀ p)) (m p v))
      refine ⟨U,ho,hx,Λ,B,Y,Z,W,M,N',T',Z',oΛ,fun _ h => sub h.1.1,oB,oY,oZ,oW,hu,nm.trans dm,
        ha,ht,act,fst.1,fst.2.1,snd.2.1,fst.2.2.1,snd.2.2.1,dir.2.2.1,chain left ?_,chain right ?_⟩
      all_goals
        intro b hb d v hv
        have ii := chartMap (I i.val) (mi hb.1.2.1.1) oY (yu.trans su₁)
        have jj := chartMap (I j.val) (mj hb.1.2.1.1) oZ (zv.trans sv₁)
        have kk := chartMap (I l.val) (ml hb.1.2.1.2) oW (wv.trans sv₂)
        have localJ := F.base.locally_standard (z b)
          (F.base.rootParent_inside (label i.val) ((I i.val).root (mi hb.1.2.1.1)))
        obtain ⟨a,b,_,_,_,_,_,_,_,act⟩ := law b hb
        have an := kk.2.1.1 d v hv
        have mid := (oldMap localJ b).1 d _ an
        have ax := oldMap localJ a
        have via := jj.2.1.1 d _ (jj.1.1 d _ mid)
        have h := ax.2 d _ _ via mid (jj.2.2 d _ mid)
        have e₁ := ii.1.2 d _ _ (ax.1 d _ via) (ax.1 d _ mid) h
        obtain ⟨_,hn,ho,_,hr⟩ := act d _ an
        first
        | exact fun k x hx => (e₁ k x hx).trans
            (ii.1.2 d _ _ hn (fibre_congr hn (fun k x hx => (ho k x hx).symm)) ho k x hx)
        | exact fun k x hx => (e₁ k x hx).trans
            (ii.1.2 d _ _ hn (fibre_congr hn (fun k x hx => (hr k x hx).symm)) hr k x hx)
    have quads (i j l n : active x) : ∃ V, IsOpen V ∧ x.val ∈ V ∧ four i.val j.val l.val n.val V := by
      obtain ⟨_,_,_,B,_,_,_,_,_,_,_,_,_,_,_,_,h₄,_,_,_,_,
        Λ,D,M,_,_,Z,N',oΛ,pΛ,sub,_,_,oD,cD,hd,dm,mh,_,_,_,_,_,hm,_,ha⟩ :=
        (faces i j l).2.2 (label n.val) (q n) ⟨root n,same i n⟩ (test i j l n)
          (edge n.val) (ep n) (eq n)
      obtain ⟨U,ho,hx,hu⟩ := shrink ((base Λ oΛ pΛ).and (cones i D oD cD hd))
      refine ⟨U,ho,hx,Λ,D,Z,N',oΛ,oD,cD,hu,?_,ha⟩
      intro b hb
      refine ⟨dm.trans (mh.trans (h₄ b (sub hb))),?_⟩
      intro u hu
      exact ⟨(hm b hb u hu).1,(hm b hb u hu).2.2⟩
    obtain ⟨V₂,o₂,h₂,t₂⟩ := gather x.val (fun t : active x × active x => pair t.1.val t.2.val)
      (fun t => pairs t.1 t.2)
    obtain ⟨V₃,o₃,h₃,t₃⟩ := gather x.val
      (fun t : active x × active x × active x => triple t.1.val t.2.1.val t.2.2.val)
      (fun t => triples t.1 t.2.1 t.2.2)
    obtain ⟨V₄,o₄,h₄,t₄⟩ := gather x.val
      (fun t : active x × active x × active x × active x => four t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val)
      (fun t => quads t.1 t.2.1 t.2.2.1 t.2.2.2)
    refine ⟨interior (U₀ x) ∩ V₂ ∩ V₃ ∩ V₄,((isOpen_interior.inter o₂).inter o₃).inter o₄,
      ⟨⟨⟨mem_interior_iff_mem_nhds.mpr (h₀ x),h₂⟩,h₃⟩,h₄⟩,
      fun _ h => interior_subset h.1.1.1,?_,?_,?_⟩
    · intro i j
      obtain ⟨V,o,s,h⟩ := t₂ (i,j)
      exact ⟨V,o,fun _ h => s h.1.1.2,h⟩
    · intro i j l
      obtain ⟨V,o,s,h⟩ := t₃ (i,j,l)
      exact ⟨V,o,fun _ h => s h.1.2,h⟩
    · intro i j l n
      obtain ⟨V,o,s,h⟩ := t₄ (i,j,l,n)
      exact ⟨V,o,fun _ h => s h.2,h⟩
  choose U hU using localTests
  obtain ⟨l,W₀,tag,pt,center,hc,hw⟩ :=
    stars (fun x _ _ => U x) (fun x _ _ _ => (hU x).1.mem_nhds (hU x).2.1)
  refine ⟨U,hU,l,W₀,tag,pt,center,hc,?_⟩
  intro b
  obtain ⟨ho,hpt,hs,ht,hd,hp,h⟩ := hw b
  exact ⟨ho,hpt,hs,ht,hd,hp,h 0 Fin.elim0 (fun j => Fin.elim0 j)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
