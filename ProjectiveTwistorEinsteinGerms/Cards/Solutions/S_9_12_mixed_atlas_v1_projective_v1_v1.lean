module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_atlas_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_mark_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_topological_closed_star_without_metric_v1
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_affine_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_action_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_mixed_tags_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology

/-- H.1 and H.4. On a compact part of a fixed hit chart, retain every
original root reading of every model direction in the given model chart.
For each label the full graph of readings is compact and has continuous
projection to the original sky. Finitely many buffered local choices
cover each graph. Each closed star in parameter and model coordinates
has a common center carrying the old readings of all adjacent tags. -/
private def T_9_12_mixed_tags_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {Ω : Set (H1PassiveParameterV1 k)} {R T : ℝ}
    {G A : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ : H1PassiveParameterV1 k × Point → Point}
    {γ : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {center : H1PassiveParameterV1 k} {δ r : ℝ}
    {H : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι × P9Pt}
    {τH : H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι → ℂ},
    HasH1FaithfulSeparatedGermAtV3Projective F →
    Thm912ComplexSkyChartV1 O Ω R T G A φ γ center δ r H τH →
    (∀ s ∈ ball center δ, φ (s,0) = 0) →
    let B := H1PassiveParameterV1 k
    let K := a.retained ×ˢ closedBall (0 : ℂ) Rrad
    let Q := fun s : B => O s.1 s.2
    let J := F.base.rootAtlas
    ∀ (P : GenerationPresentation) (I : K5Chart) (Ki : Set B),
    IsCompact Ki → Ki ⊆ K ∩ ball center δ →
    let X := B × P9Pt
    let Y := X × H3ModQ
    let S := Ki ×ˢ {z : P9Pt | CompactModelSky z}
    let hit := fun x : X => H x.1 (P.physicalChart I) (generationFlatToPhysical x.2)
    let read := fun (c : α) (x : X) (q : H3ModQ) =>
      let j := J.index c
      AtlasInChart (Q x.1).OY (hit x) j ∧
      h912LegCoordV1 (Q x.1) j (q 0,q 1) = atlasCoord (Q x.1).phiY (hit x) j
    let core := fun (c : α) => {y : Y | y.1 ∈ S ∧
      ((y.1.1,0),y.2) ∈ F.base.rootCore c ∧ read c y.1 y.2}
    let old := fun (c : α) (y : Y) =>
      let σ := (Q y.1.1).modPatch (J.index c)
      (y.1.1,skySpinChart σ.1 σ.2 (y.2 0,y.2 1))
    T2Space SkySpinPoint ∧ IsCompact S ∧
    (∀ x ∈ S, ∃ c q, (x,q) ∈ core c) ∧
    (∀ c (x : X) q, ((x.1,0),q) ∈ F.base.rootCore c →
      let σ := (Q x.1).modPatch (J.index c)
      (read c x q ↔ AtlasSame (Q x.1).OY (Q x.1).phiY (hit x)
        ((Q x.1).Q 0 σ.1 σ.2 (q 0,q 1)))) ∧
    (∀ c, IsCompact (core c) ∧ ContinuousOn (old c) (core c) ∧
      IsCompact (old c '' core c) ∧ IsClosed (old c '' core c) ∧
      ∀ x q q', (x,q) ∈ core c → (x,q') ∈ core c → q = q') ∧
    ∀ Good : α → Y → ℝ → Prop,
      (∀ c, ∀ y ∈ core c, ∃ w > 0, Good c y w) →
      ∃ (n : α → ℕ) (z : (Σ c, Fin (n c)) → Y)
        (radius width : (Σ c, Fin (n c)) → ℝ) (margin : ℝ),
        let Tag := Σ c, Fin (n c)
        let L := fun t : Tag => core t.1 ∩ closedBall (z t) (radius t)
        let A := fun t => Prod.fst '' L t
        0 < margin ∧
        (∀ t : Tag, z t ∈ L t ∧ 0 < radius t ∧ radius t + margin ≤ width t ∧
          Good t.1 (z t) (width t) ∧ IsCompact (L t) ∧
          IsCompact (A t) ∧ IsClosed (A t) ∧
          IsCompact (old t.1 '' L t) ∧ IsClosed (old t.1 '' L t)) ∧
        (∀ c, ∀ y ∈ core c, ∃ j, y ∈ ball (z ⟨c,j⟩) (radius ⟨c,j⟩) ∧ y ∈ L ⟨c,j⟩) ∧
        (⋃ t, A t) = S ∧
        ∀ (U : ↥S → Set X) (V : ↥S → Tag → Set X),
          (∀ x, U x ∈ 𝓝 x.val) →
          (∀ x t, x.val ∈ A t → V x t ∈ 𝓝 x.val) →
          ∃ (m : ℕ) (W : Fin m → Set X) (tag : Fin m → Tag) (pt ctr : Fin m → ↥S),
            S ⊆ ⋃ b, W b ∧
            ∀ b, IsOpen (W b) ∧ (pt b).val ∈ W b ∩ A (tag b) ∧
              IsCompact (h4ClosedStar W b) ∧ h4ClosedStar W b ⊆ U (ctr b) ∧
              (∀ t, (h4ClosedStar W b ∩ A t).Nonempty → (ctr b).val ∈ A t) ∧
              (∀ t, (ctr b).val ∈ A t → h4ClosedStar W b ⊆ V (ctr b) t) ∧
              ∀ d, (closure (W b) ∩ closure (W d)).Nonempty →
                (ctr b).val ∈ A (tag d) ∧ closure (W d) ⊆ h4ClosedStar W b
end

-- Proof adapted from S_9_12_mixed_tags_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology
open scoped Matrix

-- Use the spin-chart topology and tagged star construction of
-- S_9_12_quantized_sky_refinement_v1_projective_v1_v1 on a different incidence space.
-- The inversion graph stays closed across the two missing poles.
private theorem closedSpinGraph {Z : Type} [TopologicalSpace Z] (a b : Bool)
    {f g : Z → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z | P1Same a (f z) b (g z)} := by
  by_cases h : a = b
  · simpa [P1Same,h] using isClosed_eq hf hg
  have he : {z | P1Same a (f z) b (g z)} = {z | f z * g z = 1} := by
    ext z
    constructor
    · rintro (⟨h',_⟩ | ⟨_,hn,he⟩)
      · exact (h h').elim
      · change f z * g z = 1
        rw [he,mul_inv_cancel₀ hn]
    · intro he
      change f z * g z = 1 at he
      have hn : f z ≠ 0 := fun hz => zero_ne_one (by simpa only [hz,zero_mul] using he)
      refine Or.inr ⟨h,hn,?_⟩
      calc
        g z = (f z)⁻¹ * (f z * g z) := (inv_mul_cancel_left₀ hn _).symm
        _ = (f z)⁻¹ := by rw [he,mul_one]
  rw [he]
  exact isClosed_eq (hf.mul hg) continuous_const

private theorem skyChartTopology
    (charts : T_4_2_sky_open_presentation) (conv : T_6_3_tr3_p1p1_same_conv) :
    T2Space SkySpinPoint ∧ ∀ a b, IsOpenEmbedding (skySpinChart a b) := by
  obtain ⟨ident,cont,onto,_⟩ := charts
  have op (a b : Bool) : IsOpenMap (skySpinChart a b) := by
    intro U hU c d
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨w,hw,he⟩
    obtain ⟨hconv,hcont,hev⟩ := conv ((ident _ _ _ _ _ _).mp he.symm)
    have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
    filter_upwards [hm,hev] with t ht ht'
    exact ⟨_,ht,((ident _ _ _ _ _ _).mpr ht').symm⟩
  constructor
  · constructor
    intro x y hne
    obtain ⟨a,b,z,rfl⟩ := onto x
    obtain ⟨c,d,w,rfl⟩ := onto y
    let E : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {v | P1P1Same a b v.1 c d v.2}
    have hE : IsClosed E :=
      (closedSpinGraph a c continuous_fst.fst continuous_snd.fst).inter
        (closedSpinGraph b d continuous_fst.snd continuous_snd.snd)
    have hn : (z,w) ∈ Eᶜ := fun h => hne ((ident _ _ _ _ _ _).mpr h)
    obtain ⟨U,V,hu,hz,hv,hw,hsub⟩ := mem_nhds_prod_iff'.mp (hE.isOpen_compl.mem_nhds hn)
    refine ⟨_,_,op a b U hu,op c d V hv,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩,disjoint_left.mpr ?_⟩
    rintro _ ⟨u,hu',rfl⟩ ⟨v,hv',he⟩
    exact hsub (show (u,v) ∈ U ×ˢ V from ⟨hu',hv'⟩) ((ident _ _ _ _ _ _).mp he.symm)
  · intro a b
    refine .of_continuous_injective_isOpenMap (cont a b) ?_ (op a b)
    intro z w he
    obtain ⟨hz,hw⟩ := (ident _ _ _ _ _ _).mp he
    exact Prod.ext (by simpa [P1Same] using hz) (by simpa [P1Same] using hw)

private theorem starContainsNeighbor {X J : Type} [TopologicalSpace X] (V : J → Set X)
    {b d : J} (h : (closure (V b) ∩ closure (V d)).Nonempty) :
    closure (V d) ⊆ h4ClosedStar V b := by
  intro x hx
  exact mem_iUnion.mpr ⟨d, by rw [ite_eq_left h]; exact hx⟩

private theorem starRestrict {X I J : Type} [TopologicalSpace X] (V : J → Set X)
    (f : I → J) (b : I) : h4ClosedStar (V ∘ f) b ⊆ h4ClosedStar V (f b) := by
  classical
  intro x hx
  obtain ⟨d,hd⟩ := mem_iUnion.mp (show x ∈ ⋃ d, if
    (closure ((V ∘ f) b) ∩ closure ((V ∘ f) d)).Nonempty then closure ((V ∘ f) d) else ∅ from hx)
  split at hd
  · exact starContainsNeighbor V (b := f b) (d := f d) (by assumption) hd
  · exact False.elim hd

-- Exclude all inactive tags before taking the closed stars. Keep only
-- pieces meeting K, so each tag can be read at a point of its piece.
private theorem commonTaggedStars
    (stars : T_h_4c2d_topological_closed_star_without_metric_v1)
    {X I : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [Finite I]
    (K : Set X) (A : I → Set X) (P : ↥K → Set X) (R : ↥K → I → Set X)
    (hK : IsCompact K) (ha : ∀ i, IsClosed (A i)) (hc : (⋃ i, A i) = K)
    (hp : ∀ x, P x ∈ 𝓝 x.val) (hr : ∀ x i, x.val ∈ A i → R x i ∈ 𝓝 x.val) :
    ∃ (m : ℕ) (V : Fin m → Set X) (tag : Fin m → I) (pt center : Fin m → ↥K),
      K ⊆ ⋃ b, V b ∧
      ∀ b, IsOpen (V b) ∧ (pt b).val ∈ V b ∩ A (tag b) ∧
        IsCompact (h4ClosedStar V b) ∧ h4ClosedStar V b ⊆ P (center b) ∧
        (∀ t, (h4ClosedStar V b ∩ A t).Nonempty → (center b).val ∈ A t) ∧
        (∀ t, (center b).val ∈ A t → h4ClosedStar V b ⊆ R (center b) t) ∧
        ∀ d, (closure (V b) ∩ closure (V d)).Nonempty →
          (center b).val ∈ A (tag d) ∧ closure (V d) ⊆ h4ClosedStar V b := by
  classical
  let U := fun (x : ↥K) (i : I) => if x.val ∈ A i then interior (R x i) else (A i)ᶜ
  let B := fun x => interior (P x) ∩ ⋂ i, U x i
  have hb (x : ↥K) : IsOpen (B x) ∧ x.val ∈ B x := by
    refine ⟨isOpen_interior.inter (isOpen_iInter_of_finite ?_),
      mem_interior_iff_mem_nhds.mpr (hp x),mem_iInter.mpr ?_⟩
    · intro i
      unfold U
      split
      · exact isOpen_interior
      · exact (ha i).isOpen_compl
    · intro i
      unfold U
      split
      · exact mem_interior_iff_mem_nhds.mpr (hr x i (by assumption))
      · assumption
  obtain ⟨n,W,a,hW,ho,hw⟩ := stars K B hK hb
  let J := {i : Fin n // (K ∩ W i).Nonempty}
  let m := Fintype.card J
  let f : Fin m ≃ J := (Fintype.equivFin J).symm
  let l := fun b => (f b).val
  let V := W ∘ l
  have hpt : ∀ b : Fin m, ∃ (x : ↥K) (t : I), x.val ∈ V b ∩ A t := by
    intro b
    obtain ⟨p,hpK,hpW⟩ := (f b).property
    obtain ⟨t,ht⟩ := mem_iUnion.mp (show p ∈ ⋃ i, A i by rw [hc]; exact hpK)
    exact ⟨⟨p,hpK⟩,t,hpW,ht⟩
  choose pt tag htag using hpt
  refine ⟨m,V,tag,pt,a ∘ l,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hW hx)
    refine mem_iUnion.mpr ⟨f.symm ⟨i,x,hx,hi⟩,?_⟩
    simpa only [V,Function.comp_apply,l,Equiv.apply_symm_apply] using hi
  · intro b
    let x := a (l b)
    have hsub : h4ClosedStar V b ⊆ h4ClosedStar W (l b) := starRestrict W l b
    have hB : h4ClosedStar V b ⊆ B x := hsub.trans (hw _).2
    have hcomp : IsCompact (h4ClosedStar V b) := by
      apply (hw (l b)).1.of_isClosed_subset _ hsub
      unfold h4ClosedStar
      apply isClosed_iUnion_of_finite
      intro d
      split
      · exact isClosed_closure
      · exact isClosed_empty
    have active : ∀ t, (h4ClosedStar V b ∩ A t).Nonempty → x.val ∈ A t := by
      rintro t ⟨p,hs,ht⟩
      by_contra hn
      have hv : p ∈ U x t := mem_iInter.mp (hB hs).2 t
      rw [show U x t = (A t)ᶜ by simp only [U,ite_eq_right hn]] at hv
      exact hv ht
    refine ⟨ho _,htag b,hcomp,fun _ hy => interior_subset (hB hy).1,active,?_,?_⟩
    · intro t ht y hy
      change x.val ∈ A t at ht
      have hv : y ∈ U x t := mem_iInter.mp (hB hy).2 t
      rw [show U x t = interior (R x t) by simp only [U,ite_eq_left ht]] at hv
      exact interior_subset hv
    · intro d hd
      have hcl := starContainsNeighbor V hd
      exact ⟨active (tag d) ⟨(pt d).val,hcl (subset_closure (htag d).1),(htag d).2⟩,hcl⟩

private lemma mixedCoverMinimum {ι : Type} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 < w i) : ∃ b > 0, ∀ i ∈ t, b ≤ w i := by
  by_cases h : t.Nonempty
  · obtain ⟨i,hi,hmin⟩ := t.exists_min_image w h
    exact ⟨w i,hw i hi,hmin⟩
  · exact ⟨1,one_pos,fun i hi => (h ⟨i,hi⟩).elim⟩

private lemma mixedCoverModel (z : P9Pt) (hz : CompactModelSky z) :
    (![0,0,z 2,0,z 4] : P9Pt) = z := by
  have h : z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 := hz.1
  funext j
  fin_cases j
  · exact h.1.symm
  · exact h.2.1.symm
  · rfl
  · exact h.2.2.symm
  · rfl

private lemma mixedCoverCompact : IsCompact {z : P9Pt | CompactModelSky z} := by
  let Z := fun x : ℂ × ℂ => (![0,0,x.1,0,x.2] : P9Pt)
  have hc : Continuous Z := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_fst
    · exact continuous_const
    · exact continuous_snd
  let C := closedBall (0 : ℂ) 1
  have he : {z : P9Pt | CompactModelSky z} = Z '' (C ×ˢ C) := by
    ext z
    constructor
    · intro hz
      change CompactModelSky z at hz
      refine ⟨(z 2,z 4),⟨?_,?_⟩,mixedCoverModel z hz⟩
      · simpa only [C,mem_closedBall,dist_zero_right] using hz.2.1
      · simpa only [C,mem_closedBall,dist_zero_right] using hz.2.2
    · rintro ⟨x,hx,rfl⟩
      change CompactModelSky (Z x)
      refine ⟨⟨rfl,rfl,rfl⟩,?_,?_⟩
      · change ‖x.1‖ ≤ 1
        simpa only [C,mem_closedBall,dist_zero_right] using hx.1
      · change ‖x.2‖ ≤ 1
        simpa only [C,mem_closedBall,dist_zero_right] using hx.2
  rw [he]
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hc

private lemma cal_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma cal_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h12 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h12.1, by rw [← h12.2, h1.2, h2.2]⟩

-- An actual old chart reading is intrinsically the hit point. Both
-- directions here need the original point to be visible in the chart.
private lemma mtReadIff {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    (p q : ι × P9Pt) (j : ι) (hq : AtlasInChart O q j) :
    (AtlasInChart O p j ∧ atlasCoord φ q j = atlasCoord φ p j) ↔ AtlasSame O φ p q := by
  constructor
  · rintro ⟨hp,he⟩
    have hpj : AtlasSame O φ p (j,atlasCoord φ p j) := ⟨hp,rfl⟩
    have hqj : AtlasSame O φ q (j,atlasCoord φ p j) := ⟨hq,he⟩
    exact cal_atlasSame_trans hAt hpj (cal_atlasSame_symm hAt hqj)
  · intro he
    have h := hAt.2.2.2.2.2.2.1 p.1 q.1 j p.2 he.1 (by rw [he.2]; exact hq)
    exact ⟨h.1,(congrArg (φ q.1 j) he.2).symm.trans h.2⟩

-- Unique values defined by local continuous graphs give a continuous
-- function on the retained part, even at its boundary.
private lemma mtGlue {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (D : X → Y → Prop) (y₀ : Y)
    (hu : ∀ x a b, D x a → D x b → a = b)
    (hl : ∀ x ∈ S, ∃ g : X → Y, ContinuousAt g x ∧ ∀ᶠ t in 𝓝 x, t ∈ S → D t (g t)) :
    ∃ f : X → Y, ContinuousOn f S ∧ ∀ x ∈ S, D x (f x) := by
  classical
  have hex (x : X) : ∃ y, x ∈ S → D x y := by
    by_cases hx : x ∈ S
    · obtain ⟨g,_,h⟩ := hl x hx
      exact ⟨g x,h.self_of_nhds⟩
    · exact ⟨y₀,fun h => (hx h).elim⟩
  choose f hf using hex
  refine ⟨f,?_,hf⟩
  intro x hx
  obtain ⟨g,hg,h⟩ := hl x hx
  refine hg.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h] with t ht he
  exact hu t _ _ (hf t ht) (he ht)

-- Compactness in the full graph, before projection, allows a uniform
-- buffer even when labels disappear at the edge of a compact core.
private lemma mtFinite {Y α : Type} [MetricSpace Y] [Fintype α]
    (core : α → Set Y) (hc : ∀ c, IsCompact (core c)) (Good : α → Y → ℝ → Prop)
    (hG : ∀ c, ∀ y ∈ core c, ∃ w > 0, Good c y w) :
    ∃ (n : α → ℕ) (z : (Σ c, Fin (n c)) → Y)
        (radius width : (Σ c, Fin (n c)) → ℝ) (margin : ℝ),
      0 < margin ∧
      (∀ t, z t ∈ core t.1 ∧ 0 < radius t ∧ radius t + margin ≤ width t ∧
        Good t.1 (z t) (width t)) ∧
      ∀ c, ∀ y ∈ core c, ∃ j, y ∈ ball (z ⟨c,j⟩) (radius ⟨c,j⟩) := by
  classical
  have each (c : α) :
      ∃ (n : ℕ) (z : Fin n → Y) (w : Fin n → ℝ),
        (∀ j, z j ∈ core c ∧ 0 < w j ∧ Good c (z j) (w j)) ∧
        ∀ y ∈ core c, ∃ j, y ∈ ball (z j) (w j / 2) := by
    choose d hd hg using (fun x : ↥(core c) => hG c x.val x.property)
    let U := fun x : ↥(core c) => ball x.val (d x / 2)
    obtain ⟨t,ht⟩ := (hc c).elim_finite_subcover U (fun _ => isOpen_ball) (by
      intro y hy
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (half_pos (hd ⟨y,hy⟩))⟩)
    let l := Fintype.card ↥t
    let e : Fin l ≃ ↥t := (Fintype.equivFin ↥t).symm
    let p := fun j => (e j).val
    refine ⟨l,fun j => (p j).val,d ∘ p,fun j => ⟨(p j).property,hd _,hg _⟩,?_⟩
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (ht hy)
    refine ⟨e.symm ⟨x,hx⟩,?_⟩
    simpa only [p,Function.comp_apply,Equiv.apply_symm_apply] using hxy
  choose n z w hj hcov using each
  let W := fun t : Σ c, Fin (n c) => w t.1 t.2
  let radius := fun t => W t / 2
  have hr (t) : 0 < radius t := half_pos ((hj t.1 t.2).2.1)
  obtain ⟨m,hm,hsmall⟩ := mixedCoverMinimum Finset.univ radius (fun t _ => hr t)
  refine ⟨n,fun t => z t.1 t.2,radius,W,m,hm,?_,hcov⟩
  intro t
  exact ⟨(hj t.1 t.2).1,hr t,(add_le_add_right (hsmall t (Finset.mem_univ _)) _).trans
    (le_of_eq (add_halves (W t))),(hj t.1 t.2).2.2⟩

/-- Read the hit as a continuous projective direction using the local
angular charts. The compact root core and the model directions then
form a compact equalizer. Refine it before taking any closed stars. -/
private theorem S_9_12_mixed_tags_v1_projective_v1_v1
    (mark : T_9_12_mixed_mark_v1_projective_v1)
    (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv)
    (stars : T_h_4c2d_topological_closed_star_without_metric_v1) :
    T_9_12_mixed_tags_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω R T G A φ γ center δ r H τH
    hsep hH hφ B K Q J P I Ki hKi hsub X Y S hit read core old
  obtain ⟨haus,emb⟩ := skyChartTopology charts conv
  let : T2Space SkySpinPoint := haus
  have hS : IsCompact S := hKi.prod mixedCoverCompact
  have marks := (mark F hsep hH hφ).2
  have hcov (x : X) (hx : x ∈ S) : ∃ c q, (x,q) ∈ core c := by
    obtain ⟨c,q,hr,_,_,he⟩ := (marks x.1 (hsub hx.1).1 (hsub hx.1).2 P I x.2 hx.2).2.1
    exact ⟨c,q,hx,hr,he⟩
  have hread (c : α) (x : X) (q : H3ModQ) (hr : ((x.1,0),q) ∈ F.base.rootCore c) :
      let σ := (Q x.1).modPatch (J.index c)
      read c x q ↔ AtlasSame (Q x.1).OY (Q x.1).phiY (hit x)
        ((Q x.1).Q 0 σ.1 σ.2 (q 0,q 1)) := by
    intro σ
    have hp := F.base.labelledCore_actual _ _ (F.base.rootCore_actual c hr).1
    have hm := F.base.pointCore_subset hp.1
    have ha : IsHoloAtlas 5 (Q x.1).UY (Q x.1).OY (Q x.1).phiY :=
      (F.base.fibre x.1 (F.base.pointParent_subset hm).1).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hs := F.base.locally_standard (x.1,0) hm
    exact mtReadIff ha (hit x) ((Q x.1).Q 0 σ.1 σ.2 (q 0,q 1)) (J.index c)
      (((hs.2.1 (J.index c) (q 0,q 1) 1).mp hp.2).2)
  refine ⟨haus,hS,hcov,hread,?_⟩
  let graph := fun (x : X) (v : SkySpinPoint) =>
    ∀ b d w, AtlasSame (Q x.1).OY (Q x.1).phiY (hit x) ((Q x.1).Q 0 b d w) ↔
      skySpinChart b d w = v
  have uniq (x : X) (a b : SkySpinPoint) (ha : graph x a) (hb : graph x b) : a = b := by
    obtain ⟨j,l,w,rfl⟩ := charts.2.2.1 a
    exact (hb j l w).mp ((ha j l w).mpr rfl)
  let u := fun x : X => (![x.2 2,x.2 4] : H3ModQ)
  let π := fun x : X => (x.1,u x)
  have hπ : Continuous π := by
    refine continuous_fst.prodMk (continuous_pi ?_)
    intro i
    fin_cases i
    · change Continuous (fun x : X => x.2 2)
      exact (continuous_apply 2).comp continuous_snd
    · change Continuous (fun x : X => x.2 4)
      exact (continuous_apply 4).comp continuous_snd
  have hgerm (x : X) (hx : x ∈ S) :
      ∃ g : X → SkySpinPoint, ContinuousAt g x ∧ ∀ᶠ t in 𝓝 x, t ∈ S → graph t (g t) := by
    have h := marks x.1 (hsub hx.1).1 (hsub hx.1).2 P I x.2 hx.2
    obtain ⟨c,q,_,hX,hV,hr⟩ := h.2.1
    obtain ⟨Δ,W,f,hf⟩ := h.2.2 c q hX hV hr
    let σ := (Q x.1).modPatch (J.index c)
    let g := fun t => skySpinChart σ.1 σ.2 (f (π t) 0,f (π t) 1)
    have hmem : π x ∈ Δ ×ˢ W := ⟨hf.2.1,hf.2.2.2.2.1⟩
    have hfc : ContinuousAt (f ∘ π) x :=
      (hf.2.2.2.2.2.2.2.1 (π x) hmem).continuousAt.comp hπ.continuousAt
    have hc (i : Fin 2) : ContinuousAt (fun t => f (π t) i) x :=
      (continuous_apply i).continuousAt.comp hfc
    refine ⟨g,(charts.2.1 σ.1 σ.2).continuousAt.comp ((hc 0).prodMk (hc 1)),?_⟩
    have hN := hπ.continuousAt.preimage_mem_nhds
      ((hf.1.prod hf.2.2.2.1).mem_nhds hmem)
    filter_upwards [hN] with t ht
    intro htS b d w
    have hpt := hf.2.2.2.2.2.2.2.2.2.2.2.2.2 (π t) ht
    have htest := hpt.2.2.2.2.2.2.2.1 b d w
    change AtlasSame (Q t.1).OY (Q t.1).phiY
      (H t.1 (P.physicalChart I) (generationFlatToPhysical ![0,0,t.2 2,0,t.2 4]))
      ((Q t.1).Q 0 b d w) ↔ P1P1Same b d w σ.1 σ.2 (f (π t) 0,f (π t) 1) at htest
    rw [mixedCoverModel t.2 htS.2] at htest
    exact htest.trans (charts.1 _ _ _ _ _ _).symm
  obtain ⟨sky,hsky,hgraph⟩ := mtGlue S graph (skySpinChart false false (0,0)) uniq hgerm
  let raw := fun c => {y : Y | y.1 ∈ S ∧ ((y.1.1,0),y.2) ∈ F.base.rootCore c}
  let view := fun y : Y => (y.1.1,sky y.1)
  have hraw (c : α) : IsCompact (raw c) := by
    have hc := F.base.rootCore_compact c
    have hp : Continuous (fun y : Y => ((y.1.1,(0 : MPt)),y.2)) :=
      (continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd
    refine (hS.prod (hc.image continuous_snd)).of_isClosed_subset
      ((hS.isClosed.preimage continuous_fst).inter (hc.isClosed.preimage hp)) ?_
    intro y hy
    exact ⟨hy.1,((y.1.1,0),y.2),hy.2,rfl⟩
  have hold (c : α) : ContinuousOn (old c) (raw c) := by
    intro y hy
    let j := J.index c
    let σ := (Q y.1.1).modPatch j
    let e := fun t : Y => (t.1.1,skySpinChart σ.1 σ.2 (t.2 0,t.2 1))
    have he : Continuous e := continuous_fst.fst.prodMk ((charts.2.1 σ.1 σ.2).comp
      (((continuous_apply 0).comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_snd)))
    have hp : Continuous (fun t : Y => (t.1.1,(0 : MPt))) :=
      continuous_fst.fst.prodMk continuous_const
    have hpatch : ∀ᶠ t : Y in 𝓝 y, (Q t.1.1).modPatch j = σ :=
      hp.continuousAt.eventually
        (F.modPatch_locally_constant c (y.1.1,0) (F.base.rootCore_actual c hy.2).2.1)
    suffices old c =ᶠ[𝓝 y] e from (he.continuousAt.congr_of_eventuallyEq this).continuousWithinAt
    filter_upwards [hpatch] with t ht
    change (t.1.1,skySpinChart ((Q t.1.1).modPatch j).1 ((Q t.1.1).modPatch j).2
      (t.2 0,t.2 1)) = e t
    rw [ht]
  have eq (c : α) (y : Y) (hy : y ∈ raw c) : read c y.1 y.2 ↔ old c y = view y := by
    let σ := (Q y.1.1).modPatch (J.index c)
    have h := (hread c y.1 y.2 hy.2).trans (hgraph y.1 hy.1 σ.1 σ.2 (y.2 0,y.2 1))
    exact h.trans ⟨fun eh => Prod.ext rfl eh,fun eh => congrArg Prod.snd eh⟩
  have hcore (c : α) : IsCompact (core c) := by
    have hv : ContinuousOn view (raw c) := continuous_fst.fst.continuousOn.prodMk
      (hsky.comp continuous_fst.continuousOn (fun _ hy => hy.1))
    have hset : core c = {y ∈ raw c | old c y = view y} := by
      ext y
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,(eq c y ⟨h.1,h.2.1⟩).mp h.2.2⟩,
        fun h => ⟨h.1.1,h.1.2,(eq c y h.1).mpr h.2⟩⟩
    rw [hset]
    exact (hraw c).of_isClosed_subset ((hraw c).isClosed.isClosed_eq (hold c) hv)
      (fun _ hy => hy.1)
  have hold' (c : α) : ContinuousOn (old c) (core c) :=
    (hold c).mono (fun _ hy => ⟨hy.1,hy.2.1⟩)
  constructor
  · intro c
    have hc := (hcore c).image_of_continuousOn (hold' c)
    refine ⟨hcore c,hold' c,hc,hc.isClosed,?_⟩
    intro x q q' hq hq'
    have he : old c (x,q) = old c (x,q') :=
      ((eq c (x,q) ⟨hq.1,hq.2.1⟩).mp hq.2.2).trans
        ((eq c (x,q') ⟨hq'.1,hq'.2.1⟩).mp hq'.2.2).symm
    let σ := (Q x.1).modPatch (J.index c)
    have hpair : (q 0,q 1) = (q' 0,q' 1) := (emb σ.1 σ.2).injective (congrArg Prod.snd he)
    funext i
    fin_cases i
    · exact congrArg Prod.fst hpair
    · exact congrArg Prod.snd hpair
  intro Good hG
  obtain ⟨n,z,radius,width,margin,hm,hz,hcover⟩ := mtFinite core hcore Good hG
  refine ⟨n,z,radius,width,margin,?_⟩
  intro Tag L₀ A₀
  have hL (t : Tag) : IsCompact (L₀ t) := (hcore t.1).inter_right isClosed_closedBall
  have hA (t : Tag) : IsCompact (A₀ t) := (hL t).image continuous_fst
  have hfull (c : α) (y : Y) (hy : y ∈ core c) :
      ∃ j, y ∈ ball (z ⟨c,j⟩) (radius ⟨c,j⟩) ∧ y ∈ L₀ ⟨c,j⟩ := by
    obtain ⟨j,hj⟩ := hcover c y hy
    exact ⟨j,hj,hy,ball_subset_closedBall hj⟩
  have hunion : (⋃ t, A₀ t) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact hy.1.1
    · intro hx
      obtain ⟨c,q,hq⟩ := hcov x hx
      obtain ⟨j,_,hj⟩ := hfull c (x,q) hq
      exact mem_iUnion.mpr ⟨⟨c,j⟩,(x,q),hj,rfl⟩
  refine ⟨hm,?_,hfull,hunion,?_⟩
  · intro t
    have h := hz t
    have ho := (hL t).image_of_continuousOn ((hold' t.1).mono inter_subset_left)
    exact ⟨⟨h.1,mem_closedBall_self h.2.1.le⟩,h.2.1,h.2.2.1,h.2.2.2,hL t,hA t,
      (hA t).isClosed,ho,ho.isClosed⟩
  · intro U' V' hu hv
    exact commonTaggedStars stars S A₀ U' V' hS (fun t => (hA t).isClosed) hunion hu hv


end ProjectiveStep0
end

-- Proof adapted from S_9_12_mixed_atlas_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 5500
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

private lemma mixedAtlasModel (z : P9Pt) (hz : CompactModelSky z) :
    (![0,0,z 2,0,z 4] : P9Pt) = z := by
  have h : z 0 = 0 ∧ z 1 = 0 ∧ z 3 = 0 := hz.1
  funext j
  fin_cases j
  · exact h.1.symm
  · exact h.2.1.symm
  · rfl
  · exact h.2.2.symm
  · rfl

-- The angular projection depends on z. The new angular read depends on
-- both s and this projection. Take one width for all three open tests.
private lemma mixedAtlasBox {A : Type} [MetricSpace A]
    {s₀ : A} {z₀ : P9Pt} {η : ℝ} {Δ Γ V : Set A} {U Y : Set H3ModQ}
    {u : P9Pt → H3ModQ} {q : A × H3ModQ → H3ModQ}
    (hη : 0 < η) (hd : Δ ∈ 𝓝 s₀) (hg : Γ ∈ 𝓝 s₀) (hv : V ∈ 𝓝 s₀)
    (hu : U ∈ 𝓝 (u z₀)) (hy : Y ∈ 𝓝 (q (s₀,u z₀)))
    (cu : Continuous u) (cq : ContinuousAt q (s₀,u z₀)) :
    ∃ width > 0, width ≤ η ∧ ball s₀ width ⊆ Δ ∧ MapsTo u (ball z₀ width) U ∧
      ball s₀ width ⊆ V ∧ ball s₀ width ⊆ Γ ∧
      ∀ s ∈ ball s₀ width, ∀ z ∈ ball z₀ width, q (s,u z) ∈ Y := by
  let R := fun x : A × P9Pt => (x.1,u x.2)
  have cR : Continuous R := continuous_fst.prodMk (cu.comp continuous_snd)
  have box : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀),
      x.1 ∈ Δ ∧ x.1 ∈ Γ ∧ x.1 ∈ V ∧ u x.2 ∈ U ∧ q (R x) ∈ Y := by
    have hs : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀), x.1 ∈ Δ ∩ (Γ ∩ V) :=
      continuousAt_fst.preimage_mem_nhds (inter_mem hd (inter_mem hg hv))
    have hz : ∀ᶠ x : A × P9Pt in 𝓝 (s₀,z₀), u x.2 ∈ U :=
      (cu.comp continuous_snd).continuousAt.preimage_mem_nhds hu
    have hpre : q ⁻¹' Y ∈ 𝓝 (R (s₀,z₀)) := cq.preimage_mem_nhds hy
    have hq : R ⁻¹' (q ⁻¹' Y) ∈ 𝓝 (s₀,z₀) :=
      (show ContinuousAt R (s₀,z₀) from cR.continuousAt).preimage_mem_nhds hpre
    filter_upwards [hs,hz,hq] with x a b c
    exact ⟨a.1,a.2.1,a.2.2,b,c⟩
  obtain ⟨r,hr,hbox⟩ := Metric.eventually_nhds_iff.mp box
  let w := min η r
  have hw : 0 < w := lt_min hη hr
  have good (s) (hs : s ∈ ball s₀ w) (z) (hz : z ∈ ball z₀ w) :=
    hbox (y := (s,z)) (by
      rw [Prod.dist_eq]
      exact (max_lt (mem_ball.mp hs) (mem_ball.mp hz)).trans_le (min_le_right _ _))
  refine ⟨w,hw,min_le_left _ _,fun s hs => (good s hs _ (mem_ball_self hw)).1,
    fun z hz => (good _ (mem_ball_self hw) z hz).2.2.2.1,
    fun s hs => (good s hs _ (mem_ball_self hw)).2.2.1,
    fun s hs => (good s hs _ (mem_ball_self hw)).2.1,?_⟩
  exact fun s hs z hz => (good s hs z hz).2.2.2.2

/-- The core gives the domains for the specified reading. Extend just
that reading, localize its inverse at height one and take the moving
module of the same root. Refine only after the additional local test,
retaining the original witness width as well as the reduced width. -/
private theorem S_9_12_mixed_atlas_v1_projective_v1_v1 (mark : T_9_12_mixed_mark_v1_projective_v1)
    (parent : T_9_12_mixed_affine_parent_v1) (action : T_9_12_mixed_action_v1_projective_v1)
    (tags : T_9_12_mixed_tags_v1_projective_v1) : T_9_12_mixed_atlas_v1_projective_v1 := by
  classical
  intro k ι V₁ E₁ U₁ C₁ α β _ _ _ _ _ _ _ a Tin Rrad D₁ L₁ O sites F
    Ω R T G A E₀ φ γ center δ r H τH hsep hits hφ frame
    m P a_gen W B ℓ ℓMax K' Cc Tb Tin' e
    ha hP hw hW hB Param K Q J₀ p D S Y E ψ agrees ready₀ domain hdom hK hready
    I Ki hKi hsub Base Reading Sky hit read core old u model patch
  have htags := tags F hsep hits hφ P I Ki hKi hsub
  have cu : Continuous u := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_apply 2
    · exact continuous_apply 4
  have localPatch : ∀ c, ∀ y ∈ core c, ∃ w > 0, patch c y w := by
    rintro a₁ ⟨⟨s₀,z₀⟩,q₀⟩ hcore
    have hs₀ : s₀ ∈ K := (hsub hcore.1.1).1
    have hc : s₀ ∈ ball center δ := (hsub hcore.1.1).2
    have hz₀ : CompactModelSky z₀ := hcore.1.2
    have hmarks := (mark F hsep hits hφ).2 s₀ hs₀ hc P I z₀ hz₀
    let j := J₀.index a₁
    have hXV := (F.base.rootCore_actual a₁ hcore.2.1).2
    have hr := hcore.2.2
    obtain ⟨Δ₀,V₀,angle,hangle⟩ := hmarks.2.2 a₁ q₀ hXV.1 hXV.2 hr
    have hdom₀ : p ⁻¹' domain ∈ 𝓝 s₀ := by
      have hp : p s₀ ∈ domain := hK (show e (p s₀) ∈ K by rwa [show e (p s₀) = s₀ from e.apply_symm_apply _])
      exact e.symm.continuous.continuousAt.preimage_mem_nhds (hdom.mem_nhds hp)
    have hparent := parent ha hP hw hW hB hits e s₀ (by
      filter_upwards [hdom₀,isOpen_ball.mem_nhds hc] with s hs hb
      have h := hready (p s) hs
      rw [show e (p s) = s from e.apply_symm_apply _] at h
      have tail := h.2.2.2.2
      exact ⟨h.1,hb,h.2.1,h.2.2.1,h.2.2.2.1,tail.1,
        tail.2.1.trans (frame s hb).symm,tail.2.2⟩) I z₀ hz₀ j hr.1
    obtain ⟨ρ,g,h⟩ := hparent
    have hf := h.2.2.2.2.2.2.1
    have hm := h.2.2.2.2.2.2.2.2.1
    obtain ⟨Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hedge⟩ := h.2.2.2.2.2.2.2.2.2
    have hg := hedge.1
    obtain ⟨η,ε,t,ht⟩ := hedge.2
    let M := fun s => storedMoser (Y s) I false
    let σ := P.physicalChart I
    let U := fun s z => H s σ (M s z)
    let f := fun s z => atlasCoord (D s).phi (U s z) j
    let c := fun s z => p81ContactForm (f s z) (fderiv ℂ (f s) z (Pi.single 0 1))
    let F₁ := fun s => f1ContactSymplect (f s) (c s)
    let J := fun s => f1ContactSymplect (g s) (fun w => (c s (g s w))⁻¹)
    let x := fun s z => f1ContactToPhase z (c s z)
    let y := fun s z => f1ContactToPhase (f s z) 1
    let ray := fun s (q : H3ModQ) => h912LegCoordV1 (Q s) j (q 0,q 1)
    let x₀ := f1ContactToPhase (ray s₀ q₀) 1
    have hη := ht.1
    have hn := ht.2.2.2.1
    have hηa : η ≤ a₀ := ht.2.1.trans ht.2.2.1
    have hηρ := hηa.trans hg.2.2.2.2.1
    have graph (s) (hs : s ∈ ball s₀ η) (z) (hz : z ∈ ball z₀ η) :
        x s z ∈ W' ∧ F₁ s (x s z) = y s z ∧ y s z ∈ V ∧ J s (y s z) = x s z := by
      have hc : c s z ≠ 0 :=
        (hf s (hg.2.2.1 (hn hs)) z (ball_subset_ball hηρ hz)).2.2.1
      have hray := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s (hn hs) z
        (ball_subset_ball hηa hz)
      have hx := hray.2 (c s z) hc
      have hy : f1ContactToPhase (f s z) ((c s z)⁻¹ * c s z) = y s z :=
        congrArg (f1ContactToPhase (f s z)) (inv_mul_cancel₀ hc)
      exact ⟨hx.1,hx.2.1.trans hy,hy ▸ hx.2.2.1,
        (congrArg (J s) hy.symm).trans hx.2.2.2.1⟩
    have h₀ := graph s₀ (mem_ball_self hη) z₀ (mem_ball_self hη)
    have hcenter : ray s₀ q₀ = f s₀ z₀ := by
      have he := (hm s₀ (mem_ball_self h.1) z₀ (mem_ball_self h.1) hz₀).2.1
      change ray s₀ q₀ = atlasCoord (D s₀).phi (H s₀ σ (M s₀ z₀)) j
      rw [show M s₀ z₀ = generationFlatToPhysical z₀ from he]
      exact hr.2
    have hx₀ : F₁ s₀ (x s₀ z₀) = x₀ :=
      h₀.2.1.trans (congrArg (fun z => f1ContactToPhase z 1) hcenter.symm)
    have hrev := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s₀ (hn (mem_ball_self hη)) (x s₀ z₀) h₀.1
    obtain ⟨Δᵣ,Dᵣ,hD⟩ := hrev.2.2
    have hxD : x₀ ∈ Dᵣ := hx₀ ▸ hD.2.2.2.2.2.1
    have edge := hD.2.2.2.2.2.2.2.2
    have hxW := edge.innerMaps s₀ hD.2.1 hxD
    obtain ⟨B₀,U₀,chart,hchart⟩ := action F a₁ s₀ q₀ hs₀ hXV.1 hXV.2
    obtain ⟨Γ,rₘ,zₘ,hₘ,Mₘ,Nₘ,hact⟩ := hchart.2.2.2.2.2.2.2 edge hD.2.1 hxD
      Δ₀ (ball q₀ 1) V Tgt hangle.1 hangle.2.1 isOpen_ball (mem_ball_self one_pos)
      edge.fwd.tgtOpen edge.fwd.tgtConic (edge.innerSub hxD)
      edge.fwd.srcOpen edge.fwd.srcConic (edge.revSub hxW)
    have hq := hangle.2.2.2.2.2.2
    have hu := hangle.2.2.2
    have hy : ball q₀ rₘ ∈ 𝓝 (angle (s₀,u z₀)) := by
      rw [show angle (s₀,u z₀) = q₀ from hq.1]
      exact ball_mem_nhds _ hact.2.2.2.2.2.1
    have hqa : ContinuousAt angle (s₀,u z₀) :=
      (hq.2.1 _ ⟨hangle.2.1,hu.2.1⟩).continuousAt
    obtain ⟨width,hwidth,hη',hd,hu',hp,hΓ,hq'⟩ := mixedAtlasBox hη
      (hangle.1.mem_nhds hangle.2.1) (hact.1.mem_nhds hact.2.1) hdom₀
      (hu.1.mem_nhds hu.2.1) hy cu hqa
    refine ⟨width,hwidth,hcore.2.1,hXV.1,hXV.2,hr.1,hr.2,
      Δ₀,V₀,angle,hangle,ρ,g,⟨h.1,?_,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,hf,
        h.2.2.2.2.2.2.2.1,hm⟩,Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hg,η,ε,t,ht,
      Δᵣ,Dᵣ,hD.1,hD.2.1,hD.2.2.1,hD.2.2.2.1,hD.2.2.2.2.1,hxD,
      hD.2.2.2.2.2.2.1,hD.2.2.2.2.2.2.2.1,edge,
      B₀,U₀,chart,hchart.1,hchart.2.1,hchart.2.2.1,hchart.2.2.2.1,hchart.2.2.2.2.1,
      hchart.2.2.2.2.2.1,hchart.2.2.2.2.2.2.1,Γ,rₘ,zₘ,hₘ,Mₘ,Nₘ,hact,hη',hd,hu',
      fun _ hs => hp hs,hΓ,hq',?_⟩
    · intro s hs
      have hs' := h.2.1 s hs
      have hb := hs'.2.1
      have tail := hs'.2.2.2.2.2
      exact ⟨⟨hs'.1,hs'.2.2.1,hs'.2.2.2.1,hs'.2.2.2.2.1,tail.1,
        tail.2.1.trans (frame s hb),tail.2.2⟩,hb⟩
    intro s hs z hz hz' r x' y'
    have hsz := hangle.2.2.2.2.2.2.2.2.2.2.2.2.2 (s,u z) ⟨hd hs,hu' hz⟩
    have hs' := ball_subset_ball hη' hs
    have hz₁ := ball_subset_ball hη' hz
    have hz₂ := (hm s (hg.2.2.1 (hn hs')) z (ball_subset_ball hηρ hz₁) hz').2.1
    have hcoord : h912LegCoordV1 (Q s) j (r 0,r 1) = f s z := by
      refine hsz.2.2.2.2.2.2.1.trans ?_
      have he : model (u z) = z := mixedAtlasModel z hz'
      change atlasCoord (Q s).phiY (H s σ (generationFlatToPhysical (model (u z)))) j =
        atlasCoord (Q s).phiY (H s σ (M s z)) j
      rw [he,show M s z = generationFlatToPhysical z from hz₂]
    have hp' := graph s hs' z hz₁
    have hfull := hact.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      s (hΓ hs) r (hq' s hs z hz) 1 one_ne_zero
    have he : f1ContactToPhase (ray s r) 1 = y s z :=
      congrArg (fun z => f1ContactToPhase z 1) hcoord
    have hyM : y s z ∈ Mₘ := he ▸ hfull.1
    have hxN : x s z ∈ Nₘ := ((congrArg (J s) he).trans hp'.2.2.2) ▸ hfull.2.1
    refine ⟨hn hs',hsz.1,hsz.2.1,hcoord,hp'.1,hp'.2.1,hp'.2.2.1,hp'.2.2.2,hyM,hxN,?_⟩
    intro old hold
    have ho := hsz.2.2.2.2.2.2.2.2.2.2.2.2.2 old hold
    refine ⟨ho.2.1,ho.2.2.1,?_⟩
    intro f₀
    have hleg : f₀ = f s z := by
      change h912LegCoordV1 (Q s) (old.atlas.index a₁) (r 0,r 1) = _
      rw [ho.1]
      exact hcoord
    exact ⟨hleg,hp'.2.1.trans (congrArg (fun z => f1ContactToPhase z 1) hleg.symm)⟩
  refine ⟨localPatch,htags.1,htags.2.1,htags.2.2.1,htags.2.2.2.1,htags.2.2.2.2.1,?_⟩
  intro Good hGood
  apply htags.2.2.2.2.2 (fun c y v => Good c y v ∧ ∃ w ≥ v, patch c y w)
  intro c y hy
  obtain ⟨w,hw,hpatch⟩ := localPatch c y hy
  obtain ⟨v,hv,hle,hgood⟩ := hGood c y hy w hw hpatch
  exact ⟨v,hv,hgood,w,hle,hpatch⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_mixed_atlas_v1_projective_v1_v1
    (arg0 : T_9_12_mixed_mark_v1_projective_v1)
    (arg1 : T_4_2_sky_open_presentation)
    (arg2 : T_6_3_tr3_p1p1_same_conv)
    (arg3 : T_h_4c2d_topological_closed_star_without_metric_v1)
    (arg4 : T_9_12_mixed_affine_parent_v1)
    (arg5 : T_9_12_mixed_action_v1_projective_v1) :
    T_9_12_mixed_atlas_v1_projective_v1 := by
  have aux0 : T_9_12_mixed_tags_v1_projective_v1 := @ProjectiveStep0.S_9_12_mixed_tags_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3)
  exact @ProjectiveStep1.S_9_12_mixed_atlas_v1_projective_v1_v1 (@arg0) (@arg4) (@arg5) (@aux0)

end ProjectiveTwistorEinsteinGerms.Cards
end
