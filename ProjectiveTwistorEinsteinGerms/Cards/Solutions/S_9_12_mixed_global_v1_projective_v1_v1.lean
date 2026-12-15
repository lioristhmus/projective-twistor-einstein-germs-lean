module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_global_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_topological_closed_star_without_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_enriched_atlas_v1_projective_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_mixed_stars_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology

/-- H.1 and H.4. Bring all hit and model charts back to the same original
sky over the retained parameters. Each hit chart still sees every prescribed
original root there. Keep every tagged compact core, with one common buffer.
The closed stars use a single original center for all incident tags. On
each star the prescribed neighborhoods may constrain every lift of that
center, even if more than one model direction reads the same old angle. -/
private def T_9_12_mixed_stars_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {Λ : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D Λ O sites)
    (P : GenerationPresentation) {m : ℕ}
    (H : Fin m → H1PassiveParameterV1 k → Bool × Bool → P9Pt → ι × P9Pt)
    (Ki : Fin m → Set (H1PassiveParameterV1 k)),
    let B := H1PassiveParameterV1 k
    let K := a.retained ×ˢ closedBall (0 : ℂ) Rrad
    let Q := fun s : B => O s.1 s.2
    let J := F.base.rootAtlas
    let X := B × SkySpinPoint
    let Y := (B × P9Pt) × H3ModQ
    let Sky : Set X := K ×ˢ univ
    let model := fun i => Ki i ×ˢ {z : P9Pt | CompactModelSky z}
    let hit := fun i I (x : B × P9Pt) => H i x.1 (P.physicalChart I) (generationFlatToPhysical x.2)
    let read := fun i I c (x : B × P9Pt) (q : H3ModQ) =>
      let j := J.index c
      AtlasInChart (Q x.1).OY (hit i I x) j ∧
      h912LegCoordV1 (Q x.1) j (q 0,q 1) = atlasCoord (Q x.1).phiY (hit i I x) j
    let core := fun i I c => {y : Y | y.1 ∈ model i ∧
      ((y.1.1,0),y.2) ∈ F.base.rootCore c ∧ read i I c y.1 y.2}
    let patch := fun c s => (Q s).modPatch (J.index c)
    let old := fun c (y : Y) =>
      let σ := patch c y.1.1
      (y.1.1,skySpinChart σ.1 σ.2 (y.2 0,y.2 1))
    K ⊆ ⋃ i, Ki i → (∀ i, Ki i ⊆ K) →
    (∀ i, ∀ s ∈ Ki i, ∀ a b w, ∃ I z, CompactModelSky z ∧
      AtlasSame (Q s).OY (Q s).phiY (hit i I (s,z)) ((Q s).Q 0 a b w)) →
    (∀ i I, ∀ x ∈ model i, ∃ c q, (x,q) ∈ core i I c) →
    (∀ i I c (x : B × P9Pt) q, ((x.1,0),q) ∈ F.base.rootCore c →
      let σ := patch c x.1
      read i I c x q ↔ AtlasSame (Q x.1).OY (Q x.1).phiY (hit i I x)
        ((Q x.1).Q 0 σ.1 σ.2 (q 0,q 1))) →
    ∀ (n : Fin m → K5Chart → α → ℕ) (margin : Fin m → K5Chart → ℝ),
    let LocalTag := fun i I => Σ c, Fin (n i I c)
    let Tag := Σ i, Σ I, LocalTag i I
    ∀ (z : ∀ i I, LocalTag i I → Y) (radius width : ∀ i I, LocalTag i I → ℝ),
    let ctr := fun t : Tag => z t.1 t.2.1 t.2.2
    let r := fun t : Tag => radius t.1 t.2.1 t.2.2
    let w := fun t : Tag => width t.1 t.2.1 t.2.2
    let label := fun t : Tag => t.2.2.1
    let L := fun t : Tag => core t.1 t.2.1 (label t) ∩ closedBall (ctr t) (r t)
    let e := fun t => old (label t)
    let A := fun t => e t '' L t
    (∀ i I, 0 < margin i I) →
    (∀ t, ctr t ∈ L t ∧ 0 < r t ∧ r t + margin t.1 t.2.1 ≤ w t ∧ IsCompact (L t)) →
    (∀ i I c, ∀ y ∈ core i I c, ∃ j, y ∈ L ⟨i,I,c,j⟩) →
    T2Space SkySpinPoint ∧ IsCompact Sky ∧
    (∃ μ > 0, (∀ i I, μ ≤ margin i I) ∧
      ∀ t, ctr t ∈ L t ∧ 0 < r t ∧ r t + μ ≤ w t ∧
        ∀ y ∈ L t, ball y μ ⊆ ball (ctr t) (w t)) ∧
    (∀ t, IsCompact (L t) ∧ ContinuousOn (e t) (L t) ∧ IsCompact (A t) ∧ IsClosed (A t) ∧
      ∀ y ∈ L t, y.1 ∈ model t.1 ∧ ((y.1.1,0),y.2) ∈ F.base.rootCore (label t) ∧
        read t.1 t.2.1 (label t) y.1 y.2) ∧
    (∀ i I, ∀ x ∈ model i, ∃ c j q, (x,q) ∈ L ⟨i,I,c,j⟩) ∧
    (∀ i, ∀ s ∈ Ki i, ∀ c q, ((s,0),q) ∈ F.base.rootCore c →
      ∃ I j z, ((s,z),q) ∈ L ⟨i,I,c,j⟩) ∧
    (∀ i, ∀ s ∈ Ki i, ∀ a b v, ∃ I c j z q,
      ((s,z),q) ∈ L ⟨i,I,c,j⟩ ∧
      P1P1Same a b v (patch c s).1 (patch c s).2 (q 0,q 1) ∧
      old c ((s,z),q) = (s,skySpinChart a b v)) ∧
    (∀ c d (y v : Y), old c y = old d v ↔ y.1.1 = v.1.1 ∧
      P1P1Same (patch c y.1.1).1 (patch c y.1.1).2 (y.2 0,y.2 1)
        (patch d v.1.1).1 (patch d v.1.1).2 (v.2 0,v.2 1)) ∧
    (⋃ t, A t) = Sky ∧
    ∀ (U : ↥Sky → Set X) (V : ↥Sky → Tag → Set X) (G : ↥Sky → Tag → Set Y),
      (∀ x, U x ∈ 𝓝 x.val) →
      (∀ x t, x.val ∈ A t → V x t ∈ 𝓝 x.val) →
      (∀ x t, ∀ y ∈ L t, e t y = x.val → G x t ∈ 𝓝 y) →
      ∃ (l : ℕ) (W : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W b ∧
        ∀ b, IsOpen (W b) ∧ (pt b).val ∈ W b ∩ A (tag b) ∧
          IsCompact (h4ClosedStar W b) ∧ h4ClosedStar W b ⊆ U (center b) ∧
          (∀ t, (h4ClosedStar W b ∩ A t).Nonempty → (center b).val ∈ A t) ∧
          (∀ t, (center b).val ∈ A t → h4ClosedStar W b ⊆ V (center b) t) ∧
          (∀ t, ∀ y ∈ L t, e t y ∈ h4ClosedStar W b → y ∈ G (center b) t) ∧
          ∀ d, (closure (W b) ∩ closure (W d)).Nonempty →
            (center b).val ∈ A (tag d) ∧ closure (W d) ⊆ h4ClosedStar W b
end

-- Proof adapted from S_9_12_mixed_stars_v1_v1.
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

private theorem mixedCoverMinimum {ι : Type} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 < w i) : ∃ b > 0, ∀ i ∈ t, b ≤ w i := by
  by_cases h : t.Nonempty
  · obtain ⟨i,hi,hmin⟩ := t.exists_min_image w h
    exact ⟨w i,hw i hi,hmin⟩
  · exact ⟨1,one_pos,fun i hi => (h ⟨i,hi⟩).elim⟩

-- A closed core can have many lifts of a single old point. Remove
-- the image of the bad part of the core before shrinking in the sky.
private theorem liftNeighborhood {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] (L : Set Y) (e : Y → X) (G : Set Y) (x : X)
    (hc : IsCompact L) (he : ContinuousOn e L)
    (hg : ∀ y ∈ L, e y = x → G ∈ 𝓝 y) :
    (e '' (L ∩ (interior G)ᶜ))ᶜ ∈ 𝓝 x := by
  have hbad : IsCompact (L ∩ (interior G)ᶜ) := hc.inter_right isOpen_interior.isClosed_compl
  apply (hbad.image_of_continuousOn (he.mono inter_subset_left)).isClosed.isOpen_compl.mem_nhds
  rintro ⟨y,⟨hy,hout⟩,hyx⟩
  exact hout (mem_interior_iff_mem_nhds.mpr (hg y hy hyx))

-- Shrink once in X. This controls all the preimages in the compact
-- cores, without a choice of a single-valued inverse for a hit.
private theorem liftedStars
    (stars : T_h_4c2d_topological_closed_star_without_metric_v1)
    {X Y I : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [Finite I]
    (K : Set X) (L : I → Set Y) (e : I → Y → X)
    (hc : IsCompact K) (hl : ∀ t, IsCompact (L t)) (he : ∀ t, ContinuousOn (e t) (L t))
    (hall : (⋃ t, e t '' L t) = K)
    (U : ↥K → Set X) (V : ↥K → I → Set X) (G : ↥K → I → Set Y)
    (hu : ∀ x, U x ∈ 𝓝 x.val)
    (hv : ∀ x t, x.val ∈ e t '' L t → V x t ∈ 𝓝 x.val)
    (hg : ∀ x t, ∀ y ∈ L t, e t y = x.val → G x t ∈ 𝓝 y) :
    ∃ (l : ℕ) (W : Fin l → Set X) (tag : Fin l → I) (pt center : Fin l → ↥K),
      K ⊆ ⋃ b, W b ∧
      ∀ b, IsOpen (W b) ∧ (pt b).val ∈ W b ∩ (e (tag b) '' L (tag b)) ∧
        IsCompact (h4ClosedStar W b) ∧ h4ClosedStar W b ⊆ U (center b) ∧
        (∀ t, (h4ClosedStar W b ∩ (e t '' L t)).Nonempty → (center b).val ∈ e t '' L t) ∧
        (∀ t, (center b).val ∈ e t '' L t → h4ClosedStar W b ⊆ V (center b) t) ∧
        (∀ t, ∀ y ∈ L t, e t y ∈ h4ClosedStar W b → y ∈ G (center b) t) ∧
        ∀ d, (closure (W b) ∩ closure (W d)).Nonempty →
          (center b).val ∈ e (tag d) '' L (tag d) ∧ closure (W d) ⊆ h4ClosedStar W b := by
  let A := fun t => e t '' L t
  let R := fun (x : ↥K) t => V x t ∩ (e t '' (L t ∩ (interior (G x t))ᶜ))ᶜ
  have hr (x : ↥K) (t : I) (ht : x.val ∈ A t) : R x t ∈ 𝓝 x.val :=
    inter_mem (hv x t ht) (liftNeighborhood _ _ _ _ (hl t) (he t) (hg x t))
  have ha (t : I) : IsClosed (A t) := ((hl t).image_of_continuousOn (he t)).isClosed
  obtain ⟨l,W,tag,pt,center,hw,hb⟩ := commonTaggedStars stars K A U R hc ha hall hu hr
  refine ⟨l,W,tag,pt,center,hw,?_⟩
  intro b
  obtain ⟨ho,hp,hc',hs,active,hsub,adj⟩ := hb b
  refine ⟨ho,hp,hc',hs,active,fun t ht => (hsub t ht).trans inter_subset_left,?_,adj⟩
  intro t y hy hstar
  have ht := active t ⟨e t y,hstar,y,hy,rfl⟩
  apply interior_subset
  by_contra h
  exact (hsub t ht hstar).2 ⟨y,⟨hy,h⟩,rfl⟩

/-- First realize each original root itself using the prescribed hit,
then cover its reading by one of the given cores. Pass to the original
sky only after retaining the full dependent index and its buffer. -/
private theorem S_9_12_mixed_stars_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (compactSky : T_4_2_spin_sky_compact_homeomorph)
    (conv : T_6_3_tr3_p1p1_same_conv)
    (stars : T_h_4c2d_topological_closed_star_without_metric_v1) :
    T_9_12_mixed_stars_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D Λ O sites F P m H Ki
    B K Q J X Y Sky model hit read core patch old hK hKi hreach hmodel hread n margin
    LocalTag Tag z radius width ctr r w label L e A hm ht hcover
  have haus := (skyChartTopology charts conv).1
  let : T2Space SkySpinPoint := haus
  let : CompactSpace SkySpinPoint := ⟨compactSky.1⟩
  have hcK : IsCompact K := F.base.parameter_compact.prod (isCompact_closedBall (0 : ℂ) Rrad)
  have hc : IsCompact Sky := hcK.prod compactSky.1
  have hL (t : Tag) : IsCompact (L t) := (ht t).2.2.2
  have he (t : Tag) : ContinuousOn (e t) (L t) := by
    intro y hy
    let c := label t
    let j := J.index c
    let σ := patch c y.1.1
    let f := fun v : Y => (v.1.1,skySpinChart σ.1 σ.2 (v.2 0,v.2 1))
    have hf : Continuous f := continuous_fst.fst.prodMk ((charts.2.1 σ.1 σ.2).comp
      (((continuous_apply 0).comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_snd)))
    have hp : Continuous (fun v : Y => (v.1.1,(0 : MPt))) :=
      continuous_fst.fst.prodMk continuous_const
    have hpatch : ∀ᶠ v : Y in 𝓝 y, (Q v.1.1).modPatch j = σ :=
      hp.continuousAt.eventually
        (F.modPatch_locally_constant c (y.1.1,0) (F.base.rootCore_actual c hy.1.2.1).2.1)
    suffices e t =ᶠ[𝓝 y] f from (hf.continuousAt.congr_of_eventuallyEq this).continuousWithinAt
    filter_upwards [hpatch] with v hv
    change (v.1.1,skySpinChart ((Q v.1.1).modPatch j).1 ((Q v.1.1).modPatch j).2
      (v.2 0,v.2 1)) = f v
    rw [hv]
  have hA (t : Tag) : IsCompact (A t) := (hL t).image_of_continuousOn (he t)
  have each (i : Fin m) (s : B) (hs : s ∈ Ki i) (c : α) (q : H3ModQ)
      (hq : ((s,0),q) ∈ F.base.rootCore c) :
      ∃ I j z, ((s,z),q) ∈ L ⟨i,I,c,j⟩ := by
    let σ := patch c s
    obtain ⟨I,v,hv,hh⟩ := hreach i s hs σ.1 σ.2 (q 0,q 1)
    have hr : read i I c (s,v) q := (hread i I c (s,v) q hq).mpr hh
    obtain ⟨j,hj⟩ := hcover i I c ((s,v),q) ⟨⟨hs,hv⟩,hq,hr⟩
    exact ⟨I,j,v,hj⟩
  have ang (i : Fin m) (s : B) (hs : s ∈ Ki i) (a b : Bool) (v : ℂ × ℂ) :
      ∃ I c j z q, ((s,z),q) ∈ L ⟨i,I,c,j⟩ ∧
        P1P1Same a b v (patch c s).1 (patch c s).2 (q 0,q 1) ∧
        old c ((s,z),q) = (s,skySpinChart a b v) := by
    have h0 := F.base.pointCore_center s (hKi i hs)
    obtain ⟨j,q,hq,hj⟩ := F.base.whole_sky (s,0) h0 a b v
    obtain ⟨c,hj',hr⟩ := F.base.rootCore_covers j ((s,0),q) hj
    obtain ⟨I,l,v',hl⟩ := each i s hs c q hr
    have hp : P1P1Same a b v (patch c s).1 (patch c s).2 (q 0,q 1) := by
      change P1P1Same a b v ((Q s).modPatch (F.base.rootAtlas.index c)).1
        ((Q s).modPatch (F.base.rootAtlas.index c)).2 (q 0,q 1)
      rw [hj']
      exact hq
    exact ⟨I,c,l,v',q,hl,hp,Prod.ext rfl ((charts.1 _ _ _ _ _ _).mpr hp).symm⟩
  have hall : (⋃ t, A t) = Sky := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      intro t
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨hKi t.1 hy.1.1.1,mem_univ _⟩
    · rintro ⟨s,p⟩ hsp
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hK hsp.1)
      obtain ⟨a,b,v,rfl⟩ := charts.2.2.1 p
      obtain ⟨I,c,j,z,q,hz,_,heq⟩ := ang i s hi a b v
      exact mem_iUnion.mpr ⟨⟨i,I,c,j⟩,((s,z),q),hz,heq⟩
  refine ⟨haus,hc,?_,?_,?_,each,ang,?_,hall,liftedStars stars Sky L e hc hL he hall⟩
  · obtain ⟨μ,hμ,hmin⟩ := mixedCoverMinimum (Finset.univ : Finset (Fin m × K5Chart))
      (fun p => margin p.1 p.2) (fun p _ => hm p.1 p.2)
    have small (i : Fin m) (I : K5Chart) : μ ≤ margin i I := hmin (i,I) (Finset.mem_univ _)
    refine ⟨μ,hμ,small,?_⟩
    intro t
    have hw : r t + μ ≤ w t := (add_le_add le_rfl (small t.1 t.2.1)).trans (ht t).2.2.1
    refine ⟨(ht t).1,(ht t).2.1,hw,?_⟩
    intro y hy x hx
    have hxy : dist x y < μ := mem_ball.mp hx
    have hyc : dist y (ctr t) ≤ r t := mem_closedBall.mp hy.2
    apply mem_ball.mpr
    have heq : μ + r t ≤ w t := by rw [add_comm]; exact hw
    exact lt_of_le_of_lt (dist_triangle x y (ctr t))
      (lt_of_lt_of_le (add_lt_add_of_lt_of_le hxy hyc) heq)
  · intro t
    exact ⟨hL t,he t,hA t,(hA t).isClosed,fun _ hy => hy.1⟩
  · intro i I x hx
    obtain ⟨c,q,hq⟩ := hmodel i I x hx
    obtain ⟨j,hj⟩ := hcover i I c (x,q) hq
    exact ⟨c,j,q,hj⟩
  · intro c d y v
    simp only [old,Prod.mk.injEq,charts.1]


end ProjectiveStep0
end

-- Proof adapted from S_9_12_mixed_global_v1_v1.
section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7000
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

-- Convert the chart's central hit back to its compact model coordinates.
private lemma mixedGlobalHit (P : GenerationPresentation) (c : Bool × Bool) (w : P9Pt)
    (h : hitBase c w = 0) (h₃ : ‖w 3‖ ≤ 1) (h₄ : ‖w 4‖ ≤ 1) :
    ∃ I z, CompactModelSky z ∧ P.physicalChart I = c ∧ generationFlatToPhysical z = w := by
  have ho (a : Bool) : p1Other a ≠ p1Hat a := by
    cases a <;> decide
  have h₀ : w 0 = 0 := by
    simpa [hitBase,ho] using congrFun h (p1Other c.1,p1Hat c.2)
  have h₁ : w 1 = 0 := by
    simpa [hitBase,ho] using congrFun h (p1Hat c.1,p1Other c.2)
  have h₂ : w 2 = 0 := by
    simpa [hitBase,ho] using congrFun h (p1Other c.1,p1Other c.2)
  refine ⟨P.physicalChart.symm c,![0,0,-w 3,0,-w 4],⟨⟨rfl,rfl,rfl⟩,?_,?_⟩,
    P.physicalChart.apply_symm_apply c,?_⟩
  · exact (norm_neg (w 3)).le.trans h₃
  · exact (norm_neg (w 4)).le.trans h₄
  · funext j
    fin_cases j <;> simp [generationFlatToPhysical,h₀,h₁,h₂]

/-- Derive the marked germ and the full angular range from the given
windows. Choose all local refinements before passing their actual closed
cores to the common star construction on the original sky. -/
private theorem S_9_12_mixed_global_v1_projective_v1_v1 (atlas : T_9_12_mixed_enriched_atlas_v1_projective_v1)
    (stars : T_9_12_mixed_stars_v1_projective_v1) : T_9_12_mixed_global_v1_projective_v1 := by
  classical
  intro k ι V₁ E₁ U₁ C₁ α β _ _ _ _ _ _ _ a Tin Rrad D₁ L₁ O sites F
    Ω Ω' r₀ d₀ s₀ w₀ R T G N₀ E₀ A φ ψ₀ γ hsep hnorm hΩ hR heq
    m P a_gen W B ℓ ℓMax K' Cc Tb Tin' e
    ha hP hw hW hB Param K Q J₀ p D S Y E ψ agrees ready₀ domain hdom hK hready
    l center δ r_e H τH gap Ki hits hcov hsub Base Reading X Sky models hit read core patch old
    u model joined Good row
  have hcK : IsCompact K := F.base.parameter_compact.prod (isCompact_closedBall (0 : ℂ) Rrad)
  have hc (i : Fin l) : IsCompact (Ki i) := hcK.inter_right isClosed_closedBall
  have hφ (i : Fin l) (s) (hs : s ∈ ball (center i) (δ i)) : φ (s,0) = 0 := by
    have hn := hnorm.2.2.2.2.2.2.2.2.2.2 s (hΩ ((hits i).2.1 hs))
    exact hn.2.2.1.2.2.2.1
  have frame (i : Fin l) (s) (hs : s ∈ ball (center i) (δ i)) :
      (fun x => A (s,x)) =ᶠ[𝓝 (0 : Point)] (fun x => E₀ (s,x)) :=
    eventually_of_mem (ball_mem_nhds _ hR) fun x hx => heq (s,x) ⟨(hits i).2.1 hs,hx⟩
  have reach (i : Fin l) (s) (hs : s ∈ Ki i) (d₁ d₂ v) :
      ∃ I z, CompactModelSky z ∧
        AtlasSame (Q s).OY (Q s).phiY (H i s (P.physicalChart I) (generationFlatToPhysical z))
          ((Q s).Q 0 d₁ d₂ v) := by
    obtain ⟨c,w,hw⟩ := (hits i).2.2.2.2.2.2.2.2.2.2 s (hsub i hs) d₁ d₂ v
    obtain ⟨I,z,hz,hi,hz'⟩ := mixedGlobalHit P c w hw.2.1 hw.2.2.1 hw.2.2.2.1
    refine ⟨I,z,hz,?_⟩
    rw [hi,hz']
    exact hw.2.2.2.2
  have getRow (i : Fin l) (I : K5Chart) :
      ∃ n z radius width margin, row i I n z radius width margin := by
    have h := atlas F hsep (hits i) (hφ i) (frame i) e ha hP hw hW hB domain hdom hK hready
      I (Ki i) (hc i) (fun _ hs => ⟨hs.1,hsub i hs⟩)
    obtain ⟨n,z,radius,width,margin,hfin⟩ := h.2.2.2.2.2.2
    exact ⟨n,z,radius,width,margin,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
      h.2.2.2.2.2.1,hfin⟩
  choose n z radius width margin rows using getRow
  refine ⟨n,margin,z,radius,width,rows,?_,?_⟩
  · intro t
    exact ((rows t.1 t.2.1).2.2.2.2.2.2.2.1 t.2.2).2.2.2.1
  · refine stars F P H Ki hcov (fun _ _ hs => hs.1) reach
      (fun i I => (rows i I).2.2.2.1) (fun i I => (rows i I).2.2.2.2.1)
      n margin z radius width (fun i I => (rows i I).2.2.2.2.2.2.1) ?_ ?_
    · intro t
      have h := (rows t.1 t.2.1).2.2.2.2.2.2.2.1 t.2.2
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1⟩
    · intro i I c y hy
      obtain ⟨j,_,hj⟩ := (rows i I).2.2.2.2.2.2.2.2.1 c y hy
      exact ⟨j,hj⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_mixed_global_v1_projective_v1_v1
    (arg0 : T_4_2_sky_open_presentation)
    (arg1 : T_4_2_spin_sky_compact_homeomorph)
    (arg2 : T_6_3_tr3_p1p1_same_conv)
    (arg3 : T_h_4c2d_topological_closed_star_without_metric_v1)
    (arg4 : T_9_12_mixed_enriched_atlas_v1_projective_v1) :
    T_9_12_mixed_global_v1_projective_v1 := by
  have aux0 : T_9_12_mixed_stars_v1_projective_v1 := @ProjectiveStep0.S_9_12_mixed_stars_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3)
  exact @ProjectiveStep1.S_9_12_mixed_global_v1_projective_v1_v1 (@arg4) (@aux0)

end ProjectiveTwistorEinsteinGerms.Cards
end
