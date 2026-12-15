module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_retained_core_supply_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_topological_closed_star_without_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_pairs_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_raw_frame_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_raw_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_local_ricci_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_local_mark_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_quantized_sky_refinement_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology

/-- H.1, H.4 and J.6. Refine the given quantizations at all retained
points and angles. The first neighborhoods may fix further local
data separately at each reading of a window. After the compact tags
are fixed, prescribe neighborhoods of each point of the total sky
and of all its active tags. One common center works on the entire
closed star, including every tag of every adjacent piece. -/
private def T_9_12_quantized_sky_refinement_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (n : α → ℕ) (W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι),
    Thm912QuantizedBetaCoverV1Projective Can β F n W →
    let Y := H1PassivePointV1 k × H3ModQ
    let X := H1PassivePointV1 k × SkySpinPoint
    let K : Set X := F.base.pointCore ×ˢ univ
    ∀ B : (c : α) → Fin (n c) → Y → Set Y,
      (∀ c j y, y ∈ F.base.rootCore c → y ∈ thm912WindowDomainV1 (W c j) → B c j y ∈ 𝓝 y) →
      ∃ (N : α → ℕ) (j : ∀ c, Fin (N c) → Fin (n c))
        (z : (Σ c, Fin (N c)) → Y) (G H : (Σ c, Fin (N c)) → Set Y),
        let I := Σ c, Fin (N c)
        let w := fun t : I => W t.1 (j t.1 t.2)
        let e := fun (t : I) (y : Y) =>
          (y.1, skySpinChart (w t).patch.1 (w t).patch.2 (y.2 0, y.2 1))
        let A := fun t => e t '' H t
        T2Space SkySpinPoint ∧ IsCompact K ∧
        (∀ t : I, z t ∈ H t ∧ IsCompact (H t) ∧ H t ⊆ F.base.rootCore t.1 ∧
          H t ⊆ G t ∧ IsOpen (G t) ∧
          G t ⊆ thm912WindowDomainV1 (w t) ∩ B t.1 (j t.1 t.2) (z t) ∧
          IsOpenEmbedding (e t) ∧ IsClosedEmbedding (fun y : ↥(H t) => e t y.val) ∧
          IsCompact (A t) ∧ IsClosed (A t) ∧
          ∀ y ∈ G t, Thm912QuantizedAtV1 Can β L O (w t) y.1 y.2) ∧
        (∀ c, ∀ y ∈ F.base.rootCore c, ∃ l, y ∈ H ⟨c,l⟩) ∧
        (∀ t u y v, e t y = e u v ↔ y.1 = v.1 ∧
          P1P1Same (w t).patch.1 (w t).patch.2 (y.2 0, y.2 1)
            (w u).patch.1 (w u).patch.2 (v.2 0, v.2 1)) ∧
        (⋃ t, A t) = K ∧
        (∀ s ∈ F.base.pointCore, ∀ a b r, ∃ (t : I) (q : H3ModQ),
          (s,q) ∈ H t ∧ (w t).i = F.base.rootAtlas.index t.1 ∧
          (s,q) ∈ F.base.labelledCore (w t).i ∧
          P1P1Same a b r (w t).patch.1 (w t).patch.2 (q 0,q 1) ∧
          e t (s,q) = (s,skySpinChart a b r)) ∧
        ∀ (P : ↥K → Set X) (Q : ↥K → I → Set Y),
          (∀ x, P x ∈ 𝓝 x.val) →
          (∀ x t, ∀ y ∈ H t, e t y = x.val → Q x t ∈ 𝓝 y) →
          ∃ (m : ℕ) (V : Fin m → Set X) (tag : Fin m → I) (pt center : Fin m → ↥K),
            K ⊆ ⋃ b, V b ∧
            ∀ b, IsOpen (V b) ∧ (pt b).val ∈ V b ∩ A (tag b) ∧
              IsCompact (h4ClosedStar V b) ∧ h4ClosedStar V b ⊆ P (center b) ∧
              (∀ t, (h4ClosedStar V b ∩ A t).Nonempty → (center b).val ∈ A t) ∧
              (∀ t, (center b).val ∈ A t →
                h4ClosedStar V b ⊆ e t '' (G t ∩ Q (center b) t)) ∧
              ∀ d, (closure (V b) ∩ closure (V d)).Nonempty →
                (center b).val ∈ A (tag d) ∧ closure (V d) ⊆ h4ClosedStar V b
end

-- Proof adapted from S_9_12_quantized_sky_refinement_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Set Filter Topology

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

-- Keep the original index and the actual point at which any further
-- local presentation is chosen. The same window may occur repeatedly.
private theorem shrinkRootWindows {Y J : Type} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] (K : Set Y) (U : J → Set Y) (B : J → Y → Set Y)
    (hK : IsCompact K) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ x ∈ K, ∃ i, x ∈ U i)
    (hB : ∀ i x, x ∈ K → x ∈ U i → B i x ∈ 𝓝 x) :
    ∃ (n : ℕ) (j : Fin n → J) (z : Fin n → Y) (G H : Fin n → Set Y),
      (∀ t, z t ∈ H t ∧ IsCompact (H t) ∧ H t ⊆ K ∧ H t ⊆ G t ∧
        IsOpen (G t) ∧ G t ⊆ U (j t) ∩ B (j t) (z t)) ∧
      ∀ y ∈ K, ∃ t, y ∈ H t := by
  classical
  have hex : ∀ x : ↥K, ∃ (i : J) (G L : Set Y),
      IsOpen G ∧ G ⊆ U i ∩ B i x.val ∧ IsCompact L ∧ x.val ∈ interior L ∧ L ⊆ G := by
    intro x
    obtain ⟨i,hi⟩ := hcov x.val x.property
    obtain ⟨G,hsub,ho,hm⟩ := mem_nhds_iff.mp (inter_mem ((hU i).mem_nhds hi)
      (hB i x.val x.property hi))
    obtain ⟨L,hL,hin,hLG⟩ := exists_compact_between (isCompact_singleton (x := x.val))
      ho (singleton_subset_iff.mpr hm)
    exact ⟨i,G,L,ho,hsub,hL,hin (mem_singleton x.val),hLG⟩
  choose i G L ho hsub hc hin hLG using hex
  obtain ⟨f,hf⟩ := hK.elim_finite_subcover (fun x => interior (L x))
    (fun _ => isOpen_interior) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hin ⟨y,hy⟩⟩)
  let n := Fintype.card ↥f
  let a : Fin n ≃ ↥f := (Fintype.equivFin ↥f).symm
  let p := fun t => (a t).val
  refine ⟨n,fun t => i (p t),fun t => (p t).val,fun t => G (p t),
    fun t => K ∩ L (p t),?_,?_⟩
  · intro t
    exact ⟨⟨(p t).property,interior_subset (hin (p t))⟩,hK.inter_right (hc _).isClosed,
      inter_subset_left,inter_subset_right.trans (hLG _),ho _,hsub _⟩
  · intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hf hy)
    obtain ⟨hxf,hL⟩ := mem_iUnion.mp hx
    refine ⟨a.symm ⟨x,hxf⟩,hy,?_⟩
    simpa only [p,Equiv.apply_symm_apply] using (show y ∈ L x from interior_subset hL)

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

set_option maxHeartbeats 800000 in
/-- Use the quotient of the actual angular coordinates. The window
patch is constant even when the ambient operator family varies.
Shrink on each root before taking any stars in the total space. -/
private theorem S_9_12_quantized_sky_refinement_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (compactSky : T_4_2_spin_sky_compact_homeomorph)
    (conv : T_6_3_tr3_p1p1_same_conv)
    (stars : T_h_4c2d_topological_closed_star_without_metric_v1) :
    T_9_12_quantized_sky_refinement_v1_projective_v1 := by
  classical
  intro Can β k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F n W h Y X K B hB
  obtain ⟨haus,op⟩ := skyChartTopology charts conv
  let : T2Space SkySpinPoint := haus
  let : CompactSpace SkySpinPoint := ⟨compactSky.1⟩
  have hK : IsCompact K := F.base.pointCore_compact.prod compactSky.1
  have shrink (c : α) := shrinkRootWindows (F.base.rootCore c)
    (fun i => thm912WindowDomainV1 (W c i)) (B c) (F.base.rootCore_compact c)
    (fun i => (h.valid c i).isOpen) (fun y hy => h.covers c y.1 y.2 hy) (hB c)
  choose N j z₀ G₀ H₀ h₀ using shrink
  let I := Σ c, Fin (N c)
  let z := fun t : I => z₀ t.1 t.2
  let G := fun t : I => G₀ t.1 t.2
  let H := fun t : I => H₀ t.1 t.2
  let w := fun t : I => W t.1 (j t.1 t.2)
  let e := fun (t : I) (y : Y) =>
    (y.1,skySpinChart (w t).patch.1 (w t).patch.2 (y.2 0,y.2 1))
  let A := fun t => e t '' H t
  have he (t : I) : IsOpenEmbedding (e t) :=
    IsOpenEmbedding.id.prodMap ((op (w t).patch.1 (w t).patch.2).comp
      (Homeomorph.finTwoArrow (X := ℂ)).isOpenEmbedding)
  have hA (t : I) : IsCompact (A t) := ((h₀ t.1).1 t.2).2.1.image (he t).continuous
  have hG (t : I) : H t ⊆ G t := ((h₀ t.1).1 t.2).2.2.2.1
  have hw (t : I) : G t ⊆ thm912WindowDomainV1 (w t) :=
    fun _ hy => (((h₀ t.1).1 t.2).2.2.2.2.2 hy).1
  have valid (t : I) : Thm912ValidQuantizedWindowV1Projective Can β F t.1 (w t) :=
    h.valid t.1 (j t.1 t.2)
  have hs : ∀ s ∈ F.base.pointCore, ∀ a b r, ∃ (t : I) (q : H3ModQ),
      (s,q) ∈ H t ∧ (w t).i = F.base.rootAtlas.index t.1 ∧
      (s,q) ∈ F.base.labelledCore (w t).i ∧
      P1P1Same a b r (w t).patch.1 (w t).patch.2 (q 0,q 1) ∧
      e t (s,q) = (s,skySpinChart a b r) := by
    intro s hs a b r
    obtain ⟨i,q,hq,hi⟩ := F.base.whole_sky s hs a b r
    obtain ⟨c,hc,hr⟩ := F.base.rootCore_covers i (s,q) hi
    obtain ⟨l,hl⟩ := (h₀ c).2 (s,q) hr
    let t : I := ⟨c,l⟩
    have wi : (w t).i = i := (valid t).label.trans hc
    have wp : (O s.1.1 s.1.2).modPatch i = (w t).patch := by
      rw [← wi]
      exact ((valid t).atPoint s q (hw t (hG t hl))).patch
    rw [wp] at hq
    exact ⟨t,q,hl,(valid t).label,wi.symm ▸ hi,hq,
      Prod.ext rfl ((charts.1 _ _ _ _ _ _).mpr hq).symm⟩
  have hall : (⋃ t, A t) = K := by
    apply Subset.antisymm
    · refine iUnion_subset ?_
      intro t
      rintro _ ⟨y,hy,rfl⟩
      have hr := ((h₀ t.1).1 t.2).2.2.1 hy
      have hlabel := (F.base.rootCore_actual t.1 hr).1
      exact ⟨(F.base.labelledCore_actual _ y hlabel).1,mem_univ _⟩
    · rintro ⟨s,p⟩ hsp
      obtain ⟨a,b,r,rfl⟩ := charts.2.2.1 p
      obtain ⟨t,q,hq,_,_,_,heq⟩ := hs s hsp.1 a b r
      exact mem_iUnion.mpr ⟨t,(s,q),hq,heq⟩
  refine ⟨N,j,z,G,H,haus,hK,?_,fun c => (h₀ c).2,?_,hall,hs,?_⟩
  · intro t
    obtain ⟨hm,hc,hr,hg,ho,hb⟩ := (h₀ t.1).1 t.2
    let : CompactSpace ↥(H t) := isCompact_iff_compactSpace.mp hc
    refine ⟨hm,hc,hr,hg,ho,hb,he t,?_,hA t,(hA t).isClosed,
      fun y hy => (valid t).atPoint y.1 y.2 (hw t hy)⟩
    exact ((he t).continuous.comp continuous_subtype_val).isClosedEmbedding
      ((he t).injective.comp Subtype.val_injective)
  · intro t u y v
    simp only [Prod.mk.injEq,charts.1]
  · intro P Q hp hq
    refine commonTaggedStars stars K A P (fun x t => e t '' (G t ∩ Q x t))
      hK (fun t => (hA t).isClosed) hall hp ?_
    rintro x t ⟨y,hy,hyx⟩
    have hgy := ((h₀ t.1).1 t.2).2.2.2.2.1.mem_nhds (hG t hy)
    have hmem := (he t).isOpenMap.image_mem_nhds (inter_mem hgy (hq x t y hy hyx))
    rwa [hyx] at hmem


end ProjectiveStep0
end

-- Local proposition from T_9_12_quantized_sky_module_refinement_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology

/-- H.1, H.4 and J.6. Fix a standard module chart on each compact tag
of the given quantized cover. At every point of the retained total sky,
choose the actual inverse and both transport domains for each ordered
pair through that point. Only then impose arbitrary further neighborhoods
in the total space, in each chart and in each slot of every active tuple
of length two through four. A single finite refinement respects them all
on the entire closed star, with one common center per star. -/
private def T_9_12_quantized_sky_module_refinement_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (n : α → ℕ) (W : ∀ c, Fin (n c) → Thm912QuantizedWindowV1 k ι),
    Thm912QuantizedBetaCoverV1Projective Can β F n W →
    (∀ s ∈ F.base.pointCore, ∃ e : MPt ≃L[ℂ] MPt,
      let P := thm912MarkInV1 s.2 e
      P 0 = s.2 ∧ IsIndependentOperatorObjectV2 (L s.1.1 s.1.2)
        (h4ReindexPointV1 (O s.1.1 s.1.2) P)) →
    let Y := H1PassivePointV1 k × H3ModQ
    let X := H1PassivePointV1 k × SkySpinPoint
    let K : Set X := F.base.pointCore ×ˢ univ
    ∃ (N : α → ℕ) (j : ∀ c, Fin (N c) → Fin (n c))
      (z : (Σ c, Fin (N c)) → Y) (G H : (Σ c, Fin (N c)) → Set Y),
      let Tag := Σ c, Fin (N c)
      let w := fun t : Tag => W t.1 (j t.1 t.2)
      let e := fun (t : Tag) (y : Y) =>
        (y.1, skySpinChart (w t).patch.1 (w t).patch.2 (y.2 0, y.2 1))
      let A := fun t => e t '' H t
      ∃ (Bi : Tag → Set (H1PassivePointV1 k))
        (I : ∀ t : Tag, Thm912MovingModuleChartV1Projective F t.1 (z t).1 (z t).2 (Bi t) (w t).tgt),
      T2Space SkySpinPoint ∧ IsCompact K ∧
      (∀ t : Tag, z t ∈ H t ∧ IsCompact (H t) ∧ H t ⊆ F.base.rootCore t.1 ∧
        H t ⊆ G t ∧ IsOpen (G t) ∧
        G t ⊆ thm912WindowDomainV1 (w t) ∩ ((I t).Ω ×ˢ Metric.ball (z t).2 (I t).rV) ∧
        IsOpen (Bi t) ∧ (z t).1 ∈ Bi t ∧ Bi t ⊆ F.skyParent ∧
        Bi t ×ˢ Metric.ball (z t).2 (I t).rV ⊆ thm912WindowDomainV1 (w t) ∧
        IsOpenEmbedding (e t) ∧ IsClosedEmbedding (fun y : ↥(H t) => e t y.val) ∧
        IsCompact (A t) ∧ IsClosed (A t) ∧
        ∀ y ∈ G t, Thm912QuantizedAtV1 Can β L O (w t) y.1 y.2) ∧
      (∀ c, ∀ y ∈ F.base.rootCore c, ∃ l, y ∈ H ⟨c,l⟩) ∧
      (∀ t u y v, e t y = e u v ↔ y.1 = v.1 ∧
        P1P1Same (w t).patch.1 (w t).patch.2 (y.2 0, y.2 1)
          (w u).patch.1 (w u).patch.2 (v.2 0, v.2 1)) ∧
      (⋃ t, A t) = K ∧
      (∀ s ∈ F.base.pointCore, ∀ a b r, ∃ (t : Tag) (q : H3ModQ),
        (s,q) ∈ H t ∧ (w t).i = F.base.rootAtlas.index t.1 ∧
        (s,q) ∈ F.base.labelledCore (w t).i ∧
        P1P1Same a b r (w t).patch.1 (w t).patch.2 (q 0,q 1) ∧
        e t (s,q) = (s,skySpinChart a b r)) ∧
      ∃ (Ω : ↥K → Tag → Tag → Set (H1PassivePointV1 k))
        (St Ss : ↥K → Tag → Tag → Set H3ModQ)
        (Rv : ↥K → Tag → Tag → H1PassivePointV1 k → OpModSec → OpModSec),
      (∀ (x : ↥K) t u y v, y ∈ H t → v ∈ H u → e t y = x.val → e u v = x.val →
        Thm912SkyModuleTransportV1Projective F (w t) (w u) (I t) (I u)
          y.1 y.2 v.2 (Ω x t u) (St x t u) (Ss x t u) (Rv x t u)) ∧
      ∀ (P : ↥K → Set X) (Q : ↥K → Tag → Set Y)
        (R : ↥K → ∀ l : Fin 3, (Fin (l.val + 2) → Tag) → Fin (l.val + 2) → Set Y),
        (∀ x, P x ∈ 𝓝 x.val) →
        (∀ x t, ∀ y ∈ H t, e t y = x.val → Q x t ∈ 𝓝 y) →
        (∀ (x : ↥K) (l : Fin 3) (f : Fin (l.val + 2) → Tag) (i : Fin (l.val + 2)),
          (∀ a, x.val ∈ A (f a)) → ∀ y ∈ H (f i), e (f i) y = x.val → R x l f i ∈ 𝓝 y) →
        ∃ (m : ℕ) (V : Fin m → Set X) (tag : Fin m → Tag) (pt center : Fin m → ↥K),
          K ⊆ ⋃ b, V b ∧
          ∀ b, IsOpen (V b) ∧ (pt b).val ∈ V b ∩ A (tag b) ∧
            IsCompact (h4ClosedStar V b) ∧ h4ClosedStar V b ⊆ P (center b) ∧
            (∀ t, (h4ClosedStar V b ∩ A t).Nonempty → (center b).val ∈ A t) ∧
            (∀ t, (center b).val ∈ A t →
              h4ClosedStar V b ⊆ e t '' (G t ∩ Q (center b) t)) ∧
            (∀ t u, (center b).val ∈ A t → (center b).val ∈ A u →
              h4ClosedStar V b ⊆ e t '' (G t ∩ (Ω (center b) t u ×ˢ St (center b) t u)) ∧
              h4ClosedStar V b ⊆ e u '' (G u ∩ (Ω (center b) t u ×ˢ Ss (center b) t u))) ∧
            (∀ (l : Fin 3) (f : Fin (l.val + 2) → Tag) (i : Fin (l.val + 2)),
              (∀ a, (center b).val ∈ A (f a)) →
              h4ClosedStar V b ⊆ e (f i) '' (G (f i) ∩ R (center b) l f i)) ∧
            ∀ d, (closure (V b) ∩ closure (V d)).Nonempty →
              (center b).val ∈ A (tag d) ∧ closure (V d) ⊆ h4ClosedStar V b
end

-- Proof adapted from S_9_12_quantized_sky_module_refinement_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology

-- Intersect only the constraints that apply to the given point.
private theorem reserveFinite {Y J : Type} [TopologicalSpace Y] [Finite J]
    {y : Y} (active : J → Prop) (U : J → Set Y)
    (h : ∀ j, active j → U j ∈ 𝓝 y) :
    {v | ∀ j, active j → v ∈ U j} ∈ 𝓝 y := by
  let W := ⋂ j : {j // active j}, interior (U j.val)
  have ho : IsOpen W := isOpen_iInter_of_finite (fun _ => isOpen_interior)
  have hm : y ∈ W := mem_iInter.mpr fun j => mem_interior_iff_mem_nhds.mpr (h j.val j.property)
  exact mem_of_superset (ho.mem_nhds hm) fun _ hv j hj =>
    interior_subset (mem_iInter.mp hv ⟨j,hj⟩)

-- The slot in an ordered tuple matters, including for a repeated tag.
-- For an ordered pair reserve both the incoming and outgoing products.
private theorem reserveAll {X Y I : Type} [TopologicalSpace Y] [Finite I]
    (A : I → Set X) (x : X) (t : I) (y : Y)
    (Q : Set Y) (D : I → Set Y)
    (R : ∀ n : Fin 3, (Fin (n.val + 2) → I) → Fin (n.val + 2) → Set Y)
    (hq : Q ∈ 𝓝 y) (hd : ∀ u, x ∈ A u → D u ∈ 𝓝 y)
    (hr : ∀ (n : Fin 3) (f : Fin (n.val + 2) → I) (i : Fin (n.val + 2)),
      (∀ a, x ∈ A (f a)) → f i = t → R n f i ∈ 𝓝 y) :
    ∃ B ∈ 𝓝 y, B ⊆ Q ∧ (∀ u, x ∈ A u → B ⊆ D u) ∧
      ∀ (n : Fin 3) (f : Fin (n.val + 2) → I) (i : Fin (n.val + 2)),
        (∀ a, x ∈ A (f a)) → f i = t → B ⊆ R n f i := by
  let J := Σ n : Fin 3, (Fin (n.val + 2) → I) × Fin (n.val + 2)
  let act := fun j : J => (∀ a, x ∈ A (j.2.1 a)) ∧ j.2.1 j.2.2 = t
  let U := fun j : J => R j.1 j.2.1 j.2.2
  have hD := reserveFinite (fun u => x ∈ A u) D hd
  have hR := reserveFinite (y := y) act U (fun j h => hr j.1 j.2.1 j.2.2 h.1 h.2)
  exact ⟨_,inter_mem hq (inter_mem hD hR),inter_subset_left,
    fun u hu _ hv => hv.2.1 u hu, fun n f i ha hi _ hv => hv.2.2 ⟨n,f,i⟩ ⟨ha,hi⟩⟩

set_option maxHeartbeats 1600000 in
-- Apply the original comparison at precisely these two chart readings.
-- Keep its inverse before taking any angular restriction.
private theorem pairTransport (pairs : T_9_12_quantized_module_pairs_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {Can : J6eCanonicalModelAssignment} {β : J6eObjectBetaAssignment Can}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι}
    (cover : Thm912QuantizedBetaCoverV1Projective Can β F N W)
    {c d : α} (u : Fin (N c)) (v : Fin (N d))
    {si sj : H1PassivePointV1 k} {qi rj : H3ModQ} {Bi Bj : Set (H1PassivePointV1 k)}
    (I : Thm912MovingModuleChartV1Projective F c si qi Bi (W c u).tgt)
    (J : Thm912MovingModuleChartV1Projective F d sj rj Bj (W d v).tgt)
    (s : H1PassivePointV1 k) (q r : H3ModQ)
    (hc : (s,q) ∈ F.base.rootCore c) (hd : (s,r) ∈ F.base.rootCore d)
    (hu : (s,q) ∈ thm912WindowDomainV1 (W c u) ∩ (I.Ω ×ˢ Metric.ball qi I.rV))
    (hv : (s,r) ∈ thm912WindowDomainV1 (W d v) ∩ (J.Ω ×ˢ Metric.ball rj J.rV))
    (same : P1P1Same (W c u).patch.1 (W c u).patch.2 (q 0,q 1)
      (W d v).patch.1 (W d v).patch.2 (r 0,r 1)) :
    ∃ Ω St Ss Rv, Thm912SkyModuleTransportV1Projective F (W c u) (W d v) I J s q r Ω St Ss Rv := by
  obtain ⟨hi,hσ,hy,_,_,pair⟩ := pairs cover s c u q hc hu.1
  have hp := (pairs cover s d v r hd hv.1).2.1
  rw [hσ,hp] at same
  obtain ⟨hr,hj,hτ,_,b,Ω₀,W₀,Z₀,B,P,Uo,V',R₀,ψ,old,hs₀,hq₀,hr₀,hw₀,hz₀,
    hBo,hBs,both,hx,hxj,regions,edge,readPair⟩ := pair d v r ⟨hd,hv.1,same⟩
  obtain ⟨⟨Rv,hRv⟩,useRv⟩ := readPair I J hu.2.1 hv.2.1 hu.2.2 hv.2.2
  obtain ⟨Ω,Ω',Vt,Vs,St,Ss,zt,ht,zs,hs,hΩ,hsΩ,sub₀,subB,subI,subJ,openT,
    subW,subT,openS,subZ,subS,rest⟩ :=
    useRv Rv hRv univ univ isOpen_univ (mem_univ _) isOpen_univ (mem_univ _)
  have products : Ω' ×ˢ St ∈ 𝓝 (s,q) ∧ Ω' ×ˢ Ss ∈ 𝓝 (s,r) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ho,hm,_,ot,_,mt,_,os,_,ms,_⟩ := rest
    exact ⟨(ho.prod ot).mem_nhds ⟨hm,mt⟩,(ho.prod os).mem_nhds ⟨hm,ms⟩⟩
  exact ⟨Ω',St,Ss,Rv,products.1,products.2,hi,hσ,hy,hr,hj,hτ,b,Ω₀,W₀,Z₀,B,P,Uo,V',
    R₀,ψ,old,hs₀,hq₀,hr₀,hw₀,hz₀,hBo,hBs,both,hx,hxj,regions,edge,hRv,
    Ω,Vt,Vs,zt,ht,zs,hs,hΩ,hsΩ,sub₀,subB,subI,subJ,openT,subW.trans inter_subset_left,
    subT,openS,subZ.trans inter_subset_left,subS,rest⟩

set_option maxHeartbeats 2400000 in
/-- Make the first shrinking inside actual standard charts. Uniqueness
of the coordinates in each tagged open embedding lets us fix transport
products for every common sky point. Intersect all prescriptions before
invoking the closed-star part of the same refinement. -/
private theorem S_9_12_quantized_sky_module_refinement_v1_projective_v1_v1
    (fine : T_9_12_quantized_sky_refinement_v1_projective_v1)
    (pairs : T_9_12_quantized_module_pairs_v1_projective_v1) :
    T_9_12_quantized_sky_module_refinement_v1_projective_v1 := by
  classical
  intro Can β k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F n W cover hInd Y X K
  have prepare : ∀ c (u : Fin (n c)) (y : Y), ∃ B ∈ 𝓝 y,
      y ∈ F.base.rootCore c → y ∈ thm912WindowDomainV1 (W c u) →
      ∃ (Bi : Set (H1PassivePointV1 k))
        (I : Thm912MovingModuleChartV1Projective F c y.1 y.2 Bi (W c u).tgt),
        IsOpen Bi ∧ y.1 ∈ Bi ∧ Bi ⊆ F.skyParent ∧
        Bi ×ˢ Metric.ball y.2 I.rV ⊆ thm912WindowDomainV1 (W c u) ∧
        B = I.Ω ×ˢ Metric.ball y.2 I.rV := by
    intro c u y
    by_cases h : y ∈ F.base.rootCore c ∧ y ∈ thm912WindowDomainV1 (W c u)
    · have hy := (F.base.rootCore_actual c h.1).1
      have hs := (F.base.labelledCore_actual _ y hy).1
      obtain ⟨_,_,_,_,make,_⟩ := pairs cover y.1 c u y.2 h.1 h.2
      obtain ⟨Bi,I,ho,hm,hsky,hw,_⟩ := make (hInd y.1 hs)
      exact ⟨I.Ω ×ˢ Metric.ball y.2 I.rV,
        (I.open_base.prod Metric.isOpen_ball).mem_nhds ⟨I.mem_base,Metric.mem_ball_self I.pos_V⟩,
        fun _ _ => ⟨Bi,I,ho,hm,hsky,hw,rfl⟩⟩
    · exact ⟨univ,univ_mem,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose B hB using prepare
  obtain ⟨N,j,z,G,H,haus,hK,read,roots,same,full,sky,stars⟩ :=
    fine Can β F n W cover B (fun c u y _ _ => (hB c u y).1)
  let Tag := Σ c, Fin (N c)
  let w := fun t : Tag => W t.1 (j t.1 t.2)
  let e := fun (t : Tag) (y : Y) =>
    (y.1,skySpinChart (w t).patch.1 (w t).patch.2 (y.2 0,y.2 1))
  let A := fun t => e t '' H t
  have core (t : Tag) : H t ⊆ F.base.rootCore t.1 := (read t).2.2.1
  have inside (t : Tag) : H t ⊆ G t := (read t).2.2.2.1
  have inj (t : Tag) : Function.Injective (e t) := (read t).2.2.2.2.2.2.1.injective
  have fixed (t : Tag) := (hB t.1 (j t.1 t.2) (z t)).2
    (core t (read t).1) ((read t).2.2.2.2.2.1 (inside t (read t).1)).1
  choose Bi I hI using fixed
  have domain (t : Tag) :
      G t ⊆ thm912WindowDomainV1 (w t) ∩ ((I t).Ω ×ˢ Metric.ball (z t).2 (I t).rV) := by
    rw [← (hI t).2.2.2.2]
    exact (read t).2.2.2.2.2.1
  refine ⟨N,j,z,G,H,Bi,I,haus,hK,?_,roots,same,full,sky,?_⟩
  · intro t
    obtain ⟨hm,hc,hr,hg,ho,_,last⟩ := read t
    obtain ⟨op,mem,sub,hw,_⟩ := hI t
    exact ⟨hm,hc,hr,hg,ho,domain t,op,mem,sub,hw,last⟩
  have readings : ∀ (x : ↥K) (t u : Tag), ∃ Ω St Ss Rv,
      ∀ y v, y ∈ H t → v ∈ H u → e t y = x.val → e u v = x.val →
        Thm912SkyModuleTransportV1Projective F (w t) (w u) (I t) (I u) y.1 y.2 v.2 Ω St Ss Rv := by
    intro x t u
    by_cases h : x.val ∈ A t ∧ x.val ∈ A u
    · obtain ⟨⟨⟨s,q⟩,hy,ey⟩,⟨⟨s',r⟩,hv,ev⟩⟩ := h
      obtain ⟨hs,hqr⟩ := (same t u (s,q) (s',r)).mp (ey.trans ev.symm)
      change s = s' at hs
      subst s'
      obtain ⟨Ω,St,Ss,Rv,valid⟩ := pairTransport pairs cover (j t.1 t.2) (j u.1 u.2)
        (I t) (I u) s q r (core t hy) (core u hv)
        (domain t (inside t hy)) (domain u (inside u hv)) hqr
      refine ⟨Ω,St,Ss,Rv,?_⟩
      intro y v _ _ hyx hvx
      rw [inj t (hyx.trans ey.symm),inj u (hvx.trans ev.symm)]
      exact valid
    · exact ⟨univ,univ,univ,fun _ => id,fun y v hy hv ey ev =>
        (h ⟨⟨y,hy,ey⟩,⟨v,hv,ev⟩⟩).elim⟩
  choose Ω St Ss Rv transport using readings
  refine ⟨Ω,St,Ss,Rv,transport,?_⟩
  intro P Q Rslot hp hq hr
  let both := fun (x : ↥K) (t u : Tag) =>
    (Ω x t u ×ˢ St x t u) ∩ (Ω x u t ×ˢ Ss x u t)
  have constraints : ∀ (x : ↥K) (t : Tag), ∃ J : Set Y,
      (∀ y ∈ H t, e t y = x.val → J ∈ 𝓝 y) ∧
      (x.val ∈ A t → J ⊆ Q x t ∧ (∀ u, x.val ∈ A u → J ⊆ both x t u) ∧
        ∀ (l : Fin 3) (f : Fin (l.val + 2) → Tag) (i : Fin (l.val + 2)),
          (∀ a, x.val ∈ A (f a)) → f i = t → J ⊆ Rslot x l f i) := by
    intro x t
    by_cases hx : x.val ∈ A t
    · obtain ⟨y,hy,ey⟩ := hx
      have hd : ∀ u, x.val ∈ A u → both x t u ∈ 𝓝 y := by
        rintro u ⟨v,hv,ev⟩
        have ht := (transport x t u y v hy hv ey ev).1
        have hs := (transport x u t v y hv hy ev ey).2.1
        have eq := (same u t v y).mp (ev.trans ey.symm)
        rw [eq.1] at hs
        exact inter_mem ht hs
      have ht : ∀ (l : Fin 3) (f : Fin (l.val + 2) → Tag) (i : Fin (l.val + 2)),
          (∀ a, x.val ∈ A (f a)) → f i = t → Rslot x l f i ∈ 𝓝 y := by
        intro l f i ha hi
        apply hr x l f i ha y
        · rw [hi]
          exact hy
        · rw [hi]
          exact ey
      obtain ⟨J,hJ,valid⟩ := reserveAll A x.val t y (Q x t) (both x t) (Rslot x)
        (hq x t y hy ey) hd ht
      refine ⟨J,?_,fun _ => valid⟩
      intro v _ ev
      rw [inj t (ev.trans ey.symm)]
      exact hJ
    · exact ⟨univ,fun _ _ _ => univ_mem,fun ht => (hx ht).elim⟩
  choose J hJ using constraints
  obtain ⟨m,V',tag,pt,center,cov,hstar⟩ := stars P J hp (fun x t => (hJ x t).1)
  refine ⟨m,V',tag,pt,center,cov,?_⟩
  intro b
  obtain ⟨op,ptb,comp,subP,active,subJ,adj⟩ := hstar b
  refine ⟨op,ptb,comp,subP,active,?_,?_,?_,adj⟩
  · intro t ht z' hz
    obtain ⟨y,⟨gy,jy⟩,ey⟩ := subJ t ht hz
    exact ⟨y,⟨gy,((hJ (center b) t).2 ht).1 jy⟩,ey⟩
  · intro t u htt huu
    constructor
    · intro z' hz
      obtain ⟨y,⟨gy,jy⟩,ey⟩ := subJ t htt hz
      exact ⟨y,⟨gy,(((hJ (center b) t).2 htt).2.1 u huu jy).1⟩,ey⟩
    · intro z' hz
      obtain ⟨v,⟨gv,jv⟩,ev⟩ := subJ u huu hz
      exact ⟨v,⟨gv,(((hJ (center b) u).2 huu).2.1 t htt jv).2⟩,ev⟩
  · intro l f i ha z' hz
    obtain ⟨y,⟨gy,jy⟩,ey⟩ := subJ (f i) (ha i) hz
    exact ⟨y,⟨gy,((hJ (center b) (f i)).2 (ha i)).2.2 l f i ha rfl jy⟩,ey⟩


end ProjectiveStep1
end

-- Proof adapted from S_9_12_retained_core_supply_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

-- Root transport and local reading from S_9_12_local_diagram_v1_v1.
-- Change only the endpoint index of the given root.
private theorem oldAt {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x : MPt} (P : MPt → MPt) (hp : P 0 = x)
    (h : ∀ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0),
      ∃ r : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
        Thm912ReindexedRootV1 P o r ∧ (P = id → HEq o r))
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) :
    ∃ root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
      (P = id → HEq old root) ∧
      ∃ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0), HEq old o ∧ Thm912ReindexedRootV1 P o root := by
  subst x
  obtain ⟨r, hr, hie⟩ := h old
  exact ⟨r, hie, old, HEq.rfl, hr⟩

-- The old fibre supplies the equation at zero. Continue it on the
-- given connected parent before applying the local change of marking.
private theorem atReachedPoint
    (ricci : T_9_12_original_local_ricci_v1) (mark : T_9_12_original_local_mark_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {G : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L G sites)
    (p : H1PassiveParameterV1 k) (x : MPt) (hs : (p,x) ∈ F.base.pointCore)
    (Λ : ℂ) (hL : L p.1 p.2 = Λ)
    (hw : ∃ W, x ∈ W ∧ Thm912OperatorParentV1 (G p.1 p.2) W)
    {Z : Set MPt} {g : MetricField} {e : MPt ≃L[ℂ] MPt}
    (M : Thm912LocalParentV1 (G p.1 p.2) x Z g e) :
    let O := G p.1 p.2
    let P := thm912MarkInV1 x e
    let Q := h4ReindexPointV1 O P
    (∃ old : H4OriginalRootAtEndpointV1 (α := α) O x,
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,x) old) ∧
    Thm912LocalReadingV1 Λ O x Z g e ∧ IsIndependentOperatorObjectV2 Λ Q ∧
    ∀ old : H4OriginalRootAtEndpointV1 (α := α) O x,
      ∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0, (P = id → HEq old root) ∧
        ∃ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0), HEq old o ∧ Thm912ReindexedRootV1 P o root := by
  subst Λ
  intro O P Q
  have hO := F.base.fibre p (F.base.pointParent_subset (F.base.pointCore_subset hs)).1
  have hRic := (ricci hO Z g M.isOpen M.zero M.connected M.lift M.analytic M.symmetric
    M.nondegenerate).2.2.2
  obtain ⟨W, hx, hW⟩ := hw
  obtain ⟨hI, hsky, hcanon, hroot, hP, hR, left, right, han, hd, hid, hQ, hmod, hein, hrec,
    clock, hq, ht, hdom, hact, htm, hcone, hframe, hsys, transport⟩ :=
      mark F p x hs W hW hx Z g M.isOpen M.point M.hol M.sky M.lift M.extension
        M.analytic M.symmetric hRic e M.orthogonal M.rulings
  exact ⟨hroot, ⟨hP, hR, left, right, han, hd, hid, hrec, hRic, hI, hsky, hcanon, hmod,
    hein, clock, hq, ht, hdom, hact, htm, hcone, hframe, hsys⟩, hQ, oldAt P hP transport⟩

/-- Recover the metric before choosing any retained point or frame.
Use the resulting local readings to supply the independence required
by the simultaneous refinement on the given cover. -/
private theorem S_9_12_retained_core_supply_v1_projective_v1_v1
    (frame : T_9_12_raw_frame_v1)
    (raw : T_9_12_raw_parent_v1)
    (ricci : T_9_12_original_local_ricci_v1)
    (mark : T_9_12_original_local_mark_v1_projective_v1)
    (sky : T_9_12_quantized_sky_module_refinement_v1_projective_v1) : T_9_12_retained_core_supply_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F Parent op inc
  have allPoints : ∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) Tin,
      let B := O p.1 p.2
      let Λ := L p.1 p.2
      ∃ g : MetricField, ∀ x : MPt, (p,x) ∈ F.base.pointCore →
        (∃ old : H4OriginalRootAtEndpointV1 (α := α) B x,
          h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,x) old) ∧
        (∀ Z, Parent B x Z → ∃ e : MPt ≃L[ℂ] MPt,
          Thm912RawParentV1 B x Z e ∧ (x = 0 → e = ContinuousLinearEquiv.refl ℂ MPt)) ∧
        ∀ Z e, Thm912RawParentV1 B x Z e →
          let P := thm912MarkInV1 x e
          let Q := h4ReindexPointV1 B P
          Thm912LocalParentV1 B x Z g e ∧
          (∀ (Z' : Set MPt) (g' : MetricField),
            (∀ y ∈ Z', Thm912PairingInFrameV1 (opToCalibratedAffine B) y 1 (g' y)) →
            EqOn g g' (Z ∩ Z')) ∧
          Thm912LocalReadingV1 Λ B x Z g e ∧ IsIndependentOperatorObjectV2 Λ Q ∧
          ∀ old : H4OriginalRootAtEndpointV1 (α := α) B x,
            ∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0, (P = id → HEq old root) ∧
              ∃ o : H4OriginalRootAtEndpointV1 (α := α) B (P 0),
                HEq old o ∧ Thm912ReindexedRootV1 P o root := by
    intro p hp B Λ
    have hO := F.base.fibre p hp
    obtain ⟨g, hg⟩ := raw hO
    refine ⟨g, ?_⟩
    intro x hs
    have frames : ∀ Z, Parent B x Z → ∃ e : MPt ≃L[ℂ] MPt,
        Thm912RawParentV1 B x Z e ∧ (x = 0 → e = ContinuousLinearEquiv.refl ℂ MPt) := by
      rintro Z ⟨ho, hz, hx, hc, hhol, hsky, hlift, hext⟩
      exact frame hO Z ho hz hc hhol hsky hlift hext x hx
    have hw := op (p,x) hs
    refine ⟨?_, frames, ?_⟩
    · obtain ⟨Z, hZ⟩ := inc (p,x) hs
      obtain ⟨e, M, _⟩ := frames Z hZ
      exact (atReachedPoint ricci mark F p x hs Λ rfl hw (hg x Z e M).1).1
    · intro Z e M P Q
      obtain ⟨localP, unique, _⟩ := hg x Z e M
      exact ⟨localP, unique, (atReachedPoint ricci mark F p x hs Λ rfl hw localP).2⟩
  have hInd : (∀ s ∈ F.base.pointCore, ∃ e : MPt ≃L[ℂ] MPt,
      let P := thm912MarkInV1 s.2 e
      P 0 = s.2 ∧ IsIndependentOperatorObjectV2 (L s.1.1 s.1.2)
        (h4ReindexPointV1 (O s.1.1 s.1.2) P)) := by
    intro s hs
    obtain ⟨g, hg⟩ := allPoints s.1 (F.base.pointParent_subset (F.base.pointCore_subset hs)).1
    obtain ⟨Z, hZ⟩ := inc s hs
    obtain ⟨_, frames, read⟩ := hg s.2 hs
    obtain ⟨e, M, _⟩ := frames Z hZ
    obtain ⟨_, _, reading, hQ, _⟩ := read Z e M
    exact ⟨e, reading.1, hQ⟩
  exact ⟨hInd, allPoints, fun Can β n W cover => sky Can β F n W cover hInd⟩


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_retained_core_supply_v1_projective_v1_v1
    (arg0 : T_4_2_sky_open_presentation)
    (arg1 : T_4_2_spin_sky_compact_homeomorph)
    (arg2 : T_6_3_tr3_p1p1_same_conv)
    (arg3 : T_h_4c2d_topological_closed_star_without_metric_v1)
    (arg4 : T_9_12_quantized_module_pairs_v1_projective_v1)
    (arg5 : T_9_12_raw_frame_v1)
    (arg6 : T_9_12_raw_parent_v1)
    (arg7 : T_9_12_original_local_ricci_v1)
    (arg8 : T_9_12_original_local_mark_v1_projective_v1) :
    T_9_12_retained_core_supply_v1_projective_v1 := by
  have aux0 : T_9_12_quantized_sky_refinement_v1_projective_v1 := @ProjectiveStep0.S_9_12_quantized_sky_refinement_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3)
  have aux1 : T_9_12_quantized_sky_module_refinement_v1_projective_v1 := @ProjectiveStep1.S_9_12_quantized_sky_module_refinement_v1_projective_v1_v1 (@aux0) (@arg4)
  exact @ProjectiveStep2.S_9_12_retained_core_supply_v1_projective_v1_v1 (@arg5) (@arg6) (@arg7) (@arg8) (@aux1)

end ProjectiveTwistorEinsteinGerms.Cards
end
