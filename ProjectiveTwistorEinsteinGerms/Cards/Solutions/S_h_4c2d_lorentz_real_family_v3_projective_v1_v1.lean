module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_real_family_v3_projective_v1
public import Mathlib.Topology.Compactness.LocallyCompact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_two_fixed_presentations_one_all_overlap_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_moving_fourfold_same_boxes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Filter Set Topology
open scoped Topology

/-- Carry two independent finite families of actual open occurrences
through one finite all-overlap refinement in the supplied separated
germ. The retained set is read back exactly and each tile keeps its
two original tags. The needed local analytic parents are input at the
actual retained points, not assumed on the yet-unconstructed refinement. -/
private def T_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β Z : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    [TopologicalSpace Z] [T2Space Z]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    {Ω : Set (H1PassiveParameterV1 k)} {Kc Kr : Set (H1PassivePointV1 k)}
    {realRay : H4RetainedSkyInputV1 k → Prop}
    (S : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := Z) F Ω Kc Kr realRay),
    let W : Set Z := ⋃ i, S.chart i
    ∀ {A B : Type} [Finite A] [Finite B] (K : Set Z)
      (U₁ : A → Set Z) (U₂ : B → Set Z) (r : ℕ)
      (parent : K → (Fin r → A × B) → Set Z),
    let Kloc : Set W := Subtype.val ⁻¹' K
    let P₁ : A → Set W := fun i => Subtype.val ⁻¹' U₁ i
    let P₂ : B → Set W := fun i => Subtype.val ⁻¹' U₂ i
    IsOpen Ω → Ω ⊆ F.param → IsCompact K → K ⊆ W →
    (∀ i, IsOpen (U₁ i)) → (∀ i, IsOpen (U₂ i)) →
    K ⊆ ⋃ i, U₁ i → K ⊆ ⋃ i, U₂ i →
    (∀ (x : K) (i : Fin r → A × B),
      (∀ j, x.val ∈ U₁ (i j).1 ∩ U₂ (i j).2) →
      IsOpen (parent x i) ∧ x.val ∈ parent x i) →
    Subtype.val '' Kloc = K ∧
    ∃ (n : ℕ) (V : Fin n × (A × B) → Set W) (center : Fin n → Kloc),
      Kloc ⊆ ⋃ a, V a ∧ (∀ a, IsOpen (V a) ∧ closure (V a) ⊆ P₁ a.2.1 ∩ P₂ a.2.2) ∧
      ∀ (a : Fin n × (A × B)) (t : Fin r → Fin n × (A × B)) (y : W),
        y ∈ V a → (∀ k, y ∈ V (t k)) →
        let tags := fun k => (t k).2
        let x : K := ⟨(center a.1).val.val,(center a.1).property⟩
        (∀ k, x.val ∈ U₁ (tags k).1 ∩ U₂ (tags k).2) ∧
        closure (V a) ⊆ Subtype.val ⁻¹' parent x tags ∧
        ∀ k, closure (V (t k)) ⊆ Subtype.val ⁻¹' parent x tags
end

-- Proof adapted from S_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Filter Set Topology
open scoped Topology

private theorem S_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_projective_v1_v1
    (hLocal : T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1)
    (hRefine : T_h_4c2d_two_fixed_presentations_one_all_overlap_refinement_v1) :
    T_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_projective_v1 := by
  intro k ι V E U C α β Z _ _ _ _ _ _ _ _ _ a Tin R D L O sites F Ω Kc Kr realRay S W
    A B _ _ K U₁ U₂ r parent Kloc P₁ P₂ hΩ hΩF hK hKW hO₁ hO₂ hCov₁ hCov₂ hP
  let hWCompact : LocallyCompactSpace W := (hLocal F S hΩ hΩF).2
  have hRange : K ⊆ Set.range (Subtype.val : W → Z) := fun z hz => ⟨⟨z,hKW hz⟩,rfl⟩
  have hKloc : IsCompact Kloc := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK hRange
  let P (x : Kloc) (i : Fin r → A × B) : Set W :=
    Subtype.val ⁻¹' parent ⟨x.val.val,x.property⟩ i
  have hP' (x : Kloc) (i : Fin r → A × B)
      (hi : ∀ j, x.val ∈ P₁ (i j).1 ∩ P₂ (i j).2) :
      IsOpen (P x i) ∧ x.val ∈ P x i := by
    obtain ⟨ho, hx⟩ := hP ⟨x.val.val,x.property⟩ i hi
    exact ⟨ho.preimage continuous_subtype_val,hx⟩
  have hCover₁ : Kloc ⊆ ⋃ i, P₁ i := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCov₁ hz)
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hCover₂ : Kloc ⊆ ⋃ i, P₂ i := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCov₂ hz)
    exact mem_iUnion.mpr ⟨i,hi⟩
  refine ⟨image_preimage_eq_of_subset hRange, ?_⟩
  exact @hRefine W A B _ _ hWCompact _ _ Kloc P₁ P₂ r P hKloc (fun i => (hO₁ i).preimage continuous_subtype_val)
    (fun i => (hO₂ i).preimage continuous_subtype_val) hCover₁ hCover₂ hP'


end ProjectiveStep0
end

-- Local proposition from T_h_4c2d_whole_incidence_moving_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- H.1 and H.4 (4711–4727). At every original incidence, including
moving skies, realize the local fourfold law on a common finite refinement
of any two open restrictions, keeping both sets of original labels. -/
private def T_h_4c2d_whole_incidence_moving_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
    IsH1SeparatedAtRetainedIncidenceV1Projective F → H4WholeIncidenceMovingAtV1Projective F
end

-- Proof adapted from S_h_4c2d_whole_incidence_moving_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- The two first positions may realize any ordered pair, even a repeated
occurrence. Pick once per pair. Only then intersect the reference domains
for all assignments of the four letters. -/
private theorem wholeFiniteIntersection
    (hMove : T_h_4c2d_moving_fourfold_same_boxes_v1)
    {k : ℕ} {Z : Type}
    {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : (Fin 4 × Bool) → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : (Fin 4 × Bool) → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ u, H4S3OriginalReadOnRelativeOpenV1 G ref (V u) (native u))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt)
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hG : (p,z₀) ∈ G) (hGo : IsOpen G)
    (hV : ∀ u, IsOpen (V u)) :
    ∃ (E : H4WholeOrderedBoxesV1 Q Ω p z₀) (R : Set (H1PassiveParameterV1 k × P9Pt)),
      IsOpen R ∧ (p,z₀) ∈ R ∧ R ⊆ G ∧ H4WholeMovingOnV1 Q Ω p z₀ E R := by
  classical
  have h := hMove Q Ω p z₀ hΩ hp hG hGo hV
  have hE (b c : Fin 4 × Bool) :
      Nonempty (S3R4PickedEdgeWithCenteredCancellationV1 (Q b) (Q c) Ω p
        ((Q b).fromRef p z₀) ((Q c).fromRef p z₀)) := by
    let s : Fin 4 → Fin 4 × Bool := fun i => if i = 0 then b else c
    obtain ⟨box⟩ := (h s).1
    exact ⟨box 0 1 (by decide)⟩
  let E : H4WholeOrderedBoxesV1 Q Ω p z₀ := fun b c => Classical.choice (hE b c)
  have hSlot (s : Fin 4 → Fin 4 × Bool) :=
    (h s).2 (fun i j _ => E (s i) (s j))
  choose U hU using hSlot
  let R := G ∩ ⋂ s, U s
  have hRo : IsOpen R := hGo.inter (isOpen_iInter_of_finite fun s => (hU s).1)
  have hR : (p,z₀) ∈ R := ⟨hG,mem_iInter.mpr fun s => (hU s).2.1⟩
  refine ⟨E,R,hRo,hR,inter_subset_left,?_⟩
  intro slot x box μ hμ
  have hs : R ⊆ U slot := fun _ hx => mem_iInter.mp hx.2 slot
  obtain ⟨ha,hb,N,hN,hMarks,hRest⟩ := (hU slot).2.2.2 μ (Set.image_mono hs hμ)
  exact ⟨ha,hb,N,hN,fun z hz => hMarks z (hs hz),hRest⟩

/-- Read a common chart occurrence in all eight native restrictions.
The parent is open in the actual separated germ. -/
private theorem wholeOriginalParent
    (hMove : T_h_4c2d_moving_fourfold_same_boxes_v1)
    {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
      (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
    (x : Z) (i : Fin 4 × Bool → ι) (V : Fin 4 × Bool → Set Z)
    (hV : ∀ b, IsOpen (V b) ∧ x ∈ V b ∧ V b ⊆ H.chart (i b)) :
    let P := H1PassiveParameterV1 k
    let i₀ := i (0,false)
    let h₀ := (hV (0,false)).2.2 (hV (0,false)).2.1
    let c₀ := (H.coord i₀ ⟨x,h₀⟩).val.val
    let C := fun b (y : ↥(V b)) => (H.coord (i b) ⟨y.val,(hV b).2.2 y.property⟩).val.val
    ∀ (G : Set (P × P9Pt)) (ref : P → P9Pt → Z)
        (U : Fin 4 × Bool → Set (P × P9Pt)) (native : Fin 4 × Bool → P → P9Pt → Z)
        (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (U b) (native b)),
      IsOpen G → c₀ ∈ G → ref c₀.1 c₀.2 = x →
      (∀ y : ↥(H.cap i₀), ref y.val.val.1 y.val.val.2 = ((H.coord i₀).symm y).val) →
      (∀ b, IsOpen (Set.range (C b)) ∧ IsOpen (U b) ∧ U b ⊆ Set.range (C b) ∧
        C b ⟨x,(hV b).2.1⟩ ∈ U b ∧
        (∀ y : ↥(V b), native b (C b y).1 (C b y).2 = y.val) ∧
        (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ v) ∧
        (B b).fromRef = (fun p v => (O p.1 p.2).phiY i₀ (i b) v) ∧
        (B b).toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ v)) →
      ∃ A, H4WholeMovingParentV1Projective F H x i V A := by
  intro P i₀ h₀ c₀ C G ref U native B hGo hG hMark hRef hB
  have hp : c₀.1 ∈ F.param := (H.coord i₀ ⟨x,h₀⟩).val.property.1
  obtain ⟨E,R,hRo,hR,hRG,hWindows⟩ :=
    wholeFiniteIntersection hMove B F.param c₀.1 c₀.2 F.param_open hp hG hGo
      (fun b => (hB b).2.1)
  let coord (z : ↥(H.chart i₀)) := (H.coord i₀ z).val.val
  have hc : Continuous coord :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (H.coord i₀).continuous)
  let A := (Subtype.val '' (coord ⁻¹' R)) ∩ ⋂ b, V b
  have ho : IsOpen A :=
    ((H.chart_open i₀).isOpenEmbedding_subtypeVal.isOpenMap _ (hRo.preimage hc)).inter
      (isOpen_iInter_of_finite fun b => (hV b).1)
  have hx : x ∈ A := ⟨⟨⟨x,h₀⟩,hR,rfl⟩,mem_iInter.mpr fun b => (hV b).2.1⟩
  refine ⟨A,ho,hx,hV,G,ref,U,native,B,hGo,hG,hMark,hRef,hB,E,R,hRo,hR,hRG,hWindows,?_⟩
  rintro _ ⟨⟨y,hy,rfl⟩,hAll⟩
  change coord y ∈ R at hy
  have href : ref (coord y).1 (coord y).2 = y.val :=
    (hRef (H.coord i₀ y)).trans (congrArg Subtype.val ((H.coord i₀).symm_apply_apply y))
  refine ⟨y.property,hy,href,?_⟩
  intro b
  have hb : y.val ∈ V b := mem_iInter.mp hAll b
  let z : ↥(H.chart (i b)) := ⟨y.val,(hV b).2.2 hb⟩
  have hStep := (H.same i₀ (i b) y z).mp rfl
  obtain ⟨_,_,_,_,hNative,_,hFrom,_⟩ := hB b
  let v := (B b).fromRef (coord y).1 (coord y).2
  have he : C b ⟨y.val,hb⟩ = ((coord y).1,v) := by
    refine Prod.ext hStep.1.symm ?_
    unfold v
    rw [hFrom]
    exact hStep.2.2.symm
  have hn := hNative ⟨y.val,hb⟩
  rw [he] at hn
  exact ⟨hb,(B b).from_mem (coord y) (hRG hy),he,hn⟩

/-- Use the compact closed stars of the first cover as an outer compact
buffer. Later cuts preserve both original labels. -/
private theorem wholeCompactBuffer
    {Z : Type} [TopologicalSpace Z] [T2Space Z] {K : Set Z}
    {n : ℕ} (T : Fin n → Set Z) (hCover : K ⊆ ⋃ b, T b)
    (hOpen : ∀ b, IsOpen (T b)) (hStar : ∀ b, IsCompact (h4ClosedStar T b)) :
    ∃ A : Set Z, IsOpen A ∧ K ⊆ A ∧ IsCompact (closure A) := by
  classical
  have hc : IsCompact (⋃ b, h4ClosedStar T b) := isCompact_iUnion hStar
  refine ⟨⋃ b, T b, isOpen_iUnion hOpen, hCover,
    hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)⟩
  intro z hz
  obtain ⟨b,hb⟩ := mem_iUnion.mp hz
  have hzb : z ∈ closure (T b) := subset_closure hb
  have hmeet : (closure (T b) ∩ closure (T b)).Nonempty := ⟨z,hzb,hzb⟩
  refine mem_iUnion.mpr ⟨b,?_⟩
  unfold h4ClosedStar
  refine mem_iUnion.mpr ⟨b,?_⟩
  rwa [ite_eq_left hmeet]

/-- Choose actual parents for valid tuples before forming the cover.
The arbitrary value at an invalid tuple can never be used by an active
overlap, by the centre condition in the two-choice theorem. -/
private theorem wholeRefine
    (hTwo : T_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_projective_v1)
    {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
      (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
    (K : Set Z) (hK : IsCompact K) (hAll : ∀ z : Z, z ∈ ⋃ i, H.chart i)
    (hBuffer : ∃ A : Set Z, IsOpen A ∧ K ⊆ A ∧ IsCompact (closure A))
    (hLocal : ∀ x ∈ K, ∀ (i : Fin 4 × Bool → ι) (V : Fin 4 × Bool → Set Z),
      (∀ b, IsOpen (V b) ∧ x ∈ V b ∧ V b ⊆ H.chart (i b)) →
      ∃ A, H4WholeMovingParentV1Projective F H x i V A) :
    H4WholeMovingRefinementV1Projective F H K := by
  classical
  intro I J _ _ i j U V hU hV hKU hKV
  let label (t : Fin 4 → I × J) (b : Fin 4 × Bool) :=
    if b.2 then j (t b.1).2 else i (t b.1).1
  let cap (t : Fin 4 → I × J) (b : Fin 4 × Bool) :=
    if b.2 then V (t b.1).2 else U (t b.1).1
  have hChoose (x : K) (t : Fin 4 → I × J) :
      ∃ A, (∀ l, x.val ∈ U (t l).1 ∩ V (t l).2) →
        H4WholeMovingParentV1Projective F H x.val (label t) (cap t) A := by
    by_cases hx : ∀ l, x.val ∈ U (t l).1 ∩ V (t l).2
    · have hcap (b : Fin 4 × Bool) :
          IsOpen (cap t b) ∧ x.val ∈ cap t b ∧ cap t b ⊆ H.chart (label t b) := by
        rcases b with ⟨l, _ | _⟩
        · exact ⟨(hU _).1,(hx l).1,(hU _).2⟩
        · exact ⟨(hV _).1,(hx l).2,(hV _).2⟩
      obtain ⟨A,hA⟩ := hLocal x.val x.property (label t) (cap t) hcap
      exact ⟨A,fun _ => hA⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose parent hParent using hChoose
  refine ⟨parent,hParent,?_⟩
  intro W Kloc
  obtain ⟨A,hAo,hKA,hAc⟩ := hBuffer
  let U' (b : I) := U b ∩ A
  have hKU' : K ⊆ ⋃ b, U' b := by
    intro x hx
    obtain ⟨b,hb⟩ := mem_iUnion.mp (hKU hx)
    exact mem_iUnion.mpr ⟨b,hb,hKA hx⟩
  have hP (x : K) (t : Fin 4 → I × J)
      (ht : ∀ l, x.val ∈ U' (t l).1 ∩ V (t l).2) :
      IsOpen (parent x t) ∧ x.val ∈ parent x t := by
    have h := hParent x t (fun l => ⟨(ht l).1.1,(ht l).2⟩)
    exact ⟨h.1,h.2.1⟩
  obtain ⟨he,n,T,center,hCov,hCap,hBoth⟩ :=
    hTwo F H K U' V 4 parent F.param_open (Set.Subset.refl _) hK (fun z _ => hAll z)
      (fun b => (hU b).1.inter hAo) (fun b => (hV b).1) hKU' hKV hP
  refine ⟨he,n,T,center,hCov,?_,?_⟩
  · have hRange : closure A ⊆ Set.range (Subtype.val : W → Z) :=
      fun z _ => ⟨⟨z,hAll z⟩,rfl⟩
    have hC : IsCompact ((Subtype.val : W → Z) ⁻¹' closure A) :=
      IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hAc hRange
    intro b
    have hs := (hCap b).2
    refine ⟨(hCap b).1,hC.of_isClosed_subset isClosed_closure ?_,?_⟩
    · exact fun _ hz => subset_closure (hs hz).1.2
    · exact fun _ hz => ⟨(hs hz).1.1,(hs hz).2⟩
  · intro b t y hy ht
    obtain ⟨hTags,hb,hT⟩ := hBoth b t y hy ht
    exact ⟨fun l => ⟨(hTags l).1.1,(hTags l).2⟩,hb,hT⟩

/-- Use the separated representative once. Everything below lives on its
own open germ, including the finite family of fourfold comparisons. -/
private theorem S_h_4c2d_whole_incidence_moving_v1_projective_v1_v1
    (hFull : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (hTwo : T_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_projective_v1)
    (hMove : T_h_4c2d_moving_fourfold_same_boxes_v1) :
    T_h_4c2d_whole_incidence_moving_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F hSep
  unfold H4WholeIncidenceMovingAtV1Projective
  intro P A S
  obtain ⟨r,q,π,hOpen,hr,hπ,hPar,hCompact,hRead,W,hWo,keep,hT,hMore⟩ := hFull F hSep
  let w := fun u => (⟨q u,keep u⟩ : ↥W)
  obtain ⟨H,hOwn,hCap,hGraph,hAll,hK,hEntry,hLabels,hB2,hStar,hCommon,_⟩ := hMore
  refine ⟨r,q,π,hOpen,hr,hπ,hPar,hCompact,hRead,W,hWo,keep,hT,H,hOwn,hCap,hGraph,hAll,hK,
    hEntry,hLabels,hB2,hStar,hCommon,?_,?_⟩
  · intro u i hi
    obtain ⟨j,_,_,_,_,_,_,hj,hj'⟩ := hLabels u
    have he := ((H.same i j ⟨w u,hi⟩ ⟨w u,hj⟩).mp rfl).1
    exact he.trans (congrArg Prod.fst hj')
  · have hOld (i : ι) : IsOpen (H.chart i) ∧ H.chart i ⊆ H.chart (id i) :=
      ⟨H.chart_open i,Set.Subset.refl _⟩
    have hCov : Set.range w ⊆ ⋃ i, H.chart i := fun x _ => hAll x
    obtain ⟨_,T,_,_,hCover,hStars⟩ := hStar id id H.chart H.chart hOld hOld hCov hCov
    have hBuffer := wholeCompactBuffer T hCover (fun i => (hStars i).1)
      (fun i => (hStars i).2.1)
    intro I J _ _ l m
    refine wholeRefine hTwo F H (Set.range w) hK hAll hBuffer ?_ l m
    rintro _ ⟨u,rfl⟩ i V hV
    let i₀ := i (0,false)
    have h₀ : w u ∈ H.chart i₀ := (hV (0,false)).2.2 (hV (0,false)).2.1
    obtain ⟨G,ref,U,native,B,hGo,hG,hMark,hRef,hB⟩ := hCommon u i₀ h₀ i V hV
    exact wholeOriginalParent hMove F H (w u) i V hV G ref U native B hGo hG hMark hRef hB


end ProjectiveStep1
end

-- Proof adapted from S_h_4c2d_lorentz_real_family_v3_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2

/-- Convert the original germ to relative separation once. Apply both
constructions to that same family and separation proof. -/
private theorem S_h_4c2d_lorentz_real_family_v3_projective_v1_v1
    (hSep : T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1)
    (hMove : T_h_4c2d_whole_incidence_moving_v1_projective_v1)
    (hReal : T_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1) :
    T_h_4c2d_lorentz_real_family_v3_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F
  have h : HasH1FaithfulSeparatedGermAtV3Projective F ↔ IsH1SeparatedAtRetainedIncidenceV1Projective F := hSep F
  refine ⟨h, fun hGerm => ?_⟩
  have hs := h.mp hGerm
  exact ⟨hMove F hs, hReal F hs⟩


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_lorentz_real_family_v3_projective_v1_v1
    (arg0 : T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1)
    (arg1 : T_h_4c2d_two_fixed_presentations_one_all_overlap_refinement_v1)
    (arg2 : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (arg3 : T_h_4c2d_moving_fourfold_same_boxes_v1)
    (arg4 : T_h_4c2d_h1_separated_germ_iff_retained_separation_v1_projective_v1)
    (arg5 : T_h_4c2d_lorentz_fine_family_with_descent_v1_projective_v1) :
    T_h_4c2d_lorentz_real_family_v3_projective_v1 := by
  have aux0 : T_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_projective_v1 := @ProjectiveStep0.S_h_4c2d_two_choice_all_overlap_refinement_in_same_original_open_germ_v2_projective_v1_v1 (@arg0) (@arg1)
  have aux1 : T_h_4c2d_whole_incidence_moving_v1_projective_v1 := @ProjectiveStep1.S_h_4c2d_whole_incidence_moving_v1_projective_v1_v1 (@arg2) (@aux0) (@arg3)
  exact @ProjectiveStep2.S_h_4c2d_lorentz_real_family_v3_projective_v1_v1 (@arg4) (@aux1) (@arg5)

end ProjectiveTwistorEinsteinGerms.Cards
end
