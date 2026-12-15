module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_separation_at_retained_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_original_separated_representative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_fixed_fibre_actual_quad_from_same_triples_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- A single centred packet per ordered pair of occurrences. The reverse
letter within this choice is the inverse in that very packet. -/
abbrev H4WholeOrderedBoxesV1
    {k : ℕ} {Z : Type}
    {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : (Fin 4 × Bool) → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : (Fin 4 × Bool) → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ u, H4S3OriginalReadOnRelativeOpenV1 G ref (V u) (native u))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt) :=
  ∀ b c, S3R4PickedEdgeWithCenteredCancellationV1 (Q b) (Q c) Ω p
    ((Q b).fromRef p z₀) ((Q c).fromRef p z₀)

/-- One open domain in the reference chart for every ordered selection of
four slots, including repetitions. The windows can depend on the parameter,
the operators and translations are read from the fixed ordered boxes. -/
def H4WholeMovingOnV1
    {k : ℕ} {Z : Type}
    {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : (Fin 4 × Bool) → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : (Fin 4 × Bool) → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ u, H4S3OriginalReadOnRelativeOpenV1 G ref (V u) (native u))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt)
    (E : H4WholeOrderedBoxesV1 Q Ω p z₀)
    (U : Set (H1PassiveParameterV1 k × P9Pt)) : Prop :=
  ∀ slot : Fin 4 → Fin 4 × Bool,
    let x := fun i => (Q (slot i)).fromRef p z₀
    let box := fun (i j : Fin 4) (_ : i < j) => E (slot i) (slot j)
    ∀ μ ∈ Prod.fst '' U, μ ∈ Ω ∧ (∀ i j hij, μ ∈ (box i j hij).par) ∧
    let H := fun (i j : Fin 4) (X : F1ZSym) =>
      if h : i < j then h2ContactTransOpLift (s3R4PickedCenterInverseV1 (x i)) ((box i j h).kF μ X)
      else if h' : j < i then (box j i h').kI μ (h2ContactTransOpLift (p9ToH2Pt (x j)) X)
      else X
    let F := fun (i j : Fin 4) (q : F1PhasePt) =>
      if i < j then s3R4PickedForwardPhaseV1 (Q (slot i)) (Q (slot j)) (x i) μ q
      else if j < i then s3R4PickedInversePhaseV1 (Q (slot j)) (Q (slot i)) (x j) μ q
      else q
    let P := s3LiteralQuadEulerAtFibre H
    ∃ N : Fin 4 → Set F1PhasePt,
      (∀ i, IsOpen (N i) ∧ f1IsConic (N i) ∧ N i ⊆ f1ConicSector ∧
        ∀ v ∈ N i, (μ,f1PhaseToContact v) ∈ V (slot i)) ∧
      (∀ z, (μ,z) ∈ U → ∀ t : ℂ, t ≠ 0 → ∀ i,
        let y := (Q (slot i)).fromRef μ z
        f1ContactToPhase y ((Q (slot i)).toFactor μ y * t) ∈ N i) ∧
      (∀ i j hij,
        N i ⊆ h2ContactTransPhase (s3R4PickedCenterInverseV1 (x i)) ⁻¹' h2ConicTube 0 (box i j hij).rt ∧
        N i ⊆ h2ContactTransPhase (s3R4PickedCenterInverseV1 (x i)) ⁻¹' h2ConicTube 0 (box i j hij).ri ∧
        N j ⊆ h2ConicTube (p9ToH2Pt (x j)) (box i j hij).rs ∧
        N j ⊆ h2ConicTube (p9ToH2Pt (x j)) (box i j hij).rr) ∧
      (∀ i j, MapsTo (F i j) (N i) (N j)) ∧
      (∀ i j, i ≠ j → f1IsSheafLocalOpMap (N j) (N i) (H i j) (F i j)) ∧
      (∀ i j, i < j →
        (∀ m X, f1ZIsAnalytic m (N j) X → f1ZEqOn (N j) (H j i (H i j X)) X) ∧
        (∀ m X, f1ZIsAnalytic m (N i) X → f1ZEqOn (N i) (H i j (H j i X)) X)) ∧
      S3FibreQuadOnLiteralWindows (N 0) (N 1) (N 2) (N 3) H F ∧
      f1ZEqOn (N 0) (f1ZProd 0 0 (P 0 1 2) (P 0 2 3))
        (f1ZProd 0 0 (H 0 1 (P 1 2 3)) (P 0 1 3))

/-- Pull the common moving domain back to the actual germ. All eight chart
reads on this parent are the original ones with their actual factors. -/
def H4WholeMovingParentV1
    {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2
      (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
    (x : Z) (i : Fin 4 × Bool → ι) (V : Fin 4 × Bool → Set Z) (A : Set Z) : Prop :=
  IsOpen A ∧ x ∈ A ∧
  ∃ hV : ∀ b, IsOpen (V b) ∧ x ∈ V b ∧ V b ⊆ H.chart (i b),
    let P := H1PassiveParameterV1 k
    let i₀ := i (0,false)
    let h₀ := (hV (0,false)).2.2 (hV (0,false)).2.1
    let c₀ := (H.coord i₀ ⟨x,h₀⟩).val.val
    let C := fun b (y : ↥(V b)) => (H.coord (i b) ⟨y.val,(hV b).2.2 y.property⟩).val.val
    ∃ (G : Set (P × P9Pt)) (ref : P → P9Pt → Z)
        (U : Fin 4 × Bool → Set (P × P9Pt)) (native : Fin 4 × Bool → P → P9Pt → Z)
        (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (U b) (native b)),
      IsOpen G ∧ c₀ ∈ G ∧ ref c₀.1 c₀.2 = x ∧
      (∀ y : ↥(H.cap i₀), ref y.val.val.1 y.val.val.2 = ((H.coord i₀).symm y).val) ∧
      (∀ b, IsOpen (Set.range (C b)) ∧ IsOpen (U b) ∧ U b ⊆ Set.range (C b) ∧
        C b ⟨x,(hV b).2.1⟩ ∈ U b ∧
        (∀ y : ↥(V b), native b (C b y).1 (C b y).2 = y.val) ∧
        (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ v) ∧
        (B b).fromRef = (fun p v => (O p.1 p.2).phiY i₀ (i b) v) ∧
        (B b).toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ v)) ∧
      ∃ (E : H4WholeOrderedBoxesV1 B F.param c₀.1 c₀.2) (R : Set (P × P9Pt)),
        IsOpen R ∧ c₀ ∈ R ∧ R ⊆ G ∧ H4WholeMovingOnV1 B F.param c₀.1 c₀.2 E R ∧
        ∀ y ∈ A, ∃ hy : y ∈ H.chart i₀,
          let c := (H.coord i₀ ⟨y,hy⟩).val.val
          c ∈ R ∧ ref c.1 c.2 = y ∧
          ∀ b, ∃ hb : y ∈ V b, let v := (B b).fromRef c.1 c.2
            (c.1,v) ∈ U b ∧ C b ⟨y,hb⟩ = (c.1,v) ∧ native b c.1 v = y

/-- Two arbitrary finite restrictions of original charts. The parent indexed
by a retained centre and four pairs of tags works on all closed tiles active
at a common point, even a point outside the retained set. -/
def H4WholeMovingRefinementV1
    {k : ℕ} {ι V E U C α β Z : Type} [TopologicalSpace Z] [T2Space Z]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2
      (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
    (K : Set Z) : Prop :=
  ∀ {I J : Type} [Finite I] [Finite J] (i : I → ι) (j : J → ι)
      (U : I → Set Z) (V : J → Set Z),
    (∀ b, IsOpen (U b) ∧ U b ⊆ H.chart (i b)) →
    (∀ b, IsOpen (V b) ∧ V b ⊆ H.chart (j b)) →
    K ⊆ ⋃ b, U b → K ⊆ ⋃ b, V b →
    ∃ parent : K → (Fin 4 → I × J) → Set Z,
      (∀ (x : K) (tags : Fin 4 → I × J), (∀ l, x.val ∈ U (tags l).1 ∩ V (tags l).2) →
        H4WholeMovingParentV1 F H x.val
          (fun b => if b.2 then j (tags b.1).2 else i (tags b.1).1)
          (fun b => if b.2 then V (tags b.1).2 else U (tags b.1).1)
          (parent x tags)) ∧
      let W : Set Z := ⋃ i, H.chart i
      let Kloc : Set W := Subtype.val ⁻¹' K
      Subtype.val '' Kloc = K ∧
      ∃ (n : ℕ) (T : Fin n × (I × J) → Set W) (center : Fin n → Kloc),
        Kloc ⊆ ⋃ a, T a ∧
        (∀ a, IsOpen (T a) ∧ IsCompact (closure (T a)) ∧
          closure (T a) ⊆ Subtype.val ⁻¹' (U a.2.1 ∩ V a.2.2)) ∧
        ∀ (a : Fin n × (I × J)) (t : Fin 4 → Fin n × (I × J)) (y : W),
          y ∈ T a → (∀ l, y ∈ T (t l)) →
          let tags := fun l => (t l).2
          let x : K := ⟨(center a.1).val.val,(center a.1).property⟩
          (∀ l, x.val ∈ U (tags l).1 ∩ V (tags l).2) ∧
          closure (T a) ⊆ Subtype.val ⁻¹' parent x tags ∧
          ∀ l, closure (T (t l)) ⊆ Subtype.val ⁻¹' parent x tags

/-- Full complex incidence and the finite moving fourfold law on one
separated original germ. No assertion identifies separately chosen
quantizations, or extends origin module data to distant physical points. -/
def H4WholeIncidenceMovingAtV1
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites) : Prop :=
    let P := H1PassiveParameterV1 k
    let A := fun i => ↥(h4c2dActualGermChartV1 O F.param i)
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (r : Setoid (Sigma A)) (q : ↥S → Quotient r) (π : Quotient r → P),
      IsOpenMap (Quotient.mk r) ∧
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) ∧
      Continuous π ∧ (∀ u, π (q u) = u.val.1.1) ∧ IsCompact (Set.range q) ∧
      (∀ u : ↥S, let y := h4c2dRetainedSkyReadV1 O u.val
            ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O F.param y.1,
              q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩) ∧
      ∃ (W : Set (Quotient r)), IsOpen W ∧ ∃ (keep : ∀ u, q u ∈ W) (hT : T2Space ↥W),
        letI := hT
        let w := fun u => (⟨q u,keep u⟩ : ↥W)
        ∃ H : H4OriginalSeparatedRepresentativeOnSameFamilyV2
            (Z := ↥W) F F.param F.base.pointCore ∅ (fun _ => False),
          F.base.pointCore ⊆ H.P_sky ∧
          (∀ i, H.cap i = h4c2dGermRestrictedLocusV1 r W i) ∧
          (∀ i (x : ↥(H.cap i)),
            ((H.coord i).symm x).val.val = h4c2dGermQuotientChartV1 r i x.val) ∧
          (∀ z : ↥W, z ∈ ⋃ i, H.chart i) ∧ IsCompact (Set.range w) ∧
          (∀ (u : ↥S) (i : ι) (y : P9Pt),
            let B := O u.val.1.1.1 u.val.1.1.2
            AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val) (i,y) ↔
            ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val = (u.val.1.1,y)) ∧
          (∀ u : ↥S,
            let B := O u.val.1.1.1 u.val.1.1.2
            ∃ (i : ι) (v : H3ModQ) (c : α),
              let σ := B.modPatch i
              P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) ∧
              (u.val.1,v) ∈ F.base.labelledCore i ∧ F.base.rootAtlas.index c = i ∧
              (u.val.1,v) ∈ F.base.rootCore c ∧
              ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val =
                (u.val.1.1,atlasCoord B.phiY (B.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)) ∧
          (∀ i j (p : P) (y z : P9Pt),
            (p,y) ∈ h4c2dActualGermCapV1 O F.param r W i →
            (p,z) ∈ h4c2dActualGermCapV1 O F.param r W j →
            (∃ (ps : ℕ → P) (ys : ℕ → P9Pt),
              (∀ n, ps n ∈ F.param ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
              Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
              Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
            y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z) ∧
          (∀ {I J : Type} [Finite I] [Finite J] (i : I → ι) (j : J → ι)
              (U : I → Set ↥W) (V : J → Set ↥W),
            (∀ b, IsOpen (U b) ∧ U b ⊆ H.chart (i b)) →
            (∀ b, IsOpen (V b) ∧ V b ⊆ H.chart (j b)) →
            Set.range w ⊆ ⋃ b, U b → Set.range w ⊆ ⋃ b, V b →
            ∃ (n : ℕ) (T : Fin n → Set ↥W) (l : Fin n → I) (m : Fin n → J),
              Set.range w ⊆ ⋃ b, T b ∧ ∀ b, IsOpen (T b) ∧
                IsCompact (h4ClosedStar T b) ∧ h4ClosedStar T b ⊆ U (l b) ∩ V (m b) ∧
                h4ClosedStar T b ⊆ H.chart (i (l b)) ∩ H.chart (j (m b))) ∧
          (∀ (u : ↥S) (i₀ : ι) (h₀ : w u ∈ H.chart i₀)
              {J : Type} [Finite J] (i : J → ι) (V : J → Set ↥W)
              (hV : ∀ b, IsOpen (V b) ∧ w u ∈ V b ∧ V b ⊆ H.chart (i b)),
            let c₀ := (H.coord i₀ ⟨w u,h₀⟩).val.val
            let C := fun b (x : ↥(V b)) => (H.coord (i b) ⟨x.val,(hV b).2.2 x.property⟩).val.val
            ∃ (G : Set (P × P9Pt)) (ref : P → P9Pt → ↥W)
              (U : J → Set (P × P9Pt)) (native : J → P → P9Pt → ↥W)
              (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (U b) (native b)),
              IsOpen G ∧ c₀ ∈ G ∧ ref c₀.1 c₀.2 = w u ∧
              (∀ x : ↥(H.cap i₀), ref x.val.val.1 x.val.val.2 = ((H.coord i₀).symm x).val) ∧
              ∀ b, IsOpen (Set.range (C b)) ∧ IsOpen (U b) ∧ U b ⊆ Set.range (C b) ∧
                C b ⟨w u,(hV b).2.1⟩ ∈ U b ∧
                (∀ x : ↥(V b), native b (C b x).1 (C b x).2 = x.val) ∧
                (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ v) ∧
                (B b).fromRef = (fun p v => (O p.1 p.2).phiY i₀ (i b) v) ∧
                (B b).toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ v)) ∧
          (∀ (u : ↥S) (i : ι) (h : w u ∈ H.chart i),
            (H.coord i ⟨w u,h⟩).val.val.1 = u.val.1.1) ∧
          H4WholeMovingRefinementV1 F H (Set.range w)

end ProjectiveTwistorEinsteinGerms.Cards
end
