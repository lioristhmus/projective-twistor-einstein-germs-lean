module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix


/-- The source family, with *one* set of chart indices and angular patches,
has a projective H.1 presentation on an open product about the whole disk.
The diagram is arbitrary. Its buffers and the actual analytic contact
and operator data survive the restriction. -/
def T_9_12_generated_projective_entry_v1 : Prop :=
  ∀ {P : GenerationPresentation} (_hP : IsGenerationPresentation P) (src : TracedRootedClockSkySource P)
    {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let B := tracedRootedSourceNormalization src a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := D.Ω
    let F := GenerationParam k × ℂ
    let N := Ω ×ˢ ball (0 : ℂ) v.Re
    let M := a.retained ×ˢ closedBall (0 : ℂ) 1
    let X := fun (s : F) => B.ray s.1 s.2
    let φ := fun (s : F) => (X s).2.2.1
    let α := fun (s : F) => (X s).2.2.2.1
    let c := fun (s : F) => (X s).2.2.2.2.1
    let aff := fun (s : F) (i j : K5Chart) z => (storedAffine (B.Y s.1 s.2) i j (z,0)).2
    let I := closedBall (0 : ℂ × ℂ) 1
    let E := ℂ × GenerationParam k
    let Sp := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let Φ := fun i j (s : ℂ) (μ : E) q => Sp j i μ.2 0 (Sp i j μ.2 (s * μ.1) q)
    let Ψ := fun i j (s : ℂ) (μ : E) q => Sp j i μ.2 (s * μ.1) (Sp i j μ.2 0 q)
    let H := fun i j (s : ℂ) (μ : E) (q : F1PhasePt) => ∑ r : Fin 3,
      (Φ i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × E × F1PhasePt =>
        Φ i j x.1 x.2.1 x.2.2) (s, μ, q) (1, 0, 0)).1 r
    let b := fun i j s μ => f1OfDrop 1 (f1SkewLift (H i j s μ))
    let lift := fun i j s μ => f4OrientedOverlapMap v.isFwd h5K5RefOp
      (fun i j t => b i j t μ) (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let G := fun i j s μ => f4OrientedGen v.isFwd h5K5RefOp
      (fun i j t => b i j t μ) (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let Assoc := fun i j l s μ => f4NegUnitZ (fun t =>
      f4TripleGen (lift i j t μ 1) (lift j l t μ 1) (lift l i t μ 1)
        (G i j t μ) (G j l t μ) (G i l t μ)) s
    (∀ r : ℝ, 1 < r → ∃ Δ : ConditionedDiagramData k Empty Empty Empty Empty,
      IsConditionedFiniteDiagram a r Δ) ∧
    ∃ (A : Set F) (d r : ℝ) (V : Set P9Pt) (L : K5Chart → K5Chart → Set P9Pt)
        (C : F → CalibratedAffineTuple K5Chart) (Y : K5Chart → F × MPt → ℂ × ℂ → P9Pt)
        (n : ℕ) (ref : Fin n → K5Chart) (U : Fin n → Set P9Pt)
        (K : Fin n → Set (ℂ × ℂ)) (Z : F → CalibratedAffineTuple (Fin n))
        (frame : F → MPt → Fin n → ℂ × ℂ → ℂ)
        (Op : F → IndependentOperatorTuple (Fin n)),
      let Pt := A ×ˢ ball (0 : MPt) d
      let τ := fun j => ((ref j).2,(ref j).1)
      (∀ {V' E' U' C' : Type} [Fintype V'] [Fintype E'] [Fintype U'] [Fintype C']
        (r₀ : ℝ) (Δ : ConditionedDiagramData k V' E' U' C'),
        IsConditionedFiniteDiagram a r₀ Δ →
        ∃ (W : Set (GenerationParam k)) (Tin : ℝ),
          let a₀ : GenerationInput k := {a with base := W}
          let G₀ := W ×ˢ ball (0 : ℂ) Tin
          let sites := M ×ˢ ({0} : Set MPt)
          let O := fun p t => Op (p,t)
          let K₀ := fun i => sites ×ˢ ((fun q : ℂ × ℂ => (![q.1,q.2] : H3ModQ)) '' K i)
          1 < Tin ∧ Tin ≤ r₀ ∧ W ⊆ a.base ∧ IsGenerationInput a₀ ∧
          IsConditionedFiniteDiagram a₀ Tin Δ ∧ G₀ ⊆ A ∧ M ⊆ G₀ ∧
          (∀ i j l m, IsOpen {z : F × F1PhasePt | z.1 ∈ G₀ ∧
            z.2 ∈ (Op z.1).O4Op i j l m}) ∧
          ∃ (m : ℕ) (α : Type) (finite : Fintype α), letI := finite
            ∃ G : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := Fin m)
              a₀ Tin 1 Δ (fun p t => t * a.label p) O sites,
            G.base.pointParent = G₀ ×ˢ ball (0 : MPt) d ∧
            G.base.pointCore = sites ∧ G.base.labelledCore = K₀ ∧
            G.param = G₀ ∧ G.skyParent = G₀ ×ˢ ball (0 : MPt) d ∧
            IsH1SeparatedAtRetainedIncidenceV1Projective G) ∧
      IsOpen A ∧ M ⊆ A ∧ A ⊆ N ∧ 0 < d ∧ 1 < r ∧
      (∀ i, ∀ q ∈ I, ∃ j, ref j = i ∧ q ∈ K j) ∧
      (∀ j, IsOpen (U j) ∧ U j ⊆ V ∧ IsCompact (K j) ∧ K j ⊆ I ∧
        ∀ t ∈ Pt, MapsTo (Y (ref j) t) (K j) (U j)) ∧
      (∀ i j, IsOpen (L i j) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => φ t.1 i j t.2) (N ×ˢ closure (L i j)) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => c t.1 i j t.2) (N ×ˢ closure (L i j)) ∧
        AnalyticOnNhd ℂ (fun t : F × P9Pt => aff t.1 i j t.2) (N ×ˢ closure (L i j))) ∧
      (∀ s ∈ A, let X₀ := C s
        IsCalibratedAffineObject (s.2 * a.label s.1) X₀ ∧ h4IsDarbouxCalibratedAffine X₀ ∧
        X₀.U = (fun _ => V) ∧
        X₀.O = (fun i j => {z ∈ V | z ∈ L i j ∧ φ s i j z ∈ V}) ∧
        X₀.phi = φ s ∧ X₀.alpha = α s ∧ X₀.c = c s ∧ X₀.a = aff s ∧ X₀.e0 = 1 ∧ X₀.beta0 = 1 ∧
        ∃ g, CalibratedAffineRecovers X₀ g ∧ RayRecoversT (X s) g ∧
          IsMarkedEinsteinGerm (s.2 * a.label s.1) g) ∧
      (∀ i, ∀ s ∈ M, ∀ q ∈ I,
        AnalyticAt ℂ (h5AN49PositionClock P u.W B i) (s,0,q) ∧
        (fun t : MPt × (ℂ × ℂ) => (C s).tau t.1 i.2 i.1 t.2 i) =ᶠ[𝓝 (0,q)]
          fun t => h5AN49PositionClock P u.W B i (s,t)) ∧
      (∀ s ∈ A, let H := Z s; let X := C s
        ∃ (h_to : CalibratedAffineHom K5Chart (Fin n))
          (h_from : CalibratedAffineHom (Fin n) K5Chart),
      IsCalibratedAffineObject (s.2 * a.label s.1) H ∧
      h4IsDarbouxCalibratedAffine H ∧
      H.U = U ∧
      (∀ a b, H.O a b = {y ∈ X.O (ref a) (ref b) | y ∈ U a ∧ X.phi (ref a) (ref b) y ∈ U b}) ∧
      (∀ a b, H.phi a b = X.phi (ref a) (ref b)) ∧
      (∀ a, H.alpha a = X.alpha (ref a)) ∧
      (∀ a b, H.c a b = X.c (ref a) (ref b)) ∧
      (∀ a b, H.a a b = X.a (ref a) (ref b)) ∧
      (∀ x ab1 ab2 z a, H.tau x ab1 ab2 z a = X.tau x ab1 ab2 z (ref a)) ∧
      H.e0 = X.e0 ∧ H.beta0 = X.beta0 ∧
      (∀ a b, IsAtlasHolOn H.O H.phi (ball (0 : MPt) d ×ˢ Set.univ)
        (fun y : MPt × (ℂ × ℂ) => H.Q y.1 a b y.2)) ∧
      (∀ x ∈ ball (0 : MPt) d, IsSkyAt H.O H.phi H.alpha H.c H.Q x) ∧
      (∀ x ∈ ball (0 : MPt) d, ∀ (a b : Bool) (z : ℂ × ℂ) (i : Fin n),
        AtlasInChart H.O (H.Q x a b z) i →
        AtlasInChart X.O (X.Q x a b z) (ref i) ∧
        atlasCoord H.phi (H.Q x a b z) i = atlasCoord X.phi (X.Q x a b z) (ref i)) ∧
      (∀ x ∈ ball (0 : MPt) d, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a ∧
          AtlasSame X.O X.phi (ref a, atlasCoord H.phi (H.Q x ab1 ab2 z) a) (X.Q x ab1 ab2 z)) ∧
        (∀ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a →
          AtlasSame X.O X.phi (ref a, atlasCoord H.phi (H.Q x ab1 ab2 z) a) (X.Q x ab1 ab2 z)) ∧
        (∀ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a ↔
          AtlasInChart X.O (X.Q x ab1 ab2 z) (ref a) ∧
            atlasCoord X.phi (X.Q x ab1 ab2 z) (ref a) ∈ U a)) ∧
      h_to.base = id ∧ h_from.base = id ∧
      (∀ i, h_to.Vsrc i = {y ∈ X.U i | ∃ a : Fin n, y ∈ X.O i (ref a) ∧ X.phi i (ref a) y ∈ U a}) ∧
      (∀ i a y, h_to.unit i a y = X.c i (ref a) y ∧ h_to.shift i a y = X.a i (ref a) y) ∧
      (∀ (p : K5Chart × P9Pt) (q : Fin n × P9Pt),
        AtlasMapsTo X.O X.phi H.O H.phi h_to.Vsrc h_to.f p q ↔
          ∃ a y, y ∈ U a ∧ AtlasSame X.O X.phi p (ref a, y) ∧ AtlasSame H.O H.phi (a, y) q) ∧
      IsCalibratedAffineComparison X H h_to ∧
      IsCalibratedAffineComparison H X h_from ∧
      CalibratedAffineComparisonGermEq X X
        (h4CompAffHom H h_to h_from) (idCalibratedAffineHom X) ∧
      CalibratedAffineComparisonGermEq H H
        (h4CompAffHom X h_from h_to) (idCalibratedAffineHom H)) ∧
      (∀ t ∈ Pt, ∀ b e q j, let R := Z t.1
        (AtlasInChart R.O (R.Q t.2 b e q) j ↔
          ∃ w ∈ ball (0 : ℂ × ℂ) r, P1P1Same b e q (τ j).1 (τ j).2 w ∧ Y (ref j) t w ∈ U j) ∧
        (∀ w, P1P1Same b e q (τ j).1 (τ j).2 w → AtlasInChart R.O (R.Q t.2 b e q) j →
          w ∈ ball (0 : ℂ × ℂ) r ∧ Y (ref j) t w ∈ U j ∧ atlasCoord R.phi (R.Q t.2 b e q) j = Y (ref j) t w)) ∧
      let R :=  fun b e j => {z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ Pt ∧
        AtlasInChart (Z z.1.1).O ((Z z.1.1).Q z.1.2 b e z.2) j}
      (∀ b e j, IsOpen (R b e j) ∧ AnalyticOnNhd ℂ (fun z => atlasCoord (Z z.1.1).phi
        ((Z z.1.1).Q z.1.2 b e z.2) j) (R b e j)) ∧
      (∀ i, AnalyticOnNhd ℂ (fun u => frame u.1.1 u.1.2 i u.2)
        (R (τ i).1 (τ i).2 i)) ∧
      ∀ s ∈ A, let O := Op s
        let C := Z s
        let modPatch := τ
        let skyFrame := frame s
        let W := ball (0 : MPt) d
        let phiOp := fun i j => D.op (ref i) (ref j) (s.2,s.1)
        let COp := fun i j l => Assoc (ref i) (ref j) (ref l) 1 (s.2,s.1)
        ∃ (φ_st : Fin n → MPt → F1PhasePt → F1PhasePt)
        (straight : Fin n → MPt → F1ZSym → F1ZSym),
        opToCalibratedAffine O = C ∧
        (∀ i j, O.OOp i j ⊆ D.O (ref i) (ref j)) ∧
        (∀ i j l, O.O3Op i j l ⊆ D.O3 (ref i) (ref j) (ref l)) ∧
        (∀ i j l m, O.O4Op i j l m ⊆ D.O4 (ref i) (ref j) (ref l) (ref m)) ∧
        (∀ a b c, O.O3Op a b c =
          {q ∈ f1ConicSector | f1PhaseToContact q ∈ C.O a b ∧
            C.phi a b (f1PhaseToContact q) ∈ C.O b c ∧ f1PhaseToContact q ∈ C.O a c}) ∧
        (∀ a b c d, O.O4Op a b c d =
          {q ∈ O.O3Op a b c | q ∈ O.O3Op a c d ∧ q ∈ O.O3Op a b d ∧
            f1ContactSymplect (C.phi a b) (C.c a b) q ∈ O.O3Op b c d}) ∧
        (∀ x i P v, O.modAct x i P v = h4GermStdModAct (straight i x P) v) ∧
        (∀ a b, O.phiOp a b = phiOp a b) ∧
        (∀ a b c, O.COp a b c = COp a b c) ∧
        (∀ a, O.modPatch a = modPatch a) ∧
        (∀ x a q, O.skyFrame x a q = skyFrame x a q) ∧
        (∀ a b x ab1 ab2 q, O.rootTrans a b x ab1 ab2 q =
          h4P1RootTrans (modPatch a) (modPatch b)
            (p1p1Coord (ab1,ab2) (modPatch a) q)) ∧
        (∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b}) ∧
        (∀ a b, O.u1Torsor a b = f1UnitOfNeg1 (fun q =>
          O.cY a b (f1PhaseToContact q) * (q.2 0)⁻¹ * O.u1Shift a b (f1PhaseToContact q))) ∧
        IsIndependentOperatorObjectV2 (s.2 * a.label s.1) O ∧ h4HasOrder0SymbolLaw O ∧
        O.UOp = (fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C.U a}) ∧
        O.coneLocSys = (fun _ => f1TrivialConeLocalSystem) ∧ O.coneFrame = (fun _ => 1) ∧
        O.baseCanonFactor = (fun _ _ _ => 1) ∧
        O.rootSquareId = (fun a b x l m q => (O.rootTrans a b x l m q) ^ 2) ∧
        O.totalCanonCocycle = O.rootSquareId ∧
        O.modDom = (fun x i => {p | p.2 ≠ 0 ∧
          AtlasInChart C.O (C.Q x (modPatch i).1 (modPatch i).2 p.1) i}) ∧
        ∀ x ∈ W, OpIsLocallyStandardModuleAtV2 O x ∧ h4HasOrder0SymbolLawAt O x ∧
          (∀ i (q : ℂ × ℂ) (D : Set H3ModQ),
            IsOpen D → IsPreconnected D → (![q.1, q.2] : H3ModQ) ∈ D →
            IsCompact (closure D) →
            (∀ z ∈ closure D, ((z 0,z 1),(1 : ℂ)) ∈ O.modDom x i) →
            ∃ r θ, H1ChosenStraighteningV1 O x i q D r θ (φ_st i x) (straight i x) id id) ∧
          ∀ i : Fin n,
          (∀ U W, OpModDomLiftsInto O x i U W → ∀ v : H1SymbolSection W,
            ∃ U' ⊆ U, OpModDomLiftsInto O x i U' W ∧ ∃ P, f1ZIsAnalytic 0 U' P ∧
              ∀ p ∈ W, f1Principal 0 P (h1SymbolSkyLift O x i p) =
                opModPrincipal 0 v.val p.1 p.2) ∧
          ∀ p ∈ O.modDom x i, ∃ E : H1RootGermV1 O x i p ≃ ℂ,
            ∀ v : H1RootGermRepV1 O x i p,
              E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2

end ProjectiveTwistorEinsteinGerms.Cards
end
