module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_joint_analytic_op_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Sufficient checked data for the projective H.1 entry. No analyticity of
an inverse symbol operator or existence of an H.1 package is assumed.
The compact labels enter only through genuine charts of the incidence. -/
def T_h_1_quantized_atlas_to_relative_family_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    (a : GenerationInput k) (Tin R : ℝ) (D : ConditionedDiagramData k V E U C)
    (L : GenerationParam k → ℂ → ℂ) (O : GenerationParam k → ℂ → IndependentOperatorTuple ι),
    IsGenerationInput a → IsConditionedFiniteDiagram a Tin D → 1 ≤ R → R < Tin →
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    let K₀ := a.retained ×ˢ Metric.closedBall (0 : ℂ) R
    let sites := K₀ ×ˢ ({0} : Set MPt)
    let A := fun s : H1PassivePointV1 k => O s.1.1 s.1.2
    AnalyticOnNhd ℂ (fun s : H1PassiveParameterV1 k => L s.1 s.2) Ω →
    (∀ s ∈ Ω, IsIndependentOperatorObjectV2 (L s.1 s.2) (O s.1 s.2)) →
    AnalyticOnNhd ℂ (fun s : H1PassiveParameterV1 k => (O s.1 s.2).e0) Ω →
    ∀ (P : Set (H1PassivePointV1 k))
      (K : ι → Set (H1PassivePointV1 k × H3ModQ)) (σ : ι → P1P1Chart),
    IsOpen Ω → K₀ ⊆ Ω →
    IsOpen P → P ⊆ Ω ×ˢ Set.univ → sites ⊆ P →
    (∀ s ∈ P, ∀ i, (A s).modPatch i = σ i) →
    (∀ i, IsCompact (K i)) →
    (∀ i p, p ∈ K i → p.1 ∈ sites ∧
      AtlasInChart (A p.1).OY ((A p.1).Q p.1.2 (σ i).1 (σ i).2 (p.2 0,p.2 1)) i ∧
      ((p.2 0,p.2 1),(1 : ℂ)) ∈ (A p.1).modDom p.1.2 i) →
    (∀ s ∈ sites, ∀ l m (q : ℂ × ℂ), ∃ (i : ι) (v : H3ModQ),
      P1P1Same l m q (σ i).1 (σ i).2 (v 0,v 1) ∧ (s,v) ∈ K i) →
    (∀ s ∈ P, let Q := A s; let x := s.2
      IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x ∧
      Q.coneLocSys x = f1TrivialConeLocalSystem ∧ Q.coneFrame x = 1 ∧
      (∀ i j, Q.baseCanonFactor i j x = 1) ∧
      (∀ i j q, let τ := Q.modPatch i
        Q.rootTrans i j x τ.1 τ.2 q = h4P1RootTrans τ (Q.modPatch j) q ∧
        Q.rootSquareId i j x τ.1 τ.2 q = (Q.rootTrans i j x τ.1 τ.2 q) ^ 2 ∧
        Q.totalCanonCocycle i j x τ.1 τ.2 q = Q.rootSquareId i j x τ.1 τ.2 q) ∧
      OpIsLocallyStandardModuleAtV2 Q x ∧ h4HasOrder0SymbolLawAt Q x ∧
      (∀ i (q : ℂ × ℂ) (D' : Set H3ModQ),
        IsOpen D' → IsPreconnected D' → (![q.1,q.2] : H3ModQ) ∈ D' →
        IsCompact (closure D') →
        (∀ z ∈ closure D', ((z 0,z 1),(1 : ℂ)) ∈ Q.modDom x i) →
        ∃ r θ φ st, H1ChosenStraighteningV1 Q x i q D' r θ φ st id id) ∧
      ∀ i U' W, OpModDomLiftsInto Q x i U' W → ∀ v : H1SymbolSection W,
        ∃ U'' ⊆ U', OpModDomLiftsInto Q x i U'' W ∧ ∃ S, f1ZIsAnalytic 0 U'' S ∧
          ∀ p ∈ W, f1Principal 0 S (h1SymbolSkyLift Q x i p) =
            opModPrincipal 0 v.val p.1 p.2) →
    (∀ i, let b := (σ i).1; let c := (σ i).2
      let W := {p : H1PassivePointV1 k × (ℂ × ℂ) | p.1 ∈ P ∧
        AtlasInChart (A p.1).OY ((A p.1).Q p.1.2 b c p.2) i}
      IsOpen W ∧
      AnalyticOnNhd ℂ (fun p => atlasCoord (A p.1).phiY ((A p.1).Q p.1.2 b c p.2) i) W ∧
      (∀ p ∈ K i, ∃ g : H1PassivePointV1 k × (ℂ × ℂ) → ℂ,
        AnalyticAt ℂ g (p.1,(p.2 0,p.2 1)) ∧
        ∀ᶠ u in 𝓝[K i] p,
          (fun z : MPt × (ℂ × ℂ) => (A u.1).tau z.1 b c z.2 i)
            =ᶠ[𝓝 (u.1.2,(u.2 0,u.2 1))]
          (fun z => g ((u.1.1,z.1),z.2))) ∧
      AnalyticOnNhd ℂ (fun p => (A p.1).skyFrame p.1.2 i p.2) W) →
    ∀ (B : ι → Set P9Pt) (L₀ : ι → ι → Set P9Pt),
    let F := H1PassiveParameterV1 k
    let X := fun s : F => O s.1 s.2
    (∀ i, IsOpen (B i)) → (∀ i j, IsOpen (L₀ i j)) →
    (∀ s ∈ Ω, let Q := X s
      IsHoloAtlas 5 Q.UY Q.OY Q.phiY ∧
      IsHoloContact Q.UY Q.OY Q.phiY Q.alphaY Q.cY ∧
      Q.UY = B ∧
      (∀ i j, Q.OY i j = {z ∈ B i | z ∈ L₀ i j ∧ Q.phiY i j z ∈ B j}) ∧
      (∀ i j, Q.u1Torsor i j = f1UnitOfNeg1 (fun q =>
        Q.cY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * Q.u1Shift i j (f1PhaseToContact q))) ∧
      (∀ i j, Q.OOp i j = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q.OY i j}) ∧
      (∀ i j l, Q.O3Op i j l = {q ∈ f1ConicSector | f1PhaseToContact q ∈ Q.OY i j ∧
        Q.phiY i j (f1PhaseToContact q) ∈ Q.OY j l ∧ f1PhaseToContact q ∈ Q.OY i l}) ∧
      ∀ i j l m, Q.O4Op i j l m =
        {q ∈ Q.O3Op i j l | q ∈ Q.O3Op i l m ∧ q ∈ Q.O3Op i j m ∧
          f1ContactSymplect (Q.phiY i j) (Q.cY i j) q ∈ Q.O3Op j l m}) →
    (∀ i j, let D := Ω ×ˢ closure (L₀ i j)
      AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).phiY i j z.2) D ∧
      AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).cY i j z.2) D ∧
      AnalyticOnNhd ℂ (fun z : F × P9Pt => (X z.1).u1Shift i j z.2) D) →
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
      (M : Set Z) (u : F → Z)
      (V₀ : ι → Set F1PhasePt) (E₂ : ι → ι → Set F1PhasePt)
      (E₃ : ι → ι → ι → Set F1PhasePt)
      (t : ι → ι → Z → F1ZSym → F1ZSym) (c : ι → ι → ι → Z → F1ZSym),
    IsOpen M → AnalyticOnNhd ℂ u Ω → MapsTo u Ω M →
    (∀ i, IsOpen (V₀ i) ∧ f1IsConic (V₀ i)) →
    (∀ i j, H4JointAnalyticOpTransportV1 M (V₀ j) (E₂ i j) (t i j)) →
    (∀ i j l, f4FamilyIsAnalytic 0 M (E₃ i j l) (c i j l)) →
    (∀ s ∈ Ω, let Q := X s
      (∀ i j, Q.OOp i j ⊆ E₂ i j) ∧ (∀ i j l, Q.O3Op i j l ⊆ E₃ i j l) ∧
      (∀ i j, Q.phiOp i j = t i j (u s)) ∧ ∀ i j l, Q.COp i j l = c i j l (u s)) →
    (∀ i j l m, IsOpen {z : F × F1PhasePt | z.1 ∈ Ω ∧ z.2 ∈ (X z.1).O4Op i j l m}) ∧
    ∃ (n : ℕ) (α : Type) (finite : Fintype α), letI := finite
      ∃ G : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := Fin n) a Tin R D L O sites,
        G.base.pointParent = P ∧ G.base.pointCore = sites ∧ G.base.labelledCore = K ∧
        G.param = Ω ∧ G.skyParent = P ∧ IsH1SeparatedAtRetainedIncidenceV1Projective G

end ProjectiveTwistorEinsteinGerms.Cards
end
