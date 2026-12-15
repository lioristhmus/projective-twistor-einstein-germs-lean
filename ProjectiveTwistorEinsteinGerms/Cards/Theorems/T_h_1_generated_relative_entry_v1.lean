module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Enter the relative bounded independent domain with the very same
generated operator family, point parent, compact central labels and
buffered overlaps. The labelled cores lie over the entire retained
parameter and amplitude set at the mark. The intrinsic vertical margin
is deduced from compactness and the marked affine sky lift. The local
module and symbol data are those on the prescribed generated cover. -/
def T_h_1_generated_relative_entry_v1 : Prop :=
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
    ∀ (param : Set (H1PassiveParameterV1 k)) (P : Set (H1PassivePointV1 k))
      (K : ι → Set (H1PassivePointV1 k × H3ModQ)) (σ : ι → P1P1Chart),
    IsOpen param → param ⊆ Ω → K₀ ⊆ param →
    IsOpen P → P ⊆ param ×ˢ Set.univ → sites ⊆ P →
    (∀ s ∈ P, ∀ i, (A s).modPatch i = σ i) →
    (∀ i, IsCompact (K i)) →
    (∀ i p, p ∈ K i → p.1 ∈ sites ∧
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
    (∀ i j, AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt =>
      (O p.1.1 p.1.2).phiY i j p.2)
      (h1RelativeContactOverlapV1 param (fun s => opToCalibratedAffine (O s.1 s.2)) i j)) →
    ∀ (torsorParent : ι → ι → Set (H1PassiveParameterV1 k × F1PhasePt)),
    (∀ i j, IsOpen (torsorParent i j)) →
    (∀ i j, ∀ u ∈ torsorParent i j, u.1 ∈ param ∧ u.2 ∈ (O u.1.1 u.1.2).OOp i j) →
    (∀ i j s, f1IsConic {q | (s,q) ∈ torsorParent i j}) →
    (∀ i j, ∀ p ∈ h1RelativeContactOverlapV1 param (fun s => opToCalibratedAffine (O s.1 s.2)) i j,
      ∃ t : ℂ, t ≠ 0 ∧ (p.1,f1ContactToPhase p.2 t) ∈ torsorParent i j) →
    (∀ i j, AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt =>
      (O u.1.1 u.1.2).u1Torsor i j (-1) u.2.1 u.2.2) (torsorParent i j)) →
    ∀ (n : ℕ) (opParent : Fin n → H1BufferedOriginalOverlapV1 Ω D O),
    (∀ i j (s : H1PassivePointV1 k) (q : H3ModQ), (s,q) ∈ K i →
      let Q := A s
      let w := p1p1Coord (Q.modPatch i) (Q.modPatch j) (q 0,q 1)
      (s,(![w.1,w.2] : H3ModQ)) ∈ K j →
      ((Q.modPatch i).1 ≠ (Q.modPatch j).1 → q 0 ≠ 0) →
      ((Q.modPatch i).2 ≠ (Q.modPatch j).2 → q 1 ≠ 0) →
      ∃ b, (opParent b).i = i ∧ (opParent b).j = j ∧ s.1 ∈ (opParent b).param ∧
        h1SymbolSkyLift Q s.2 i ((q 0,q 1),1) ∈ (opParent b).core_i ∧
        h1SymbolSkyLift Q s.2 j (w,1) ∈ (opParent b).core_j) →
    ∃ (α : Type) (finite : Fintype α), letI := finite
      ∃ H : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := Fin n) a Tin R D L O sites,
        H.base.pointParent = P ∧ H.base.pointCore = sites ∧ H.base.labelledCore = K ∧
        H.base.opParent = opParent ∧ H.param = param ∧ H.skyParent = P ∧
        H.torsorParent = torsorParent

end ProjectiveTwistorEinsteinGerms.Cards
end
