module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_projective_payload_at_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_operator_comparison_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_selections_at_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_naturality_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
/-- J.6, lines 5302–5316, on the generated side. First turn a local
quantized edge around at a specified point. Then keep the actual source
data and both module frames. On every chosen standard tube the same
smaller pointed edge works for the two selected legs and every realized
leg with that root, in particular the selected alpha. The comparison
and its local module inverse intertwine the standard action there.
The joint formula and jets concern the source action. -/
def T_9_12_generated_standard_legs_v1_projective_v1 : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
       {B : Set E} {N T L W : Set F1PhasePt}
       {ψ ξ : E → F1PhasePt → F1PhasePt} {kQ kInv : E → F1ZSym → F1ZSym},
     h912InverseEdgeV1 B N T L W ψ ξ kQ kInv →
     (∀ ν ∈ B, ∀ x ∈ L, ψ ν (ξ ν x) = x) →
     ∀ μ ∈ B, ∀ q ∈ L, ξ μ q ∈ W →
     ∃ Δ D, IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ B ∧ IsOpen D ∧ f1IsConic D ∧
       q ∈ D ∧ D ⊆ L ∧ (∀ ν ∈ Δ, MapsTo (ξ ν) D W) ∧
       h912InverseEdgeV1 Δ T L W D ξ ψ kInv kQ) ∧
  ∀ {P : GenerationPresentation} (src : TracedRootedClockSkySource P)
    (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    D_9_12_v1_payload_at_v1_projective_v1 P (tracedRootedSourceSelection src) →
    J6eSharedBetaNaturalityAt Can β →
    ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a)
      (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc),
    let pick := tracedRootedSourceSelection src
    let B := pick.analytic a ha u
    let D := tracedRootedSourceOverlaps src a ha u v
    let Ω := pick.domain a ha u v
    let E := ℂ × GenerationParam k
    let M := Metric.ball (0 : ℂ) v.Re ×ˢ Ω
    let tube := fun V : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ V}
    let U := fun i => tube (B.D.chart i)
    let A := fun (i j : K5Chart) (p : GenerationParam k) (t : ℂ) =>
      f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false))
    let Φ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 0 (A i j μ.2 (s * μ.1) q)
    let Ψ := fun i j (s : ℂ) (μ : E) q => A j i μ.2 (s * μ.1) (A i j μ.2 0 q)
    let H := fun i j (s : ℂ) (μ : E) (q : F1PhasePt) => ∑ r : Fin 3,
      (Φ i j s μ q).2 r * (fderiv ℂ (fun x : ℂ × E × F1PhasePt =>
        Φ i j x.1 x.2.1 x.2.2) (s, μ, q) (1, 0, 0)).1 r
    let b := fun i j s μ => f1OfDrop 1 (f1SkewLift (H i j s μ))
    let φ := fun i j s μ => f4OrientedOverlapMap v.isFwd h5K5RefOp
      (fun i j t => b i j t μ) (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let G := fun i j s μ => f4OrientedGen v.isFwd h5K5RefOp
      (fun i j t => b i j t μ) (fun i j t => Φ i j t μ) (fun i j t => Ψ i j t μ) i j s
    let C := fun i j l s μ => f4NegUnitZ (fun t =>
      f4TripleGen (φ i j t μ 1) (φ j l t μ 1) (φ l i t μ 1)
        (G i j t μ) (G j l t μ) (G i l t μ)) s
    let f := fun i j (μ : E) => A i j μ.2 μ.1
    IsOpen Ω ∧ a.retained ⊆ Ω ∧ (∀ p ∈ Ω, ((1 : ℂ), p) ∈ M) ∧
    (∀ i j l, f4FamilyIsAnalytic 0 M (D.O3 i j l) (fun μ => C i j l 1 μ) ∧
      f4FamilyIsAnalytic 0 M (D.O3 i j l) (fun μ => f1ZAdjoint 0 (C i j l 1 μ))) ∧
    ∀ p, ∀ hp : p ∈ Ω,
      let out := pick.operator a ha u v p hp
      let O := out.tuple
      let R := out.root
      let S := B.ray p 1
      let Y := B.Y p 1
      let μ : E := (1, p)
      let Λ := a.label p
      let E' := H1PassiveParameterV1 k
      let μ₀ : E' := (p,1)
      let y := fun i w => atlasCoord O.phiY (O.Q 0 (O.modPatch i).1 (O.modPatch i).2 w) i
      let Z₀ := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
      let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
      let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
      let d := fun (a b : Bool) (q t : ℂ) => if a = b then t else -(q^2) * t
      let lift := fun (σ τ : P1P1Chart) (x : P9Pt) =>
        ![x 0, p1FactorCoord σ.1 τ.1 (x 1), d σ.1 τ.1 (x 1) (x 2),
          d σ.2 τ.2 (x 4) (x 3), p1FactorCoord σ.2 τ.2 (x 4)]
      let laws := fun (i : Fin out.n) (F G : OpModSec → OpModSec) (h : H3ModQ → ℂ)
          (B' : Set E') (V' : Set H3ModQ) (a' b' : ℝ) (N : Set F1PhasePt)
          (ψ : E' → F1PhasePt → F1PhasePt) (kQ : E' → F1ZSym → F1ZSym)
          (F' G' : OpModSec → OpModSec) =>
        ∀ (Z : Set H3ModQ) (s t : ℝ) (X : Set F1PhasePt),
          let WZ := h1SymbolCone Z
          let TZ := h3Tube Z s t
          IsOpen Z → Z ⊆ V' → 0 < s → s ≤ a' → 0 < t → t ≤ b' →
          IsOpen X → f1IsConic X → X ⊆ N → MapsTo (ψ μ₀) TZ X →
          OpModDomLiftsInto O 0 i X WZ ∧
          (∀ d f, opModIsAnalytic d WZ f →
            opModIsAnalytic d WZ (F' f) ∧ opModIsAnalytic d WZ (G' f) ∧
            opModEqOn WZ (G' (F' f)) f ∧ opModEqOn WZ (F' (G' f)) f) ∧
          (∀ f, opModIsAnalytic 0 WZ f → ∀ pt ∈ WZ,
            opModPrincipal 0 (F' f) pt.1 pt.2 = opModPrincipal 0 (F f) pt.1 pt.2 ∧
            opModPrincipal 0 (G' f) pt.1 pt.2 = opModPrincipal 0 (G f) pt.1 pt.2 ∧
            opModPrincipal 0 (G' f) pt.1 pt.2 =
              h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 f pt.1 pt.2) ∧
          (∀ m d P f, f1ZIsAnalytic m X P → opModIsAnalytic d WZ f →
            let A := kQ μ₀ P
            let x := O.modAct 0 i P f
            let u := O.modAct 0 i P (G' f)
            f1ZIsAnalytic m TZ A ∧ opModIsAnalytic (m+d) WZ x ∧
            opModEqOn WZ (F' x) (opStdModAct m d A (F' f)) ∧
            opModEqOn WZ (G' (opStdModAct m d A (F' f))) x ∧
            opModEqOn WZ (F' u) (opStdModAct m d A f) ∧
            opModEqOn WZ (G' (opStdModAct m d A f)) u) ∧
          ∀ (Δ : Set E') (m d : ℤ) (P : E' → F1ZSym) (v : E' → OpModSec),
            let A := fun ν => kQ ν (P ν)
            let model := fun ν => opStdModAct m d (A ν) (v ν)
            let germ := fun ν => h4GermStdModAct (A ν) (v ν)
            let agrees := fun u : E' → OpModSec => ∀ ν ∈ Δ, opModEqOn WZ (u ν) (model ν)
            let regular := fun u : E' → OpModSec =>
              h4JointModuleFamilyV1 Δ Z (m+d) u ∧
              ∀ (l : ℤ) (n : ℕ) (x : E' × H3ModPt), x ∈ Δ ×ˢ h3ConeDom Z →
                h5JetEq n x (fun y => u y.1 l (y.2.1 0,y.2.1 1) y.2.2)
                  (fun y => model y.1 l (y.2.1 0,y.2.1 1) y.2.2)
            IsOpen Δ → μ₀ ∈ Δ → Δ ⊆ B' → (∀ ν ∈ Δ, MapsTo (ψ ν) TZ X) →
            f4FamilyIsAnalytic m Δ X P → h4JointModuleFamilyV1 Δ Z d v →
            f4FamilyIsAnalytic m Δ TZ A ∧ h4JointModuleFamilyV1 Δ Z (m+d) model ∧
            agrees germ ∧ regular germ ∧ (∀ u, agrees u → regular u) ∧
            let x := O.modAct 0 i (P μ₀) (G' (v μ₀))
            opModEqOn WZ (F' x) (model μ₀) ∧ opModEqOn WZ (G' (model μ₀)) x
      (∃ g : MetricField, IsMarkedEinsteinGerm Λ g ∧ RayRecoversT S g ∧
        CalibratedAffineRecovers (opToCalibratedAffine O) g ∧
        germPlusRecord Λ g = generationPlus (a.input p) ∧
        germMinusRecord Λ g = generationMinus (a.input p)) ∧
      ∃ (C₀ : CalibratedAffineTuple K5Chart)
        (n : ℕ) (C₁ : CalibratedAffineTuple (Fin n)) (ref : Fin n → K5Chart)
        (ref' : Fin out.n → Fin n) (patch : Fin n → P1P1Chart)
        (frame : MPt → Fin n → ℂ × ℂ → ℂ),
        let r := ref ∘ ref'
        let op := fun i j => D.op (r i) (r j) μ
        let pair := fun i j (q : F1PhasePt) (X V : Set F1PhasePt) =>
          q ∈ O.OOp i j ∧ q ∈ D.O (r i) (r j) ∧
          ∃ (Δ : Set E) (Y : Set F1PhasePt),
            IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ M ∧ IsOpen Y ∧ f1IsConic Y ∧ q ∈ Y ∧ Y ⊆ V ∧
            (∀ ν ∈ Δ, MapsTo (f (r i) (r j) ν) Y X) ∧
            h912ForwardEdgeV1 Δ X Y (f (r i) (r j)) (D.op (r i) (r j)) ∧
            ∀ m (F : E → F1ZSym), f4FamilyIsAnalytic m Δ X F →
              h912SymbolEquationV1 m Δ Y (fun ν => D.op (r i) (r j) ν (F ν))
                (fun ν => φ (r i) (r j) 1 ν m (F ν)) ∧
              f1ZEqOn Y (O.phiOp i j (F μ)) (φ (r i) (r j) 1 μ m (F μ))
        let leg := fun (d : ℕ) (I : IndependentOperatorTuple (Fin d))
            (L : J6eFixedMarkLegData Λ O I) =>
          ∃ (hTo0 : L.cTo.affHom.base 0 = 0),
          ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
            (outer : Fin p → Fin L.m) (mid : Fin p → Fin L.n)
            (W : Fin L.m → Set P9Pt) (Z : Fin L.n → Set P9Pt)
            (P Q : Fin L.m → Fin L.n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
            (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
            let cR : OpPhysicalComparison (Fin p) (Fin p) :=
              ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
                fun a b q => L.cFrom.kOp (mid b) (outer b) (L.cTo.kOp (outer a) (mid b) q), TR,
                fun a b v => L.cFrom.FMod (mid b) (outer b) (L.cTo.FMod (outer a) (mid b) v)⟩
            let cS : OpPhysicalComparison (Fin p) (Fin p) :=
              ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
                fun a b q => L.cTo.kOp (outer b) (mid b) (L.cFrom.kOp (mid a) (outer b) q), TS,
                fun a b v => L.cTo.FMod (outer b) (mid b) (L.cFrom.FMod (mid a) (outer b) v)⟩
            IsOpFiniteRefinementV2 L.srcObj R outer ∧ IsOpFiniteRefinementV2 L.tgtObj S mid ∧
            OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
            OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
            ∀ (s t : Bool) (z : ℂ × ℂ), ∃ (a b : Fin p) (u v : ℂ × ℂ),
              let j := outer a
              let k := mid b
              let l := L.srcRef j
              P1P1Same s t z (L.srcObj.modPatch j).1 (L.srcObj.modPatch j).2 u ∧
              h912ActualPhasePairV1 L.srcObj L.tgtObj L.cTo L.cFrom W Z j k u v ∧
              h912ActualIdentityV1 R cR UR a u ∧ h912ActualIdentityV1 S cS US b v ∧
              ∀ i x, (x,(1 : ℂ)) ∈ O.modDom 0 i →
                P1P1Same s t z (O.modPatch i).1 (O.modPatch i).2 x →
                let Y₀ := O.OOp i l
                let τ := O.tauMod 0 l i
                let F := L.cTo.FMod j k ∘ τ
                h912ActualLabelV1 O L.srcObj L.srcRef i j x u ∧
                h912LegReadingV1 O L.srcObj L.tgtObj L.srcRef L.cTo L.cFrom
                  L.N1 (hTo0.symm ▸ L.N2) W Z i j k x u v R S cR cS UR US a b (P j k) (Q j k)
                  Y₀ Y₀ id id id id ∧
                ∀ X₀ ∈ 𝓝 (![x.1,x.2] : H3ModQ), ∀ Z₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ),
                ∀ K₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
                ∃ (Y V T : Set F1PhasePt) (X Z' K : Set H3ModQ) (Rv : OpModSec → OpModSec),
                  let Xi := h1SymbolCone X
                  let Xl := h1SymbolCone Z'
                  let Xt := h1SymbolCone K
                  (![x.1,x.2] : H3ModQ) ∈ X ∧ (![u.1,u.2] : H3ModQ) ∈ Z' ∧
                  (![v.1,v.2] : H3ModQ) ∈ K ∧ IsOpen X ∧ IsOpen Z' ∧ IsOpen K ∧
                  X ⊆ X₀ ∧ Z' ⊆ Z₀ ∧ K ⊆ K₀ ∧
                  OpModDomLiftsInto O 0 i Y Xi ∧ OpModDomLiftsInto O 0 l V Xl ∧
                  OpModDomLiftsInto L.srcObj 0 j V Xl ∧ OpModDomLiftsInto L.tgtObj 0 k T Xt ∧
                  OpModOvPair O 0 l i Xi Xl ∧ OpModOvPair O 0 i l Xl Xi ∧
                  OpCompModBiPair L.srcObj L.tgtObj L.cTo.affHom j k Xl Xt ∧
                  Y ⊆ O.OOp i l ∧ V ⊆ O.OOp l i ∧
                  MapsTo (f1ContactSymplect (O.phiY l i) (O.cY l i)) V Y ∧
                  MapsTo (opCompPhaseMap L.srcObj L.cTo.affHom j k) T V ∧
                  MapsTo (opCompPhaseMap L.tgtObj L.cFrom.affHom k j) V T ∧
                  (∀ t : ℂ, t ≠ 0 →
                    let q := f1ContactToPhase (h912LegCoordV1 L.srcObj j u) t
                    f1ContactToPhase (h912LegCoordV1 O i x) t ∈ Y ∧ q ∈ V ∧
                    f1ContactToPhase (h912LegCoordV1 L.tgtObj k v) t ∈ T ∧
                    pair l i q Y V) ∧
                  (∀ f, opModIsAnalytic 0 Xi f → ∀ z ∈ Xl,
                    opModPrincipal 0 (τ f) z.1 z.2 =
                      h4P1RootTrans (O.modPatch l) (O.modPatch i) z.1 *
                        opModPrincipal 0 f (p1p1Coord (O.modPatch l) (O.modPatch i) z.1) z.2) ∧
                  (∀ m B', f1ZIsAnalytic m Y B' →
                    f1ZIsAnalytic m V (op l i B') ∧
                    f1ZIsAnalytic m T (L.cTo.kOp j k (op l i B'))) ∧
                  opModIsAnalytic 0 Xi opModGen0 ∧ opModIsAnalytic 0 Xt (F opModGen0) ∧
                  opModEqOn Xi (Rv (F opModGen0)) opModGen0 ∧
                  (∀ d f, opModIsAnalytic d Xi f →
                    opModIsAnalytic d Xl (τ f) ∧ opModIsAnalytic d Xt (F f) ∧
                    opModEqOn Xi (Rv (F f)) f ∧
                    ∀ m B', f1ZIsAnalytic m Y B' →
                      opModEqOn Xt (F (O.modAct 0 i B' f))
                        (L.tgtObj.modAct 0 k (L.cTo.kOp j k (op l i B')) (F f))) ∧
                  ∀ d f, opModIsAnalytic d Xt f →
                    opModIsAnalytic d Xi (Rv f) ∧ opModEqOn Xt (F (Rv f)) f
        let onTube := fun (i : Fin out.n) (w : ℂ × ℂ) (Ws D₀ : Set F1PhasePt)
            (V₀ : Set H3ModQ) (ξ₀ ψ₀ : F1PhasePt → F1PhasePt)
            (A₀ k₀ : F1ZSym → F1ZSym) (F' G' : OpModSec → OpModSec)
            (d : ℕ) (I : IndependentOperatorTuple (Fin d)) (L : J6eFixedMarkLegData Λ O I) =>
          ∃ (hTo0 : L.cTo.affHom.base 0 = 0),
          ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
            (outer : Fin p → Fin L.m) (mid : Fin p → Fin L.n)
            (W : Fin L.m → Set P9Pt) (Z : Fin L.n → Set P9Pt)
            (P Q : Fin L.m → Fin L.n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
            (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
            let cR : OpPhysicalComparison (Fin p) (Fin p) :=
              ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
                fun a b q => L.cFrom.kOp (mid b) (outer b) (L.cTo.kOp (outer a) (mid b) q), TR,
                fun a b v => L.cFrom.FMod (mid b) (outer b) (L.cTo.FMod (outer a) (mid b) v)⟩
            let cS : OpPhysicalComparison (Fin p) (Fin p) :=
              ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
                fun a b q => L.cTo.kOp (outer b) (mid b) (L.cFrom.kOp (mid a) (outer b) q), TS,
                fun a b v => L.cTo.FMod (outer b) (mid b) (L.cFrom.FMod (mid a) (outer b) v)⟩
            IsOpFiniteRefinementV2 L.srcObj R outer ∧ IsOpFiniteRefinementV2 L.tgtObj S mid ∧
            OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
            OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
            ∃ (a b : Fin p) (u v : ℂ × ℂ),
              let j := outer a
              let k := mid b
              let l := L.srcRef j
              let cmp := L.cTo.FMod j k ∘ O.tauMod 0 l i
              let KOp := L.cTo.kOp j k ∘ op l i ∘ A₀
              let fwd := cmp ∘ G'
              let read := h912LegReadingV1 O L.srcObj L.tgtObj L.srcRef L.cTo L.cFrom
                L.N1 (hTo0.symm ▸ L.N2) W Z i j k w u v R S cR cS UR US a b (P j k) (Q j k)
              P1P1Same (O.modPatch i).1 (O.modPatch i).2 w
                (L.srcObj.modPatch j).1 (L.srcObj.modPatch j).2 u ∧
              h912ActualPhasePairV1 L.srcObj L.tgtObj L.cTo L.cFrom W Z j k u v ∧
              h912ActualIdentityV1 R cR UR a u ∧ h912ActualIdentityV1 S cS US b v ∧
              h912ActualLabelV1 O L.srcObj L.srcRef i j w u ∧
              read (O.OOp i l) (O.OOp i l) id id id id ∧
              read Ws D₀ ξ₀ ψ₀ A₀ k₀ ∧
              ∀ X₀ ∈ 𝓝 (![w.1,w.2] : H3ModQ), ∀ Z₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ),
              ∀ K₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
              ∃ (Y C M T : Set F1PhasePt) (X Z' K : Set H3ModQ) (Rv : OpModSec → OpModSec),
                let Xi := h1SymbolCone X
                let Xl := h1SymbolCone Z'
                let Xt := h1SymbolCone K
                let back := F' ∘ Rv
                (![w.1,w.2] : H3ModQ) ∈ X ∧ (![u.1,u.2] : H3ModQ) ∈ Z' ∧
                (![v.1,v.2] : H3ModQ) ∈ K ∧ IsOpen X ∧ IsOpen Z' ∧ IsOpen K ∧
                X ⊆ X₀ ∧ Z' ⊆ Z₀ ∧ K ⊆ K₀ ∧ X ⊆ V₀ ∧
                (∀ t : ℂ, t ≠ 0 →
                  let q := f1ContactToPhase (h912LegCoordV1 O i w) t
                  q ∈ Y ∧ ξ₀ q ∈ C ∧ f1ContactToPhase (h912LegCoordV1 L.srcObj j u) t ∈ M ∧
                  f1ContactToPhase (h912LegCoordV1 L.tgtObj k v) t ∈ T) ∧
                Y ⊆ D₀ ∧ Y ⊆ O.OOp i l ∧ IsOpen C ∧ f1IsConic C ∧ C ⊆ Ws ∧
                MapsTo ξ₀ Y C ∧ MapsTo ψ₀ C Y ∧
                OpModDomLiftsInto O 0 i Y Xi ∧ OpModDomLiftsInto O 0 l M Xl ∧
                OpModDomLiftsInto L.srcObj 0 j M Xl ∧ OpModDomLiftsInto L.tgtObj 0 k T Xt ∧
                OpModOvPair O 0 l i Xi Xl ∧ OpModOvPair O 0 i l Xl Xi ∧
                OpCompModBiPair L.srcObj L.tgtObj L.cTo.affHom j k Xl Xt ∧
                h912RechartedModuleV1 O 0 i A₀ Y C Xi ∧
                (∀ m B, f1ZIsAnalytic m C B → f1ZIsAnalytic m T (KOp B)) ∧
                (∀ d f, opModIsAnalytic d Xi f →
                  opModIsAnalytic d Xt (cmp f) ∧ opModEqOn Xi (Rv (cmp f)) f) ∧
                (∀ d f, opModIsAnalytic d Xt f →
                  opModIsAnalytic d Xi (Rv f) ∧ opModEqOn Xt (cmp (Rv f)) f) ∧
                (∀ d f, opModIsAnalytic d Xi f →
                  opModIsAnalytic d Xt (fwd f) ∧ opModEqOn Xi (back (fwd f)) f ∧
                  ∀ m B, f1ZIsAnalytic m Ws B →
                    opModEqOn Xt (fwd (opStdModAct m d B f)) (L.tgtObj.modAct 0 k (KOp B) (fwd f))) ∧
                ∀ d f, opModIsAnalytic d Xt f →
                  opModIsAnalytic d Xi (back f) ∧ opModEqOn Xt (fwd (back f)) f ∧
                  ∀ m B, f1ZIsAnalytic m Ws B →
                    opModEqOn Xi (back (L.tgtObj.modAct 0 k (KOp B) f)) (opStdModAct m d B (back f))
        IsCalibratedAffineObject (a.label p) C₀ ∧ IsCalibratedAffineObject (a.label p) C₁ ∧
        HasH5StoredSkyRestriction C₀ S ∧
        h4IsCalibratedAffineFiniteRefinement C₀ C₁ ref ∧
        h4IsCalibratedAffineFiniteRefinement C₁ (opToCalibratedAffine O) ref' ∧
        (∀ i, R.index i = i ∧ R.X i = univ ∧ R.V i = {q | sameSourceKeep O 0 i q}) ∧
        (∀ i s, R.standard i s = id) ∧
        (∀ i s q, (R.line i).frame.line (s,q) = LinearEquiv.refl ℂ ℂ) ∧
        J6SkyCoveringRootAtlas O (fun _ => (0 : MPt)) R ∧
        (∀ i, O.modPatch i = patch (ref' i)) ∧
        (∀ x i q, O.skyFrame x i q = frame x (ref' i) q) ∧
        (∀ i, O.UOp i ⊆ U (r i)) ∧
        (∀ i j, O.OOp i j ⊆ D.O (r i) (r j)) ∧
        (∀ i j l, O.O3Op i j l ⊆ D.O3 (r i) (r j) (r l)) ∧
        (∀ i j l d, O.O4Op i j l d ⊆ D.O4 (r i) (r j) (r l) (r d)) ∧
        (∀ i j, ∀ y ∈ O.OY i j,
          y ∈ S.2.1 (r i) (r j) ∧
          O.phiY i j y = storedPoint Y (r i) (r j) y ∧
          O.cY i j y = Y (.multiplier (r i) (r j) false) y ∧ O.cY i j y ≠ 0 ∧
          ∀ t ∈ Metric.ball (0 : ℂ) B.D.affineRadius,
            storedAffine Y (r i) (r j) (y,t) =
              (O.phiY i j y, (O.cY i j y)⁻¹ * t + O.u1Shift i j y)) ∧
        (∀ i j, EqOn (f1ContactSymplect (O.phiY i j) (O.cY i j))
          (A (r i) (r j) p 1) (O.OOp i j)) ∧
        (∀ i j, O.phiOp i j = D.op (r i) (r j) μ) ∧
        (∀ i j l, O.COp i j l = C (r i) (r j) (r l) 1 μ) ∧
        (∀ i j, ∀ q ∈ O.OOp i j,
          let clock := fun z => -Y (.multiplier (r i) (r j) false) z *
            (storedAffine Y (r i) (r j) (z,0)).2
          f1UnitLog (O.u1Torsor i j) q = -f1InvHomLift clock q) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
          (∃ i, AtlasInChart O.OY (O.Q x a b z) i) ∧
          (∀ i, AtlasInChart O.OY (O.Q x a b z) i →
            AtlasSame S.2.1 S.2.2.1 (r i, atlasCoord O.phiY (O.Q x a b z) i) (S.2.2.2.2.2.1 x a b z) ∧
            O.tau x a b z i = C₀.tau x a b z (r i)) ∧
          ∀ t : ℂ, t ≠ 0 → ∀ i j l d, AtlasInChart O.OY (O.Q x a b z) i →
            AtlasInChart O.OY (O.Q x a b z) j → AtlasInChart O.OY (O.Q x a b z) l →
            AtlasInChart O.OY (O.Q x a b z) d →
            let q := f1ContactToPhase (atlasCoord O.phiY (O.Q x a b z) i) t
            q ∈ O.OOp i j ∧ q ∈ O.O3Op i j l ∧ q ∈ O.O4Op i j l d ∧
            q ∈ D.O (r i) (r j) ∧ q ∈ D.O3 (r i) (r j) (r l) ∧
            q ∈ D.O4 (r i) (r j) (r l) (r d)) ∧
        (∀ (a b : Bool) (z : ℂ × ℂ), ∃ (I : K5Chart) (w : ℂ × ℂ),
          P1P1Same a b z I.2 I.1 w ∧ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧
          ∀ i, AtlasInChart O.OY (O.Q 0 a b z) i →
            AtlasSame S.2.1 S.2.2.1 (r i, atlasCoord O.phiY (O.Q 0 a b z) i)
              (I, ![0, 0, w.1, 0, w.2])) ∧
        (∀ i s (hs : s ∈ R.X i) pt (ht : pt ∈ h1SymbolCone (R.V i))
            (b : H1RootGermRepV1 O 0 (R.index i) pt),
          h1GermAngularReadV1 (R.line i) s hs pt ht (Quot.mk _ b) =
            opModPrincipal 0 b.rep.val pt.1 pt.2) ∧
        (∀ (a b : Bool) (z : ℂ × ℂ), ∃ i w,
          P1P1Same a b z (O.modPatch i).1 (O.modPatch i).2 w ∧
          (w,(1 : ℂ)) ∈ O.modDom 0 i) ∧
        (∀ i j x a b z, O.rootTrans i j x a b z =
          h4P1RootTrans (O.modPatch i) (O.modPatch j) (p1p1Coord (a,b) (O.modPatch i) z)) ∧
        (∀ i j, ∀ q ∈ O.OOp i j, ∀ X V, IsOpen X → f1IsConic X → X ⊆ O.UOp j →
          f1ContactSymplect (O.phiY i j) (O.cY i j) q ∈ X →
          IsOpen V → f1IsConic V → V ⊆ O.OOp i j → q ∈ V → pair i j q X V) ∧
        ∃ (hInd : IsIndependentOperatorObjectV2 Λ O)
          (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) O 0),
          let B₀ := β Λ O root hInd
          let F := B₀.data
          let N := Can Λ B₀.gE B₀.hgE
          (∃ hk : root.keep = sameSourceKeep O, hk ▸ root.atlas = R) ∧
          (∀ root' : H4OriginalRootAtEndpointV1 (α := Fin out.n) O 0,
            (∃ hk : root'.keep = sameSourceKeep O, hk ▸ root'.atlas = R) → root' = root) ∧
          IsValidJ6eObjectBetaEntry Λ O root Can B₀ ∧
          F.h_beta = h4CompAffHom (opToCalibratedAffine F.Q_FO) F.h_FO_to F.h_Qtheta ∧
          Thm912RealizedLegAtV1 Λ O F.Q_FO F.h_FO_to F.h_FO_from root F.old_FO F.rhoLeg ∧
          leg F.n_FO F.Q_FO F.rhoLeg ∧ leg N.n_can N.Q_can F.betaLeg ∧
          ∃ s : (0 : MPt) ∈ N.W_can,
            Thm912RealizedLegAtV1 Λ F.Q_FO N.Q_can F.h_Qtheta F.h_QthetaInv
              F.old_FO (N.oldQ_can 0 s) F.QthetaLeg ∧
            Thm912RealizedLegAtV1 Λ O N.Q_can F.h_beta F.h_betaInv
              root (N.oldQ_can 0 s) F.betaLeg ∧
            J6eFixedMarkLegComp Λ O F.Q_FO N.Q_can root (N.oldQ_can 0 s)
              F.rhoLeg F.QthetaLeg F.betaLeg ∧
            (∀ (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g),
              germPlusRecord Λ g = generationPlus (a.input p) →
              germMinusRecord Λ g = generationMinus (a.input p) →
              let N' := Can Λ g hg
              thm912AlphaAtV2 Can β Λ out hInd root g hg ∧
              germPlusRecord Λ B₀.gE = germPlusRecord Λ g ∧
              germMinusRecord Λ B₀.gE = germMinusRecord Λ g ∧
              ∃ (η : MPt → MPt)
                (e : CalibratedAffineHom (Fin N.n_can) (Fin N'.n_can))
                (ei : CalibratedAffineHom (Fin N'.n_can) (Fin N.n_can))
                (α : CalibratedAffineHom (Fin out.n) (Fin N'.n_can))
                (αi : CalibratedAffineHom (Fin N'.n_can) (Fin out.n))
                (Eη : J6eFixedMarkLegData Λ N.Q_can N'.Q_can)
                (Lα : J6eFixedMarkLegData Λ O N'.Q_can)
                (s' : (0 : MPt) ∈ N'.W_can),
                IsFixedMarkIsometryVia η B₀.gE g ∧
                α = h4CompAffHom (opToCalibratedAffine N.Q_can) F.h_beta e ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O)
                  (opToCalibratedAffine N'.Q_can) α ∧
                α.base =ᶠ[𝓝 (0 : MPt)] η ∧
                IsValidJ6eFixedMarkLegData Λ N.Q_can N'.Q_can e ei
                  (N.oldQ_can 0 s) (N'.oldQ_can 0 s') Eη ∧
                IsValidJ6eFixedMarkLegData Λ O N'.Q_can α αi root (N'.oldQ_can 0 s') Lα ∧
                Thm912RealizedLegAtV1 Λ N.Q_can N'.Q_can e ei
                  (N.oldQ_can 0 s) (N'.oldQ_can 0 s') Eη ∧
                Thm912RealizedLegAtV1 Λ O N'.Q_can α αi root (N'.oldQ_can 0 s') Lα ∧
                J6eFixedMarkLegComp Λ O N.Q_can N'.Q_can root (N'.oldQ_can 0 s')
                  F.betaLeg Eη Lα ∧
                J6SourceSideAlphaComparison Λ O (fun _ : MPt => (0 : MPt)) R B₀.gE g ∧
                leg N'.n_can N'.Q_can Lα) ∧
            let Can0 := N
            (∀ i (w : ℂ × ℂ), (w,(1 : ℂ)) ∈ O.modDom 0 i →
              let σ := O.modPatch i
              ∃ (V : Set H3ModQ) (a b : ℝ) (φ : F1PhasePt → F1PhasePt)
                (A : F1ZSym → F1ZSym) (F G : OpModSec → OpModSec)
                (K : H1ChosenStraighteningPhaseInverseV1 V a b φ),
                let g := G opModGen0
                let h := fun q : H3ModQ => opModPrincipal 0 g (q 0,q 1) 1
                H1ChosenStraighteningV1 O 0 i w V a b φ A F G ∧
                Nonempty (H1ChosenStraighteningOperatorInverseV1 K A) ∧
                OpModDomLiftsInto O 0 i K.U (h1SymbolCone V) ∧ V ⊆ R.V i ∧
                opModIsAnalytic 0 (h1SymbolCone V) g ∧ opModEqOn (h1SymbolCone V) (F g) opModGen0 ∧
                AnalyticOnNhd ℂ h V ∧ (∀ q ∈ V, h q ≠ 0) ∧
                (∀ pt ∈ h1SymbolCone V, ∀ b : H1RootGermRepV1 O 0 i pt,
                  opModPrincipal 0 b.rep.val pt.1 pt.2 =
                    h (h1ProjectiveAngleV1 pt) * opModPrincipal 0 (F b.rep.val) pt.1 pt.2) ∧
                (∀ pt ∈ h1SymbolCone V, ∀ c : ℂ,
                  h (h1ProjectiveAngleV1 pt) *
                    opModPrincipal 0 (F (opModSmul c opModGen0)) pt.1 pt.2 = c) ∧
                (∀ m d P f, f1ZIsAnalytic m K.U P → opModIsAnalytic d (h1SymbolCone V) f →
                  opModEqOn (h1SymbolCone V) (F (O.modAct 0 i P f)) (opStdModAct m d (A P) (F f)) ∧
                  opModEqOn (h1SymbolCone V) (G (opStdModAct m d (A P) (F f))) (O.modAct 0 i P f)) ∧
                (∀ (V' : Set H3ModQ) (a' b' : ℝ) (ψ : F1PhasePt → F1PhasePt)
                  (A' : F1ZSym → F1ZSym) (K' : H1ChosenStraighteningPhaseInverseV1 V' a' b' ψ),
                  IsOpen V' → IsPreconnected V' → (![w.1,w.2] : H3ModQ) ∈ V' → V' ⊆ V →
                  0 < a' → 0 < b' → K'.U ⊆ O.UOp i →
                  AnalyticOnNhd ℂ ψ (h3Tube V' a' b') →
                  (∀ q ∈ h3Tube V' a' b', ∀ c : ℂ, c ≠ 0 →
                    ψ (q.1,c • q.2) = ((ψ q).1,c • (ψ q).2)) →
                  h1ChosenStraighteningLiouvilleV1 ψ (h3Tube V' a' b') →
                  (∀ q ∈ h3Tube V' a' b' ∩ h3Lambda0Set, ∃ t : ℂ, t ≠ 0 ∧
                    ψ q = f1ContactToPhase
                      (atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (h3BaseQ q 0,h3BaseQ q 1)) i) t) →
                  f1IsSheafLocalOpMap (O.UOp i) (h3Tube V' a' b') A' ψ →
                  H1ChosenStraighteningOperatorInverseV1 K' A' →
                  ∃ F' G', H1ChosenStraighteningV1 O 0 i w V' a' b' ψ A' F' G' ∧
                    ∀ Z, IsOpen Z → Z ⊆ V' → ∀ f, opModIsAnalytic 0 (h1SymbolCone Z) f →
                      ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (F' f) pt.1 pt.2 =
                        opModPrincipal 0 (F f) pt.1 pt.2) ∧
                let q₀ : H3ModQ := ![w.1,w.2]
                let valid := fun (I : K5Chart) (z : ℂ × ℂ) =>
                  P1P1Same σ.1 σ.2 w I.2 I.1 z ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1
                (∃ I z, valid I z) ∧ ∀ I z, valid I z →
                let τ := (I.2,I.1)
                let K₀ := fun x => J (lift σ τ x)
                let Φ₀ := fun (ν : E') x => storedPoint (B.Y ν.1 ν.2) I (r i) (K₀ x)
                let Φ₁ := fun (ν : E') x => lift τ σ (L (storedPoint (B.Y ν.1 ν.2) (r i) I x))
                let c := fun (ν : E') x => B.Y ν.1 ν.2 (.multiplier I (r i) false) (K₀ x)
                let ψ := fun ν => f1ContactSymplect (Φ₀ ν) (c ν)
                let ξ := fun ν => f1ContactSymplect (Φ₁ ν) (fun y => (c ν (Φ₁ ν y))⁻¹)
                p1p1Coord σ τ (q₀ 0,q₀ 1) = z ∧ K₀ (Z₀ q₀) = ![0,0,z.1,0,z.2] ∧
                Φ₀ μ₀ (Z₀ q₀) = y i w ∧
                ∃ (B' : Set E') (ρ a' b' : ℝ) (N L' W : Set F1PhasePt)
                  (kQ kInv : E' → F1ZSym → F1ZSym),
                  let V' := ball q₀ ρ
                  let T := h3Tube V' a' b'
                  IsOpen B' ∧ μ₀ ∈ B' ∧ B' ⊆ Ω ×ˢ ball (0 : ℂ) v.Re ∧
                  0 < ρ ∧ IsOpen V' ∧ IsPreconnected V' ∧ q₀ ∈ V' ∧ V' ⊆ V ∧
                  0 < a' ∧ 0 < b' ∧ N ⊆ O.UOp i ∧
                  h912InverseEdgeV1 B' N T L' W ψ ξ kQ kInv ∧
                  AnalyticOnNhd ℂ (fun u : E' × F1PhasePt => ψ u.1 u.2) (B' ×ˢ T) ∧
                  AnalyticOnNhd ℂ (fun u : E' × F1PhasePt => ξ u.1 u.2) (B' ×ˢ N) ∧
                  (∀ ν ∈ B', ∀ x ∈ N, ψ ν (ξ ν x) = x) ∧
                  (∀ (Δ : Set E') (X Y : Set F1PhasePt),
                    IsOpen Δ → Δ ⊆ B' → IsOpen X → f1IsConic X → X ⊆ T →
                    IsOpen Y → f1IsConic Y → Y ⊆ N → (∀ ν ∈ Δ, MapsTo (ξ ν) Y X) →
                    H4JointAnalyticOpTransportV1 Δ X Y kInv) ∧
                  (∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q₀ t ∈ W ∧
                    f1ContactToPhase (y i w) t ∈ L') ∧
                  (∀ q ∈ V', Φ₀ μ₀ (Z₀ q) = y i (q 0,q 1)) ∧
                  (∀ ν ∈ B', (∀ q ∈ V', c ν (Z₀ q) ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
                      ψ ν (h1ChosenStraighteningAxisV1 q t) =
                        f1ContactToPhase (Φ₀ ν (Z₀ q)) ((c ν (Z₀ q))⁻¹ * t)) ∧
                    ∃ K' : H1ChosenStraighteningPhaseInverseV1 V' a' b' (ψ ν),
                      K'.inv = ξ ν ∧ K'.U = ψ ν '' T ∧ L' ⊆ K'.U ∧ K'.U ⊆ N ∧
                      ∃ H' : H1ChosenStraighteningOperatorInverseV1 K' (kQ ν), H'.inv = kInv ν) ∧
                  ∃ F' G', H1ChosenStraighteningV1 O 0 i w V' a' b' (ψ μ₀) (kQ μ₀) F' G' ∧
                    (∀ Z, IsOpen Z → Z ⊆ V' → ∀ f, opModIsAnalytic 0 (h1SymbolCone Z) f →
                      ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (F' f) pt.1 pt.2 =
                        opModPrincipal 0 (F f) pt.1 pt.2) ∧
                    laws i F G h B' V' a' b' N ψ kQ F' G' ∧
                    ∃ (Δ : Set E') (D₀ : Set F1PhasePt) (V₀ : Set H3ModQ) (s₀ t₀ : ℝ),
                      IsOpen Δ ∧ μ₀ ∈ Δ ∧ Δ ⊆ B' ∧ IsOpen D₀ ∧ f1IsConic D₀ ∧ D₀ ⊆ L' ∧
                      h912InverseEdgeV1 Δ T L' W D₀ ξ ψ kInv kQ ∧
                      (∀ t : ℂ, t ≠ 0 →
                        let x := f1ContactToPhase (y i w) t
                        x ∈ D₀ ∧ ξ μ₀ x ∈ W ∧
                        ξ μ₀ x = h1ChosenStraighteningAxisV1 q₀ (c μ₀ (Z₀ q₀) * t)) ∧
                      IsOpen V₀ ∧ q₀ ∈ V₀ ∧ V₀ ⊆ V' ∧
                      0 < s₀ ∧ s₀ ≤ a' ∧ 0 < t₀ ∧ t₀ ≤ b' ∧
                      h3Tube V₀ s₀ t₀ ⊆ W ∧ MapsTo (ψ μ₀) (h3Tube V₀ s₀ t₀) D₀ ∧
                      let useLeg := onTube i w W D₀ V₀ (ξ μ₀) (ψ μ₀) (kInv μ₀) (kQ μ₀) F' G'
                      useLeg B₀.data.n_FO B₀.data.Q_FO B₀.data.rhoLeg ∧
                      useLeg Can0.n_can Can0.Q_can B₀.data.betaLeg ∧
                      ∀ (d' : ℕ) (I' : IndependentOperatorTuple (Fin d'))
                        (h : CalibratedAffineHom (Fin out.n) (Fin d'))
                        (g : CalibratedAffineHom (Fin d') (Fin out.n))
                        (old : H4OriginalRootAtEndpointV1 (α := Fin d') I' 0)
                        (L' : J6eFixedMarkLegData Λ O I'),
                        Thm912RealizedLegAtV1 Λ O I' h g root old L' → useLeg d' I' L')

end ProjectiveTwistorEinsteinGerms.Cards
end
