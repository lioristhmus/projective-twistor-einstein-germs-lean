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
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_tubes_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_old_module_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 6000 in
/-- J.6 on the original side, lines 5311–5318. For the fixed selection,
keep the actual source root, two refinements, beta, rho, and the comparison
alpha for each original metric. At every genuine pair of angles use one
compact model chart to straighten both source modules and read those
same legs. In these very frames the generated operator words and the
normalized intertwiners are jointly holomorphic near amplitude one.
Read the true transition and its inverse on all local analytic sections
at the marked parameter. Other fibre identifications use the stated
semilinearity and mark, without differentiating any choices. -/
def T_9_12_generated_overlap_reading_v1_projective_v1 : Prop :=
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
            let E := E'
            let Z := Z₀
            let H := lift
            let keep := fun (I : K5Chart) (i : Fin out.n) (w : ℂ × ℂ)
                (B' : Set E) (V' : Set H3ModQ) (a' b' : ℝ) (N L' W : Set F1PhasePt)
                (ψ ξ : E → F1PhasePt → F1PhasePt) (kQ kInv : E → F1ZSym → F1ZSym)
                (F' G' : OpModSec → OpModSec) (h : H3ModQ → ℂ) =>
              let q₀ : H3ModQ := ![w.1,w.2]
              let T := h3Tube V' a' b'
              let c := fun (ν : E) x => B.Y ν.1 ν.2 (.multiplier I (r i) false)
                (J (H (O.modPatch i) (I.2,I.1) x))
              N ⊆ O.UOp i ∧ V' ⊆ R.V i ∧ AnalyticOnNhd ℂ h V' ∧
              (∃ (V : Set H3ModQ) (a b : ℝ) (φ : F1PhasePt → F1PhasePt)
                 (A : F1ZSym → F1ZSym) (F G : OpModSec → OpModSec),
                H1ChosenStraighteningV1 O 0 i w V a b φ A F G ∧ V' ⊆ V ∧
                (∀ q, h q = opModPrincipal 0 (G opModGen0) (q 0,q 1) 1) ∧
                laws i F G h B' V' a' b' N ψ kQ F' G') ∧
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
                  Thm912RealizedLegAtV1 Λ O I' h g root old L' → useLeg d' I' L'
            let F := fun i j (ν : E) => storedPoint (B.Y ν.1 ν.2) (r i) (r j)
            let C := fun i j (ν : E) => B.Y ν.1 ν.2 (.multiplier (r i) (r j) false)
            let f := fun i j ν => f1ContactSymplect (F i j ν) (C i j ν)
            let op := fun i j (ν : E) => D.op (r i) (r j) (ν.2,ν.1)
            ∀ i j (w z : ℂ × ℂ),
            let σ := O.modPatch i
            let τ := O.modPatch j
            let q₀ : H3ModQ := ![w.1,w.2]
            let χ := h912OldAngleV1 σ τ
            let η := h912OldAngleV1 τ σ
            let R := fun q : H3ModQ => h4P1RootTrans σ τ (q 0,q 1)
            (w,(1 : ℂ)) ∈ O.modDom 0 i →
            (z,(1 : ℂ)) ∈ O.modDom 0 j →
            P1P1Same σ.1 σ.2 w τ.1 τ.2 z →
            let valid := fun (I : K5Chart) (x : ℂ × ℂ) =>
              P1P1Same σ.1 σ.2 w I.2 I.1 x ∧ P1P1Same τ.1 τ.2 z I.2 I.1 x ∧
              ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1
            (∃ I x, valid I x) ∧ ∀ I x, valid I x →
            let γ := (I.2,I.1)
            let K := fun l x => J (H (O.modPatch l) γ x)
            let Φ := fun l (ν : E) x => storedPoint (B.Y ν.1 ν.2) I (r l) (K l x)
            let G := fun l (ν : E) x => H γ (O.modPatch l) (L (storedPoint (B.Y ν.1 ν.2) (r l) I x))
            let c := fun l (ν : E) x => B.Y ν.1 ν.2 (.multiplier I (r l) false) (K l x)
            let φ := fun l ν => f1ContactSymplect (Φ l ν) (c l ν)
            let ξ := fun l ν => f1ContactSymplect (G l ν) (fun y => (c l ν (G l ν y))⁻¹)
            let present := fun (l : Fin out.n) (u : ℂ × ℂ) (B' : Set E) (V : Set H3ModQ)
                (a b : ℝ) (N L' W : Set F1PhasePt) (A A' : E → F1ZSym → F1ZSym)
                (F G : OpModSec → OpModSec) (h : H3ModQ → ℂ)
                (K : H1ChosenStraighteningPhaseInverseV1 V a b (φ l μ₀))
                (J : H1ChosenStraighteningOperatorInverseV1 K (A μ₀)) =>
              let q : H3ModQ := ![u.1,u.2]
              let T := h3Tube V a b
              μ₀ ∈ B' ∧ IsOpen V ∧ q ∈ V ∧ 0 < a ∧ 0 < b ∧
              h912InverseEdgeV1 B' N T L' W (φ l) (ξ l) A A' ∧
              AnalyticOnNhd ℂ (fun v : E × F1PhasePt => φ l v.1 v.2) (B' ×ˢ T) ∧
              AnalyticOnNhd ℂ (fun v : E × F1PhasePt => ξ l v.1 v.2) (B' ×ˢ N) ∧
              (∀ ν ∈ B', ∀ y ∈ N, φ l ν (ξ l ν y) = y) ∧
              (∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ W) ∧
              K.inv = ξ l μ₀ ∧ J.inv = A' μ₀ ∧
              H1ChosenStraighteningV1 O 0 l u V a b (φ l μ₀) (A μ₀) F G ∧
              (∀ q ∈ V, h q ≠ 0) ∧
              (∀ Z, IsOpen Z → Z ⊆ V → ∀ v, opModIsAnalytic 0 (h1SymbolCone Z) v →
                ∀ pt ∈ h1SymbolCone Z, opModPrincipal 0 (G v) pt.1 pt.2 =
                  h ![pt.1.1,pt.1.2] * opModPrincipal 0 v pt.1 pt.2) ∧
              keep I l u B' V a b N L' W (φ l) (ξ l) A A' F G h
            K i (Z q₀) = ![0,0,x.1,0,x.2] ∧ K j (Z (χ q₀)) = ![0,0,x.1,0,x.2] ∧
            ∃ (Bi Bj : Set E) (Vi Vj : Set H3ModQ) (ai bi aj bj : ℝ)
              (Ni Li Wi Nj Lj Wj : Set F1PhasePt) (Ai Ai' Aj Aj' : E → F1ZSym → F1ZSym)
              (Fi Gi Fj Gj : OpModSec → OpModSec) (hi hj : H3ModQ → ℂ)
              (Ki : H1ChosenStraighteningPhaseInverseV1 Vi ai bi (φ i μ₀))
              (Ii : H1ChosenStraighteningOperatorInverseV1 Ki (Ai μ₀))
              (Kj : H1ChosenStraighteningPhaseInverseV1 Vj aj bj (φ j μ₀))
              (Ij : H1ChosenStraighteningOperatorInverseV1 Kj (Aj μ₀)),
              present i w Bi Vi ai bi Ni Li Wi Ai Ai' Fi Gi hi Ki Ii ∧
              present j z Bj Vj aj bj Nj Lj Wj Aj Aj' Fj Gj hj Kj Ij ∧
              let Φ := h912RechartPhaseV1 (φ i) (f i j) (ξ j)
              let ΦInv := h912RechartPhaseV1 (φ j) (f j i) (ξ i)
              let ψ := h912RechartOpV1 Ai (op i j) Aj'
              let ψInv := h912RechartOpV1 Aj (op j i) Ai'
              let f := f1ContactSymplect (O.phiY i j) (O.cY i j)
              (∀ P, ψ μ₀ P = Ai μ₀ (O.phiOp i j (Ij.inv P))) ∧
              (∀ y, φ i μ₀ y ∈ O.OOp i j → Φ μ₀ y = Kj.inv (f (φ i μ₀ y))) ∧
              ∃ (Ω : Set E) (ρt ρs zt ht zs hs : ℝ),
                let Vt := ball q₀ ρt
                let Vs := ball (χ q₀) ρs
                let T := h3Tube Vt zt ht
                let S := h3Tube Vs zs hs
                let lam := fun (_ : E) (_ : H3ModQ) => (1 : ℂ)
                let root := fun (_ : E) => R
                Ω ⊆ pick.domain a ha u v ×ˢ ball (0 : ℂ) v.Re ∧ Ω ⊆ Bi ∧ Ω ⊆ Bj ∧
                0 < ρt ∧ Vt ⊆ Vi ∧ 0 < ρs ∧ Vs ⊆ Vj ∧
                zt ≤ ai ∧ ht ≤ bi ∧ zs ≤ aj ∧ hs ≤ bj ∧ T ⊆ Wi ∧ S ⊆ Wj ∧
                (∀ q ∈ Vt, O.rootTrans i j 0 σ.1 σ.2 (q 0,q 1) = R q ∧
                  ∀ t : ℂ, t ≠ 0 → ((q 0,q 1),t) ∈ O.modDom 0 i ∧
                    ((χ q 0,χ q 1),t) ∈ O.modDom 0 j) ∧
                (∀ ν ∈ Ω, MapsTo (ΦInv ν) S (h3Tube Vi ai bi)) ∧
                (IsOpen Ω ∧ μ₀ ∈ Ω ∧
                IsOpen Vs ∧ IsPreconnected Vs ∧
                IsOpen Vt ∧ IsPreconnected Vt ∧ q₀ ∈ Vt ∧
                0 < zs ∧ 0 < hs ∧ 0 < zt ∧ 0 < ht ∧
                AnalyticOnNhd ℂ (fun p : E × F1PhasePt => Φ p.1 p.2)
                  (Ω ×ˢ T) ∧
                AnalyticOnNhd ℂ (fun p : E × F1PhasePt => ΦInv p.1 p.2)
                  (Ω ×ˢ S) ∧
                AnalyticOnNhd ℂ (fun p : E × H3ModQ => χ p.2) (Ω ×ˢ Vt) ∧
                AnalyticOnNhd ℂ (fun p : E × H3ModQ => η p.2) (Ω ×ˢ Vs) ∧
                AnalyticOnNhd ℂ (fun p : E × H3ModQ => lam p.1 p.2) (Ω ×ˢ Vt) ∧
                AnalyticOnNhd ℂ (fun p : E × H3ModQ => root p.1 p.2) (Ω ×ˢ Vt) ∧
                (∀ μ ∈ Ω, ∀ q ∈ Vt,
                  χ q ∈ Vs ∧ η (χ q) = q ∧ lam μ q ≠ 0 ∧ root μ q ≠ 0 ∧
                  (root μ q) ^ 2 =
                    (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
                     fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) ∧
                (∀ μ ∈ Ω,
                  Set.MapsTo (Φ μ) T S ∧
                  (∀ pt ∈ T, ΦInv μ (Φ μ pt) = pt) ∧
                  (∀ pt ∈ T, ∀ c : ℂ, c ≠ 0 →
                    Φ μ (pt.1, c • pt.2) = ((Φ μ pt).1, c • (Φ μ pt).2)) ∧
                  (∀ pt ∈ T, ∀ v : F1PhasePt,
                    ∑ a : Fin 3, (Φ μ pt).2 a * (fderiv ℂ (Φ μ) pt v).1 a =
                      ∑ a : Fin 3, pt.2 a * v.1 a) ∧
                  (∀ q ∈ Vt, ∀ t : ℂ, t ≠ 0 →
                    Φ μ (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam μ q * t, 0, 0]))) ∧
                (∀ μ ∈ Ω, f1IsSheafLocalOpMap S T (ψ μ) (Φ μ)) ∧
                (∀ μ ∈ Ω, f1IsSheafLocalOpMap T S (ψInv μ) (ΦInv μ)) ∧
                (∀ μ ∈ Ω, ∀ V1 V2, IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
                  Set.MapsTo (Φ μ) V2 V1 → Set.MapsTo (ΦInv μ) V1 V2 →
                  (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψInv μ (ψ μ P)) P) ∧
                  (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ μ (ψInv μ Q)) Q)) ∧
                (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
                  IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
                  (∀ μ ∈ Δ, Set.MapsTo (Φ μ) V2 V1) →
                  h2FamilyIsAnalytic m Δ V1 P → h2FamilyIsAnalytic m Δ V2 (fun μ => ψ μ (P μ))) ∧
                (∀ (Δ : Set E) (V1 V2 : Set F1PhasePt) (m : ℤ) (Q : E → F1ZSym),
                  IsOpen Δ → Δ ⊆ Ω → IsOpen V1 → f1IsConic V1 → V1 ⊆ S →
                  IsOpen V2 → f1IsConic V2 → V2 ⊆ T →
                  (∀ μ ∈ Δ, Set.MapsTo (ΦInv μ) V1 V2) →
                  h2FamilyIsAnalytic m Δ V2 Q → h2FamilyIsAnalytic m Δ V1 (fun μ => ψInv μ (Q μ)))) ∧
                let B := fun v => Fi (O.tauMod 0 i j (Gj v))
                let m := fun q : H3ModQ => h4P1RootTrans σ τ (q 0,q 1) * hj (χ q) / hi q
                let mark := m q₀
                let jets := fun (Δ : Set E) (V : Set H3ModQ) (v w : E → OpModSec) =>
                  ∀ (a : ℤ) (n : ℕ) (p : E × H3ModPt), p ∈ Δ ×ˢ h3ConeDom V →
                    h5JetEq n p (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
                      (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2)
                χ q₀ = ![z.1,z.2] ∧ mark ≠ 0 ∧
                ∃ (Ω' : Set E) (St Ss : Set H3ModQ) (z t : ℝ)
                  (F G : E → OpModSec → OpModSec),
                  IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
                  IsOpen St ∧ IsPreconnected St ∧ q₀ ∈ St ∧ St ⊆ Vt ∧
                  IsOpen Ss ∧ IsPreconnected Ss ∧ χ q₀ ∈ Ss ∧ Ss ⊆ Vs ∧
                  χ '' St = Ss ∧ MapsTo η Ss St ∧
                  0 < z ∧ z ≤ zt ∧ 0 < t ∧ t ≤ ht ∧
                  (∀ μ ∈ Ω',
                    opModPrincipal 0 (F μ opModGen0) (q₀ 0,q₀ 1) 1 = mark ∧
                    ∀ p ∈ h1SymbolCone St, opModPrincipal 0 (F μ opModGen0) p.1 p.2 =
                      (mark / root μ q₀) * root μ ![p.1.1,p.1.2]) ∧
                  h4JointModuleFamilyV1 Ω' St 0 (fun μ => F μ opModGen0) ∧
                  h4JointModuleFamilyV1 Ω' Ss 0 (fun μ => G μ opModGen0) ∧
                  (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
                    IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
                    (MapsTo χ Y X → ∀ d v, h4JointModuleFamilyV1 Δ X d v →
                      h4JointModuleFamilyV1 Δ Y d (fun μ => F μ (v μ))) ∧
                    (MapsTo η X Y → ∀ d w, h4JointModuleFamilyV1 Δ Y d w →
                      h4JointModuleFamilyV1 Δ X d (fun μ => G μ (w μ)))) ∧
                  (∀ μ ∈ Ω', ∀ (X Y : Set H3ModQ), IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St →
                    (MapsTo χ Y X → ∀ s r : ℝ, 0 < s → s ≤ zs → 0 < r → r ≤ hs →
                      h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
                        h4GermStdModAct h4GermStdModAct (ψ μ) (F μ)) ∧
                    (MapsTo η X Y → ∀ s r : ℝ, 0 < s → s ≤ z → 0 < r → r ≤ t →
                      h4IsOpModSemiOn (h3Tube Y s r) (h1SymbolCone Y) (h1SymbolCone X)
                        h4GermStdModAct h4GermStdModAct (ψInv μ) (G μ)) ∧
                    (MapsTo χ Y X → MapsTo η X Y →
                      (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
                        opModEqOn (h1SymbolCone X) (G μ (F μ v)) v) ∧
                      ∀ d w, opModIsAnalytic d (h1SymbolCone Y) w →
                        opModEqOn (h1SymbolCone Y) (F μ (G μ w)) w)) ∧
                  (∀ (Δ : Set E) (X Y : Set H3ModQ), IsOpen Δ → Δ ⊆ Ω' →
                    IsOpen X → X ⊆ Ss → IsOpen Y → Y ⊆ St → MapsTo χ Y X → MapsTo η X Y →
                    (∀ d v, h4JointModuleFamilyV1 Δ X d v →
                      jets Δ X (fun μ => G μ (F μ (v μ))) v ∧
                      ∀ w : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone Y) (w μ) (F μ (v μ))) →
                        h4JointModuleFamilyV1 Δ Y d w ∧ jets Δ Y w (fun μ => F μ (v μ))) ∧
                    (∀ d w, h4JointModuleFamilyV1 Δ Y d w →
                      jets Δ Y (fun μ => F μ (G μ (w μ))) w ∧
                      ∀ v : E → OpModSec, (∀ μ ∈ Δ, opModEqOn (h1SymbolCone X) (v μ) (G μ (w μ))) →
                        h4JointModuleFamilyV1 Δ X d v ∧ jets Δ X v (fun μ => G μ (w μ)))) ∧
                  (∃ Rv : OpModSec → OpModSec,
                    let BInv := fun v => Fj (Rv (Gi v))
                    ∀ Y₀ ∈ 𝓝 q₀, ∀ X₀ ∈ 𝓝 (χ q₀),
                    ∃ (Y : Set H3ModQ) (u v : ℝ),
                      let X := χ '' Y
                      let WY := h1SymbolCone Y
                      let WX := h1SymbolCone X
                      IsOpen Y ∧ IsPreconnected Y ∧ q₀ ∈ Y ∧ Y ⊆ Y₀ ∧ Y ⊆ Vi ∧ Y ⊆ St ∧
                      IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ X₀ ∧ X ⊆ Vj ∧ X ⊆ Ss ∧
                      MapsTo η X Y ∧ OpModOvPair O 0 i j WX WY ∧ OpModOvPair O 0 j i WY WX ∧
                      0 < u ∧ u ≤ ai ∧ 0 < v ∧ v ≤ bi ∧
                      MapsTo (φ i μ₀) (h3Tube Y u v) Ki.U ∧ MapsTo (φ i μ₀) (h3Tube Y u v) (O.OOp i j) ∧
                      MapsTo (fun x => f (φ i μ₀ x)) (h3Tube Y u v) Kj.U ∧
                      EqOn (Φ μ₀) (fun x => Kj.inv (f (φ i μ₀ x))) (h3Tube Y u v) ∧
                      (∀ q ∈ Y, m q ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
                        opModPrincipal 0 (B opModGen0) (q 0,q 1) t = m q) ∧
                      (∀ d w, opModIsAnalytic d WY w →
                        opModIsAnalytic d WX (Rv w) ∧ opModEqOn WY (O.tauMod 0 i j (Rv w)) w ∧
                        opModIsAnalytic d WX (BInv w) ∧ opModEqOn WY (B (BInv w)) w ∧
                        opModEqOn WX (BInv w) (G μ₀ w)) ∧
                      ∀ d w, opModIsAnalytic d WX w →
                        opModIsAnalytic d WY (B w) ∧ opModEqOn WX (BInv (B w)) w ∧
                        opModEqOn WY (B w) (F μ₀ w)) ∧
                  ∀ μ ∈ Ω', ∀ Y : Set H3ModQ, IsOpen Y → Y ⊆ St → IsPreconnected Y → q₀ ∈ Y →
                    let X := χ '' Y
                    IsOpen X ∧ IsPreconnected X ∧ χ q₀ ∈ X ∧ X ⊆ Ss ∧ MapsTo η X Y ∧
                    ∀ (B : OpModSec → OpModSec) (s r : ℝ),
                      0 < s → s ≤ zs → 0 < r → r ≤ hs →
                      opModPrincipal 0 (B opModGen0) (q₀ 0,q₀ 1) 1 = mark →
                      (h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Y)
                         h4GermStdModAct h4GermStdModAct (ψ μ) B ∨
                       ∃ u v : ℝ, 0 < u ∧ 0 < v ∧
                        ∀ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z → Z ⊆ Y →
                          0 < a → a ≤ u → 0 < b → b ≤ v →
                          MapsTo (Φ μ) (h3Tube Z a b) (h3Tube X s r) →
                          h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Z)
                            h4GermStdModAct h4GermStdModAct (ψ μ) B) →
                      (∀ d v, opModIsAnalytic d (h1SymbolCone X) v →
                        opModEqOn (h1SymbolCone Y) (B v) (F μ v)) ∧
                      ∀ (BInv : OpModSec → OpModSec) d w, opModIsAnalytic d (h1SymbolCone Y) w →
                        opModIsAnalytic d (h1SymbolCone X) (BInv w) →
                        opModEqOn (h1SymbolCone Y) (B (BInv w)) w →
                        opModEqOn (h1SymbolCone X) (BInv w) (G μ w)

end ProjectiveTwistorEinsteinGerms.Cards
end
