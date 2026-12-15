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

set_option maxHeartbeats 900000 in
/-- J.6, original input. One pinned root and one pair of source
refinements work for every marked germ with the specified records.
All five fixed-mark legs are read both ways with both compositions.
At every angle the three legs starting at the generated object share
all its old labels. On their actual source cones the operator used in
the module equation is the stored quantization, with a joint local
representative and mixed jets at each lifted phase. The target actions
and inverse module maps here are read in the selected fibre. -/
def T_9_12_generated_alpha_reading_v1_projective_v1 : Prop :=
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
                    opModPrincipal 0 (F f) pt.1 pt.2)) ∧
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
            ∀ (g : MetricField) (hg : IsMarkedEinsteinGerm Λ g),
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
                leg N'.n_can N'.Q_can Lα

end ProjectiveTwistorEinsteinGerms.Cards
end
