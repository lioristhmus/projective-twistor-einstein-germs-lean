module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix


open Amplitude Metric
/-- Quantize a calibrated refinement inside the overlap packet, with fixed
labels and specified frames at the actual amplitude. The resulting operator
uses the very same maps and associators on the restricted conic domains. -/
def T_h_1_same_packet_admission_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} (a : GenerationInput k)
    (u : SameSourceAnalyticRequest P a) (v : SameSourceOverlapRequest u.Tc)
    (B : AnalyticGenerationNormalization k) (D : SameRootedClockSkyOverlaps k),
    IsGenerationInput a → IsLaunchAnalyticNormalization P a u.W B →
    B.Tc = u.Tc → SameRootedClockSkyOverlapSpec u v B D →
    let Ω := D.Ω
    let E := ℂ × GenerationParam k
    let M := Metric.ball (0 : ℂ) v.Re ×ˢ Ω
    let tube := fun V : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ V}
    let _U := fun i => tube (B.D.chart i)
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
    let Assoc := fun i j l s μ => f4NegUnitZ (fun t =>
      f4TripleGen (φ i j t μ 1) (φ j l t μ 1) (φ l i t μ 1)
        (G i j t μ) (G j l t μ) (G i l t μ)) s
    ∀ (p : GenerationParam k) (t : ℂ), (t,p) ∈ M →
    let X := B.ray p t
    ∀ (C₀ : CalibratedAffineTuple K5Chart),
    (∀ i, C₀.U i ⊆ B.D.chart i) →
    C₀.phi = X.2.2.1 → C₀.c = X.2.2.2.2.1 →
    (∀ i j, C₀.O i j ⊆ X.2.1 i j) →
    (∀ i j l m (q : F1PhasePt), q ∈ f1ConicSector →
      let z := f1PhaseToContact q
      z ∈ C₀.O i j → z ∈ C₀.O i l → z ∈ C₀.O i m →
      q ∈ D.O i j ∧ q ∈ D.O3 i j l ∧ q ∈ D.O4 i j l m) →
    ∀ (n : ℕ) (ref : Fin n → K5Chart) (C : CalibratedAffineTuple (Fin n))
      (W : Set MPt) (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ),
    let modPatch := fun a => ((ref a).2,(ref a).1)
    let phiOp := fun i j => D.op (ref i) (ref j) (t,p)
    let COp := fun i j l => Assoc (ref i) (ref j) (ref l) 1 (t,p)
    (∀ a, C.U a ⊆ C₀.U (ref a)) →
    (∀ a b, C.O a b ⊆ C₀.O (ref a) (ref b)) →
    (∀ a b, C.phi a b = C₀.phi (ref a) (ref b)) →
    (∀ a b, C.c a b = C₀.c (ref a) (ref b)) →
    (∀ (a : Fin n) (x : MPt) (q : ℂ × ℂ), x ∈ W →
      AtlasInChart C.O (C.Q x (modPatch a).1 (modPatch a).2 q) a →
      AnalyticAt ℂ (fun p : MPt × (ℂ × ℂ) => skyFrame p.1 a p.2) (x, q) ∧ skyFrame x a q ≠ 0) →
    (∀ x : MPt, ∀ a b : Fin n, ∀ q : ℂ × ℂ, x ∈ W →
      let σ := modPatch a
      let τ := modPatch b
      (σ.1 ≠ τ.1 → q.1 ≠ 0) → (σ.2 ≠ τ.2 → q.2 ≠ 0) →
      AtlasInChart C.O (C.Q x σ.1 σ.2 q) a → AtlasInChart C.O (C.Q x σ.1 σ.2 q) b →
      C.c a b (atlasCoord C.phi (C.Q x σ.1 σ.2 q) a) * skyFrame x a q =
        h4P1RootTrans σ τ q * skyFrame x b (p1p1Coord σ τ q)) →
    ∀ (r : ℝ) (Y : Fin n → MPt → ℂ × ℂ → P9Pt),
    IsCalibratedAffineObject (t * a.label p) C → h4IsDarbouxCalibratedAffine C →
    W ∈ 𝓝 (0 : MPt) → IsOpen W → 1 < r →
    (∀ b c, IsAtlasHolOn C.O C.phi (W ×ˢ Set.univ) (fun y => C.Q y.1 b c y.2)) →
    (∀ x ∈ W, IsSkyAt C.O C.phi C.alpha C.c C.Q x) →
    (∀ x ∈ W, ∀ b e q j, let τ := modPatch j
      (AtlasInChart C.O (C.Q x b e q) j ↔
        ∃ w ∈ Metric.ball (0 : ℂ × ℂ) r, P1P1Same b e q τ.1 τ.2 w ∧ Y j x w ∈ C.U j) ∧
      (∀ w, P1P1Same b e q τ.1 τ.2 w → AtlasInChart C.O (C.Q x b e q) j →
        w ∈ Metric.ball (0 : ℂ × ℂ) r ∧ Y j x w ∈ C.U j ∧
          atlasCoord C.phi (C.Q x b e q) j = Y j x w)) →
    (∀ j : Fin n,
    ∃ (V : Set H3ModQ) (rZ rTh : ℝ)
       (φ ψ : MPt → F1PhasePt → F1PhasePt)
       (st stI : MPt → F1ZSym → F1ZSym),
      let T := h3Tube V rZ rTh
      let D := {z ∈ f1ConicSector | f1PhaseToContact z ∈ C.U j}
      IsOpen V ∧ IsPreconnected V ∧ 0 < rZ ∧ 0 < rTh ∧
      ∀ t ∈ W,
      (∀ q ∈ Metric.closedBall (0 : ℂ × ℂ) r, Y j t q ∈ C.U j → (![q.1, q.2] : H3ModQ) ∈ V) ∧
      AnalyticOnNhd ℂ (φ t) (T) ∧
      AnalyticOnNhd ℂ (ψ t) D ∧
      Set.MapsTo (ψ t) D (T) ∧
      (∀ q ∈ T,
        φ t q ∈ f1ConicSector ∧ ψ t (φ t q) = q) ∧
      (∀ w ∈ D, φ t (ψ t w) = w) ∧
      (∀ q ∈ T, ∀ c : ℂ, c ≠ 0 →
        φ t (q.1, c • q.2) = ((φ t q).1, c • (φ t q).2)) ∧
      (∀ w ∈ D, ∀ c : ℂ, c ≠ 0 →
        ψ t (w.1, c • w.2) = ((ψ t w).1, c • (ψ t w).2)) ∧
      (∀ q ∈ T, ∀ v : F1PhasePt,
        ∑ m : Fin 3, (φ t q).2 m * (fderiv ℂ (φ t) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
      (∀ q ∈ T ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧ φ t q = f1ContactToPhase (Y j t q2) t') ∧
      f1IsSheafLocalOpMap D (T)
        (st t) (φ t) ∧
      f1IsSheafLocalOpMap (T) D
        (stI t) (ψ t) ∧
      (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ D →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ T →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (φ t) V_t V_s → Set.MapsTo (ψ t) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (stI t (st t P)) P) ∧
      (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ T →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ D →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (ψ t) V_r V_t → Set.MapsTo (φ t) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (st t (stI t P)) P)) →
    ∃ (O : IndependentOperatorTuple (Fin n))
      (φ_st : Fin n → MPt → F1PhasePt → F1PhasePt)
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
      IsIndependentOperatorObjectV2 (t * a.label p) O ∧ h4HasOrder0SymbolLaw O ∧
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
