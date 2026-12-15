module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Admit the generated operator object on the prescribed finite cover
itself, using the actual angular representatives in a bounded chart
at every moving point. Derive both bounds for the square root of the
Jacobian on all overlaps from the visibility law. -/
def T_h_1_prescribed_cover_admission_v1 : Prop :=
  ∀ (Lam : ℂ) (n : ℕ) (C : CalibratedAffineTuple (Fin n))
    (modPatch : Fin n → P1P1Chart) (W : Set MPt)
    (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ)
    (phiOp : Fin n → Fin n → F1ZSym → F1ZSym) (COp : Fin n → Fin n → Fin n → F1ZSym),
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
    let UOp := fun a => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C.U a}
    let OOp := fun a b => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C.O a b}
    let O3Op := fun a b c => {q ∈ f1ConicSector | f1PhaseToContact q ∈ C.O a b ∧
      C.phi a b (f1PhaseToContact q) ∈ C.O b c ∧ f1PhaseToContact q ∈ C.O a c}
    let A := fun a b => f1ContactSymplect (C.phi a b) (C.c a b)
    let O4Op := fun a b c d => {q ∈ O3Op a b c | q ∈ O3Op a c d ∧ q ∈ O3Op a b d ∧ A a b q ∈ O3Op b c d}
    f1IsStructuredQuantization UOp OOp O3Op O4Op phiOp COp (fun a b f q => f (A a b q)) →
    (∀ a b, f1IsSheafLocalOpMap (UOp b) (OOp a b) (phiOp a b) (A a b)) →
    (∀ a P, phiOp a a P = P) →
    (∀ a b c X Y, IsOpen X → f1IsConic X → X ⊆ UOp c →
      IsOpen Y → f1IsConic Y → Y ⊆ O3Op a b c → MapsTo (A a c) Y X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (phiOp a b (phiOp b c P))
        (f1ZProd m 0 (f1ZProd 0 m (COp a b c) (phiOp a c P)) (f1ZAdjoint 0 (COp a b c)))) →
    (∀ a b X Y, IsOpen X → f1IsConic X → X ⊆ UOp b →
      IsOpen Y → f1IsConic Y → Y ⊆ OOp b a → Y ⊆ X →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Y (phiOp b a (phiOp a b P)) P) →
    ∀ (r : ℝ) (Y : Fin n → MPt → ℂ × ℂ → P9Pt),
    IsCalibratedAffineObject Lam C → h4IsDarbouxCalibratedAffine C →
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
      (∀ i j, O.OOp i j ⊆ OOp i j) ∧
      (∀ i j l, O.O3Op i j l ⊆ O3Op i j l) ∧
      (∀ i j l m, O.O4Op i j l m ⊆ O4Op i j l m) ∧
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
      IsIndependentOperatorObjectV2 Lam O ∧ h4HasOrder0SymbolLaw O ∧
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
