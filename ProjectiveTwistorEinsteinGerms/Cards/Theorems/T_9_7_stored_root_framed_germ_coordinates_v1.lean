module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- Put the actual prescribed comparison table on a finite moving sky
module cover. The operator comparisons and associators are reindexed on
a single root-preserving refinement of the supplied affine atlas. On the
same generated object, the coefficient in the retained module chart on
the marked sky is a coordinate of the exact intrinsic point germ. -/
def T_9_7_stored_root_framed_germ_coordinates_v1 : Prop :=
  ∀ (Lam : ℂ) (n : ℕ) (C : CalibratedAffineTuple (Fin n))
    (modPatch : Fin n → P1P1Chart) (W : Set MPt)
    (skyFrame : MPt → Fin n → ℂ × ℂ → ℂ)
    (phiOp : Fin n → Fin n → F1ZSym → F1ZSym) (COp : Fin n → Fin n → Fin n → F1ZSym),
    IsCalibratedAffineObject Lam C → h4IsDarbouxCalibratedAffine C →
    W ∈ 𝓝 (0 : MPt) → IsOpen W →
    (∀ x ∈ W, ∀ (ab1 ab2 : Bool) (q : ℂ × ℂ), ∃ a : Fin n,
      modPatch a = (ab1, ab2) ∧ AtlasInChart C.O (C.Q x ab1 ab2 q) a) →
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
    ∃ (n' : ℕ) (O : IndependentOperatorTuple (Fin n')) (ref : Fin n' → Fin n)
      (h_to : CalibratedAffineHom (Fin n) (Fin n'))
      (h_from : CalibratedAffineHom (Fin n') (Fin n)),
      IsCalibratedAffineObject Lam (opToCalibratedAffine O) ∧
      h4IsDarbouxCalibratedAffine (opToCalibratedAffine O) ∧
      h4IsCalibratedAffineFiniteRefinement C (opToCalibratedAffine O) ref ∧
      h_to.base = id ∧ h_from.base = id ∧
      IsCalibratedAffineComparison C (opToCalibratedAffine O) h_to ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) C h_from ∧
      CalibratedAffineComparisonGermEq C C
        (h4CompAffHom (opToCalibratedAffine O) h_to h_from) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O) (opToCalibratedAffine O)
        (h4CompAffHom C h_from h_to) (idCalibratedAffineHom (opToCalibratedAffine O)) ∧
      (∀ a b, O.phiOp a b = phiOp (ref a) (ref b)) ∧
      (∀ a b c, O.COp a b c = COp (ref a) (ref b) (ref c)) ∧
      (∀ a, O.modPatch a = modPatch (ref a)) ∧
      (∀ x a q, O.skyFrame x a q = skyFrame x (ref a) q) ∧
      (∀ a b x ab1 ab2 q, O.rootTrans a b x ab1 ab2 q =
        h4P1RootTrans (modPatch (ref a)) (modPatch (ref b))
          (p1p1Coord (ab1,ab2) (modPatch (ref a)) q)) ∧
      (∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b}) ∧
      (∀ a b, O.u1Torsor a b = f1UnitOfNeg1 (fun q =>
        O.cY a b (f1PhaseToContact q) * (q.2 0)⁻¹ * O.u1Shift a b (f1PhaseToContact q))) ∧
      IsIndependentOperatorObjectV2 Lam O ∧ h4HasOrder0SymbolLaw O ∧
      ∀ i : Fin n',
        (∀ U W, OpModDomLiftsInto O 0 i U W → ∀ v : H1SymbolSection W,
          ∃ U' ⊆ U, OpModDomLiftsInto O 0 i U' W ∧ ∃ P, f1ZIsAnalytic 0 U' P ∧
            ∀ p ∈ W, f1Principal 0 P (h1SymbolSkyLift O 0 i p) =
              opModPrincipal 0 v.val p.1 p.2) ∧
        ∀ p ∈ O.modDom 0 i, ∃ E : H1RootGermV1 O 0 i p ≃ ℂ,
          ∀ v : H1RootGermRepV1 O 0 i p,
            E (Quot.mk _ v) = opModPrincipal 0 v.rep.val p.1 p.2

end ProjectiveTwistorEinsteinGerms.Cards

end
