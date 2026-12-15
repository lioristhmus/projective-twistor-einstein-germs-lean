module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_graded_root_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- The angular domains of the moving quadrics only. -/
def H3AngularDomainsAtV4 {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) : Prop :=
  (∀ (i : ι) (q : ℂ × ℂ) (t : ℂ),
    (q, t) ∈ O.modDom x i ↔
      t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i)

/-- The geometric root kept in H.1, with its square and base factor.
There is no action, generator or module transition in this predicate. -/
def H3RootDataV4 {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧
    (∀ x ∈ W, H3AngularDomainsAtV4 O x) ∧
    (∀ i j (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i → AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
      AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => O.rootTrans i j xp.1 ab1 ab2 xp.2) (x, p) ∧
      O.rootTrans i j x ab1 ab2 p ≠ 0 ∧
      (O.rootTrans i j x ab1 ab2 p) ^ 2 = O.rootSquareId i j x ab1 ab2 p ∧
      O.totalCanonCocycle i j x ab1 ab2 p =
        O.rootSquareId i j x ab1 ab2 p * O.baseCanonFactor i j x) ∧
    (∀ i (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
      O.rootTrans i i x ab1 ab2 p = 1 ∧ O.rootSquareId i i x ab1 ab2 p = 1) ∧
    (∀ i j k (ab1 ab2 : Bool), ∀ x ∈ W, ∀ p : ℂ × ℂ,
      AtlasInChart O.OY (O.Q x ab1 ab2 p) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 p) j →
      AtlasInChart O.OY (O.Q x ab1 ab2 p) k →
      O.rootTrans i j x ab1 ab2 p * O.rootTrans j k x ab1 ab2 p = O.rootTrans i k x ab1 ab2 p ∧
      O.rootSquareId i j x ab1 ab2 p * O.rootSquareId j k x ab1 ab2 p =
        O.rootSquareId i k x ab1 ab2 p) ∧
    (∀ i j (x : MPt) (σ τ : P1P1Chart) (p : ℂ × ℂ), x ∈ W →
      (σ.1 ≠ τ.1 → p.1 ≠ 0) → (σ.2 ≠ τ.2 → p.2 ≠ 0) →
      AtlasInChart O.OY (O.Q x σ.1 σ.2 p) i → AtlasInChart O.OY (O.Q x σ.1 σ.2 p) j →
      O.rootTrans i j x σ.1 σ.2 p = O.rootTrans i j x τ.1 τ.2 (p1p1Coord σ τ p) ∧
      O.rootSquareId i j x σ.1 σ.2 p = O.rootSquareId i j x τ.1 τ.2 (p1p1Coord σ τ p))

/-- Square coordinates for the relative canonical line in actual angle charts.
This omits all readings on modules. -/
structure H3GeometricRootV4 {ι : Type} (O : IndependentOperatorTuple ι) where
  base : Set MPt
  base_open : IsOpen base
  base_zero : (0 : MPt) ∈ base
  squareCoord : MPt → ι → (ℂ × ℂ) → ℂ
  squareCoord_local : ∀ x ∈ base, ∀ i, ∀ p ∈ O.modDom x i,
    squareCoord x i p.1 ≠ 0 ∧ AnalyticAt ℂ (fun y : MPt × (ℂ × ℂ) => squareCoord y.1 i y.2) (x, p.1)
  square : ∀ x ∈ base, ∀ i j (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O x i j →
    O.rootSquareId i j x (O.modPatch i).1 (O.modPatch i).2 q * squareCoord x i q =
      h1RootRelJacV1 (O.modPatch i) (O.modPatch j) q *
        squareCoord x j (p1p1Coord (O.modPatch i) (O.modPatch j) q)

/-- Fixed algebroid on the incidence germ and prescribed geometric data.
The label is kept for compatibility of the indexing with H.1. No
modAct or tauMod at a nearby point enters this predicate. -/
def IsH3PointAlgebroidV4 {ι : Type} (_Lam : ℂ) (O : IndependentOperatorTuple ι) : Prop :=
  f1IsStructuredQuantization O.UOp O.OOp O.O3Op O.O4Op O.phiOp O.COp
    (opClassicalSymbolMap O.phiY O.cY) ∧
  -- Sheaf-locality of overlap morphisms and sheaf-local triple associator conjugation.
  (∀ i j,
    f1IsSheafLocalOpMap (O.UOp j) (O.OOp i j) (O.phiOp i j)
      (f1ContactSymplect (O.phiY i j) (O.cY i j))) ∧
  (∀ i j k V_k V_i,
    IsOpen V_k → f1IsConic V_k → V_k ⊆ O.UOp k →
    IsOpen V_i → f1IsConic V_i → V_i ⊆ O.O3Op i j k →
    Set.MapsTo (f1ContactSymplect (O.phiY i k) (O.cY i k)) V_i V_k →
    ∀ m P, f1ZIsAnalytic m V_k P →
      f1ZEqOn V_i (O.phiOp i j (O.phiOp j k P))
        (f1ZProd m 0 (f1ZProd 0 m (O.COp i j k) (O.phiOp i k P)) (f1ZAdjoint 0 (O.COp i j k)))) ∧
  -- Exact Darboux contact form normalization matching f1ContactSymplect and opCompPhaseMap.
  (∀ i, ∀ y ∈ O.UY i, ∀ w : Fin 5 → ℂ, O.alphaY i y w = p81ContactForm y w) ∧
  -- Conic chart / symmetric overlap / triple / quadruple phase-space compatibility.
  (∀ i, O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i)) ∧
  (∀ i j, Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i)) ∧
  (∀ i j k,
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.O3Op i j k) (O.OOp j k)) ∧
  (∀ i j k l,
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.O4Op i j k l) (O.O3Op j k l)) ∧
  -- Phase-space sky coverage of the symplectization lift of O.Q x near 0.
  (∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
    (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
    (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
    (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) j → AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
      AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
      f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l)) ∧
  -- Intrinsic 𝒰₁-torsor cocycle linked directly to phiOp and affine shift u1Shift.
  (∀ i j,
    f1ZIsAnalytic 0 (O.OOp i j) (O.u1Torsor i j) ∧
    f1FirstUnitClass (O.OOp i j) (O.u1Torsor i j) ∧
    ∀ q ∈ O.OOp i j,
      f1UnitLog (O.u1Torsor i j) q =
        O.cY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * O.u1Shift i j (f1PhaseToContact q)) ∧
  (∀ i, f1ModFNeg2 (O.OOp i i) (O.u1Torsor i i) f1ZOne) ∧
  (∀ i j k,
    f1ModFNeg2 (O.O3Op i j k) (O.u1Torsor i k)
      (f1ZProd 0 0 (O.phiOp i j (O.u1Torsor j k)) (O.u1Torsor i j))) ∧
  (IsSkyIncidence O.UY O.OY O.phiY O.alphaY O.cY O.Q ∧
   H3RootDataV4 O)

/-- All nearby skies are available, while the actual initial module
is required at the single reference point x0 only. -/
def h3PointSkyDataV4 {ι : Type} (O : IndependentOperatorTuple ι) (x0 : MPt) : Prop :=
  ∃ W ∈ 𝓝 x0, IsOpen W ∧
    (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => O.Q y.1 ab1 ab2 y.2)) ∧
    ∀ x ∈ W,
      IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
        (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
        (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
        (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
          AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
          f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l)) ∧
      OpIsLocallyStandardModuleAtV2 O x0 ∧ H3AngularDomainsAtV4 O x

end ProjectiveTwistorEinsteinGerms.Cards

end
