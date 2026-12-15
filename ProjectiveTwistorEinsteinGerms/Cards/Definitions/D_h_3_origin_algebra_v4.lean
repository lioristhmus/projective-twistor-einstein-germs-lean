module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The diagram after deriving the incidence geometry of H.3 and reading
the calibrated affine data required in H.1. All operator charts and
operator coherences are retained. The action and descent on modules are
used at the single marked point only. Elsewhere only the angular domain
is prescribed, to make restriction of a refinement unambiguous. -/
def H3OriginAlgebraV4 {ι : Type} (Lam : ℂ) (O : IndependentOperatorTuple ι) : Prop :=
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
  IsCalibratedAffineObject Lam (opToCalibratedAffine O) ∧
  OpIsLocallyStandardModuleAtV2 O 0 ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ i q t, (q, t) ∈ O.modDom x i ↔
    t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i)

/-- Supports and conic lifts are local; the module laws are required
only at the indicated fibre. -/
def H3OriginLocalV4 {ι : Type} (O : IndependentOperatorTuple ι) (x0 : MPt) : Prop :=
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
      (x = x0 → OpIsLocallyStandardModuleAtV2 O x)

/-- Common refinement retaining the actual restricted algebroid, the
single module and both directions of the same affine identification. -/
structure H3OriginRefinementV4 {ι α : Type} [Fintype α]
    (Lam : ℂ) (O : IndependentOperatorTuple ι) (ref : α → ι) (U : α → Set P9Pt) where
  object : IndependentOperatorTuple α
  toHom : CalibratedAffineHom ι α
  fromHom : CalibratedAffineHom α ι
  independent : H3OriginAlgebraV4 Lam object
  finite : IsOpFiniteRefinementV2 O object ref
  chart : object.UY = U
  phase : ∀ a, object.UOp a = {q ∈ O.UOp (ref a) | f1PhaseToContact q ∈ U a}
  phi : ∀ a b, object.phiY a b = O.phiY (ref a) (ref b)
  toBase : toHom.base = id
  fromBase : fromHom.base = id
  toSrc : ∀ i, toHom.Vsrc i = {y ∈ O.UY i | ∃ a : α, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ U a}
  toUnit : ∀ i a y, toHom.unit i a y = O.cY i (ref a) y
  fromUnit : ∀ a i y, fromHom.unit a i y = O.cY (ref a) i y
  forward : IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine object) toHom
  backward : IsCalibratedAffineComparison (opToCalibratedAffine object) (opToCalibratedAffine O) fromHom
  toTgt : toHom.Vtgt = U
  fromSrc : fromHom.Vsrc = U
  fromTgt : fromHom.Vtgt = toHom.Vsrc
  toInv : toHom.fInv = (fun p => (ref p.1, p.2))
  fromMap : fromHom.f = (fun p => (ref p.1, p.2))

end ProjectiveTwistorEinsteinGerms.Cards
end
