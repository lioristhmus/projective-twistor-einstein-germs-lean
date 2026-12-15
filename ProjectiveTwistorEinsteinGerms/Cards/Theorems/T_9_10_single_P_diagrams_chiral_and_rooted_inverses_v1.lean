module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4a_chiral_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_pillar4b_family_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_fixed_geometric_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1

/-!
# Unified Single-`(P, pick)` Diagrams, Chiral/Lorentz-Real Families, and Rooted Inverses (`T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) asserting that ONE single fixed
presentation `P` and ONE single rooted source selection `pick : SameRootedSourceSelection P`
simultaneously carry:
1. `IsP59RepairPresentation P` and Theorem 2.4 `HasSinglePRoundTrip P`,
2. Definition 2.1 conditioned finite diagram common domains & finite Taylor jets
   (`HasSinglePConditionedDiagramCommonDomain P`),
3. Lorentz-real bounded real-analytic family common domains
   (`HasSinglePLorentzRealFamilyCommonDomain P`) and pure-chiral axis family alignment
   (`HasSinglePChiralAxisFamilyAlignment P`),
4. Theorem 9.10 original-side rooted operator units for all families `a` and all single inputs
   (explicitly covering every `Λ : ℂ`, including `Λ = 0`),
5. Theorem 9.10 arbitrary fixed-object rooted counit (`HasSameRootedIndependentCounit P pick`),
6. Theorem 9.10 retained-fibre bounded-family counit (`HasSameRootedRetainedIndependentCounit P pick`),
7. Theorem 9.10 fixed-sky geometric-root calibrated counit for every `H1FixedGeometricRootV1 Λ Q`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- One single fixed presentation `P` and one single rooted selection `pick` simultaneously carry
Theorem 2.4 round-trip, Definition 2.1 conditioned diagrams, Lorentz-real and pure-chiral families,
all Theorem 9.10 units (including all `Λ : ℂ` and `Λ = 0`), arbitrary and retained-fibre rooted
counits, and the fixed-sky geometric-root calibrated counit. -/
def T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1 : Prop :=
  ∃ (P : GenerationPresentation) (pick : SameRootedSourceSelection P),
    IsP59RepairPresentation P ∧
    HasSinglePRoundTrip P ∧
    HasSinglePConditionedDiagramCommonDomain P ∧
    HasSinglePLorentzRealFamilyCommonDomain P ∧
    HasSinglePChiralAxisFamilyAlignment P ∧
    (∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha) ∧
    (∀ (Λ : ℂ) (a : OriginalInputRep) (ha : IsOriginalInput a),
      HasSameRootedOriginalUnit P pick (singleGenerationInput Λ a) (sameRootedSingleInput Λ a ha)) ∧
    HasSameRootedIndependentCounit P pick ∧
    HasSameRootedRetainedIndependentCounit P pick ∧
    ∀ {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
      (G : H1FixedGeometricRootV1 Λ Q),
      ∃ (A : H1FixedAngularSymbolCalibrationV1 Λ Q)
        (anchor : ∀ (i : ι) (p : (ℂ × ℂ) × ℂ), p.2 ≠ 0 →
          H1RootGermV1 Q 0 i p ≃ H1RootGermV1 Q 0 i (p.1, 1))
        (α : Type)
        (R : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) (fun _ => (0 : MPt))),
        (∀ i q (h : (q, (1 : ℂ)) ∈ Q.modDom 0 i), A.read i q (G.basis i q h) = 1) ∧
        (∀ i w, A.squareCoord i w = G.relativeSquare i w 1) ∧
        (∀ i, A.baseFrame i = Q.baseCanonFactor G.baseChart i 0 * (G.baseCoordinate : ℂ)) ∧
        (∀ i p (ht : p.2 ≠ 0) (v : H1RootGermRepV1 Q 0 i p),
          ∃ h : (p.1, (1 : ℂ)) ∈ v.W,
            anchor i p ht (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, v.lift, h, v.rep⟩) ∧
        R.flat 0 ((false, false), false) f1CalibratedConePt = Q.coneFrame 0 ∧
        (∀ c (s : MPt) (hs : s ∈ R.X c) p (hp : p ∈ h1SymbolCone (R.V c))
          (v : H1RootGermV1 Q 0 (R.index c) p),
          let read := h1GermAngularReadV1 (R.line c) s hs p hp v
          let v₁ := anchor (R.index c) p hp.2 v
          read = A.read (R.index c) p.1 v₁ ∧
          (R.line c).frame.relativeSquare (s, h1ProjectiveAngleV1 p) * read ^ 2 =
            h1FixedSymbolRelativeSquareV1 A (R.index c) p.1 v₁ ∧
          (R.line c).frame.baseFrame s = A.baseFrame (R.index c)) ∧
        (∀ c (I : F1ConeCoverIdx) (z : F1QuadricPt), I.1 = Q.modPatch (R.index c) →
          z ∈ f1SkyConeSlitDom I → ∀ hs : (0 : MPt) ∈ R.X c,
          let p := h1RootOpMarkV1 I z
          ∀ (hp : p ∈ h1SymbolCone (R.V c)) (v : H1RootGermV1 Q 0 (R.index c) p),
            h1GermSlitReadV1 (R.line c) 0 hs (R.flat 0) I z hp v =
              A.read (R.index c) p.1 (anchor (R.index c) p hp.2 v) *
                h1ProjectiveFlatReadV1 (R.flat 0) I z) ∧
        HasSameRootedIndependentCounitAt P pick Λ Q (fun _ => 0) R

end ProjectiveTwistorEinsteinGerms.Cards

end
