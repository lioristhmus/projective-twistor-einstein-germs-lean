module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_family_prescribed_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Matrix

/-- Read the relative simple-symbol sheaf from the generated module action
on a common open sky parent. The compact labelled cores must lie inside
the joint chart loci. On every chart the reading is the actual principal
symbol, with trivial square and base coordinates. The transition law is
for the supplied module comparison on every compatible open pair. -/
def T_h_1_generated_family_root_sheaf_v1 : Prop :=
  ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (i₀ : ι) (P : Set B) (O : B → IndependentOperatorTuple ι) (x : B → MPt)
    (K : ι → Set (B × H3ModQ)),
    IsOpen P → (∀ i, IsCompact (K i)) →
    (∀ i, K i ⊆ interior {p : B × H3ModQ | p.1 ∈ P ∧
      ((p.2 0,p.2 1),(1 : ℂ)) ∈ (O p.1).modDom (x p.1) i}) →
    (∀ s ∈ P, let A := O s; let y := x s
      (∃ Λ : ℂ, IsIndependentOperatorObjectV2 Λ A) ∧
      IsSkyAt A.OY A.phiY A.alphaY A.cY A.Q y ∧
      A.coneLocSys y = f1TrivialConeLocalSystem ∧ A.coneFrame y = 1 ∧
      (∀ i j, A.baseCanonFactor i j y = 1) ∧
      (∀ i j q, let σ := A.modPatch i
        A.rootTrans i j y σ.1 σ.2 q = h4P1RootTrans σ (A.modPatch j) q ∧
        A.rootSquareId i j y σ.1 σ.2 q = (A.rootTrans i j y σ.1 σ.2 q) ^ 2 ∧
        A.totalCanonCocycle i j y σ.1 σ.2 q = A.rootSquareId i j y σ.1 σ.2 q) ∧
      OpIsLocallyStandardModuleAtV2 A y ∧ h4HasOrder0SymbolLawAt A y ∧
      (∀ i (q : ℂ × ℂ) (D : Set H3ModQ),
        IsOpen D → IsPreconnected D → (![q.1,q.2] : H3ModQ) ∈ D →
        IsCompact (closure D) →
        (∀ z ∈ closure D, ((z 0,z 1),(1 : ℂ)) ∈ A.modDom y i) →
        ∃ r θ φ st, H1ChosenStraighteningV1 A y i q D r θ φ st id id) ∧
      ∀ i U W, OpModDomLiftsInto A y i U W → ∀ v : H1SymbolSection W,
        ∃ U' ⊆ U, OpModDomLiftsInto A y i U' W ∧ ∃ R, f1ZIsAnalytic 0 U' R ∧
          ∀ p ∈ W, f1Principal 0 R (h1SymbolSkyLift A y i p) =
            opModPrincipal 0 v.val p.1 p.2) →
    ∃ χ : H1FamilyPrescribedRootSheafCoordinatesV1 P O x K,
      χ.symbol = (fun _ _ q v => opModPrincipal 0 v q 1) ∧
      χ.square = (fun _ _ _ => 1) ∧ χ.baseChart = i₀ ∧ χ.baseCoordinate = (fun _ => 1)

end ProjectiveTwistorEinsteinGerms.Cards

end
