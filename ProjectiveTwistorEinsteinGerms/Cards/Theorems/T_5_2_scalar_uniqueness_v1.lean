module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

/-!
# Proposition 5.2 Helper Lemma 1: Normalized Scalar Uniqueness and Flat `A_0` Seed

Standard lemma card `T_5_2_scalar_uniqueness_v1` bundling:
1. `A_n`-truncation of a finite contact stage over `A_{n+1}` preserves `IsFiniteContactStage`.
2. Uniqueness of normalized finite scalar families (`𝒜_{Φ_{ij}} f_j = f_i`, `𝔢(f) = x`) on the
   common direction domain `min R₁ R₂` of any two direction covers `R₁, R₂ > 1` on any finite
   contact stage `C : GenerationStage N` with flat `ε = 0` residue.
3. Existence of the flat `A_0` seed with joint holomorphy, four-evaluation normalization, and full
   five-coordinate graph action `HasFiniteScalarGraphAction`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Amplitude Metric Filter Set
open scoped Topology

/-- Uniqueness of normalized finite scalar families on any finite contact stage with flat residue,
stage truncation preservation, and flat `A_0` seed (Section 5, Proposition 5.2 helper). -/
def T_5_2_scalar_uniqueness_v1 : Prop :=
  let lowerContact : ∀ {n : ℕ}, GenerationStage (n + 1) → GenerationStage n :=
    fun {n} C =>
      { chart := C.chart
        overlap := C.overlap
        point := fun i j z d => restriction n (C.point i j z d)
        logCoeff := C.logCoeff
        graph := 0
        trialCauchy := 0
        cauchy := 0
        density := 0
        trialDefect := 0
        trialSchouten := 0
        opticalClass := 0
        trialRecord := 0
        scalarBeforeConstantCorrection := 0
        densityBeforeConstantCorrection := 0 }
  (∀ {n : ℕ} (C : GenerationStage (n + 1)),
    IsFiniteContactStage C → IsFiniteContactStage (lowerContact C)) ∧
  (∀ (N : ℕ) (C : GenerationStage N),
    IsFiniteContactStage C →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    ∀ (x : MPt) (R₁ R₂ : ℝ), 1 < R₁ → 1 < R₂ →
    ∀ (f g : FiniteScalarFamily N),
      IsNormalizedFiniteScalarFamilyOn C f x R₁ →
      IsNormalizedFiniteScalarFamilyOn C g x R₂ →
      ∀ i q, q ∈ finiteScalarDirectionDomain (min R₁ R₂) → f i q = g i q) ∧
  (∀ (C : GenerationStage 0),
    IsFiniteContactStage C →
    (∀ i j z, z ∈ C.overlap i j → ∀ q,
      C.point i j z q = algebraMap ℂ (JetAlgebra 0) (k5Transition i j z q)) →
    let g : SpatialFiniteScalarFamily 0 :=
      fun i x q => algebraMap ℂ (JetAlgebra 0) (sourceFlatScalar i x q)
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      IsJointNormalizedFiniteScalarFamilyOn C g (ball (0 : MPt) δ) R ∧
      ∀ x ∈ ball (0 : MPt) δ, HasFiniteScalarGraphAction C (fun i => g i x) R)

end ProjectiveTwistorEinsteinGerms.Cards
