module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_repair_op_defs_v1

/-!
# FT12 repair-extension lemmas and unified fixed presentation `ft14MainPresentation` (`P_main`)

Statement card bundling the FT12 ideal monotonicity, shrinking, linear extension, and
defect lemmas (`FT12RepairPart`) together with the complete presentation certification
of `ft14MainPresentation` (`FT14FixedPresentation`): `IsGenerationPresentation`,
`IsFixedSec5CochainOperations`, S-1 repair inputs, and S-4 presentation inputs.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped NNReal

def T_5_ft14_fixed_presentation_v1 : Prop :=
  -- Part 1: FT12 repair extension and gauge monotonicity (`FT12RepairPart`)
  (∀ {d : ℕ} (S : Finset (Fin d)) {U V : Set (Fin d → ℂ)}, V ⊆ U →
    ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ), h ∈ k5GenIdeal S U n → h ∈ k5GenIdeal S V n) ∧
  (∀ {d : ℕ} (S : Finset (Fin d)) {U V : Set (Fin d → ℂ)}, IsOpen V → V ⊆ U →
    ∀ (n : ℕ) {h : (Fin d → ℂ) → ℂ}, h ∈ k5LocIdeal S U n → h ∈ k5LocIdeal S V n) ∧
  (∀ {U V : Set P9Pt}, IsOpen V → V ⊆ U → ∀ {h : P9Pt → ℂ},
    h ∈ k5CubicGauge U → h ∈ k5CubicGauge V) ∧
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {p : GenerationParam k}
    {N : ℕ} {previous : GenerationStage N} {O : Sec5StepOutput N},
    FT12StepRepair P a p previous O →
    ∀ (ov : K5Chart → K5Chart → Set P9Pt) (ch : K5Chart → Set P9Pt),
    (∀ i j, IsOpen (ov i j)) → (∀ i j, ov i j ⊆ O.next.overlap i j) →
    (∀ i, ch i ⊆ O.next.chart i) →
    FT12StepRepair P a p previous
      { O with next := { O.next with overlap := ov, chart := ch } }) ∧
  (∀ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ))
    (r : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (hr : r ∈ W),
    ft12ExtendRepair W K r = K ⟨r, hr⟩) ∧
  (∀ (P : GenerationPresentation)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
    (ft12WithRepair P W K).repair 0 = 0 ∧
      ∀ (r t : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (c : ℂ),
        (ft12WithRepair P W K).repair (r + c • t) =
          (ft12WithRepair P W K).repair r + c • (ft12WithRepair P W K).repair t) ∧
  (∀ {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
      (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
      IsGenerationPresentation (ft12WithRepair P W K)) ∧
  (∀ (P : GenerationPresentation)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ))
    (D : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (hD : D ∈ W)
    (U : K5Chart → K5Chart → Set P9Pt),
    (∀ i j, K ⟨D, hD⟩ i j ∈ k5CubicGauge (U j i)) →
    (∀ i j k, ∀ z ∈ U i j, z ∈ U i k →
      k5Transition i j z ∈ U j k →
      K ⟨D, hD⟩ j k (k5Transition i k z) +
          k5Multiplier j k (k5Transition i j z) * K ⟨D, hD⟩ i j (k5Transition i j z) -
        K ⟨D, hD⟩ i k (k5Transition i k z) = D i j k (k5Transition i k z)) →
    (∀ i j, (ft12WithRepair P W K).repair D i j ∈ k5CubicGauge (U j i)) ∧
    (∀ i j k, ∀ z ∈ U i j, z ∈ U i k →
      let w := k5Transition i j z
      let y := k5Transition i k z
      w ∈ U j k →
      (ft12WithRepair P W K).repair D j k y +
          k5Multiplier j k w * (ft12WithRepair P W K).repair D i j w -
        (ft12WithRepair P W K).repair D i k y = D i j k y)) ∧
  (∀ {N : ℕ} (U : GenerationStage (N + 1)) (V : K5Chart → K5Chart → Set P9Pt),
    (∀ i k, V i k ⊆ k5Overlap i k) →
    ∀ i j k, ∀ x ∈ V i j, x ∈ V i k →
      k5Transition i j x ∈ V j k →
      let z := k5Transition i k x
      let displacement := fun q =>
        jetCoeff (N + 1)
          (generationPointComp (N + 1) (U.point j k) (U.point i j) x q -
            U.point i k x q) (N + 1)
      ft12DefectOf U i j k z = -k5Alpha z displacement) ∧
  -- Part 2: Unified main presentation `ft14MainPresentation` (`FT14FixedPresentation`)
  IsGenerationPresentation ft14MainPresentation ∧
  IsFixedSec5CochainOperations ft14MainPresentation ∧
  (ft14MainPresentation.repair 0 = 0) ∧
  (∀ lower : C1HomogeneousPartial,
    ft14MainPresentation.liftCorrection =
      (appendixCGuardedC1Presentation ft14MainPresentation lower 3).liftCorrection) ∧
  (∀ m, 2 ≤ m → ft14MainPresentation.liftCorrection m 0 = 0) ∧
  -- Bundled S-1 repair inputs
  (IsGenerationPresentation ft14MainPresentation ∧
    ∃ (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
      (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)),
      FT13RepairOpSpec W K ∧ ft14MainPresentation.repair = ft12ExtendRepair W K) ∧
  -- Bundled S-4 presentation inputs
  (IsGenerationPresentation ft14MainPresentation ∧
    IsFixedSec5CochainOperations ft14MainPresentation ∧
    ft14MainPresentation.repair 0 = 0 ∧
    (∀ lower : C1HomogeneousPartial,
      ft14MainPresentation.liftCorrection =
        (appendixCGuardedC1Presentation ft14MainPresentation lower 3).liftCorrection) ∧
    ∀ m, 2 ≤ m → ft14MainPresentation.liftCorrection m 0 = 0)

end ProjectiveTwistorEinsteinGerms.Cards
