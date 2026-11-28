module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_faces
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (moser-field, Checks.ContactRepairAllOrderedFaces.contactRepairAllOrderedFaces): a 2-cocycle whose increasing faces are the coboundary of holomorphic increasing edges is the coboundary of the completed edge cochain. -/
def T_5_contact_repair_all_ordered_faces : Prop :=
  ∀ (a b : ℕ) (R : ℝ),
    (1 < R) →
    ∀ (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (v : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
    (IsP1P1Cochain2 R e) →
    (IsP1P1Cocycle2 a b R e) →
    (∀ i j, contactRepairFaceNumber i < contactRepairFaceNumber j → DifferentiableOn ℂ (v i j) (p1p1Overlap R i j)) →
    (∀ i j k, contactRepairFaceNumber i < contactRepairFaceNumber j →
      contactRepairFaceNumber j < contactRepairFaceNumber k → ∀ p ∈ p1p1Overlap3 R i j k,
      e i j k p = p1p1CechDelta1 a b v i j k p) →
    (let c := fun i j p => if i = j then e i i i p else if contactRepairFaceNumber i < contactRepairFaceNumber j
      then v i j p else e i j i p + e i i i p - p1p1Read a b i j (v j i) p
    IsP1P1Cochain1 R c ∧ ∀ i j k p, p ∈ p1p1Overlap3 R i j k →
      e i j k p = p1p1CechDelta1 a b c i j k p)

end ProjectiveTwistorEinsteinGerms.Cards
