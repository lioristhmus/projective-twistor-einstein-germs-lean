module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_contour_cochain
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

/-- First fixed contour splitting of the homogeneous graph-defect polynomial,
with all ordered chart faces and the original weight-(1,1) transition. -/
def contactRepairPolynomialFirst (m : ℕ) (r : ℝ)
    (D : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → D5Poly) : WChart1 :=
  fun i j z => ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset,
    monomial e (contactRepairContourCochain r (fun a b c p => (D a b c p).coeff e) i j z)

end ProjectiveTwistorEinsteinGerms.Cards
