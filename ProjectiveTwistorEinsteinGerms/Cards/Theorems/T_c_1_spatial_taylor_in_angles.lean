module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_spatial_homogeneous
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves ActualSpinTaylor

/-- Internal auxiliary card (Appendix C.1): for a function of a spatial point and two angles,
analytic at `(0,q)` for every `q` in an open set `U`, the degree-`n` homogeneous spatial Taylor
polynomials of the slices are the values of one family of homogeneous polynomials whose
coefficients are holomorphic on `U`. -/
def T_c_1_spatial_taylor_in_angles : Prop :=
  ∀ (n : ℕ) (U : Set (ℂ × ℂ)), IsOpen U → ∀ (F : Point × (ℂ × ℂ) → ℂ),
    (∀ q ∈ U, AnalyticAt ℂ F (0,q)) →
    ∃ v : ℂ × ℂ → D5Poly,
      (∀ q, v q ∈ d5Hom n) ∧
      (∀ e : Index →₀ ℕ, DifferentiableOn ℂ (fun q => (v q).coeff e) U) ∧
      ∀ q ∈ U, ∀ hf : AnalyticAt ℂ (fun x : Point => F (x,q)) 0,
        v q = appendixCSpatialHomogeneous n (taylor (fun x : Point => F (x,q)) hf)

end ProjectiveTwistorEinsteinGerms.Cards
