module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- Descent on a parameter ball uses identities of germs in x, with no
uniformity of the initial fibre radii. The open charts D need only be
provided on the two finite coordinate discs. The representative F and
the splitting b are holomorphic in all variables. -/
def T_7_1_cousin_from_fibres_v4 : Prop :=
  ∀ {k : ℕ} {ι : Type} (p : GenerationParam k)
    (D : Bool → ι → Set ((GenerationParam k × MPt) × ℂ))
    (c : Bool → ι → ι → (GenerationParam k × MPt) × ℂ → ℂ),
    (∀ a i, IsOpen (D a i)) →
    (∀ a z, ‖z‖ ≤ 2 → ∃ i, ((p,0),z) ∈ D a i ∧
      (1 / 2 ≤ ‖z‖ → ((p,0),z⁻¹) ∈ D (!a) i)) →
    (∀ a i j, AnalyticOnNhd ℂ (c a i j) (D a i ∩ D a j)) →
    (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
      (∀ a i j l z, ((q,x),z) ∈ D a i → ((q,x),z) ∈ D a j → ((q,x),z) ∈ D a l →
        c a i j ((q,x),z) + c a j l ((q,x),z) = c a i l ((q,x),z)) ∧
      ∀ a i j z, z ≠ 0 → ((q,x),z) ∈ D a i → ((q,x),z) ∈ D a j →
        ((q,x),z⁻¹) ∈ D (!a) i → ((q,x),z⁻¹) ∈ D (!a) j →
        c a i j ((q,x),z) = z ^ (-6 : ℤ) * c (!a) i j ((q,x),z⁻¹)) →
    ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
      (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
      (W : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
      0 < r ∧ (∀ a i, IsOpen (W a i) ∧ W a i ⊆ D a i) ∧
      (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ W a i) ∧
      DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
      (∀ a i, DifferentiableOn ℂ (b a i) (W a i)) ∧
      (∀ a i j, ∀ u ∈ W a i ∩ W a j, c a i j u = b a j u - b a i u) ∧
      ∀ i j t z, t ∈ ball (p,(0 : MPt)) r → (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
        (t,z) ∈ W false i → (t,z⁻¹) ∈ W true j →
        c false i j (t,z) - F (t,z) =
          z ^ (-6 : ℤ) * b true j (t,z⁻¹) - b false i (t,z)

end ProjectiveTwistorEinsteinGerms.Cards
