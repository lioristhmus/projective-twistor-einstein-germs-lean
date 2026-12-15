module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Every holomorphic tangent-valued one-cocycle on an arbitrary open
cover of the ordered quadric is a coboundary on the same cover.
Coordinates are read in all four full affine charts. The two minus
signs come from differentiating inversion in the respective ruling.
This is the tangent term needed to lift a normal correction to a
correction of parametrized maps in the analytic construction for H.3. -/
def T_h_3_sky_tangent_coboundary_v4 : Prop :=
  ∀ (ι : Type) (W : Bool → Bool → ι → Set (ℂ × ℂ))
    (c : Bool → Bool → ι → ι → ℂ × ℂ → ℂ × ℂ),
    (∀ a b i, IsOpen (W a b i)) →
    (∀ a b t z, ∃ i, (t,z) ∈ W a b i) →
    (∀ a i t z, z ≠ 0 → ((t,z) ∈ W a false i ↔ (t,z⁻¹) ∈ W a true i)) →
    (∀ b i t z, t ≠ 0 → ((t,z) ∈ W false b i ↔ (t⁻¹,z) ∈ W true b i)) →
    (∀ a b i j, DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j)) →
    (∀ a b i j k, ∀ p ∈ W a b i ∩ W a b j ∩ W a b k,
      c a b i j p + c a b j k p = c a b i k p) →
    (∀ a i j t z, z ≠ 0 → (t,z) ∈ W a false i → (t,z) ∈ W a false j →
      c a false i j (t,z) =
        ((c a true i j (t,z⁻¹)).1, -(z^2) * (c a true i j (t,z⁻¹)).2)) →
    (∀ b i j t z, t ≠ 0 → (t,z) ∈ W false b i → (t,z) ∈ W false b j →
      c false b i j (t,z) =
        (-(t^2) * (c true b i j (t⁻¹,z)).1, (c true b i j (t⁻¹,z)).2)) →
    ∃ d : Bool → Bool → ι → ℂ × ℂ → ℂ × ℂ,
      (∀ a b i, DifferentiableOn ℂ (d a b i) (W a b i)) ∧
      (∀ a b i j, ∀ p ∈ W a b i ∩ W a b j, c a b i j p = d a b j p - d a b i p) ∧
      (∀ a i t z, z ≠ 0 → (t,z) ∈ W a false i →
        d a false i (t,z) = ((d a true i (t,z⁻¹)).1, -(z^2) * (d a true i (t,z⁻¹)).2)) ∧
      (∀ b i t z, t ≠ 0 → (t,z) ∈ W false b i →
        d false b i (t,z) = (-(t^2) * (d true b i (t⁻¹,z)).1, (d true b i (t⁻¹,z)).2))

end ProjectiveTwistorEinsteinGerms.Cards
