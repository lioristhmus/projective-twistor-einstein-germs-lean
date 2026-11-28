module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (§5): on the contact overlap of the swapped charts, with
`q = (z 2, z 4)`, the `𝒪(1,1)` multiplier `M` and the contact multiplier `m` are inverse, and the
Čech relation `δg = -M · H(y)` is equivalent to the target-frame relation
`g τ (p1p1Coord σ τ q) = m · g σ q - H y` (`y` the contact transition of `z`). -/
def T_5_scalar_graph_cech_orientation : Prop :=
  ∀ (σ τ : P1P1Chart) (z : P9Pt), z ∈ k5Overlap σ.swap τ.swap →
    ∀ (g : P1P1Chart → ℂ × ℂ → ℂ) (H : P9Pt → ℂ),
    (let q := (z 2,z 4)
    let M := p1p1Mult 1 1 σ τ q
    let m := k5Multiplier σ.swap τ.swap z
    let y := k5Transition σ.swap τ.swap z
    M * m = 1 ∧
      (p1p1CechDelta0 1 1 g σ τ q = -M * H y ↔
        g τ (p1p1Coord σ τ q) = m * g σ q - H y))

end ProjectiveTwistorEinsteinGerms.Cards
