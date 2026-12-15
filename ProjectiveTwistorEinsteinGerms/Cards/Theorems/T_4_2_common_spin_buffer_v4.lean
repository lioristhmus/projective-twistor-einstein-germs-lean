module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace Filter Metric Set
open scoped Topology

/-- Refine a cover of the projective spin sky, keeping a uniform
parameter tube on every overlap and a common first-order bound for a
holomorphic change of angular presentations. Any extra conditions open
on the total space may be retained at the same time. -/
def T_4_2_common_spin_buffer_v4 : Prop :=
  ∀ {P E ι : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : ι → Opens SkySpinPoint) (_ : ∀ x, ∃ i, x ∈ V i)
    (G : ι → ι → P → SkySpinPoint → E)
    (D : ι → ι → P → SkySpinPoint → Prop),
    (∀ i j a b z, skySpinChart a b z ∈ V i → skySpinChart a b z ∈ V j →
      (∃ L : (P × (ℂ × ℂ)) →L[ℂ] E, HasStrictFDerivAt
        (fun t : P × (ℂ × ℂ) => G i j t.1 (skySpinChart a b t.2)) L (0,z)) ∧
      ∀ᶠ t : P × (ℂ × ℂ) in 𝓝 (0,z), D i j t.1 (skySpinChart a b t.2)) →
    ∃ (I : Type) (_ : Fintype I) (A : I → ι) (U : I → Opens SkySpinPoint)
      (r M : ℝ), 0 < r ∧ 0 ≤ M ∧
      (∀ i, (U i : Set SkySpinPoint) ⊆ V (A i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      ∀ t ∈ ball (0 : P) r, ∀ i j x, x ∈ U i → x ∈ U j →
        D (A i) (A j) t x ∧
        ‖G (A i) (A j) t x - G (A i) (A j) 0 x‖ ≤ M * ‖t‖

end ProjectiveTwistorEinsteinGerms.Cards
