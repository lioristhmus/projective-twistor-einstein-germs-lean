module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_optical_frame_v6

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- §8.1, D.8, J.4. Construct a joint optical pair from one initial
coefficient. A chosen change of contact frame acts on the same pair,
including the triangular companion formula, on a common neighborhood.
The optical branch at each moving point is unique after any base change.
The final test is the corresponding conjugate uniqueness on real overlaps. -/
def T_8_1_joint_optical_columns_v6 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ : E × ℂ → ℂ) (x : E × ℂ) (e : ℂ),
    AnalyticAt ℂ τ x → e ^ 2 * opticalDtV6 τ x = 1 →
    ∃ σ : E × ℂ → ℂ, σ x = e ∧
      (∀ᶠ z in 𝓝 x, IsJointOpticalFrameV6 τ σ z) ∧
      (∀ (d u r : E → ℂ), AnalyticAt ℂ d x.1 → AnalyticAt ℂ u x.1 →
        AnalyticAt ℂ r x.1 → d x.1 ≠ 0 → (∀ᶠ q in 𝓝 x.1, r q ^ 2 = d q) →
        let τ' := fun z : E × ℂ => (d z.1)⁻¹ * τ z + u z.1
        let σ' := fun z : E × ℂ => r z.1 * σ z
        ∀ᶠ z in 𝓝 x, IsJointOpticalFrameV6 τ' σ' z ∧
          d z.1 * opticalDtV6 τ' z = opticalDtV6 τ z ∧
          σ' z * τ' z = (r z.1)⁻¹ * (σ z * τ z) + (r z.1 * u z.1) * σ z) ∧
      ∀ {B : Type} [TopologicalSpace B] (p : B) (f : B → E × ℂ) (s : B → ℂ),
        ContinuousAt f p → f p = x → ContinuousAt s p → s p = star e →
        (∀ᶠ b in 𝓝 p, s b ^ 2 * star (opticalDtV6 τ (f b)) = 1) →
        s =ᶠ[𝓝 p] fun b => star (σ (f b))

end ProjectiveTwistorEinsteinGerms.Cards
end
