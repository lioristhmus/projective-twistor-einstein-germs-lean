module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology

/-- Make a forward angular tube after fixing the opposite tube.
Two independent conic conditions are imposed on the two paths.
A phase is only required to be continuous at the marked direction,
and homogeneous where the forward path is defined. No map in the
reverse direction is required to map the entire source into the
smaller target. -/
def T_h_3_paired_quantization_parents_v5 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : E) (v w : H3ModQ) (A B : E → F1PhasePt → Prop)
    (Y Z : E → H3ModQ → Prop) (f : E → F1PhasePt → F1PhasePt)
    (u : E → H3ModQ → H3ModQ) (a : ℂ),
    let ax := fun x : H3ModQ => ((![0, x 0, x 1], ![1,0,0]) : F1PhasePt)
    (∀ᶠ p : E × F1PhasePt in 𝓝 (μ,ax v), A p.1 p.2) →
    (∀ᶠ p : E × F1PhasePt in 𝓝 (μ,ax w), B p.1 p.2) →
    (∀ᶠ p : E × H3ModQ in 𝓝 (μ,v), Y p.1 p.2) →
    (∀ᶠ p : E × H3ModQ in 𝓝 (μ,w), Z p.1 p.2) →
    (∀ b t, A b t → ∀ c : ℂ, c ≠ 0 → A b (t.1, c • t.2)) →
    (∀ b t, B b t → ∀ c : ℂ, c ≠ 0 → B b (t.1, c • t.2)) →
    ContinuousAt (fun p : E × F1PhasePt => f p.1 p.2) (μ,ax v) →
    (∀ b t, A b t → ∀ c : ℂ, c ≠ 0 → f b (t.1,c • t.2) = ((f b t).1,c • (f b t).2)) →
    a ≠ 0 → f μ (ax v) = ((ax w).1, a • (ax w).2) →
    ContinuousAt (fun p : E × H3ModQ => u p.1 p.2) (μ,v) → u μ v = w →
    ∃ (Ω : Set E) (s r : ℝ), IsOpen Ω ∧ μ ∈ Ω ∧ 0 < s ∧ 0 < r ∧
      ∀ b ∈ Ω,
        (∀ t ∈ h3Tube (ball w s) s s, B b t) ∧
        (∀ q ∈ ball w s, Z b q) ∧
        (∀ t ∈ h3Tube (ball v r) r r, A b t ∧ f b t ∈ h3Tube (ball w s) s s) ∧
        ∀ q ∈ ball v r, Y b q ∧ u b q ∈ ball w s

end ProjectiveTwistorEinsteinGerms.Cards
end
