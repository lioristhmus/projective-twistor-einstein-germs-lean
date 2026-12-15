module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric Amplitude
open scoped Topology BigOperators

/-- Two local inverse choices of the same normalized vertex phase
induce the same finite vertex unit on their common cone. The two
windows can have distinct marked centers and amplitude radii. -/
def T_9_7_selected_finite_vertex_unit_gluing_v1 : Prop :=
  ∀ (N : ℕ) (Φ Ψ₁ Ψ₂ : ℂ → F1PhasePt → F1PhasePt)
    (U₁ U₂ : Set F1PhasePt) (r₁ r₂ : ℝ),
    IsOpen U₁ → IsOpen U₂ → f1IsConic U₁ → f1IsConic U₂ →
    0 < r₁ → 0 < r₂ →
    (∀ a ∈ ball (0 : ℂ) r₁, ∀ v ∈ U₁, Ψ₁ a (Φ a v) = v) →
    (∀ a ∈ ball (0 : ℂ) r₂, ∀ v ∈ U₂, Φ a (Ψ₂ a v) = v) →
    (∀ v ∈ U₂, Ψ₂ 0 v = v ∧ ContinuousAt (fun a : ℂ => Ψ₂ a v) 0) →
    let H := fun Ψ a w =>
      let v := Ψ a w
      ∑ r : Fin 3, (Φ a v).2 r *
        (fderiv ℂ (fun x : ℂ × F1PhasePt => Φ x.1 x.2) (a,v) (1,0)).1 r
    let b := fun Ψ n => f1OfDrop 1 (f1SkewLift (fun w => ampTaylorCoeff (fun a => -H Ψ a w) n))
    (∀ v ∈ U₁ ∩ U₂, (fun a => Ψ₁ a v) =ᶠ[𝓝 (0 : ℂ)] fun a => Ψ₂ a v) ∧
    f1JetEqOn N (U₁ ∩ U₂) (f4FiniteFundUnit N (b Ψ₁)) (f4FiniteFundUnit N (b Ψ₂))

end ProjectiveTwistorEinsteinGerms.Cards

end
