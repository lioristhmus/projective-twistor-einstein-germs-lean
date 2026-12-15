module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_counit_optical_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_vertical_physical_naturality_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- On a real ray through the mark, the supplied analytic density is the
source selected root as soon as its square converts the actual ray velocity
to the clock-normalized vertical generator. The actual affine comparison
determines the angular lift and the target signed root in the transported
time frame. -/
def T_h_5_counit_shared_ray_selected_root_v1 : Prop :=
  ∀ {ι κ : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (D : CalibratedAffineTuple κ)
    (gS : MetricField) (h : CalibratedAffineHom ι κ),
    IsCalibratedAffineObject Λ C → IsCalibratedAffineObject Λ D → CalibratedAffineRecovers C gS →
    HasH5MatchedRayClock C D h → C.e0 = 1 →
    ∀ (i : ι) (j : κ) (z : P9Pt) (s₀ : ℂ) (a b A B : Bool)
      (X : ℂ → MPt) (w : ℂ → ℂ × ℂ) (σ : MPt → ℂ) (Q₀ : ℂ × ℂ),
      z ∈ h.Vsrc i → AtlasInChart D.O (h.f (i,z)) j →
      AnalyticAt ℂ X s₀ → AnalyticAt ℂ w s₀ → X s₀ = 0 →
      AnalyticAt ℂ σ (X s₀) → σ (X s₀) = 1 →
      AtlasSame D.O D.phi (D.Q 0 A B Q₀) (j,atlasCoord D.phi (h.f (i,z)) j) →
      (∀ᶠ s in 𝓝 s₀, AtlasSame C.O C.phi (C.Q (X s) a b (w s)) (i,z) ∧
        h5VerticalDensityEval C gS (X s) a b (w s) i = (σ (X s)) ^ 2 • deriv X s) →
      let τS := fun s => C.tau (X s) a b (w s) i
      let σS := σ ∘ X
      let u := h.unit i j z
      ∃ Q : ℂ → ℂ × ℂ,
        Q s₀ = Q₀ ∧ AnalyticAt ℂ Q s₀ ∧
        (∀ᶠ s in 𝓝 s₀, AtlasSame D.O D.phi (D.Q (h.base (X s)) A B (Q s))
          (j,atlasCoord D.phi (h.f (i,z)) j)) ∧
        let τD := fun s => D.tau (h.base (X s)) A B (Q s) j
        let βD := D.beta0 / deriv τD s₀
        let σD := fun s => D.e0 * σS s
        u ≠ 0 ∧ deriv τS s₀ = 1 ∧ deriv τD s₀ = u⁻¹ ∧ βD * D.e0 ^ 2 = u ∧
        (τD =ᶠ[𝓝 s₀] fun s => u⁻¹ * τS s + h.shift i j z) ∧
        AnalyticAt ℂ σD s₀ ∧ σD s₀ = D.e0 ∧
        (∀ᶠ s in 𝓝 s₀, σS s ≠ 0 ∧ σD s ≠ 0 ∧
          σS s ^ 2 = (deriv τS s)⁻¹ ∧ βD * σD s ^ 2 = (deriv τD s)⁻¹) ∧
        (∀ f : ℂ → ℂ, ContinuousAt f s₀ → f s₀ = C.e0 →
          (∀ᶠ s in 𝓝 s₀, f s ^ 2 = (deriv τS s)⁻¹) → f =ᶠ[𝓝 s₀] σS) ∧
        (∀ f : ℂ → ℂ, ContinuousAt f s₀ → f s₀ = D.e0 →
          (∀ᶠ s in 𝓝 s₀, βD * f s ^ 2 = (deriv τD s)⁻¹) → f =ᶠ[𝓝 s₀] σD)

end ProjectiveTwistorEinsteinGerms.Cards
end
