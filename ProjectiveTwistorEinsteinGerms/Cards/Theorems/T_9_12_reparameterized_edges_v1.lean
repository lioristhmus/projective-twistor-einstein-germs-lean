module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6. A linear change of passive coordinates preserves the
given forward edge or inverse pair on any open subset of the preimage.
For two contact lifts with jointly local contact inverses the same
assertion holds for an arbitrary analytic parameter map between H.1
parameter spaces. The input symbols may depend on every new variable.
All four phase domains and both symbol operators are retained. -/
def T_9_12_reparameterized_edges_v1 : Prop :=
  let contact (k : ℕ) (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
      (Φ Ψ : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ) :=
    ∀ μ ∈ Ω, ∀ q ∈ U,
      let y := f1PhaseToContact q
      ∃ (B : Set (H1PassiveParameterV1 k)) (r : ℝ),
        IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2) (B ×ˢ Metric.ball y r) ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Ψ p.1 p.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
        AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2) (B ×ˢ Metric.ball y r) ∧
        c μ y ≠ 0 ∧
        (∀ ν ∈ B, ∀ z ∈ Metric.ball y r, ∀ v : P9Pt,
          p81ContactForm (Φ ν z) (fderiv ℂ (Φ ν) z v) = c ν z * p81ContactForm z v) ∧
        (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ, y), Ψ p.1 (Φ p.1 p.2) = p.2) ∧
        (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ, Φ μ y), Φ p.1 (Ψ p.1 p.2) = p.2)
  (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F]
      (e : E ≃L[ℂ] F) (Δ : Set E) (Ω : Set F) (S U : Set F1PhasePt)
      (Φ : F → F1PhasePt → F1PhasePt) (A : F → F1ZSym → F1ZSym),
    IsOpen Δ → Δ ⊆ e ⁻¹' Ω → h912ForwardEdgeV1 Ω S U Φ A →
    h912ForwardEdgeV1 Δ S U (fun p => Φ (e p)) (fun p => A (e p))) ∧
  (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup F] [NormedSpace ℂ F]
      (e : E ≃L[ℂ] F) (Δ : Set E) (Ω : Set F) (S U V W : Set F1PhasePt)
      (Φ Ψ : F → F1PhasePt → F1PhasePt) (A R : F → F1ZSym → F1ZSym),
    IsOpen Δ → Δ ⊆ e ⁻¹' Ω → h912InverseEdgeV1 Ω S U V W Φ Ψ A R →
    h912InverseEdgeV1 Δ S U V W (fun p => Φ (e p)) (fun p => Ψ (e p))
      (fun p => A (e p)) (fun p => R (e p))) ∧
  ∀ {k ℓ : ℕ} (π : H1PassiveParameterV1 ℓ → H1PassiveParameterV1 k)
      (Δ : Set (H1PassiveParameterV1 ℓ)) (Ω : Set (H1PassiveParameterV1 k))
      (S U V W : Set F1PhasePt)
      (Φ Ψ Φ' Ψ' : H1PassiveParameterV1 k → P9Pt → P9Pt)
      (c d : H1PassiveParameterV1 k → P9Pt → ℂ)
      (A R : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let f := fun p => f1ContactSymplect (Φ p) (c p)
    let g := fun p => f1ContactSymplect (Ψ p) (d p)
    IsOpen Δ → AnalyticOnNhd ℂ π Δ → Δ ⊆ π ⁻¹' Ω →
    S ⊆ f1ConicSector → U ⊆ f1ConicSector →
    contact k Ω U Φ Φ' c → contact k Ω V Ψ Ψ' d →
    h912InverseEdgeV1 Ω S U V W f g A R →
    h912InverseEdgeV1 Δ S U V W (fun p => f (π p)) (fun p => g (π p))
      (fun p => A (π p)) (fun p => R (π p))

end ProjectiveTwistorEinsteinGerms.Cards
end
