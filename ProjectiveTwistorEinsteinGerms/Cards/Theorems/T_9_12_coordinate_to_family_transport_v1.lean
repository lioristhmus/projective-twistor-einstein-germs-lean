module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.1 and H.4. First pull back a single symbol family and its factorial
bounds. Next upgrade the images of the three position coordinates to
transport of arbitrary symbol families, using a jointly local contact
inverse and the actual sheaf map on the stated cones. Finally pull back
such an edge. In the last conclusion the input symbols may vary in all
new parameters, even along a fibre of the parameter map. -/
def T_9_12_coordinate_to_family_transport_v1 : Prop :=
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
  (∀ {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup B] [NormedSpace ℂ B]
      (π : E → B) (Δ : Set E) (Ω : Set B) (U : Set F1PhasePt) (m : ℤ) (P : B → F1ZSym),
      IsOpen Δ → AnalyticOnNhd ℂ π Δ → MapsTo π Δ Ω → f4FamilyIsAnalytic m Ω U P →
      f4FamilyIsAnalytic m Δ U (fun μ => P (π μ))) ∧
  (∀ {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (S U : Set F1PhasePt)
      (Φ Ψ : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ)
      (A : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
    IsOpen Ω → IsOpen S → f1IsConic S → S ⊆ f1ConicSector →
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    contact k Ω U Φ Ψ c →
    ContinuousOn (fun x : H1PassiveParameterV1 k × F1PhasePt => f x.1 x.2) (Ω ×ˢ U) →
    (∀ μ ∈ Ω, ∀ q ∈ U, ∀ t : ℂ, t ≠ 0 → f μ (q.1, t • q.2) = ((f μ q).1, t • (f μ q).2)) →
    (∀ μ ∈ Ω, MapsTo (f μ) U S) →
    (∀ μ ∈ Ω, f1IsSheafLocalOpMap S U (A μ) (f μ)) →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun μ => A μ (f1ZCoordY l))) →
    h912ForwardEdgeV1 Ω S U f A) ∧
  ∀ {k ℓ : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (S U : Set F1PhasePt)
      (Φ Ψ : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ)
      (A : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
      (π : H1PassiveParameterV1 ℓ → H1PassiveParameterV1 k) (Δ : Set (H1PassiveParameterV1 ℓ)),
    let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
    S ⊆ f1ConicSector → U ⊆ f1ConicSector → contact k Ω U Φ Ψ c →
    h912ForwardEdgeV1 Ω S U f A →
    IsOpen Δ → AnalyticOnNhd ℂ π Δ → MapsTo π Δ Ω →
    h912ForwardEdgeV1 Δ S U (fun μ => f (π μ)) (fun μ => A (π μ))

end ProjectiveTwistorEinsteinGerms.Cards
end
