module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_flat_scalar_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter
open scoped Topology

/-- Flat scalar reference cover, primitive base translation, flat residue of
normalized finite scalar families, and forward/backward native graph domains
(Section 5, `FlatScalarReferenceCover` .. `NormalizedSourceGraphDomains`). -/
def T_5_moser_flat_reference_cover_v1 : Prop :=
  (∀ σ : P1P1Chart,
    Differentiable ℂ (fun s : MPt × (ℂ × ℂ) => flatScalarReferencePoint σ s.1 s.2)) ∧
  (∀ {R : ℝ}, 1 < R → ∀ (σ τ : P1P1Chart) (x : MPt) (u : ℂ × ℂ),
    u ∈ p1p1Overlap R σ τ → flatScalarReferencePoint σ x u ∈ k5Overlap σ.swap τ.swap) ∧
  (∀ (σ τ : P1P1Chart) (x : MPt) (u : ℂ × ℂ),
    flatScalarReferencePoint σ x u ∈ k5Overlap σ.swap τ.swap →
    k5Transition σ.swap τ.swap (flatScalarReferencePoint σ x u) =
      flatScalarReferencePoint τ x (p1p1Coord σ τ u)) ∧
  (∀ (r : ℝ), 1 < r → ∀ (f g : P1P1Chart → ℂ × ℂ → ℂ),
    IsP1P1Cochain0 r f → IsP1P1Cochain0 r g →
    (∀ σ τ, ∀ q ∈ p1p1Overlap r σ τ, p1p1CechDelta0 1 1 f σ τ q = p1p1CechDelta0 1 1 g σ τ q) →
    let e := fun q => f (false, false) q - g (false, false) q
    ∀ σ q, q ∈ p1p1ChartDomain r →
      f σ q = g σ q + sourceFlatScalar σ.swap (scalarBaseShift e) ![q.1, q.2]) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (f : FiniteScalarFamily N) (x : MPt) (R : ℝ), 1 < R →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    IsNormalizedFiniteScalarFamilyOn C f x R →
    ∀ i q, q ∈ finiteScalarDirectionDomain R → residue N (f i q) = sourceFlatScalar i x q) ∧
  (∀ {N : ℕ} (C : GenerationStage N) (f : FiniteScalarFamily N) (x : MPt) (R : ℝ), 1 < R →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    IsNormalizedFiniteScalarFamilyOn C f x R →
    ∀ (σ τ : P1P1Chart) (u : ℂ × ℂ), u ∈ p1p1Overlap R σ τ →
    let z := finiteTrialScalarGraph (finiteTrialScalarOfLower f) σ.swap (0, trialDirection u)
    z = flatScalarReferencePoint σ x u ∧ z ∈ C.overlap σ.swap τ.swap ∧
      z ∈ k5Overlap σ.swap τ.swap ∧ k5Transition σ.swap τ.swap z ∈ C.overlap τ.swap σ.swap)

end ProjectiveTwistorEinsteinGerms.Cards
