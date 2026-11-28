module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

/-!
# Block C-2: Canonical Tractor Sections `I_ε, X`, Scale-Plane Gram Determinant `-1`,
and Affine Line of `X` Along Null Geodesics

Formalizes manuscript §6.1 eq. (L1212–1222): for every cosmological constant `Λ`, metric `g`,
geodesic flow `γ`, and tractor parallel transport `P`, `trForm (trI Λ) (trI Λ) = -Λ/3`,
`trForm (trI Λ) trX = 1`, `trForm trX trX = 0`, the scale-plane Gram determinant is `-1`,
`P` fixes `trI Λ`, transports `trTheta k` to `trTheta (γ'(t))`, and satisfies
`P (trX + t • trTheta k) = trX` along every null geodesic.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Block C-2 milestone helper (Conjunct 5 of Proposition 6.1 Plan B). -/
def T_6_1_canonical_tractor_affine_line_v1 : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T : ℝ),
    IsHitFlowData g F γ ρ₀ R K T →
    IsTractorTransportOn Λ g R K T γ P →
    trForm (trI Λ) (trI Λ) = -Λ / 3 ∧
    trForm (trI Λ) trX = 1 ∧
    trForm trX trX = 0 ∧
    trForm (trI Λ) (trI Λ) * trForm trX trX - trForm (trI Λ) trX * trForm trX (trI Λ) = -1 ∧
    ∀ u ∈ flowDom R K T,
      metricPair (g u.1) u.2.1 u.2.1 = 0 →
      (P u.1 u.2.1 u.2.2).mulVec (trI Λ) = trI Λ ∧
      (P u.1 u.2.1 u.2.2).mulVec (trTheta u.2.1) = trTheta (deriv (γ u.1 u.2.1) u.2.2) ∧
      (P u.1 u.2.1 u.2.2).mulVec (trX + u.2.2 • trTheta u.2.1) = trX

end ProjectiveTwistorEinsteinGerms.Cards
