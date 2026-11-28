module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The canonical frame at one hit (manuscript 600: evaluation at a point trivializes the bundle
on the sky), without the sky family. Under `IsHitFlowData g F γ ρ₀ R K T`, a tractor transport
`P` on `(R, K, T)` and `Tm ≤ T`: let `‖x‖ < R`, `k = F(x)(λ_d(z₁) ⊗ π_d(z₂))` with `‖z₁‖, ‖z₂‖ < 2`,
and let the geodesic of `(x, k)` hit the point `w` of the chart `c` (`‖hitBase c w‖ < R`) at time
`τ` with velocity factor `s`. The vectors `E_l = M(F y)⁻¹ P(x, k, τ) e_l` (`y = hitBase c w`) are
linearly independent, have `H`-Gram matrix `trFormMatAt (g x)`, give
`Σ_l I_l E_l = I` and `Σ_l X_l E_l = X - τ s θ(λ ⊗ π at w)`. (Holomorphic dependence on the
point of the sky and the `q`-fiber condition of `IsRayFrameAt` are not included.) -/
def T_4_2_tractor_frame_core : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T Tm : ℝ),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P → Tm ≤ T →
    ∀ (x : Point) (d c : Bool × Bool) (z : ℂ × ℂ) (w : Fin 5 → ℂ) (s τ : ℂ),
      ‖x‖ < R → ‖z.1‖ < 2 → ‖z.2‖ < 2 → ‖hitBase c w‖ < R →
      canonHitAt F γ Tm x ((F x).mulVec (nullDir d z)) c w s τ →
      LinearIndependent ℂ
        (tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w)) ∧
      (∀ l l' : Fin 6, bundleForm (trFormMatAt metric)
        (tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w) l)
        (tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w) l') =
          trFormMatAt (g x) l l') ∧
      ∑ l : Fin 6, trI Λ l •
        tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w) l = trI Λ ∧
      ∑ l : Fin 6, trX l •
        tractorFrameVec F P x ((F x).mulVec (nullDir d z)) τ (hitBase c w) l =
          trX + (-(τ * s)) • trTheta (nullDir c (hitDir w))

end ProjectiveTwistorEinsteinGerms.Cards
