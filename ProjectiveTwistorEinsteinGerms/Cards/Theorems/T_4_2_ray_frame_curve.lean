module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_ray_frame_rep

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Along the `q`-fiber the canonical frame is parallel (Proposition 4.2, manuscript 600). Under
`IsHitFlowData`, `IsTractorTransportOn Λ g R K T γ P`, `0 < r ≤ R`, `3r ≤ Tm ≤ T` and
`IsHitTransition F γ Tm r e φ`, for `‖x‖ < r/5`, `‖ζ₁‖, ‖ζ₂‖ < 5/4` and a chart `i` containing the
branch hit `w₀` of `(c, ζ)` from `x` (velocity factor `s₀`), there is a local section
`p ↦ (X p, Z p)` of the hit (the statement of `T_4_2_sky_local_section`: `X (w₀, t₀) = x`,
`Z (w₀, t₀) = ζ`, both differentiable there, `∂_t X = s₀⁻¹ F(x)(nullDir c ζ)`, and near `(w₀, t₀)`
the branch hit of `(c, Z p)` from `X p` is `p.1`), such that along `t ↦ (w₀, t)` the frame
`skyFrameRep … (X (w₀, t)) k c (Z (w₀, t)) i` has derivative
`Σ_l trConnCLM Λ g x l k (∂_t X) • skyFrameRep … x l c ζ i` at `t₀` for every `k`. -/
def T_4_2_ray_frame_curve : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ₀ R K T r Tm : ℝ) (ι : Type) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHitFlowData g F γ ρ₀ R K T → IsTractorTransportOn Λ g R K T γ P →
    0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T → IsHitTransition F γ Tm r e φ →
    ∀ (x : Point) (c : Bool × Bool) (ζ : ℂ × ℂ) (i : ι), ‖x‖ < r / 5 →
      ‖ζ.1‖ < 5 / 4 → ‖ζ.2‖ < 5 / 4 →
      AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
        (e.symm c, (skyBranch F γ Tm r x c ζ).1) i →
      ∃ (X : (Fin 5 → ℂ) × ℂ → Point) (Z : (Fin 5 → ℂ) × ℂ → ℂ × ℂ) (t₀ : ℂ),
        X ((skyBranch F γ Tm r x c ζ).1, t₀) = x ∧ Z ((skyBranch F γ Tm r x c ζ).1, t₀) = ζ ∧
        DifferentiableAt ℂ X ((skyBranch F γ Tm r x c ζ).1, t₀) ∧
        DifferentiableAt ℂ Z ((skyBranch F γ Tm r x c ζ).1, t₀) ∧
        fderiv ℂ X ((skyBranch F γ Tm r x c ζ).1, t₀) (0, 1) =
          ((skyBranch F γ Tm r x c ζ).2.1)⁻¹ • (F x).mulVec (nullDir c ζ) ∧
        (∀ᶠ p in 𝓝 ((skyBranch F γ Tm r x c ζ).1, t₀),
          ‖X p‖ < r / 5 ∧ ‖(Z p).1‖ < 5 / 4 ∧ ‖(Z p).2‖ < 5 / 4 ∧
            (skyBranch F γ Tm r (X p) c (Z p)).1 = p.1) ∧
        ∀ k : Fin 6, HasDerivAt
          (fun t : ℂ => skyFrameRep F γ P Tm r e φ (X ((skyBranch F γ Tm r x c ζ).1, t)) k c
            (Z ((skyBranch F γ Tm r x c ζ).1, t)) i)
          (∑ l : Fin 6, trConnCLM Λ g x l k
              (fderiv ℂ X ((skyBranch F γ Tm r x c ζ).1, t₀) (0, 1)) •
            skyFrameRep F γ P Tm r e φ x l c ζ i) t₀

end ProjectiveTwistorEinsteinGerms.Cards
