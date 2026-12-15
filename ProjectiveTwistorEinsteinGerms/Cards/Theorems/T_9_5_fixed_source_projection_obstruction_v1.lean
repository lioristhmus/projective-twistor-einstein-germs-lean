module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_obs_and_i1_v1

/-!
# Proposition 9.5: Fixed-Source Projection Obstruction (`T_9_5_fixed_source_projection_obstruction_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing Proposition 9.5
(manuscript L1902–1920):
1. Fiber-independence characterization of `pr`-projectibility for `pr = p9PosChart`.
2. Every holomorphic positive contact lift `p9PosLift F` has base components
   `(∂_{w^1} F, -∂_{w^0} F, 0)` independent of `(ϱ, s)`, and hence is `pr`-projectible to `T_0`.
3. For the displayed original negative class `F_{-6} = 24 / ζ` with dual witness
   `G = (η^{0'})^4 / ϱ` (`p95NegWitness`) and `A = w^0 + ϱ w^1 + ζ s` (`p95A`),
   `h_- = -4 ζ A^3 / ϱ`, `X_{h_-} ζ = -12 ζ^2 A^2 / ϱ`, and
   `∂_s (X_{h_-} ζ) = -24 ζ^3 A / ϱ ≠ 0` on `p95Overlap` (`eq:gg-fixed-source-projection-obstruction`).
4. On every nonempty open subset `U ⊆ p9Overlap`, neither `X_{h_-}` nor its negation `-X_{h_-}`
   is `pr`-related to any vector field on `T_0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Proposition 9.5 (manuscript L1902–1920): positive lifts are `pr`-projectible to `T_0`,
whereas the negative lift of `G = e^4 / r` (and its negation) fails to descend through the fixed
cotangent projection `pr(w^0, w^1, ϱ, s, ζ) = (w^0, w^1, ζ)` on every nonempty open subset of the
overlap `ϱ ≠ 0, ζ ≠ 0`. -/
def T_9_5_fixed_source_projection_obstruction_v1 : Prop :=
  (∀ (U : Set P9Pt) (X : P9Pt → P9Pt),
    IsP95PrProjectible U X ↔
      ∀ x y : P9Pt, x ∈ U → y ∈ U → p9PosChart x = p9PosChart y →
        p9PosChart (X x) = p9PosChart (X y)) ∧
  (∀ (U : Set P9Pt) (V : Set P9Base) (F : P9Base → ℂ),
    IsOpen U → IsOpen V → Set.MapsTo p9PosChart U V → AnalyticOnNhd ℂ F V →
      (∀ x ∈ U, p9PosChart (p81ContactVector (p9PosLift F) x) =
        ![p9BaseD 1 F (p9PosChart x), -p9BaseD 0 F (p9PosChart x), 0]) ∧
      IsP95PrProjectible U (p81ContactVector (p9PosLift F))) ∧
  (CechNormalArray (-6) p95NegArray ∧
   (∀ (w : CechFiber) (zeta : ℂ), zeta ≠ 0 →
     cechNormalSeries (-6) p95NegArray (w, zeta) = 24 / zeta) ∧
   (∀ (y : P9Base), y 2 ≠ 0 →
     derivedDualClass p95NegArray (![y 0, y 1], y 2) = p95NegWitness y)) ∧
  (let hMinus := p9NegLift p95NegWitness
   (∀ x ∈ p9Overlap,
     hMinus x = -4 * x 4 * p95A x ^ 3 / x 2 ∧
     p81ContactVector hMinus x 4 = -12 * x 4 ^ 2 * p95A x ^ 2 / x 2 ∧
     p9D 3 (fun y => p81ContactVector hMinus y 4) x = -24 * x 4 ^ 3 * p95A x / x 2) ∧
   IsOpen p95Overlap ∧
   p95Overlap.Nonempty ∧
   p95Overlap ⊆ p9Overlap ∧
   (∀ x ∈ p95Overlap, p9D 3 (fun y => p81ContactVector hMinus y 4) x ≠ 0) ∧
   (∀ U : Set P9Pt, IsOpen U → U.Nonempty → U ⊆ p9Overlap →
     ¬ IsP95PrProjectible U (p81ContactVector hMinus) ∧
     ¬ IsP95PrProjectible U (fun x => -p81ContactVector hMinus x)))

end ProjectiveTwistorEinsteinGerms.Cards
