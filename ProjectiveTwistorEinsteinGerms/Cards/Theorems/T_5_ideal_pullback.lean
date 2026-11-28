module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_cubic_gauge

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Pullback of coordinate ideal powers by holomorphic maps: if `Ψ : ℂ^d → ℂ^e` is holomorphic
on an open `U`, maps `U` into an open `U'`, and pulls each generator `y_i` (`i ∈ S'`) back into
the first power of the ideal of `S` on `U`, then `k ↦ k ∘ Ψ` maps the `n`-th power of the ideal
of `S'` on `U'` into the `n`-th power of the ideal of `S` on `U`, for every `n`. -/
def T_5_ideal_pullback : Prop :=
  ∀ (d e : ℕ) (S : Finset (Fin d)) (S' : Finset (Fin e)) (U : Set (Fin d → ℂ))
    (U' : Set (Fin e → ℂ)) (Ψ : (Fin d → ℂ) → (Fin e → ℂ)),
    IsOpen U → IsOpen U' → Set.MapsTo Ψ U U' → AnalyticOnNhd ℂ Ψ U →
    (∀ i ∈ S', (fun x => Ψ x i) ∈ k5LocIdeal S U 1) →
    ∀ (n : ℕ) (k : (Fin e → ℂ) → ℂ), k ∈ k5LocIdeal S' U' n →
      (fun x => k (Ψ x)) ∈ k5LocIdeal S U n

end ProjectiveTwistorEinsteinGerms.Cards
