module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The constant data of the canonical tractor bundle in frame components. (1) components of
`trVec`; (2) every `u` is `trVec (u 0) (trMu u) (u 5)`; (3) `trFrame F (σ, μ, ρ) = (σ, Fμ, ρ)`;
(4) `trFormMatAt m` is symmetric when `m` is; (5) `det (trFormMatAt m) ≠ 0` when `det m ≠ 0`;
(6) `trForm(I, I) = -Λ/3`, `trForm(X, X) = 0`, `trForm(X, T) = 0`, `trForm(T, T) = 0`,
`trForm(I, X) = 1`, `trForm(I, T) = 0` and `T ≠ 0` for `I = (1, 0, -Λ/6)`, `X = (0, 0, 1)`,
`T = θ(λ ⊗ π) = (0, nullDir c z, 0)` (manuscript 544, 548–549; the nullity of `T` is 601). -/
def T_4_2_tractor_const_data : Prop :=
  (∀ (σ ρ : ℂ) (μ : Point), trVec σ μ ρ 0 = σ ∧ trVec σ μ ρ 5 = ρ ∧ trMu (trVec σ μ ρ) = μ) ∧
  (∀ u : Fin 6 → ℂ, trVec (u 0) (trMu u) (u 5) = u) ∧
  (∀ (F : Matrix Index Index ℂ) (σ ρ : ℂ) (μ : Point),
    trFrame F (trVec σ μ ρ) = trVec σ (F.mulVec μ) ρ) ∧
  (∀ m : Matrix Index Index ℂ, m.transpose = m → (trFormMatAt m).transpose = trFormMatAt m) ∧
  (∀ m : Matrix Index Index ℂ, m.det ≠ 0 → (trFormMatAt m).det ≠ 0) ∧
  (∀ (Λ : ℂ) (c : Bool × Bool) (z : ℂ × ℂ),
    trForm (trI Λ) (trI Λ) = -Λ / 3 ∧ trForm trX trX = 0 ∧
    trForm trX (trTheta (nullDir c z)) = 0 ∧
    trForm (trTheta (nullDir c z)) (trTheta (nullDir c z)) = 0 ∧
    trForm (trI Λ) trX = 1 ∧ trForm (trI Λ) (trTheta (nullDir c z)) = 0 ∧
    trTheta (nullDir c z) ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards
