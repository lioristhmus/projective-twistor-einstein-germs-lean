module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Proposition 5.3 / Appendix D.2: the tangent-sky graph and the optical potential on a ray

First piece of `ℰ_J` (the global bundle, the density line `ℬ` and its root are not
yet defined). At a fixed `z ∈ Z`, a ray is a curve `u ↦ (x(u), w(u))` in the incidence with
`q(x(u), w(u)) = z`. The tangent spaces `T_z Q_{x(u)}` form a Lagrangian curve in the contact
plane `𝒟_z`. In a constant symplectic frame `(e₀, e₁, f₀, f₁)` of `𝒟_z` (chart coordinates)
it is the graph `{ Σ b_k (e_k + Σ_l S(u)_{kl} f_l) }` of a symmetric `S(u)`
(`IsTangentSkyGraph`). The matrix Schwarzian and the optical potential (manuscript
equation after line 3101) are
`𝒮_u(S) = ½ (S')⁻¹ S''' - ¾ ((S')⁻¹ S'')²`, `κ_u = ½ tr 𝒮_u(S)`,
and the ray equation is `y'' + κ_u y = 0`.

Normalization: `matrixSchwarzian` is the manuscript's `𝒮_u` (lines 887 and 3103), which is
one half of the classical matrix Schwarzian `{S, u} = (S')⁻¹ S''' - 3/2 ((S')⁻¹ S'')²`. For
`S = f · 1` one gets `κ_u = ½ {f, u}`, consistent with the transformation rule
`κ_v = f'^{-2} (κ_u - ½ {f, u})` (line 3140).

The domain `D` is open and the curve, `S` and the solutions are holomorphic on `D`, so the
`iteratedDeriv` terms are the actual derivatives (no default values enter).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The `n`-th derivative of a `2 × 2` matrix curve, as a matrix. -/
def matDeriv (n : ℕ) (S : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (iteratedDeriv n S u)

/-- The matrix Schwarzian `𝒮_u(S) = ½ (S')⁻¹ S''' - ¾ ((S')⁻¹ S'')²` of manuscript lines 887
and 3103 (one half of the classical matrix Schwarzian). -/
def matrixSchwarzian (S : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((matDeriv 1 S u)⁻¹ * matDeriv 3 S u) -
    (3 / 4 : ℂ) • (((matDeriv 1 S u)⁻¹ * matDeriv 2 S u) * ((matDeriv 1 S u)⁻¹ * matDeriv 2 S u))

/-- The optical potential `κ_u = ½ tr 𝒮_u(S)`. -/
def opticalPotential (S : ℂ → Fin 2 → Fin 2 → ℂ) (u : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (matrixSchwarzian S u).trace

/-- `S` is the tangent-sky graph along the ray `u ↦ (x u, (a, b, w u))` through the point
with chart-`j` coordinates `zc`, in the frame `(e, f)` of the contact plane: the ray stays at
`zc`, and the image of the derivative of `Q_{x u}` at `w u` is spanned by the graph vectors
`e_k + Σ_l S(u)_{kl} f_l`, with `S` symmetric and `S'` invertible. `D` is open and
`x`, `w`, `S` are holomorphic on `D` (`u` is a ray coordinate, line 3099). `det S' ≠ 0` and the
graph form are the manuscript's "regular symmetric graph" in a constant symplectic frame
(lines 883, 3099). The contact property of `α` (`α_j(zc) ≠ 0`) is supplied by the ambient
sky-incidence predicate, not here. -/
def IsTangentSkyGraph {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (j : ι) (zc : Fin 5 → ℂ)
    (a b : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → (Fin 5 → ℂ))
    (D : Set ℂ) (S : ℂ → Fin 2 → Fin 2 → ℂ) : Prop :=
  (∀ k, α j zc (e k) = 0 ∧ α j zc (f k) = 0) ∧
  (∃ μ : ℂ, μ ≠ 0 ∧ ∀ k l, formDeriv (α j) zc (e k) (e l) = 0 ∧
    formDeriv (α j) zc (f k) (f l) = 0 ∧
    formDeriv (α j) zc (e k) (f l) = if k = l then μ else 0) ∧
  IsOpen D ∧ DifferentiableOn ℂ x D ∧ DifferentiableOn ℂ w D ∧ DifferentiableOn ℂ S D ∧
  ∀ u ∈ D, AtlasInChart O (Q (x u) a b (w u)) j ∧ atlasCoord φ (Q (x u) a b (w u)) j = zc ∧
    (∀ k l, S u k l = S u l k) ∧ (matDeriv 1 S u).det ≠ 0 ∧
    (∀ k : Fin 2, ∃ t : ℂ × ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') j) (w u) t =
        e k + ∑ l, S u k l • f l) ∧
    (∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) a b w') j) (w u) t =
        ∑ k, c k • (e k + ∑ l, S u k l • f l))

/-- `y` is a holomorphic solution of the ray equation `y'' + κ y = 0` on the open set `D`. -/
def IsRayOpticalSolution (κ : ℂ → ℂ) (D : Set ℂ) (y : ℂ → ℂ) : Prop :=
  IsOpen D ∧ DifferentiableOn ℂ y D ∧ ∀ u ∈ D, iteratedDeriv 2 y u + κ u * y u = 0

end ProjectiveTwistorEinsteinGerms.Cards
