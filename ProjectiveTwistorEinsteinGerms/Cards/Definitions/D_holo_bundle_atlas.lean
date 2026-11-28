module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Holomorphic vector bundles, sections, quadratic forms and affine line subbundles
# on a holomorphic atlas presentation (transition data)

Fiber coordinates over chart `i` are vectors in `ℂ^r`. The transition `G i j x` sends
the chart-`i` fiber coordinates at `x ∈ O i j` to the chart-`j` fiber coordinates at
`φ i j x`. A line bundle has scalar transitions `λ i j x` with the same convention:
a section has coefficients `s_j (φ i j x) = λ i j x * s_i x`.

A quadratic form `H` is a chartwise symmetric nondegenerate matrix compatible with the
transitions. An affine line subbundle is given chartwise by a point `Y i x` and a
nonzero generator `T i x` of its translation line, so that its fiber is
`{Y i x + t • T i x}`; the transitions map these affine lines onto each other.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Scalar transition data of a holomorphic line bundle: holomorphic on overlaps,
identity on each chart, cocycle on triple overlaps. -/
def IsHoloLineBundle {ι : Type} {n : ℕ} (U : ι → Set (Fin n → ℂ))
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (lam : ι → ι → (Fin n → ℂ) → ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (lam i j) (O i j)) ∧
  (∀ i, ∀ x ∈ U i, lam i i x = 1) ∧
  (∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → lam j l (φ i j x) * lam i j x = lam i l x)

/-- Matrix transition data of a rank-`r` holomorphic vector bundle. -/
def IsHoloBundle {ι : Type} {n : ℕ} (U : ι → Set (Fin n → ℂ))
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (r : ℕ)
    (G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ i j a b, DifferentiableOn ℂ (fun x => G i j x a b) (O i j)) ∧
  (∀ i, ∀ x ∈ U i, G i i x = 1) ∧
  (∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → G j l (φ i j x) * G i j x = G i l x)

/-- `s` is a holomorphic section of the bundle `G` over the chartwise sets `V`. -/
def IsBundleSectionOn {ι : Type} {n r : ℕ} (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (V : ι → Set (Fin n → ℂ)) (s : ι → (Fin n → ℂ) → (Fin r → ℂ)) : Prop :=
  (∀ i, DifferentiableOn ℂ (s i) (V i)) ∧
  (∀ i j, ∀ x ∈ O i j, x ∈ V i → φ i j x ∈ V j → s j (φ i j x) = (G i j x).mulVec (s i x))

/-- The bilinear form `H(u, v) = uᵀ H v` of a chartwise matrix. -/
def bundleForm {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ) (u v : Fin r → ℂ) : ℂ :=
  dotProduct u (H.mulVec v)

/-- `H` is a holomorphic nondegenerate quadratic form on the bundle `G`. -/
def IsBundleQuadForm {ι : Type} {n r : ℕ} (U : ι → Set (Fin n → ℂ))
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (H : ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  (∀ i a b, DifferentiableOn ℂ (fun x => H i x a b) (U i)) ∧
  (∀ i, ∀ x ∈ U i, (H i x).transpose = H i x ∧ (H i x).det ≠ 0) ∧
  (∀ i j, ∀ x ∈ O i j, (G i j x).transpose * H j (φ i j x) * G i j x = H i x)

/-- `(Y, T)` is a holomorphic affine line subbundle of the bundle `G`: chartwise
`{Y i x + t • T i x}` with `T i x ≠ 0`, preserved by the transitions. -/
def IsAffineLineSubbundle {ι : Type} {n r : ℕ} (U : ι → Set (Fin n → ℂ))
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (G : ι → ι → (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ)
    (Y T : ι → (Fin n → ℂ) → (Fin r → ℂ)) : Prop :=
  (∀ i, DifferentiableOn ℂ (Y i) (U i) ∧ DifferentiableOn ℂ (T i) (U i)) ∧
  (∀ i, ∀ x ∈ U i, T i x ≠ 0) ∧
  (∀ i j, ∀ x ∈ O i j, ∃ a c : ℂ, c ≠ 0 ∧
    (G i j x).mulVec (T i x) = c • T j (φ i j x) ∧
    (G i j x).mulVec (Y i x) = Y j (φ i j x) + a • T j (φ i j x))

end ProjectiveTwistorEinsteinGerms.Cards
