module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Holomorphic atlas presentations of complex manifolds (gluing data)

An `n`-dimensional complex manifold presented by charts indexed by an arbitrary type `ι`
(finiteness of `ι` is not required by this definition; statements quantify a finite type `ι`
with `Fintype ι`): chart domains
`U i ⊆ ℂⁿ` (open), overlap sets `O i j ⊆ U i` (open; the part of chart `i` that also lies
in chart `j`), and transition maps `φ i j`, holomorphic on `O i j`, sending the chart-`i`
coordinates of a point of the overlap to its chart-`j` coordinates. The conditions are
the gluing conditions: `O i i = U i` with `φ i i = id` there, `φ i j` maps `O i j` into
`O j i` with inverse `φ j i`, the cocycle condition on triple overlaps, and the
Hausdorff condition that the graph of each transition is relatively closed in
`U i × U j`. The glued space is then a Hausdorff complex manifold.

The transition here goes from chart `i` to chart `j`; the manuscript's stored point map
`Φ_ij : Z_j → Z_i` (line 662) is `φ j i` in this notation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic atlas presentation (gluing data) of an `n`-dimensional complex
manifold with charts indexed by `ι`. -/
def IsHoloAtlas {ι : Type} (n : ℕ) (U : ι → Set (Fin n → ℂ))
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  (∀ i, IsOpen (U i)) ∧
  (∀ i j, IsOpen (O i j) ∧ O i j ⊆ U i) ∧
  (∀ i, O i i = U i ∧ ∀ x ∈ U i, φ i i x = x) ∧
  (∀ i j, DifferentiableOn ℂ (φ i j) (O i j)) ∧
  (∀ i j, Set.MapsTo (φ i j) (O i j) (O j i)) ∧
  (∀ i j, ∀ x ∈ O i j, φ j i (φ i j x) = x) ∧
  (∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → x ∈ O i l ∧ φ j l (φ i j x) = φ i l x) ∧
  (∀ i j, ∀ x ∈ U i, ∀ y ∈ U j,
    (∃ s : ℕ → Fin n → ℂ, (∀ m, s m ∈ O i j) ∧
      Filter.Tendsto s Filter.atTop (nhds x) ∧
      Filter.Tendsto (fun m => φ i j (s m)) Filter.atTop (nhds y)) →
    x ∈ O i j ∧ φ i j x = y)

end ProjectiveTwistorEinsteinGerms.Cards
