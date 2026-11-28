module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_bundle_atlas

/-!
# Holomorphic contact structures on a holomorphic atlas presentation

The contact structure is given by a chartwise holomorphic one-form `α i` with values in
the contact line `𝓛 = TZ/D`, read in a local frame of `𝓛`. On overlaps
`(φ i j)^* α j = c i j • α i`, the local law of the manuscript (equation after line
1112, `Φ_ij^* α_i = c_ij α_j`, with the chart order of this atlas). The coefficients of a
section of `𝓛` then change by `s_j = c i j * s_i`, so `c` is the transition data of the
contact line. Contactness is the nondegeneracy of `dα` on `ker α`:
`dα(v, w) = Dα(v)(w) - Dα(w)(v)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The exterior derivative of a chartwise one-form at `x`, evaluated on `(v, w)`. -/
def formDeriv {n : ℕ} (α : (Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] ℂ)) (x v w : Fin n → ℂ) : ℂ :=
  fderiv ℂ α x v w - fderiv ℂ α x w v

/-- `(α, c)` is a holomorphic contact structure on the atlas, with contact line given by
the transition data `c`. -/
def IsHoloContact {ι : Type} {n : ℕ} (U : ι → Set (Fin n → ℂ))
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (α : ι → (Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin n → ℂ) → ℂ) : Prop :=
  IsHoloLineBundle U O φ c ∧
  (∀ i, DifferentiableOn ℂ (α i) (U i)) ∧
  (∀ i, ∀ x ∈ U i, α i x ≠ 0) ∧
  (∀ i, ∀ x ∈ U i, ∀ v, α i x v = 0 →
    (∀ w, α i x w = 0 → formDeriv (α i) x v w = 0) → v = 0) ∧
  (∀ i j, ∀ x ∈ O i j, ∀ v, α j (φ i j x) (fderiv ℂ (φ i j) x v) = c i j x * α i x v)

end ProjectiveTwistorEinsteinGerms.Cards
