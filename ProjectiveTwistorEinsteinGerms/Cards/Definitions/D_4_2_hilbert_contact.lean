module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas

/-!
# The Hilbert contact form on the hit charts (Proposition 4.2, manuscript 559–579, 596)

Explicit formulas for the contact data of the canonical ray geometry on the hit chart atlas.

* `hitCoordCLM c q`: the linear form `δ ↦ (hitBase c δ)^q` on the hit chart `c`
  (`0` for the hyperplane coordinate `q = (â, b̂)`, otherwise a coordinate projection).
* `hilbertCovec g F c w q = Σ_p k̂_p g_{pq}(y)`: the components of the covector `g_y(k̂, ·)`,
  with `y = hitBase c w` and `k̂ = canonDir F c w`.
* `hilbertForm g F e i w = Σ_q hilbertCovec g F (e i) w q • hitCoordCLM (e i) q`: the Hilbert form
  `α_i(w)(δ) = g_y(k̂, hitBase δ)` (the conjunct on `α` of `IsCanonicalRayOf`).
* `hitSpeed F γ Tm e φ i j w`: the velocity factor `s` of the hit of the null geodesic of `w`
  (chart `i`) at the point `φ i j w` (chart `j`): `γ'(τ) = s • canonDir F (e j) (φ i j w)`
  (chosen by `Classical.epsilon`; any value if there is no such hit).
* `hitContactScale F γ Tm e φ i j w = (hitSpeed F γ Tm e φ i j w)⁻¹`: the transition data `c`
  of the contact line (in `IsCanonicalRayOf` the velocity factor is `(c i j w)⁻¹`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields
open scoped BigOperators

/-- The linear form `δ ↦ (hitBase c δ)^q` of the hit chart `c`. -/
def hitCoordCLM (c : Bool × Bool) (q : Index) : (Fin 5 → ℂ) →L[ℂ] ℂ :=
  if q = (p1Hat c.1, p1Hat c.2) then 0
  else if q = (p1Other c.1, p1Hat c.2) then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0
  else if q = (p1Hat c.1, p1Other c.2) then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1
  else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2

/-- The components of the covector `g_y(k̂, ·)` at the hit chart point `w` of the chart `c`. -/
def hilbertCovec (g : MetricField) (F : Point → Matrix Index Index ℂ) (c : Bool × Bool)
    (w : Fin 5 → ℂ) : Point :=
  fun q => ∑ p : Index, canonDir F c w p * g (hitBase c w) p q

/-- The Hilbert form `α_i(w)(δ) = g_y(k̂, hitBase δ)` on the hit chart `e i`. -/
def hilbertForm {ι : Type} (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (e : ι ≃ Bool × Bool) : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ) :=
  fun i w => ∑ q : Index, hilbertCovec g F (e i) w q • hitCoordCLM (e i) q

/-- The velocity factor of the hit of the null geodesic of `w` (chart `i`) at `φ i j w`. -/
def hitSpeed {ι : Type} (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (Tm : ℝ) (e : ι ≃ Bool × Bool) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) :
    ι → ι → (Fin 5 → ℂ) → ℂ :=
  fun i j w => Classical.epsilon fun s : ℂ => ∃ τ : ℂ,
    canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ

/-- The transition data `c = s⁻¹` of the contact line. -/
def hitContactScale {ι : Type} (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (Tm : ℝ) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) : ι → ι → (Fin 5 → ℂ) → ℂ :=
  fun i j w => (hitSpeed F γ Tm e φ i j w)⁻¹

end ProjectiveTwistorEinsteinGerms.Cards
