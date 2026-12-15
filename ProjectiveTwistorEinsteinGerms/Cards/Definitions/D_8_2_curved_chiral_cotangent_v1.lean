module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_chiral_limits_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_proj_cotangent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_spin_swap
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

/-!
# Curved Chiral Limits, Alpha-Submersion, Conormal Skies, and Spin-Swap Functor (`D_8_2_curved_chiral_cotangent_v1`)

Pure definition card for Theorem 8.2 (curved pure-chiral Einstein germs,
the v1.1 manuscript, §8.2 L1588–1628):

1. `canonicalRayTuple`: the canonical hit-chart ray tuple `Z_ray(h)` of `T_4_2_ray_canonical`
   indexed by `Bool × Bool` (`e = Equiv.refl (Bool × Bool)`).
2. `curvedAlphaSubmersion`: the explicit curved alpha-submersion `ρ₊ : Z_ray(h) → Z_+(h)`
   sending `(i, w)` to `(!(e i).2, H (!(e i).2) (hitBase (e i) w, -w 4))`.
3. `curvedConormalFrameVec`, `curvedConormalCovec`, `curvedConormalSky`,
   `curvedConormalSkySwapped`: the intrinsic projectivized conormal sky families
   `ℙ(N^*_{ℓ_x/Z_+}) ⊂ ℙ(T^* Z_+)` and chirality-swapped `ℙ(N^*_{ℓ*_x/Z_-}) ⊂ ℙ(T^* Z_-)` built
   purely from the short-leaf quotient `(E, H, Γ)` of `Z_±`.
4. `spinSwapRayTuple` and `spinSwapRayHom`: the strict involutive spin-factor interchange on
   arbitrary ray tuples `RayTuple ι` and comparisons `RayHom ι κ` (conjugating `M` by
   `spinSwapPoint` and swapping the two sky rulings `(a, z₁) ↔ (b, z₂)` while keeping the contact
   fivefold and rank-six tractor bundle unchanged).
5. `rayComparisonContactMult` and `IsCotangentChartLift`: canonical contact-line multiplier
   extracted from `IsRayComparison`, and holomorphic `P81SourceComparison` chart lifts into
   `ℙ(T^* Z_±)` matching a contact-sky comparison.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Canonical ray tuple & curved alpha-submersion `ρ₊ : Z_ray(h) → Z_+(h)` -/

/-- The canonical hit-chart ray tuple `Z_ray(g)` of Proposition 4.2 indexed by `Bool × Bool`. -/
def canonicalRayTuple (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (P : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (R T : ℝ) : RayTuple (Bool × Bool) :=
  let e := Equiv.refl (Bool × Bool)
  let φ := hitTransition F γ T R e
  ((fun i => canonChart R (e i)),
   (fun i j => hitOverlap F γ T R (e i) (e j)),
   φ,
   hilbertForm g F e,
   hitContactScale F γ T e φ,
   skyFamily F γ T R e,
   tractorTransition F γ P T e φ,
   tractorChartForm,
   tractorI Λ,
   tractorY,
   tractorT e)

/-- The explicit curved alpha-submersion `ρ₊ : Z_ray(h) → Z_+(h)` descending a hit-chart point
`(i, w)` (null geodesic through `hitBase (e i) w` with primed spinor `p1Spinor (e i).2 (w 4) =
± alphaPiUp (!(e i).2) (-w 4)`) to the short alpha-leaf quotient point `H (!(e i).2) (y, -w 4)`. -/
def curvedAlphaSubmersion {ι : Type} (e : ι ≃ Bool × Bool)
    (H : Bool → Point × ℂ → Fin 3 → ℂ) (p : ι × (Fin 5 → ℂ)) : Bool × (Fin 3 → ℂ) :=
  (!(e p.1).2, H (!(e p.1).2) (hitBase (e p.1) p.2, -p.2 4))

/-! ### 2. Intrinsic curved conormal skies `ℙ(N^*_{ℓ_x/Z_+})` and `ℙ(N^*_{ℓ*_x/Z_-})` -/

/-- Intrinsic conormal frame covector `ξ^{(A)}(x, a, ζ) ∈ (ℂ³)^*` along the embedded line `ℓ_x`
in chart `a` of `Z_+`, defined purely from `(E, H, Γ)` by pairing `e_A ⊗ π^{A'}` with the leaf
section differential `dΓ`. -/
def curvedConormalFrameVec (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (x : Point) (a : Bool) (ζ : ℂ) (A : SpinIndex) : Fin 3 → ℂ :=
  fun m =>
    metricPair FixedTangent.metric
      (fun idx => if idx.1 = A then alphaPiUp a ζ idx.2 else 0)
      ((E x)⁻¹.mulVec (fderiv ℂ (fun z => (Γ a (alphaFree a x) z).1) (H a (x, ζ)) (Pi.single m 1)))

/-- Conormal covector `λ₀ ξ^{(0)} + λ₁ ξ^{(1)}` at the normalized line point `p1Normal b z₂` of
`ℓ_x`, with unprimed spinor `λ = p1Spinor a z₁`. -/
def curvedConormalCovec (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (x : Point) (a b : Bool) (z₁ z₂ : ℂ) : Fin 3 → ℂ :=
  let p := p1Normal b z₂
  (p1Spinor a z₁ 0) • curvedConormalFrameVec E H Γ x p.1 p.2 0 +
    (p1Spinor a z₁ 1) • curvedConormalFrameVec E H Γ x p.1 p.2 1

/-- Intrinsic curved projectivized conormal sky `ℙ(N^*_{ℓ_x/Z_+}) ⊂ ℙ(T^* Z_+)` on the `U⁻ = 0`
axis: `(b, z.2)` parametrizes the ordinary line `ℓ_x ≃ ℙ(S'_x)` and `(a, z.1)` parametrizes the
conormal fiber `ℙ(N^*_{ℓ_x/Z_+}|_{ℓ_x(b, z.2)}) ≃ ℙ(S_x)`. -/
def curvedConormalSky (E : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (x : MPt) (a b : Bool) (z : ℂ × ℂ) : (Bool × Fin 3) × (Fin 5 → ℂ) :=
  let p := p1Normal b z.2
  let ξ := curvedConormalCovec E H Γ x a b z.1 z.2
  let l := firstNonzeroFin3 ξ
  ((p.1, l), cotJoin (H p.1 (x, p.2)) ![ξ (cotIdx1 l) / ξ l, ξ (cotIdx2 l) / ξ l])

/-- Chirality-swapped curved projectivized conormal sky `ℙ(N^*_{ℓ*_x/Z_-}) ⊂ ℙ(T^* Z_-)` on the
`U⁺ = 0` axis: `(a, z.1)` parametrizes the dual ordinary line `ℓ*_x = ℓ_swap(spinSwapPoint x)`
and `(b, z.2)` parametrizes the conormal fiber `ℙ(N^*_{ℓ*_x/Z_-}|_{ℓ*_x(a, z.1)}) ≃ ℙ(S'_x)`. -/
def curvedConormalSkySwapped (E_sw : Point → Matrix Index Index ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (x : MPt) (a b : Bool) (z : ℂ × ℂ) : (Bool × Fin 3) × (Fin 5 → ℂ) :=
  curvedConormalSky E_sw H Γ (spinSwapPoint x) b a (z.2, z.1)

/-! ### 3. Involutive spin-factor swap on ray objects and ray comparisons -/

/-- Strict involutive spin-factor interchange on a ray object tuple: keeps the contact fivefold
and rank-six tractor bundle unchanged, conjugates the parameter space `M` by `spinSwapPoint`, and
interchanges the two sky rulings `(a, z.1) ↔ (b, z.2)`. -/
def spinSwapRayTuple {ι : Type} (S : RayTuple ι) : RayTuple ι :=
  match S with
  | (U, O, φ, α, c, Q, G, H, I, Y, T) =>
    (U, O, φ, α, c,
     fun x a b z => Q (spinSwapPoint x) b a (z.2, z.1),
     G, H, I, Y, T)

/-- Strict involutive spin-factor interchange on a ray comparison: keeps the fivefold maps and
bundle matrices unchanged and conjugates the base map `ψ` by `spinSwapPoint`. -/
def spinSwapRayHom {ι κ : Type} (h : RayHom ι κ) : RayHom ι κ :=
  match h with
  | (ψ, V, V', f, f', B) =>
    (fun x => spinSwapPoint (ψ (spinSwapPoint x)), V, V', f, f', B)

/-! ### 4. Contact multiplier extraction and cotangent chart lifts -/

/-- Canonical nonzero contact pullback multiplier `μ i j y` of a contact map `f` (the unique scalar
satisfying `α'_j(f(i, y)) ∘ d(f_{i, j})_y = μ • α_i(y)` whenever `α_i(y) ≠ 0`). -/
def rayComparisonContactMult {ι κ : Type}
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (i : ι) (j : κ) (y : Fin 5 → ℂ) : ℂ :=
  Classical.epsilon fun μ : ℂ =>
    μ ≠ 0 ∧ ∀ w : Fin 5 → ℂ,
      α' j (atlasCoord φ' (f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y w) = μ * α i y w

/-- A holomorphic `P81SourceComparison` chart lift from chart `i` of a contact 5-fold into chart `j`
of a target contact 5-fold (such as `ℙ(T^* Z_±)`), matching a given contact comparison `(V, f, μ)`
on its open source. -/
def IsCotangentChartLift {ι κ : Type}
    (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (V : ι → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (μ : ι → κ → (Fin 5 → ℂ) → ℂ)
    (i : ι) (j : κ) (A : P81SourceComparison) : Prop :=
  A.IsContactAffine (α i) (α' j) ∧
  AnalyticOnNhd ℂ A.affine A.affineSource ∧
  ∀ y ∈ A.ray.source,
    y ∈ V i ∧
    AtlasInChart O' (f (i, y)) j ∧
    A.ray y = atlasCoord φ' (f (i, y)) j ∧
    A.unit y = μ i j y

end ProjectiveTwistorEinsteinGerms.Cards

end
