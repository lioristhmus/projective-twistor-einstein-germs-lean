module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Projectivized Cotangent Contact 5-Fold, Conormal Skies, and Alpha-Submersion Interfaces (`D_8_2_proj_cotangent_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) formalizing the
geometric structures of Theorem 8.2 (the v1.1 manuscript,
§8.2 L1592–1624):

1. **Projectivized cotangent contact 5-fold atlas `projCotangent`** on any 3-dimensional
   holomorphic atlas `(U, O, φ)`:
   - Charts `(i, k) : ι × Fin 3`, coordinates `(y₀, y₁, y₂, p₁, p₂) : Fin 5 → ℂ` representing
     the point `y = cotBase z ∈ U i` and the normalized covector `ξ = cotCovector k (cotSlope z)`
     with `ξ k = 1`;
   - Covector transport `cotTransform φ i j y ξ` via the inverse transition Jacobian
     `D(φ j i)_{φ i j y}` (so `cotTransform` is manifestly holomorphic on overlaps with no matrix
     inversion needed);
   - Transition maps `projCotPhi φ`, overlap domains `projCotO O φ`, tautological contact 1-form
     `projCotAlpha`, and contact line transition `projCotC φ`.
2. **Contact-sky germ comparison `IsContactSkyComparison`** (the contact, sky-incidence, and
   biholomorphism core of `IsRayComparison`, together with contact line intertwining).
3. **Alpha-submersion `IsAlphaSubmersion` and annihilator map `annihilatorCovector` /
   `annihilatorMap`**: given a holomorphic submersion `ρ : Z_ray → Z_3` from a 5D contact manifold
   to a 3D complex manifold whose vertical fibers `𝒱 = ker dρ` lie inside the contact distribution
   `𝒟 = ker α`, defines `C(z) = Ann(dρ(𝒟_z)) ∈ ℙ(T^* Z_3)` directly from `dρ` and `α` without
   assuming injectivity of `dC` or local biholomorphism (which are proved in Theorem 8.2!).
4. **Conormal sky incidence & flat chiral limit models**: the flat ordinary twistor 3-fold
   `Z₀ = Tot(𝒪(1)²)` (`flatTwistor3`), its spin-swapped dual (`flatDualTwistor3`), their rational
   line families, conormal skies `ℙ(N^*_{ℓ_x/Z₀})`, and the explicit flat ray contact 5-fold
   (`D_5_flat_incidence_charts`) with both chiral submersions `ρ₊` and `ρ₋`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-! ### 1. Projectivized cotangent contact 5-fold atlas `ℙ(T^* Z)` -/

/-- First remaining coordinate index in `Fin 3 \ {k}`. -/
def cotIdx1 (k : Fin 3) : Fin 3 :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0

/-- Second remaining coordinate index in `Fin 3 \ {k}`. -/
def cotIdx2 (k : Fin 3) : Fin 3 :=
  match k with
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Base 3-fold coordinates `y = (z₀, z₁, z₂)` of a point `z ∈ ℂ⁵` in `ℙ(T^* Z)`. -/
def cotBase (z : Fin 5 → ℂ) : Fin 3 → ℂ := ![z 0, z 1, z 2]

/-- Affine fiber slope coordinates `p = (z₃, z₄)` of a point `z ∈ ℂ⁵` in `ℙ(T^* Z)`. -/
def cotSlope (z : Fin 5 → ℂ) : Fin 2 → ℂ := ![z 3, z 4]

/-- Assemble `(y, p) ∈ ℂ³ × ℂ²` into a 5-fold chart coordinate `z ∈ ℂ⁵`. -/
def cotJoin (y : Fin 3 → ℂ) (p : Fin 2 → ℂ) : Fin 5 → ℂ :=
  ![y 0, y 1, y 2, p 0, p 1]

/-- Normalized covector `ξ ∈ (ℂ³)^*` in affine cotangent chart `k` (`ξ k = 1`, other two entries
given by `p 0`, `p 1`). -/
def cotCovector (k : Fin 3) (p : Fin 2 → ℂ) : Fin 3 → ℂ :=
  match k with
  | ⟨0, _⟩ => ![1, p 0, p 1]
  | ⟨1, _⟩ => ![p 0, 1, p 1]
  | ⟨2, _⟩ => ![p 0, p 1, 1]

/-- Covector transport from chart `i` at `y ∈ O i j` to chart `j` at `φ i j y`:
`ξ' a = ∑ b, ξ b * (D(φ j i)_{φ i j y})_{b, a}`, satisfying `ξ' · (D(φ i j)_y v) = ξ · v`. -/
def cotTransform {ι : Type} (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (i j : ι) (y : Fin 3 → ℂ) (ξ : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun a => ∑ b : Fin 3, ξ b * fderiv ℂ (fun u => φ j i u b) (φ i j y) (Pi.single a 1)

/-- Chart domain `U i × ℂ²` of chart `(i, k)` of `ℙ(T^* Z)`. -/
def projCotU {ι : Type} (U : ι → Set (Fin 3 → ℂ)) (ik : ι × Fin 3) : Set (Fin 5 → ℂ) :=
  {z | cotBase z ∈ U ik.1}

/-- Overlap domain of charts `(i, k)` and `(j, l)` of `ℙ(T^* Z)`: base point in `O i j` and the
`l`-th component of the transported covector nonzero. -/
def projCotO {ι : Type} (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)) (ik jl : ι × Fin 3) : Set (Fin 5 → ℂ) :=
  {z | cotBase z ∈ O ik.1 jl.1 ∧
    cotTransform φ ik.1 jl.1 (cotBase z) (cotCovector ik.2 (cotSlope z)) jl.2 ≠ 0}

/-- Transition map of `ℙ(T^* Z)` from chart `(i, k)` to chart `(j, l)`. -/
def projCotPhi {ι : Type} (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ik jl : ι × Fin 3) (z : Fin 5 → ℂ) : Fin 5 → ℂ :=
  let ξ' := cotTransform φ ik.1 jl.1 (cotBase z) (cotCovector ik.2 (cotSlope z))
  let denom := ξ' jl.2
  cotJoin (φ ik.1 jl.1 (cotBase z)) ![ξ' (cotIdx1 jl.2) / denom, ξ' (cotIdx2 jl.2) / denom]

/-- Tautological contact 1-form `α_{(i, k)}(z)(v) = ∑ m, ξ_m v_m` on chart `(i, k)` of `ℙ(T^* Z)`. -/
def projCotAlpha {ι : Type} (ik : ι × Fin 3) (z : Fin 5 → ℂ) : (Fin 5 → ℂ) →L[ℂ] ℂ :=
  (cotCovector ik.2 (cotSlope z) 0) • (ContinuousLinearMap.proj 0 : (Fin 5 → ℂ) →L[ℂ] ℂ) +
  (cotCovector ik.2 (cotSlope z) 1) • (ContinuousLinearMap.proj 1 : (Fin 5 → ℂ) →L[ℂ] ℂ) +
  (cotCovector ik.2 (cotSlope z) 2) • (ContinuousLinearMap.proj 2 : (Fin 5 → ℂ) →L[ℂ] ℂ)

/-- Contact line transition multiplier `c_{(i, k), (j, l)}(z) = (ξ'_l)⁻¹` on `ℙ(T^* Z)`. -/
def projCotC {ι : Type} (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ik jl : ι × Fin 3) (z : Fin 5 → ℂ) : ℂ :=
  (cotTransform φ ik.1 jl.1 (cotBase z) (cotCovector ik.2 (cotSlope z)) jl.2)⁻¹

/-- Base projection `π : ℙ(T^* Z) → Z`. -/
def projCotProj {ι : Type} (p : (ι × Fin 3) × (Fin 5 → ℂ)) : ι × (Fin 3 → ℂ) :=
  (p.1.1, cotBase p.2)

/-! ### 2. Contact-sky germ comparison (`IsContactSkyComparison`) -/

/-- Biholomorphic germ comparison of two 5D contact manifolds with sky families along their
compact central skies, preserving the contact 1-form (with explicit nonzero multiplier intertwining
the contact line transitions) and sending each sky `Q x` into `Q' (ψ x)` preserving the rulings. -/
def IsContactSkyComparison {ι κ : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c' : κ → κ → (Fin 5 → ℂ) → ℂ)
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (ψ : MPt → MPt) (V : ι → Set (Fin 5 → ℂ)) (V' : κ → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (f' : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (μ : ι → κ → (Fin 5 → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧ HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0 ∧
  IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} ∧
  IsAtlasNbhd U' O' φ' V' {q | ∃ a b z, q = Q' 0 a b z} ∧
  IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ V' f' ∧
  (∀ p q, AtlasMapsTo O φ O' φ' V f p q → AtlasMapsTo O' φ' O φ V' f' q p) ∧
  (∀ p q, AtlasMapsTo O' φ' O φ V' f' q p → AtlasMapsTo O φ O' φ' V f p q) ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O' (f (i, y)) j →
    μ i j y ≠ 0 ∧
    (∀ w, α' j (atlasCoord φ' (f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y w) = μ i j y * α i y w)) ∧
  (∀ (i₁ i₂ : ι) (j₁ j₂ : κ) (y₁ y₂ : Fin 5 → ℂ),
    y₁ ∈ V i₁ → y₂ ∈ V i₂ → AtlasSame O φ (i₁, y₁) (i₂, y₂) →
    AtlasInChart O' (f (i₁, y₁)) j₁ → AtlasInChart O' (f (i₂, y₂)) j₂ →
    μ i₂ j₂ y₂ * c i₁ i₂ y₁ = c' j₁ j₂ (atlasCoord φ' (f (i₁, y₁)) j₁) * μ i₁ j₁ y₁) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
    AtlasMapsTo O φ O' φ' V f (Q x a b z)
      (Q' (ψ x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)))

/-! ### 3. Alpha-submersion and annihilator map `C(z) = Ann(dρ(𝒟_z))` (manuscript L1598–1618) -/

/-- A holomorphic submersion `ρ : Z_ray → Z_3` defined on a chartwise open set `V` of a 5D contact
manifold `(U, O, φ, α, c)` into a 3D complex manifold `(U_3, O_3, φ_3)` whose vertical fibers
`𝒱 = ker(dρ)` are contained in the contact distribution `𝒟 = ker(α)`. -/
def IsAlphaSubmersion {ι κ : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (U3 : κ → Set (Fin 3 → ℂ)) (O3 : κ → κ → Set (Fin 3 → ℂ))
    (φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)) (ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)) : Prop :=
  (∀ i, IsOpen (V i) ∧ V i ⊆ U i) ∧
  (∀ i, ∀ y ∈ V i, (ρ (i, y)).2 ∈ U3 (ρ (i, y)).1) ∧
  IsAtlasMapOn O φ O3 φ3 V ρ ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O3 (ρ (i, y)) j →
    Function.Surjective (fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j) y)) ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O3 (ρ (i, y)) j →
    ∀ v : Fin 5 → ℂ, fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j) y v = 0 → α i y v = 0)

/-- The annihilator covector relation: `ξ ∈ (ℂ³)^*` satisfies `ξ · (dρ_y v) = α_i(y)(v)` for all
`v ∈ ℂ⁵` in target chart `j`. -/
def IsAnnihilatorCovector {ι κ : Type}
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ))
    (i : ι) (y : Fin 5 → ℂ) (j : κ) (ξ : Fin 3 → ℂ) : Prop :=
  ∀ v : Fin 5 → ℂ,
    (∑ m : Fin 3, ξ m * fderiv ℂ (fun y' => atlasCoord φ3 (ρ (i, y')) j) y v m) = α i y v

/-- Chosen chartwise annihilator covector `ξ(i, y, j)` for `IsAlphaSubmersion`: equals the unique
solution of `IsAnnihilatorCovector` whenever one exists. -/
def annihilatorCovector {ι κ : Type}
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ))
    (i : ι) (y : Fin 5 → ℂ) (j : κ) : Fin 3 → ℂ :=
  open Classical in
  if h : ∃ ξ : Fin 3 → ℂ, IsAnnihilatorCovector α φ3 ρ i y j ξ then h.choose else 0

/-- First nonzero coordinate index of a covector `ξ ∈ ℂ³` (defaulting to `0`). -/
def firstNonzeroFin3 (ξ : Fin 3 → ℂ) : Fin 3 :=
  open Classical in
  if ξ 0 ≠ 0 then 0 else if ξ 1 ≠ 0 then 1 else 2

/-- The canonical annihilator map `C : Z_ray → ℙ(T^* Z_3)`, `C(z) = Ann(dρ(𝒟_z))`
(manuscript eq. `eq:gg-chiral-contact-annihilator-map`, L1607–1608). -/
def annihilatorMap {ι κ : Type}
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ))
    (p : ι × (Fin 5 → ℂ)) : (κ × Fin 3) × (Fin 5 → ℂ) :=
  let j := (ρ p).1
  let ξ := annihilatorCovector α φ3 ρ p.1 p.2 j
  let l := firstNonzeroFin3 ξ
  ((j, l), cotJoin (ρ p).2 ![ξ (cotIdx1 l) / ξ l, ξ (cotIdx2 l) / ξ l])

/-- Conormal condition at a point `((j, l), z)` of `ℙ(T^* Z_3)` relative to a 1-parameter curve
`γ : ℂ → κ × (Fin 3 → ℂ)` at `ζ`: the normalized covector annihilates the curve velocity in chart `j`. -/
def IsConormalToCurve {κ : Type}
    (φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (γ : ℂ → κ × (Fin 3 → ℂ)) (ζ : ℂ) (q : (κ × Fin 3) × (Fin 5 → ℂ)) : Prop :=
  cotBase q.2 = atlasCoord φ3 (γ ζ) q.1.1 ∧
  (∑ m : Fin 3, cotCovector q.1.2 (cotSlope q.2) m *
    deriv (fun ζ' => atlasCoord φ3 (γ ζ') q.1.1 m) ζ) = 0

/-! ### 4. Flat chiral limit models: `Z₀ = Tot(𝒪(1)²)`, its dual, conormal skies, and `ρ₊` / `ρ₋` -/

/-- Chart domains of the flat ordinary twistor 3-fold `Z₀ = Tot(𝒪(1)²)` (north `false` and south
`true`, each `ℂ³` with coordinates `(w⁰, w¹, ζ)`). -/
def flatTwistorU : Bool → Set (Fin 3 → ℂ) := fun _ => Set.univ

/-- Overlap domains of `Z₀ = Tot(𝒪(1)²)`: `ζ ≠ 0` when changing north/south chart. -/
def flatTwistorO (a b : Bool) : Set (Fin 3 → ℂ) :=
  if a = b then Set.univ else {y | y 2 ≠ 0}

/-- Transition maps of `Z₀ = Tot(𝒪(1)²)`: `(w⁰, w¹, ζ) ↦ (w⁰/ζ, w¹/ζ, 1/ζ)` when `a ≠ b`. -/
def flatTwistorPhi (a b : Bool) (y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if a = b then y else ![y 0 / y 2, y 1 / y 2, (y 2)⁻¹]

/-- Rational line family `ℓ_x ⊂ Z₀ = Tot(𝒪(1)²)` (`U⁻ = 0` positive chiral axis):
north `w^A = x^{(A,0)} + ζ x^{(A,1)}`, south `w̃^A = ξ x^{(A,0)} + x^{(A,1)}`. -/
def flatTwistorLinePlus (x : MPt) (a : Bool) (ζ : ℂ) : Bool × (Fin 3 → ℂ) :=
  match a with
  | false => (false, ![x (0, 0) + ζ * x (0, 1), x (1, 0) + ζ * x (1, 1), ζ])
  | true  => (true,  ![ζ * x (0, 0) + x (0, 1), ζ * x (1, 0) + x (1, 1), ζ])

/-- Projectivized conormal sky `ℙ(N^*_{ℓ_x/Z₀}) ⊂ ℙ(T^* Z₀)` on the `U⁻ = 0` axis, parametrized
by `(a, b, (z₁, z₂))` where `(a, z₁)` runs over `ℓ_x ≃ ℙ(S')` (second spin factor) and `(b, z₂)`
runs over the conormal fiber `ℙ(S)` (first spin factor). -/
def flatConormalSkyPlus (x : MPt) (a b : Bool) (z : ℂ × ℂ) : (Bool × Fin 3) × (Fin 5 → ℂ) :=
  let y := (flatTwistorLinePlus x b z.2).2
  match a, b with
  | false, false => ((false, 0), cotJoin y ![z.1, -(x (0, 1) + z.1 * x (1, 1))])
  | true,  false => ((false, 1), cotJoin y ![z.1, -(z.1 * x (0, 1) + x (1, 1))])
  | false, true  => ((true,  0), cotJoin y ![z.1, -(x (0, 0) + z.1 * x (1, 0))])
  | true,  true  => ((true,  1), cotJoin y ![z.1, -(z.1 * x (0, 0) + x (1, 0))])

/-- Rational line family `ℓ*_x ⊂ Z₀* = Tot(𝒪(1)²)` (`U⁺ = 0` negative chiral axis, spin factors
swapped: `x^{(0, A')}` and `x^{(1, A')}`). -/
def flatTwistorLineMinus (x : MPt) (a : Bool) (ϱ : ℂ) : Bool × (Fin 3 → ℂ) :=
  match a with
  | false => (false, ![-(x (0, 0) + ϱ * x (1, 0)), -(x (0, 1) + ϱ * x (1, 1)), ϱ])
  | true  => (true,  ![-(ϱ * x (0, 0) + x (1, 0)), -(ϱ * x (0, 1) + x (1, 1)), ϱ])

/-- Projectivized conormal sky `ℙ(N^*_{ℓ*_x/Z₀*}) ⊂ ℙ(T^* Z₀*)` on the `U⁺ = 0` axis. -/
def flatConormalSkyMinus (x : MPt) (a b : Bool) (z : ℂ × ℂ) : (Bool × Fin 3) × (Fin 5 → ℂ) :=
  let y := (flatTwistorLineMinus x a z.1).2
  match a, b with
  | false, false => ((false, 0), cotJoin y ![z.2, x (1, 0) + z.2 * x (1, 1)])
  | false, true  => ((false, 1), cotJoin y ![z.2, z.2 * x (1, 0) + x (1, 1)])
  | true,  false => ((true,  0), cotJoin y ![z.2, x (0, 0) + z.2 * x (0, 1)])
  | true,  true  => ((true,  1), cotJoin y ![z.2, z.2 * x (0, 0) + x (0, 1)])

/-- Flat ray contact 5-fold chart domains (the 4 `K5Chart` product charts of
`D_5_flat_incidence_charts`). -/
def flatRayU : K5Chart → Set P9Pt := fun _ => Set.univ

/-- Flat ray sky family `Q_x : ℙ¹ × ℙ¹ → Z_ray^flat` in `K5Chart` coordinates `(w⁰, w¹, ϱ, s, ζ)`,
where `(a, z.1)` is the unprimed spin factor (`κ`-chart `c.2 = a`, coordinate `ϱ = z.1`) and
`(b, z.2)` is the primed spin factor (`π`-chart `c.1 = b`, coordinate `ζ = z.2`). -/
def flatRaySky (x : MPt) (a b : Bool) (z : ℂ × ℂ) : K5Chart × P9Pt :=
  match a, b with
  | false, false => ((false, false),
      ![x (0, 0) + z.2 * x (0, 1), x (1, 0) + z.2 * x (1, 1), z.1,
        -(x (0, 1) + z.1 * x (1, 1)), z.2])
  | true,  false => ((false, true),
      ![x (1, 0) + z.2 * x (1, 1), x (0, 0) + z.2 * x (0, 1), z.1,
        -(z.1 * x (0, 1) + x (1, 1)), z.2])
  | false, true  => ((true,  false),
      ![z.2 * x (0, 0) + x (0, 1), z.2 * x (1, 0) + x (1, 1), z.1,
        -(x (0, 0) + z.1 * x (1, 0)), z.2])
  | true,  true  => ((true,  true),
      ![z.2 * x (1, 0) + x (1, 1), z.2 * x (0, 0) + x (0, 1), z.1,
        -(z.1 * x (0, 0) + x (1, 0)), z.2])

/-- Positive-chiral alpha-submersion `ρ₊ : Z_ray^flat → Z₀ = Tot(𝒪(1)²)` (dropping the `κ` fiber
and restoring standard `(w⁰, w¹)` order in the `κ = true` charts). -/
def flatAlphaSubmersionPlus (p : K5Chart × P9Pt) : Bool × (Fin 3 → ℂ) :=
  match p.1.2 with
  | false => (p.1.1, ![p.2 0, p.2 1, p.2 4])
  | true  => (p.1.1, ![p.2 1, p.2 0, p.2 4])

/-- Negative-chiral beta-submersion `ρ₋ : Z_ray^flat → Z₀* = Tot(𝒪(1)²)` (using the dual chart
`e = -(w⁰ + ϱ w¹ + ζ s)` and `s` from `D_9_1_contact_lifts.p9NegChart`, restoring standard `(η^{0'}, η^{1'})`
order in the `π = true` charts). -/
def flatAlphaSubmersionMinus (p : K5Chart × P9Pt) : Bool × (Fin 3 → ℂ) :=
  let e := -(p.2 0 + p.2 2 * p.2 1 + p.2 4 * p.2 3)
  match p.1.1 with
  | false => (p.1.2, ![e, p.2 3, p.2 2])
  | true  => (p.1.2, ![p.2 3, e, p.2 2])

end ProjectiveTwistorEinsteinGerms.Cards

end
