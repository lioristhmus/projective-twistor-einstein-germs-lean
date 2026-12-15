module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_source_affine_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_projective_calibration
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization

/-!
# Section 8.1 Proposition 8.1 Interfaces (`D_8_1_prop81_interfaces_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports) defining the
intrinsic contact-dual translation calibration, calibrated chart transitions, initialized marked
exponential, and Proposition 8.1 contact-affine chart comparison predicate for arbitrary
independently admitted ray objects `IsRayObjectT Λ S`.

Manuscript reference: the v1.1 manuscript, §8.1 Proposition 8.1
(L1511–1585).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open GenericGeodesicVelocityJacobian (Input)
open scoped Topology BigOperators

/-- An initialized marked geodesic exponential `χ = Exp` and its inverse `ψ = Exp⁻¹` for a
metric germ `g`, retaining the actual initialized geodesic ODE witness `(X, V)`. -/
def IsSourceMarkedExponential (g : MetricField) (χ ψ : Point → Point) : Prop :=
  AnalyticAt ℂ χ 0 ∧ AnalyticAt ℂ ψ 0 ∧ χ 0 = 0 ∧ ψ 0 = 0 ∧
  HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0 ∧
  (fun x => ψ (χ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x) ∧
  (fun x => χ (ψ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x) ∧
  ∃ (X V : Input Point → Point) (r : ℝ) (h : ℂ),
    0 < r ∧ h ≠ 0 ∧ h ∈ Metric.ball 0 r ∧
    (∀ x, χ x = X (((0 : Point), h⁻¹ • x), h)) ∧
    ∀ y ∈ Metric.ball (((0 : Point), (0 : Point)), (0 : ℂ)) r,
      X (y.1, 0) = 0 ∧ V (y.1, 0) = y.1.2 ∧
      HasDerivAt (fun t : ℂ => X (y.1, t)) (V y) y.2 ∧
      HasDerivAt (fun t : ℂ => V (y.1, t))
        (GenericAnalyticGeodesic.acceleration (fun _ : Point => g) y.1.1 (X y) (V y)) y.2

/-- Intrinsic contact-dual calibration of the translation generator `T` of a ray object `S` on
an atlas neighborhood `V` of the central sky `Q 0`: `Tcal i y = r i y • T i y` with holomorphic
nowhere-zero `r i` on `V i`, uniquely normalized by pairing with the soldering map `θ(v)` under
`H` to reproduce the contact Kodaira covector `skyKod φ α Q x v a b z i` for every reconstruction
frame of `S`. -/
def IsContactDualTranslation {ι : Type} (S : RayTuple ι)
    (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)) : Prop :=
  match S with
  | (U, O, φ, α, _, Q, G, H, I, Y, T) =>
    IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} ∧
    (∃ r : ι → (Fin 5 → ℂ) → ℂ,
      (∀ i, DifferentiableOn ℂ (r i) (V i)) ∧
      ∀ i, ∀ y ∈ V i, r i y ≠ 0 ∧ Tcal i y = r i y • T i y) ∧
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
      (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart O (Q x a b z) i → atlasCoord φ (Q x a b z) i ∈ V i →
        ∀ v : MPt,
          bundleForm (H i (atlasCoord φ (Q x a b z) i))
            (Tcal i (atlasCoord φ (Q x a b z) i))
            (∑ k, rayTheta A ξ x v k • E x k a b z i) =
          skyKod φ α Q x v a b z i

/-- A calibrated contact-affine chart transition `Φ : P81SourceComparison` between charts `i, i'`
of a ray object `S` equipped with contact-dual translation frame `(V, Tcal)`: `Φ.ray = φ i i'`,
`Φ.unit = c i i'`, and `Φ.shift` is the exact holomorphic shift in `G i i' Y = Y' + shift • Tcal'`. -/
def IsCalibratedChartTransition {ι : Type} (S : RayTuple ι)
    (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (i i' : ι) (Φ : P81SourceComparison) : Prop :=
  match S with
  | (_, O, φ, α, c, _, G, _, _, Y, _) =>
    Φ.IsContactAffine (α i) (α i') ∧
    AnalyticOnNhd ℂ Φ.affine Φ.affineSource ∧
    ∀ y ∈ Φ.ray.source,
      y ∈ O i i' ∧ y ∈ V i ∧ Φ.ray y ∈ V i' ∧
      Φ.ray y = φ i i' y ∧ Φ.unit y = c i i' y ∧
      (G i i' y).mulVec (Tcal i y) = (Φ.unit y)⁻¹ • Tcal i' (Φ.ray y) ∧
      (G i i' y).mulVec (Y i y) = Y i' (Φ.ray y) + Φ.shift y • Tcal i' (Φ.ray y)

/-- A Proposition 8.1 contact-affine chart comparison `A : P81SourceComparison` between two ray
objects `S₁, S₂` with contact-dual translation frames `(V₁, Tcal₁)`, `(V₂, Tcal₂)` along a ray
comparison `h` on charts `(i, j)`: `A` is holomorphic contact-affine (`IsContactAffine`), retains
the selected tractor section `I` and its quadratic norm, intertwines `(Y, Tcal)` via
`(B Tcal₁ = d⁻¹ Tcal₂, B Y₁ = Y₂ + u Tcal₂)`, and intertwines the canonical incidence affine
coordinates `τ₂ = d⁻¹ τ₁ + u` (`A.affine (y, τ₁) = (A.ray y, τ₂)`) for every reconstruction
frame near the mark. -/
def IsProp81ChartComparison {ι κ : Type} (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (h : RayHom ι κ) (i : ι) (j : κ) (A : P81SourceComparison) : Prop :=
  match S₁, S₂, h with
  | (_, O₁, φ₁, α₁, _, Q₁, G₁, H₁, I₁, Y₁, T₁),
    (_, O₂, φ₂, α₂, _, Q₂, G₂, H₂, I₂, Y₂, T₂),
    (ψ, V, V', f, _, B) =>
    A.IsContactAffine (α₁ i) (α₂ j) ∧
    AnalyticOnNhd ℂ A.affine A.affineSource ∧
    (∀ y ∈ A.ray.source,
      y ∈ V i ∧ y ∈ V₁ i ∧
      AtlasInChart O₂ (f (i, y)) j ∧
      A.ray y = atlasCoord φ₂ (f (i, y)) j ∧
      A.ray y ∈ V' j ∧ A.ray y ∈ V₂ j ∧
      (B i j y).mulVec (I₁ i y) = I₂ j (A.ray y) ∧
      bundleForm (H₁ i y) (I₁ i y) (I₁ i y) =
        bundleForm (H₂ j (A.ray y)) (I₂ j (A.ray y)) (I₂ j (A.ray y)) ∧
      (B i j y).mulVec (Tcal₁ i y) = (A.unit y)⁻¹ • Tcal₂ j (A.ray y) ∧
      (B i j y).mulVec (Y₁ i y) = Y₂ j (A.ray y) + A.shift y • Tcal₂ j (A.ray y)) ∧
    ∀ (E₁ : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A₁ : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
      (ιI₁ ξ₁ : MPt → (Fin 6 → ℂ)) (Hm₁ : MPt → Matrix (Fin 6) (Fin 6) ℂ)
      (E₂ : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ))
      (A₂ : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
      (ιI₂ ξ₂ : MPt → (Fin 6 → ℂ)) (Hm₂ : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁ E₁ A₁ ιI₁ ξ₁ Hm₁ x) →
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂ E₂ A₂ ιI₂ ξ₂ Hm₂ x) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasInChart O₁ (Q₁ x a b z) i →
        atlasCoord φ₁ (Q₁ x a b z) i ∈ A.ray.source →
        ∃ (a' b' : Bool) (z' : ℂ × ℂ),
          let y := atlasCoord φ₁ (Q₁ x a b z) i
          AtlasSame O₂ φ₂ (f (i, y)) (Q₂ (ψ x) a' b' z') ∧
          AtlasInChart O₂ (Q₂ (ψ x) a' b' z') j ∧
          ∀ τ₁ τ₂ : ℂ,
            (∑ k, ξ₁ x k • E₁ x k a b z i) = Y₁ i y + τ₁ • Tcal₁ i y →
            (∑ k, ξ₂ (ψ x) k • E₂ (ψ x) k a' b' z' j) = Y₂ j (A.ray y) + τ₂ • Tcal₂ j (A.ray y) →
            A.affine (y, τ₁) = (A.ray y, τ₂)

end ProjectiveTwistorEinsteinGerms.Cards

end
