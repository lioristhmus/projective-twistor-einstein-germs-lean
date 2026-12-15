module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_physical_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_base_pullback

/-!
# Section 8.3 Block RA Definitions: Moving Ray & Contact-Affine Physical Spin Arrows

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) for Theorem 8.3
(manuscript §8.3, L1641–1679) at the ray and contact-affine levels:

1. `scalePlaneGramMatrix` & `raySixFiberBasis`: the 2×2 scale-plane Gram matrix `[[-Λ/3, 1], [1, 0]]`
   of `(I, X)` with determinant `-1` for all `Λ : ℂ` (including `Λ = 0`, no division by `Λ`), and
   the 6-vector `(I, X, DX)` tractor-fiber basis of a reconstruction frame.
2. `IsCanonicalNormalChartOf` & `IsGeneralPhysicalSpinIsometry`: canonical normal chart/radial
   frame data `(hN, ρh, Eh, φh, ψh)` of an arbitrary marked Einstein germ `h`, and moving physical
   spin-isometries `(F, A)` from `g` to `h` retaining full `A ∈ SL_2 × SL_2`.
3. `IsRayPhysicalComparison` & `RayPhysicalComparisonGermEq`: independent moving physical ray
   comparisons `(h, A)` between arbitrary admitted ray objects `S₁ : RayTuple ι` and
   `S₂ : RayTuple κ`, sending `0 ↦ ψ 0` and mapping a neighborhood of `Q₁ 0` to a neighborhood of
   `Q₂ (ψ 0)` with explicit full spin lift `A ∈ SL_2 × SL_2` (retaining `(id, (-1, -1)) ≠ (id, 1)`).
4. `IsContactDualTranslationAt`, `IsMovingProp81ChartComparison`, `IsAffinePhysicalSpinArrow`, and
   `AffinePhysicalArrowGermEq`: moving contact-dual translation calibrations at `Q₂ (ψ 0)`,
   Proposition 8.1 contact-affine chart comparisons `(K, d, u)` along moving ray comparisons, and
   calibrated contact-affine physical spin arrows with their germ equivalence.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- The 2×2 scale-plane Gram matrix of `(I, X)` in the canonical 6D tractor fiber:
`[[H(I, I), H(I, X)], [H(X, I), H(X, X)]] = [[-Λ/3, 1], [1, 0]]`, whose determinant is `-1` for
every numerical `Λ : ℂ` (manuscript L1677, L1708). -/
def scalePlaneGramMatrix (Λ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-Λ / 3, 1], ![1, 0]]

/-- The 6 vectors `(I, X, DX(e_{(0,0)}), DX(e_{(0,1)}), DX(e_{(1,0)}), DX(e_{(1,1)}))` in the
canonical tractor fiber `Fin 6 → ℂ` of a reconstruction frame `(A, ιI, ξ)` at `x`. -/
def raySixFiberBasis (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ιI ξ : MPt → (Fin 6 → ℂ)) (x : MPt) : Fin 6 → (Fin 6 → ℂ) :=
  fun k =>
    match k with
    | ⟨0, _⟩ => ιI x
    | ⟨1, _⟩ => ξ x
    | ⟨2, _⟩ => rayTheta A ξ x (Pi.single ((0, 0) : Index) 1)
    | ⟨3, _⟩ => rayTheta A ξ x (Pi.single ((0, 1) : Index) 1)
    | ⟨4, _⟩ => rayTheta A ξ x (Pi.single ((1, 0) : Index) 1)
    | ⟨5, _⟩ => rayTheta A ξ x (Pi.single ((1, 1) : Index) 1)

/-- Canonical normal chart and radial frame data `(hN, ρh, Eh, φh, ψh)` for an arbitrary marked
Einstein germ `h` with scalar `Λ`: `φh : hN → h` and `ψh : h → hN` are mutually inverse fixed-mark
analytic isometries on `ball 0 ρh`. -/
def IsCanonicalNormalChartOf (Λ : ℂ) (h hN : MetricField) (ρh : ℝ)
    (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point) : Prop :=
  IsMarkedNormalEinsteinOn Λ hN ρh ∧
  IsRadialFrameOn hN ρh Eh ∧
  AnalyticAt ℂ φh 0 ∧ φh 0 = 0 ∧ HasFDerivAt φh (ContinuousLinearMap.id ℂ Point) 0 ∧
  AnalyticAt ℂ ψh 0 ∧ ψh 0 = 0 ∧ HasFDerivAt ψh (ContinuousLinearMap.id ℂ Point) 0 ∧
  (fun x => ψh (φh x)) =ᶠ[𝓝 (0 : Point)] id ∧
  (fun x => φh (ψh x)) =ᶠ[𝓝 (0 : Point)] id ∧
  ∀ x ∈ Metric.ball (0 : Point) ρh,
    AnalyticAt ℂ φh x ∧ AnalyticAt ℂ ψh (φh x) ∧ ψh (φh x) = x ∧
    ActualNonlinearMetricPullback.pullback φh h =ᶠ[𝓝 x] hN ∧
    ActualNonlinearMetricPullback.pullback ψh hN =ᶠ[𝓝 (φh x)] h

/-- Canonical normal chart `(hN, ρ, E, φ, ψ)` of `(S, g)` whose radius `ρ > 0` is admissible for
moving base pullbacks of the ray object `S`: every analytic `F` sending `0` into `φ (ball 0 ρ)`
with differential `Dφ(ψ(F 0)) E(ψ(F 0)) vectorMatrix A` pulls back `S` to an object of `𝔖_Λ`
recovering `pullback F g`. -/
def IsRayPullbackAdmissible {ι : Type} (Λ : ℂ) (S : RayTuple ι) (g hN : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point) : Prop :=
  IsCanonicalNormalChartOf Λ g hN ρ E φ ψ ∧
  ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
    AnalyticAt ℂ F 0 →
    ψ (F 0) ∈ Metric.ball (0 : Point) ρ →
    φ (ψ (F 0)) = F 0 →
    HasFDerivAt F
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
    IsRayObjectT Λ (rayBasePullback F S) ∧
    RayRecoversT (rayBasePullback F S) (ActualNonlinearMetricPullback.pullback F g)

/-- Short physical spin-isometry `(F, A)` from an arbitrary marked Einstein germ `g` to `h`
relative to a canonical normal chart `(ρh, Eh, φh, ψh)` of `h`, retaining the explicit full spin
lift `A ∈ SL_2 × SL_2`. -/
def IsGeneralPhysicalSpinIsometry (g h : MetricField) (ρh : ℝ)
    (Eh : Point → Matrix Index Index ℂ) (φh ψh : Point → Point)
    (F : Point → Point) (A : FullSpinGroup.Spin) : Prop :=
  AnalyticAt ℂ F 0 ∧
  ψh (F 0) ∈ Metric.ball (0 : Point) ρh ∧
  φh (ψh (F 0)) = F 0 ∧
  HasFDerivAt F
    (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φh (ψh (F 0)) * Eh (ψh (F 0))) *
      FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
  ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g

/-- Independent moving physical ray comparison `(h, A)` between arbitrary ray objects
`S₁ : RayTuple ι` and `S₂ : RayTuple κ`, relative to target normal-chart radial frame data
`(ρ₂, E₂, φ₂, ψ₂)`:
- `ψ` is analytic at `0`, sends `0` to `ψ 0` inside the normal chart ball `φ₂ (ball 0 ρ₂)`, with
  differential `Dψ(0) = Dφ₂(ψ₂(ψ 0)) ∘ E₂(ψ₂(ψ 0)) ∘ vectorAction A`;
- `(f, f')` is a biholomorphic contact germ between an atlas neighborhood `V` of the central sky
  `Q₁ 0` and an atlas neighborhood `V'` of the moved target sky `Q₂ (ψ 0)`;
- `f` maps nearby skies `Q₁ x` into `Q₂ (ψ x)` preserving the ordered rulings;
- `B` is a holomorphic tractor bundle isomorphism preserving `H`, `I`, and the affine line `(Y, T)`;
- the full spin lift `A ∈ SL_2 × SL_2` is retained explicitly as part of the arrow data. -/
def IsRayPhysicalComparison {ι κ : Type}
    (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h : RayHom ι κ) (A : FullSpinGroup.Spin) : Prop :=
  match S₁, S₂, h with
  | (U, O, φ, α, _, Q, G, H, I, Y, T),
    (U', O', φ', α', _, Q', G', H', I', Y', T'),
    (ψ, V, V', f, f', B) =>
    AnalyticAt ℂ ψ 0 ∧
    ψ₂ (ψ 0) ∈ Metric.ball (0 : Point) ρ₂ ∧
    φ₂ (ψ₂ (ψ 0)) = ψ 0 ∧
    HasFDerivAt ψ
      (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (ψ 0)) * E₂ (ψ₂ (ψ 0))) *
        FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
    IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} ∧
    IsAtlasNbhd U' O' φ' V' {q | ∃ a b z, q = Q' (ψ 0) a b z} ∧
    IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ V' f' ∧
    (∀ p q, AtlasMapsTo O φ O' φ' V f p q → AtlasMapsTo O' φ' O φ V' f' q p) ∧
    (∀ p q, AtlasMapsTo O' φ' O φ V' f' q p → AtlasMapsTo O φ O' φ' V f p q) ∧
    (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O' (f (i, y)) j →
      ∃ μ : ℂ, μ ≠ 0 ∧ ∀ w,
        α' j (atlasCoord φ' (f (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord φ' (f (i, y')) j) y w) = μ * α i y w) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo O φ O' φ' V f (Q x a b z)
        (Q' (ψ x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2))) ∧
    (∀ (i : ι) (j : κ) a b, DifferentiableOn ℂ (fun y => B i j y a b)
      {y | y ∈ V i ∧ AtlasInChart O' (f (i, y)) j}) ∧
    (∀ (i i₂ : ι) (j j₂ : κ) (y y₂ : Fin 5 → ℂ), y ∈ V i → y₂ ∈ V i₂ →
      AtlasSame O φ (i, y) (i₂, y₂) → AtlasInChart O' (f (i, y)) j →
      AtlasInChart O' (f (i₂, y₂)) j₂ →
      B i₂ j₂ y₂ * G i i₂ y = G' j j₂ (atlasCoord φ' (f (i, y)) j) * B i j y) ∧
    (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ), y ∈ V i → AtlasInChart O' (f (i, y)) j →
      let y' := atlasCoord φ' (f (i, y)) j
      (B i j y).transpose * H' j y' * B i j y = H i y ∧ (B i j y).det ≠ 0 ∧
      (B i j y).mulVec (I i y) = I' j y' ∧
      (∃ e : ℂ, e ≠ 0 ∧ (B i j y).mulVec (T i y) = e • T' j y') ∧
      (∃ t : ℂ, (B i j y).mulVec (Y i y) = Y' j y' + t • T' j y'))

/-- Germ equivalence of moving physical ray comparisons: the ray comparisons agree as germs along
the source central sky `Q₁ 0` (via `RayComparisonGermEqT`) AND the full spin lifts in `SL_2 × SL_2`
are literally equal, retaining `(id, (-1, -1)) ≠ (id, (1, 1))`. -/
def RayPhysicalComparisonGermEq {ι κ : Type} (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (p₁ p₂ : RayHom ι κ × FullSpinGroup.Spin) : Prop :=
  RayComparisonGermEqT S₁ S₂ p₁.1 p₂.1 ∧ p₁.2 = p₂.2

/-- The identity ray morphism on a ray tuple `S` over the full chart domains `U`. -/
def idRayHom {ι : Type} (S : RayTuple ι) : RayHom ι ι :=
  match S with
  | (U, _, _, _, _, _, G, _, _, _, _) =>
    (id, U, U, id, id, fun i j y => G i j y)

/-- Intrinsic contact-dual calibration of the translation generator `T` of a ray object `S` on an
atlas neighborhood `V` of the moved sky `Q x₀`. When `x₀ = 0` this coincides with
`IsContactDualTranslation`. -/
def IsContactDualTranslationAt {ι : Type} (S : RayTuple ι) (x₀ : MPt)
    (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)) : Prop :=
  match S with
  | (U, O, φ, α, _, Q, G, H, I, Y, T) =>
    IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q x₀ a b z} ∧
    (∃ r : ι → (Fin 5 → ℂ) → ℂ,
      (∀ i, DifferentiableOn ℂ (r i) (V i)) ∧
      ∀ i, ∀ y ∈ V i, r i y ≠ 0 ∧ Tcal i y = r i y • T i y) ∧
    ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
      (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 x₀, IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      ∀ᶠ x in 𝓝 x₀, ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart O (Q x a b z) i → atlasCoord φ (Q x a b z) i ∈ V i →
        ∀ v : MPt,
          bundleForm (H i (atlasCoord φ (Q x a b z) i))
            (Tcal i (atlasCoord φ (Q x a b z) i))
            (∑ k, rayTheta A ξ x v k • E x k a b z i) =
          skyKod φ α Q x v a b z i

/-- Moving Proposition 8.1 contact-affine chart comparison `C : P81SourceComparison` along a moving
ray comparison `h` from `S₁` (calibrated around `Q₁ 0`) to `S₂` (calibrated around `Q₂ (h.1 0)`):
`C` is holomorphic contact-affine (`IsContactAffine`), retains `I` and `H(I, I)`, intertwines
`(Y, Tcal)` via `(d⁻¹ Tcal₂, Y₂ + u Tcal₂)`, and intertwines the canonical incidence affine
coordinates `τ₂ = d⁻¹ τ₁ + u` near `0` (source) and `h.1 0` (target). -/
def IsMovingProp81ChartComparison {ι κ : Type} (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (h : RayHom ι κ) (i : ι) (j : κ) (C : P81SourceComparison) : Prop :=
  match S₁, S₂, h with
  | (_, O₁, φ₁, α₁, _, Q₁, G₁, H₁, I₁, Y₁, T₁),
    (_, O₂, φ₂, α₂, _, Q₂, G₂, H₂, I₂, Y₂, T₂),
    (ψ, V, V', f, _, B) =>
    C.IsContactAffine (α₁ i) (α₂ j) ∧
    AnalyticOnNhd ℂ C.affine C.affineSource ∧
    (∀ y ∈ C.ray.source,
      y ∈ V i ∧ y ∈ V₁ i ∧
      AtlasInChart O₂ (f (i, y)) j ∧
      C.ray y = atlasCoord φ₂ (f (i, y)) j ∧
      C.ray y ∈ V' j ∧ C.ray y ∈ V₂ j ∧
      (B i j y).mulVec (I₁ i y) = I₂ j (C.ray y) ∧
      bundleForm (H₁ i y) (I₁ i y) (I₁ i y) =
        bundleForm (H₂ j (C.ray y)) (I₂ j (C.ray y)) (I₂ j (C.ray y)) ∧
      (B i j y).mulVec (Tcal₁ i y) = (C.unit y)⁻¹ • Tcal₂ j (C.ray y) ∧
      (B i j y).mulVec (Y₁ i y) = Y₂ j (C.ray y) + C.shift y • Tcal₂ j (C.ray y)) ∧
    ∀ (E₁ : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A₁ : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
      (ιI₁ ξ₁ : MPt → (Fin 6 → ℂ)) (Hm₁ : MPt → Matrix (Fin 6) (Fin 6) ℂ)
      (E₂ : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ))
      (A₂ : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
      (ιI₂ ξ₂ : MPt → (Fin 6 → ℂ)) (Hm₂ : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁ E₁ A₁ ιI₁ ξ₁ Hm₁ x) →
      (∀ᶠ x in 𝓝 (ψ 0), IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂ E₂ A₂ ιI₂ ξ₂ Hm₂ x) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
        AtlasInChart O₁ (Q₁ x a b z) i →
        atlasCoord φ₁ (Q₁ x a b z) i ∈ C.ray.source →
        ∃ (a' b' : Bool) (z' : ℂ × ℂ),
          let y := atlasCoord φ₁ (Q₁ x a b z) i
          AtlasSame O₂ φ₂ (f (i, y)) (Q₂ (ψ x) a' b' z') ∧
          AtlasInChart O₂ (Q₂ (ψ x) a' b' z') j ∧
          ∀ τ₁ τ₂ : ℂ,
            (∑ k, ξ₁ x k • E₁ x k a b z i) = Y₁ i y + τ₁ • Tcal₁ i y →
            (∑ k, ξ₂ (ψ x) k • E₂ (ψ x) k a' b' z' j) = Y₂ j (C.ray y) + τ₂ • Tcal₂ j (C.ray y) →
            C.affine (y, τ₁) = (C.ray y, τ₂)

/-- Data of a calibrated contact-affine physical spin arrow from `S₁` to `S₂`: a moving ray
comparison `h`, explicit full spin lift `A ∈ SL_2 × SL_2`, calibrated contact-dual translation
frames `(V₁, Tcal₁)` around `Q₁ 0` and `(V₂, Tcal₂)` around `Q₂ (h.1 0)`, and chartwise
Proposition 8.1 contact-affine comparisons `chartAff` covering every central-sky chart pair. -/
structure AffinePhysicalArrowData (ι κ : Type) where
  rayHom : RayHom ι κ
  spin : FullSpinGroup.Spin
  V₁ : ι → Set (Fin 5 → ℂ)
  Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)
  V₂ : κ → Set (Fin 5 → ℂ)
  Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)
  chartAff : Bool → Bool → (ℂ × ℂ) → ι → κ → P81SourceComparison

/-- Predicate that `D : AffinePhysicalArrowData ι κ` is a valid moving contact-affine physical
spin arrow from `S₁` to `S₂` relative to `(ρ₂, E₂, φ₂, ψ₂)`. -/
def IsAffinePhysicalSpinArrow {ι κ : Type}
    (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (D : AffinePhysicalArrowData ι κ) : Prop :=
  IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ D.rayHom D.spin ∧
  IsContactDualTranslation S₁ D.V₁ D.Tcal₁ ∧
  IsContactDualTranslationAt S₂ (D.rayHom.1 0) D.V₂ D.Tcal₂ ∧
  match S₁, S₂, D.rayHom with
  | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _),
    (_, O₂, φ₂', _, _, _, _, _, _, _, _),
    (_, V, V', f, _, _) =>
    (∀ (a b : Bool) (z₀ : ℂ × ℂ), ∃ (i : ι) (j : κ),
      AtlasInChart O₁ (Q₁ 0 a b z₀) i ∧
      let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
      y₀ ∈ V i ∧ y₀ ∈ D.V₁ i ∧
      AtlasInChart O₂ (f (i, y₀)) j ∧
      atlasCoord φ₂' (f (i, y₀)) j ∈ V' j ∧
      atlasCoord φ₂' (f (i, y₀)) j ∈ D.V₂ j) ∧
    ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
      AtlasInChart O₁ (Q₁ 0 a b z₀) i →
      let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
      let C := D.chartAff a b z₀ i j
      (y₀ ∈ V i → y₀ ∈ D.V₁ i →
        AtlasInChart O₂ (f (i, y₀)) j →
        atlasCoord φ₂' (f (i, y₀)) j ∈ V' j →
        atlasCoord φ₂' (f (i, y₀)) j ∈ D.V₂ j →
        y₀ ∈ C.ray.source) ∧
      (y₀ ∈ C.ray.source →
        IsMovingProp81ChartComparison S₁ S₂ D.V₁ D.Tcal₁ D.V₂ D.Tcal₂ D.rayHom i j C)

/-- Germ equivalence of calibrated contact-affine physical spin arrows: the underlying moving ray
comparisons and full spin lifts agree as germs (`RayPhysicalComparisonGermEq`), AND at every common
central-sky chart representative `(a, b, z₀, i, j)`, the contact-affine triples `(K, d, u)` and
affine maps `C.affine` agree on an open neighborhood `U` (resp. `U ×ˢ Set.univ`). -/
def AffinePhysicalArrowGermEq {ι κ : Type} (S₁ : RayTuple ι) (S₂ : RayTuple κ)
    (D₁ D₂ : AffinePhysicalArrowData ι κ) : Prop :=
  RayPhysicalComparisonGermEq S₁ S₂ (D₁.rayHom, D₁.spin) (D₂.rayHom, D₂.spin) ∧
  match S₁ with
  | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
    ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
      AtlasInChart O₁ (Q₁ 0 a b z₀) i →
      let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i
      let C₁ := D₁.chartAff a b z₀ i j
      let C₂ := D₂.chartAff a b z₀ i j
      y₀ ∈ C₁.ray.source → y₀ ∈ C₂.ray.source →
      ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
        U ⊆ C₁.ray.source ∧ U ⊆ C₂.ray.source ∧
        Set.EqOn C₁.ray C₂.ray U ∧
        Set.EqOn C₁.unit C₂.unit U ∧
        Set.EqOn C₁.shift C₂.shift U ∧
        Set.EqOn C₁.affine C₂.affine (U ×ˢ Set.univ)

end ProjectiveTwistorEinsteinGerms.Cards

end
