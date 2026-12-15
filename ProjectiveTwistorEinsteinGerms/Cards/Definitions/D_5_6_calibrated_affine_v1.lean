module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_normal_prolongation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_ray_affine_reality_v1

/-!
# Definition 5.6: Independent Calibrated Affine Domain `ℭ_Λ` (`D_5_6_calibrated_affine_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) formalizing the
independent calibrated affine category `ℭ_Λ` of Definition 5.6 and Appendices D.7–D.9
(the v1.1 manuscript, L1095–1124, L3351–3544) without inputting
a metric or a rank-6 tractor bundle:

1. **Scalar Schwarzian and root-free fractional-linear projective jet formula (Appendix D.8):**
   - `scalarSchwarzian`: `{f, u} = f''' / f' - (3/2) (f'' / f')²`;
   - `p57ProjectiveJet`, `p57ProjectiveJetMatrix`, `p57ProjectiveJetInv`:
     `τ(w) = τ₀ + v₀ w / (1 - d₀ w)` with matrix `[[v₀ - τ₀ d₀, τ₀], [-d₀, 1]]` of determinant `v₀`
     and inverse `w = (τ - τ₀) / (v₀ + d₀ (τ - τ₀))`, working even when `d₀ = 0` or nilpotent;
   - `IsProjectiveAffineExtension`: fiberwise projective isomorphism `J̄ : ℙ(ℰ_J^*) → Ā` extending
     `j_A ∘ ι⁻¹`.
2. **Independent Calibrated Affine Objects (`CalibratedAffineTuple ι`, `IsCalibratedAffineObject Λ C`,
   `CalibratedAffineRecovers C g`):**
   - Regular contact atlas `(U, O, phi, alpha, c)` with complete 4D compact Legendrian quadric
     family `Q` (`IsSkyIncidence`), ordered rulings and original marking at `0`;
   - Affine-line torsor `A → Z` with translation identification `T(A) = 𝓛⁻¹` (`IsCalibratedAffineTorsor`),
     presented on overlaps by holomorphic shifts `a i j` obeying `(phi i j z, (c i j z)⁻¹ τ + a i j z)`
     and `a i k z = a j k (phi i j z) + (c j k (phi i j z))⁻¹ * a i j z`;
   - Unique lifted skies `j_A : F → A` (`tau`, `IsCalibratedAffineSkyLift`) with trivial lifted normal
     bundle `𝒪_Q⁴` (invertible vertical derivative `Θ = d_q j_A ≠ 0`);
   - Optical root pair `β(s²) = beta0 * s²` with nonzero central marked value `e0` (`beta0 * e0² = 1`),
     projective extension `IsCalibratedAffineProjectiveExt`, and Proposition 5.4 finite-jet numerical
     invariant equal to `Λ : ℂ` (for ALL `Λ : ℂ`, including `Λ = 0`).
3. **Comparisons, Physical Full-Spin Arrows, and Antiholomorphic Conjugation:**
   - `CalibratedAffineHom ι κ`, `IsCalibratedAffineComparison`, `CalibratedAffineComparisonGermEq`,
     `CalibratedAffineComparable`, `idCalibratedAffineHom`, `calibratedAffineBasePullback`;
   - `IsCalibratedAffinePhysicalArrow`, `CalibratedAffinePhysicalArrowGermEq` (retaining full
     `A ∈ SL_2 × SL_2`, matching `D_8_3_ray_affine_physical_hom_v1`);
   - `conjCalibratedAffineTuple`, `conjCalibratedAffineHom`, `IsCalibratedAffineRealityInvolution`
     (matching `D_8_4_ray_affine_reality_v1`), ready for downstream Theorem H.4 (`𝔒_Λ ≃ ℭ_Λ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-! ### 1. Scalar Schwarzian and Root-Free Projective Jet Formula (Appendix D.8) -/

/-- The classical scalar Schwarzian derivative `{f, u} = f'''/f' - (3/2) (f''/f')²`
(`eq:gg-affine-schwarzian`, manuscript L3449). -/
def scalarSchwarzian (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  iteratedDeriv 3 f u / deriv f u - (3 / 2 : ℂ) * (iteratedDeriv 2 f u / deriv f u) ^ 2

/-- Root-free fractional-linear projective jet formula `τ(w) = τ₀ + v₀ w / (1 - d₀ w)`
(`eq:gg-affine-projective-jet-formula`, manuscript L3456). Works uniformly when `d₀ = 0`. -/
def p57ProjectiveJet (tau0 v0 d0 w : ℂ) : ℂ :=
  tau0 + v0 * w / (1 - d0 * w)

/-- The 2×2 projective matrix `[[v₀ - τ₀ d₀, τ₀], [-d₀, 1]]` of determinant `v₀` over any
commutative ring `R` (including finite Artin algebras where `d₀` may be zero or nilpotent;
`eq:gg-affine-projective-jet-formula`, manuscript L3457–3461). -/
def p57ProjectiveJetMatrix {R : Type} [CommRing R] (tau0 v0 d0 : R) : P57Matrix R :=
  !![v0 - tau0 * d0, tau0; -d0, 1]

/-- Root-free inverse fractional-linear formula `w = (τ - τ₀) / (v₀ + d₀ (τ - τ₀))`
(manuscript L3463). -/
def p57ProjectiveJetInv (tau0 v0 d0 tau : ℂ) : ℂ :=
  (tau - tau0) / (v0 + d0 * (tau - tau0))

/-- Fiberwise projective extension predicate along a ray at `u0`: `τ` extends `j_A ∘ ι⁻¹`
to a fiberwise projective isomorphism `J̄ : ℙ(ℰ_J^*) → Ā` via the root-free fractional-linear
jet law `τ(u) = τ₀ + v₀ (w(u) - w(u₀)) / (1 - d₀ (w(u) - w(u₀)))` with unit `v₀ ≠ 0`. -/
def IsProjectiveAffineExtension (tau w : ℂ → ℂ) (u0 : ℂ) : Prop :=
  ∃ tau0 v0 d0 : ℂ, v0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 u0,
      1 - d0 * (w u - w u0) ≠ 0 ∧ tau u = p57ProjectiveJet tau0 v0 d0 (w u - w u0)

/-! ### 2. Independent Calibrated Affine Objects (`ℭ_Λ`, Definition 5.6) -/

/-- Data tuple of an independent calibrated affine object of `ℭ_Λ` with chart index type `ι`
(Definition 5.6, L1095–1108): contact atlas `(U, O, phi, alpha, c)`, derived complete 4D sky
family `Q`, affine-line torsor overlap shifts `a`, lifted sky affine coordinates `tau` (`j_A`),
and marked optical root parameters `(e0, beta0)` fixing `b(o) = β(e₀²)`.
No metric and no rank-6 tractor bundle are included. -/
structure CalibratedAffineTuple (ι : Type) where
  U : ι → Set (Fin 5 → ℂ)
  O : ι → ι → Set (Fin 5 → ℂ)
  phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)
  alpha : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)
  c : ι → ι → (Fin 5 → ℂ) → ℂ
  Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)
  a : ι → ι → (Fin 5 → ℂ) → ℂ
  tau : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ
  e0 : ℂ
  beta0 : ℂ

/-- Holomorphic affine-line torsor `A → Z` with specified translation identification `T(A) = 𝓛⁻¹`:
overlap shifts `a i j` are holomorphic on `O i j`, vanish on diagonals, and obey the exact
translation cocycle `a i k z = a j k (phi i j z) + (c j k (phi i j z))⁻¹ * a i j z`
(`eq:gg-affine-local-law`, `eq:gg-affine-translation-cocycle`). -/
def IsCalibratedAffineTorsor {ι : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (c a : ι → ι → (Fin 5 → ℂ) → ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (a i j) (O i j)) ∧
  (∀ i, ∀ z ∈ U i, a i i z = 0) ∧
  (∀ i j k, ∀ z ∈ O i j, phi i j z ∈ O j k →
    a i k z = a j k (phi i j z) + (c j k (phi i j z))⁻¹ * a i j z)

/-- Holomorphic lifted compact sky family `j_A : F → A` (`tau`) matching the affine torsor
transitions on overlaps, with trivial lifted normal bundle `N_{\widehat Q/A} = 𝒪_Q^4`
(equivalently invertible vertical derivative `Θ = d_q j_A ≠ 0` along `ker dq`,
`eq:gg-affine-vertical-derivative`, manuscript L3427–3433). -/
def IsCalibratedAffineSkyLift {ι : Type}
    (O : ι → ι → Set (Fin 5 → ℂ))
    (phi : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (a : ι → ι → (Fin 5 → ℂ) → ℂ)
    (tau : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : MPt),
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x ab1 ab2 z) i →
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => tau y.1 ab1 ab2 y.2 i) (x, z)) ∧
    (∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
      AtlasInChart O (Q x false b z) i → AtlasInChart O (Q x true b (z.1⁻¹, z.2)) i →
      tau x false b z i = tau x true b (z.1⁻¹, z.2) i) ∧
    (∀ (ab1 : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
      AtlasInChart O (Q x ab1 false z) i → AtlasInChart O (Q x ab1 true (z.1, z.2⁻¹)) i →
      tau x ab1 false z i = tau x ab1 true (z.1, z.2⁻¹) i) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
      AtlasInChart O (Q x ab1 ab2 z) i → AtlasInChart O (Q x ab1 ab2 z) j →
      let y := atlasCoord phi (Q x ab1 ab2 z) i
      tau x ab1 ab2 z j = (c i j y)⁻¹ * tau x ab1 ab2 z i + a i j y) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord phi (Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
        (v, w) ≠ 0 →
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) ≠ 0)

/-- Chart-independent vertical-derivative / contact-Kodaira pairing `Θ(v, w) · skyKod(u)`
derived purely from `(phi, alpha, Q, tau)` (no input metric or tractor bundle). -/
def affineVerticalPairing {ι : Type} (C : CalibratedAffineTuple ι)
    (x : MPt) (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι)
    (v : MPt) (w : ℂ × ℂ) (u : MPt) : ℂ :=
  fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z) (v, w) *
    skyKod C.phi C.alpha C.Q x u ab1 ab2 z i

/-- `g` is the metric germ intrinsically derived from the calibrated affine object `C` via the
chart-independent pairing `g_x(v, u) = Θ(v, w) · skyKod_x(u)` on `ker dq` (analogous to
`RayRecoversT S g`; `g` is derived, not an input of `C`). -/
def CalibratedAffineRecovers {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField) : Prop :=
  (∀ p q : Index, AnalyticAt ℂ (fun x => g x p q) 0) ∧
  ∀ᶠ x in 𝓝 (0 : MPt),
    (∀ p q : Index, g x p q = g x q p) ∧
    (g x).det ≠ 0 ∧
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
        ∀ u : MPt, metricPair (g x) v u = affineVerticalPairing C x ab1 ab2 z i v w u

/-- The independent projective extension condition of Definition 5.6 (`eq:gg-independent-projective-extension`,
Appendix D.8 L3446–3463): along every short `q`-fiber ray carrying a regular tangent-sky graph
`Sgr` passing through a neighborhood `W` of the mark, `tau` obeys `{τ, u} = 2 κ_u` and extends
via the root-free fractional-linear projective isomorphism `J̄ : ℙ(ℰ_J^*) → Ā` for every
normalized optical solution pair `(y₁, y₂)` of `y'' + κ_u y = 0`. -/
def IsCalibratedAffineProjectiveExt {ι : Type} (C : CalibratedAffineTuple ι) : Prop :=
  ∃ W ∈ 𝓝 (0 : MPt),
    ∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
      (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
      IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr →
      let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
      let kappa : ℂ → ℂ := opticalPotential Sgr
      ∀ u0 ∈ D, gamma u0 ∈ W →
        AnalyticAt ℂ tauRay u0 ∧ deriv tauRay u0 ≠ 0 ∧
        scalarSchwarzian tauRay u0 = 2 * kappa u0 ∧
        ∀ y1 y2 : ℂ → ℂ,
          IsRayOpticalSolution kappa D y1 → IsRayOpticalSolution kappa D y2 →
          y1 u0 ≠ 0 → y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0 ≠ 0 →
          IsProjectiveAffineExtension tauRay (fun u => y2 u / y1 u) u0

/-- Independent admission predicate for an object `C : CalibratedAffineTuple ι` of `ℭ_Λ`
(Definition 5.6, manuscript L1095–1108, for ALL `Λ : ℂ` including `Λ = 0`):
1. Regular contact atlas and complete 4D compact Legendrian quadric family (`IsSkyIncidence`);
2. Ordered rulings and original marking on the central sky `Q 0` (`rayKodModel`);
3. Holomorphic affine-line torsor `A → Z` with `T(A) = 𝓛⁻¹` (`IsCalibratedAffineTorsor`);
4. Holomorphic lifted compact skies `j_A : F → A` with trivial lifted normal bundle `𝒪_Q⁴`
   (`IsCalibratedAffineSkyLift`);
5. Optical root pair `β(s²) = beta0 * s²` with nonzero central marked value `e0` (`beta0 * e0² = 1`)
   and central isometric marking `Θ · skyKod = η` at `0`;
6. Fiberwise projective extension `J̄ : ℙ(ℰ_J^*) → Ā` (`IsCalibratedAffineProjectiveExt`);
7. Proposition 5.4 finite-jet numerical invariant equal to `Λ` at the mark. -/
def IsCalibratedAffineObject {ι : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) : Prop :=
  IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q ∧
  (∀ (b : Bool) (z2 : ℂ), ∃ pi : Fin 2 → ℂ, pi ≠ 0 ∧
    ∀ (ab1 : Bool) (z1 : ℂ) (j : ι), AtlasInChart C.O (C.Q 0 ab1 b (z1, z2)) j →
      ∃ lam : Fin 2 → ℂ, ∀ v : MPt,
        skyKod C.phi C.alpha C.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v) ∧
  (∀ (ab1 : Bool) (z1 : ℂ), ∃ lam : Fin 2 → ℂ, lam ≠ 0 ∧
    ∀ (b : Bool) (z2 : ℂ) (j : ι), AtlasInChart C.O (C.Q 0 ab1 b (z1, z2)) j →
      ∃ pi : Fin 2 → ℂ, ∀ v : MPt,
        skyKod C.phi C.alpha C.Q 0 v ab1 b (z1, z2) j = rayKodModel lam pi v) ∧
  IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a ∧
  IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau ∧
  C.e0 ≠ 0 ∧ C.beta0 ≠ 0 ∧ C.beta0 * C.e0 ^ 2 = 1 ∧
  (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
    ∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
      ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u) ∧
  IsCalibratedAffineProjectiveExt C ∧
  ∀ g : MetricField, CalibratedAffineRecovers C g →
    normalProlongationLambda g (fun _ => 1) 0 = Λ

/-! ### 3. Calibrated Affine Comparisons, Pullbacks, Physical Spin Arrows, and Reality -/

/-- Pull back the base parameter of a calibrated affine tuple `C` along a base map `F : MPt → MPt`,
keeping the contact atlas, affine torsor, and marked root parameters unchanged (analogous to
`rayBasePullback`). -/
def calibratedAffineBasePullback {ι : Type} (F : MPt → MPt) (C : CalibratedAffineTuple ι) :
    CalibratedAffineTuple ι where
  U := C.U
  O := C.O
  phi := C.phi
  alpha := C.alpha
  c := C.c
  Q := fun x => C.Q (F x)
  a := C.a
  tau := fun x => C.tau (F x)
  e0 := C.e0
  beta0 := C.beta0

/-- Data of a calibrated affine comparison `h : C₁ → C₂` between objects of `ℭ_Λ`:
base map germ `base`, contact biholomorphism `(Vsrc, Vtgt, f, fInv)`, contact pullback
multiplier `unit`, and calibrated affine fiber shift `shift` (`τ₂ = unit⁻¹ τ₁ + shift`,
matching `P81SourceComparison` on each chart pair `(i, j)`). -/
structure CalibratedAffineHom (ι κ : Type) where
  base : MPt → MPt
  Vsrc : ι → Set (Fin 5 → ℂ)
  Vtgt : κ → Set (Fin 5 → ℂ)
  f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)
  fInv : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)
  unit : ι → κ → (Fin 5 → ℂ) → ℂ
  shift : ι → κ → (Fin 5 → ℂ) → ℂ

/-- The identity calibrated affine comparison on `C` over its full chart domains `C.U`,
with chartwise transition `(c, a)`. -/
def idCalibratedAffineHom {ι : Type} (C : CalibratedAffineTuple ι) : CalibratedAffineHom ι ι where
  base := id
  Vsrc := C.U
  Vtgt := C.U
  f := id
  fInv := id
  unit := C.c
  shift := C.a

/-- Fixed-mark calibrated affine comparison predicate (`IsCalibratedAffineComparison C1 C2 h`),
directly matching `IsRayComparison` and `IsProp81ChartComparison` without requiring any rank-6
tractor bundle. -/
def IsCalibratedAffineComparison {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) : Prop :=
  AnalyticAt ℂ h.base 0 ∧ h.base 0 = 0 ∧ HasFDerivAt h.base (ContinuousLinearMap.id ℂ MPt) 0 ∧
  IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} ∧
  IsAtlasNbhd C2.U C2.O C2.phi h.Vtgt {q | ∃ ab1 ab2 z, q = C2.Q 0 ab1 ab2 z} ∧
  IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f ∧
  IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv ∧
  (∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q →
    AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p) ∧
  (∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p →
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q) ∧
  (∀ (i : ι) (j : κ),
    DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧
    DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j}) ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
    h.unit i j y ≠ 0 ∧
    ∀ w : Fin 5 → ℂ,
      C2.alpha j (atlasCoord C2.phi (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord C2.phi (h.f (i, y')) j) y w) =
      h.unit i j y * C1.alpha i y w) ∧
  (∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ),
    y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
    AtlasSame C1.O C1.phi (i, y) (i2, y2) →
    AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
    let y' := atlasCoord C2.phi (h.f (i, y)) j
    h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * h.unit i j y ∧
    (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 =
      (C2.c j j2 y')⁻¹ * h.shift i j y + C2.a j j2 y') ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    let a' := (r1 ab1 z.1).1
    let b' := (r2 ab2 z.2).1
    let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f
      (C1.Q x ab1 ab2 z) (C2.Q (h.base x) a' b' z') ∧
    ∀ (i : ι) (j : κ), AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
      let y := atlasCoord C1.phi (C1.Q x ab1 ab2 z) i
      y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
      AtlasInChart C2.O (C2.Q (h.base x) a' b' z') j →
      C2.tau (h.base x) a' b' z' j = (h.unit i j y)⁻¹ * C1.tau x ab1 ab2 z i + h.shift i j y)

/-- Two calibrated affine objects are comparable at the fixed mark (`≃` in `ℭ_Λ`). -/
def CalibratedAffineComparable {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ) : Prop :=
  ∃ h : CalibratedAffineHom ι κ, IsCalibratedAffineComparison C1 C2 h

/-- Germ equivalence of calibrated affine comparisons `h1, h2 : C1 → C2` along the central sky
`C1.Q 0` (representative-independent across charts, matching `RayComparisonGermEq`). -/
def CalibratedAffineComparisonGermEq {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (h1 h2 : CalibratedAffineHom ι κ) : Prop :=
  h1.base =ᶠ[𝓝 (0 : MPt)] h2.base ∧
  ∃ W : ι → Set (Fin 5 → ℂ),
    IsAtlasNbhd C1.U C1.O C1.phi W {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} ∧
    (∀ p : ι × (Fin 5 → ℂ), AtlasIn C1.O C1.phi W p →
      AtlasIn C1.O C1.phi h1.Vsrc p ∧ AtlasIn C1.O C1.phi h2.Vsrc p) ∧
    (∀ (p : ι × (Fin 5 → ℂ)) (q : κ × (Fin 5 → ℂ)), AtlasIn C1.O C1.phi W p →
      (AtlasMapsTo C1.O C1.phi C2.O C2.phi h1.Vsrc h1.f p q ↔
        AtlasMapsTo C1.O C1.phi C2.O C2.phi h2.Vsrc h2.f p q)) ∧
    (∀ (i i2 : ι) (j : κ) (y y2 : Fin 5 → ℂ),
      y ∈ h1.Vsrc i → y2 ∈ h2.Vsrc i2 →
      AtlasIn C1.O C1.phi W (i, y) → AtlasSame C1.O C1.phi (i, y) (i2, y2) →
      AtlasInChart C2.O (h1.f (i, y)) j → AtlasInChart C2.O (h2.f (i2, y2)) j →
      h2.unit i2 j y2 * C1.c i i2 y = h1.unit i j y ∧
      (h2.unit i2 j y2)⁻¹ * C1.a i i2 y + h2.shift i2 j y2 = h1.shift i j y)

/-- Agreement of a calibrated affine comparison `h` with a Proposition 8.1 contact-affine chart
comparison `A : P81SourceComparison` on chart pair `(i, j)`. -/
def CalibratedAffineMatchesP81 {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) (A : P81SourceComparison) : Prop :=
  A.IsContactAffine (C1.alpha i) (C2.alpha j) ∧
  AnalyticOnNhd ℂ A.affine A.affineSource ∧
  ∀ y ∈ A.ray.source,
    y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j ∧
    A.ray y = atlasCoord C2.phi (h.f (i, y)) j ∧
    A.unit y = h.unit i j y ∧ A.shift y = h.shift i j y

/-- Moving physical full-spin arrow `(h, A)` between calibrated affine objects `C1, C2 ∈ ℭ_Λ`
relative to target normal-chart radial frame data `(rho2, E2, phi2, psi2)`, retaining the
explicit full spin lift `A ∈ SL_2 × SL_2` (matching `IsRayPhysicalComparison` in
`D_8_3_ray_affine_physical_hom_v1`). -/
def IsCalibratedAffinePhysicalArrow {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) : Prop :=
  AnalyticAt ℂ h.base 0 ∧
  psi2 (h.base 0) ∈ Metric.ball (0 : Point) rho2 ∧
  phi2 (psi2 (h.base 0)) = h.base 0 ∧
  HasFDerivAt h.base
    (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian phi2 (psi2 (h.base 0)) *
      E2 (psi2 (h.base 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 ∧
  IsAtlasNbhd C1.U C1.O C1.phi h.Vsrc {p | ∃ ab1 ab2 z, p = C1.Q 0 ab1 ab2 z} ∧
  IsAtlasNbhd C2.U C2.O C2.phi h.Vtgt {q | ∃ ab1 ab2 z, q = C2.Q (h.base 0) ab1 ab2 z} ∧
  IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f ∧
  IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv ∧
  (∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q →
    AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p) ∧
  (∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p →
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q) ∧
  (∀ (i : ι) (j : κ),
    DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧
    DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j}) ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
    h.unit i j y ≠ 0 ∧
    ∀ w : Fin 5 → ℂ,
      C2.alpha j (atlasCoord C2.phi (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord C2.phi (h.f (i, y')) j) y w) =
      h.unit i j y * C1.alpha i y w) ∧
  (∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ),
    y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
    AtlasSame C1.O C1.phi (i, y) (i2, y2) →
    AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
    let y' := atlasCoord C2.phi (h.f (i, y)) j
    h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * h.unit i j y ∧
    (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 =
      (C2.c j j2 y')⁻¹ * h.shift i j y + C2.a j j2 y') ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
    let a' := (r1 ab1 z.1).1
    let b' := (r2 ab2 z.2).1
    let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f
      (C1.Q x ab1 ab2 z) (C2.Q (h.base x) a' b' z') ∧
    ∀ (i : ι) (j : κ), AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
      let y := atlasCoord C1.phi (C1.Q x ab1 ab2 z) i
      y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
      AtlasInChart C2.O (C2.Q (h.base x) a' b' z') j →
      C2.tau (h.base x) a' b' z' j = (h.unit i j y)⁻¹ * C1.tau x ab1 ab2 z i + h.shift i j y)

/-- Germ equivalence of moving calibrated affine physical full-spin arrows: the underlying
comparisons agree as germs along `C1.Q 0` AND the full spin lifts in `SL_2 × SL_2` are equal,
retaining `(id, (-1, -1)) ≠ (id, (1, 1))`. -/
def CalibratedAffinePhysicalArrowGermEq {ι κ : Type}
    (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ)
    (p1 p2 : CalibratedAffineHom ι κ × FullSpinGroup.Spin) : Prop :=
  CalibratedAffineComparisonGermEq C1 C2 p1.1 p2.1 ∧ p1.2 = p2.2

/-- Antiholomorphic conjugate calibrated affine tuple `conjCalibratedAffineTuple C`, matching
`conjRayTuple` and `conjP81Comparison` in `D_8_4_ray_affine_reality_v1`: conjugates the contact
atlas, affine shifts, lifted skies (swapping the two `ℙ¹` rulings and pulling back by `σ`),
and marked root parameters. Strictly involutive. -/
def conjCalibratedAffineTuple {ι : Type} (C : CalibratedAffineTuple ι) :
    CalibratedAffineTuple ι where
  U := conjAtlasSets C.U
  O := fun i j => conjVec ⁻¹' C.O i j
  phi := fun i j y => conjVec (C.phi i j (conjVec y))
  alpha := fun i y => conjCLM (C.alpha i (conjVec y))
  c := fun i j y => star (C.c i j (conjVec y))
  Q := fun x ab1 ab2 z => conjAtlasPt (C.Q (LorentzWavePair.sigma x) ab2 ab1 (conjAngular z))
  a := fun i j y => star (C.a i j (conjVec y))
  tau := fun x ab1 ab2 z i => star (C.tau (LorentzWavePair.sigma x) ab2 ab1 (conjAngular z) i)
  e0 := star C.e0
  beta0 := star C.beta0

/-- Antiholomorphic conjugate calibrated affine comparison `conjCalibratedAffineHom h`, matching
`conjRayHom` and `conjP81Comparison` in `D_8_4_ray_affine_reality_v1`. Strictly involutive. -/
def conjCalibratedAffineHom {ι κ : Type} (h : CalibratedAffineHom ι κ) :
    CalibratedAffineHom ι κ where
  base := conjBaseMap h.base
  Vsrc := conjAtlasSets h.Vsrc
  Vtgt := conjAtlasSets h.Vtgt
  f := fun p => conjAtlasPt (h.f (conjAtlasPt p))
  fInv := fun q => conjAtlasPt (h.fInv (conjAtlasPt q))
  unit := fun i j y => star (h.unit i j (conjVec y))
  shift := fun i j y => star (h.shift i j (conjVec y))

/-- Involutive Lorentzian reality comparison on a calibrated affine object `C ∈ ℭ_Λ`
(matching `IsRayRealityInvolution` in `D_8_4_ray_affine_reality_v1`). -/
def IsCalibratedAffineRealityInvolution {ι : Type}
    (C : CalibratedAffineTuple ι) (J : CalibratedAffineHom ι ι) : Prop :=
  IsCalibratedAffineComparison C (conjCalibratedAffineTuple C) J ∧
  IsCalibratedAffineComparison (conjCalibratedAffineTuple C) C (conjCalibratedAffineHom J) ∧
  (fun x => (conjCalibratedAffineHom J).base (J.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
  (fun x => J.base ((conjCalibratedAffineHom J).base x)) =ᶠ[𝓝 (0 : MPt)] id

end ProjectiveTwistorEinsteinGerms.Cards

end
