module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_i_2_projective_infinity_structure_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_metric_screen_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_physical_affine_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Convex.Basic

/-!
# Appendix J.2–J.4 Shared Pure Definitions: Raywise Local-Twistor Descent, Naturality, Optical Point Pencil, and Affine Slice (`D_j_2_raywise_local_twistor_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) providing the shared
algebraic, differential, geometric, and finite-jet definitions for Theorem J.2, Proposition J.3,
and Proposition J.4 (the v1.1 manuscript, L5109–5233), directly
reusing `D_i_2_projective_infinity_structure_v1`:

1. **Raywise local-twistor partial-connection ODE transport, descended bundle `𝒯_{LT,ray}`,
   volume, flag `ℓ_γ ⊂ h_γ`, and tautological line pairing `ℓ ⊗ Ann(h) ≃ ℒ⁻¹` (Theorem J.2):**
   - `j2Vec4Over`, `J2IsRayMatrixODEOn`, `J2IsRayMatrixODEFrom`, `J2IsHolomorphicRayTransport`,
     `J2IsRayParallelVec`, `J2IsRayParallelCovec`, `J2IsRayParallelTwoForm`;
   - `J2IsDescendedLTBundleCocycle`, `j2RayLTTransition`;
   - `j2NullSolder`, `j2LowerSpinor`, `j2FlagVec`, `j2FlagCovec`, `j2CovecMat`, `j2FlagLine`,
     `j2FlagHyperplane`, `j2FlagAnnLine`, `j2FlagLinePairing`, `J2IsSpinorParallelOn`;
   - `j2SkyTrivialBasis`, `j2SkyFlagLineSec`, `j2SkyFlagAnnSec`, `j2SkyNullCovecSec`.
2. **Regular affine domain and raywise descent predicates for alternating forms (Theorem J.2):**
   - `J2IsRegularAffineDomain`, `J2IsNullRayParallelAt`, `J2IsSkyRayParallelAt`,
     `J2IsExtSquareNullParallelAt`.
3. **Raywise naturality comparison, affine torsor shift, actual associators, and central Spin
   action structures (Proposition J.3):**
   - `j3InducedLTMatrix`, `j3RelativeLTMatrix`, `j3ConjugateLTMatrix`, `j3PullbackTwoForm`,
     `j3PushforwardContraTwoForm`, `j3AffineFiberMap`, `j3ShiftAffHom`, `J3ActualOpAssociators`.
4. **Optical two-plane `V_γ`, Cauchy pairing `V_γ^* ≃ ℰ_{J,γ}`, completed projective optical
   pencil over local commutative `ℂ`-algebras `R`, and affine slice `A_s` (Proposition J.4):**
   - `j4CurveTractorD`, `j4OpticalPlane`, `J4IsParallelOpticalFunctional`, `j4ClockChangeMatrix`;
   - `j4IsNullWithUnit`, `j4IsPrimitivePair`, `j4IsPrimitiveVec2`, `j4Outer2`, `j4PencilMat`,
     `j4PencilKer`, `j4PointPlaneOver`, `j4PencilGen1`, `j4PencilGen2`, `j4PencilLineOver`,
     `j4PencilHyperplaneOver`, `j4IsIntermediatePencilPlane`;
   - `j4AffineSlice`, `j4EvalSlicePt`, `j4Wronskian`, `j4WronskianTrans`,
     `j4AffineEvalOnBasis`, `j4JetMat`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Raywise Local-Twistor ODE Transport, Descended Bundle, Flag `ℓ ⊂ h`, and Line Pairing -/

/-- Assemble two `2`-component spinors `(u, v)` into a `4`-component local-twistor vector over any
type `R` (matching `i3TwistorCol` over `ℂ`). -/
def j2Vec4Over {R : Type} (u v : Fin 2 → R) : Fin 4 → R :=
  ![u 0, u 1, v 0, v 1]

/-- Initialized finite `4 × 4` matrix ODE transport `G(0) = 1`, `G'(t) = -Γ(t) G(t)` along a ray
parameter domain `D ⊆ ℂ`. -/
def J2IsRayMatrixODEOn (D : Set ℂ) (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (0 : ℂ) ∈ D ∧ G 0 = 1 ∧
  ∀ t ∈ D, ∀ i j : Fin 4,
    HasDerivAt (fun u => G u i j) (-(Γ t * G t) i j) t

/-- Initialized finite `4 × 4` matrix ODE transport starting at an arbitrary base point `s0 ∈ D`:
`G(s0) = 1` and `G'(t) = -Γ(t) G(t)` on `D`. -/
def J2IsRayMatrixODEFrom (D : Set ℂ) (s0 : ℂ) (Γ G : ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  s0 ∈ D ∧ G s0 = 1 ∧
  ∀ t ∈ D, ∀ i j : Fin 4,
    HasDerivAt (fun u => G u i j) (-(Γ t * G t) i j) t

/-- Jointly holomorphic parameterized initialized `4 × 4` matrix ODE transport on a common ball
around `(q0, 0)` in `E × ℂ`. -/
def J2IsHolomorphicRayTransport {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (q0 : E) (r : ℝ) (Γ G : E × ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  0 < r ∧
  (∀ i j : Fin 4, AnalyticOnNhd ℂ (fun p => G p i j) (Metric.ball (q0, (0 : ℂ)) r)) ∧
  (∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, G (p.1, 0) = 1) ∧
  (∀ p ∈ Metric.ball (q0, (0 : ℂ)) r, ∀ i j : Fin 4,
    HasDerivAt (fun ζ => G (p.1, ζ) i j) (-(Γ p * G p) i j) p.2)

/-- Raywise parallel rank-four local-twistor vector section `D_q s = 0` (`s' = -Γ s`) on `D`. -/
def J2IsRayParallelVec (D : Set ℂ) (Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (s : ℂ → Fin 4 → ℂ) : Prop :=
  ∀ t ∈ D, ∀ i : Fin 4, HasDerivAt (fun u => s u i) (-((Γ t).mulVec (s t)) i) t

/-- Raywise parallel rank-four local-twistor covector section `D_q α = 0` (`α' = α Γ`) on `D`. -/
def J2IsRayParallelCovec (D : Set ℂ) (Γ : ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (α : ℂ → Fin 4 → ℂ) : Prop :=
  ∀ t ∈ D, ∀ i : Fin 4, HasDerivAt (fun u => α u i) ((Matrix.vecMul (α t) (Γ t)) i) t

/-- Raywise parallel covariant alternating `2`-form `D_q^∧ K = 0` (`K' = Γᵀ K + K Γ`) on `D`. -/
def J2IsRayParallelTwoForm (D : Set ℂ) (Γ K : ℂ → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ t ∈ D, ∀ i j : Fin 4,
    HasDerivAt (fun u => K u i j) (((Γ t).transpose * K t + K t * Γ t) i j) t

/-- Holomorphic `SL_4(ℂ)` transition cocycle on a ray-space atlas `(U, O, φ)` representing the
descended bundle `𝒯_{LT,ray}` together with its descended volume form (`det = 1`), diagonal
identity, exact inverse law, and exact triple composition cocycle. -/
def J2IsDescendedLTBundleCocycle {ι : Type}
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (T_LT : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  (∀ i j, ∀ a b : Fin 4, DifferentiableOn ℂ (fun w => T_LT i j w a b) (O i j)) ∧
  (∀ i j, ∀ w ∈ O i j, (T_LT i j w).det = 1) ∧
  (∀ i, ∀ w ∈ U i, T_LT i i w = 1) ∧
  (∀ i j, ∀ w ∈ O i j, φ i j w ∈ O j i → T_LT j i (φ i j w) * T_LT i j w = 1) ∧
  (∀ i j k, ∀ w ∈ O i j, φ i j w ∈ O j k → w ∈ O i k →
    T_LT j k (φ i j w) * T_LT i j w = T_LT i k w)

/-- Explicit hit-chart local-twistor transition matrix `L_F(y_j)⁻¹ * P_LT(y_i, k_i, τ) * L_F(y_i)`
descending `𝒯_{LT}` along hit transitions (analogous to `tractorTransition` in `D_4_2`). -/
def j2RayLTTransition {ι : Type}
    (L_F : Point → Matrix (Fin 4) (Fin 4) ℂ)
    (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point)
    (P_LT : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (Tm : ℝ) (e : ι ≃ Bool × Bool)
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (i j : ι) (w : Fin 5 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (L_F (hitBase (e j) (φ i j w)))⁻¹ *
    P_LT (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
    L_F (hitBase (e i) w)

/-- Null tangent soldering matrix `θ_{AA'} = κ^A π^{A'}` of an unprimed/primed spinor pair `(κ, π)`. -/
def j2NullSolder (κ π : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => κ a * π b

/-- Lowering a two-spinor by `ε_{AB}` (`u_A = ∑_B ε_{AB} u^B = (J u)_A`, matching `FixedTangent.epsilonLower`). -/
def j2LowerSpinor (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  i3SympJ.mulVec u

/-- Distinguished parallel flag vector `(0, π_{A'}) ∈ 𝒯_{LT}` generating the rank-1 line `ℓ_γ`
(Theorem J.2, manuscript L5131). -/
def j2FlagVec (π : Fin 2 → ℂ) : Fin 4 → ℂ :=
  i3TwistorCol 0 (j2LowerSpinor π)

/-- Distinguished parallel flag covector `(κ_A, 0) ∈ 𝒯_{LT}^*` generating `Ann(h_γ)`
(Theorem J.2, manuscript L5131). -/
def j2FlagCovec (κ : Fin 2 → ℂ) : Fin 4 → ℂ :=
  i3TwistorCol (j2LowerSpinor κ) 0

/-- `1 × 4` row matrix representing the linear functional `v ↦ dotProduct α v`. -/
def j2CovecMat (α : Fin 4 → ℂ) : Matrix Unit (Fin 4) ℂ :=
  Matrix.of fun _ j => α j

/-- Rank-1 line `ℓ_γ = span(0, π_{A'}) ⊂ 𝒯_{LT}` of a null ray with primed spinor `π`. -/
def j2FlagLine (π : Fin 2 → ℂ) : Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.span ℂ {j2FlagVec π}

/-- Rank-3 hyperplane `h_γ = ker(κ_A, 0) ⊂ 𝒯_{LT}` of a null ray with unprimed spinor `κ`. -/
def j2FlagHyperplane (κ : Fin 2 → ℂ) : Submodule ℂ (Fin 4 → ℂ) :=
  LinearMap.ker (Matrix.toLin' (j2CovecMat (j2FlagCovec κ)))

/-- Annihilator line `Ann(h_γ) = span(κ_A, 0) ⊂ 𝒯_{LT}^*`. -/
def j2FlagAnnLine (κ : Fin 2 → ℂ) : Submodule ℂ (Fin 4 → ℂ) :=
  Submodule.span ℂ {j2FlagCovec κ}

/-- Bilinear tautological line pairing `ℓ ⊗ Ann(h) → T_x^* M` sending `((0, π_{A'}), (κ_A, 0))` to
the null covector `v ↦ ∑_{A, A'} κ_A π_{A'} v^{AA'}` (matching `rayKodModel κ π v` and `q^* ℒ⁻¹`). -/
def j2FlagLinePairing (w α : Fin 4 → ℂ) (v : MPt) : ℂ :=
  ∑ A : Fin 2, ∑ A' : Fin 2, α (Fin.castAdd 2 A) * w (Fin.natAdd 2 A') * v (A, A')

/-- Parallel unprimed and primed spinor factors `(κ(t), π(t))` along a curve under trace-free
Levi-Civita spin connection factors `(U(t), V(t))`. -/
def J2IsSpinorParallelOn (D : Set ℂ)
    (U V : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (κ π : ℂ → Fin 2 → ℂ) : Prop :=
  (∀ t ∈ D, SpinConnectionAlgebra.TraceFree (U t) ∧ SpinConnectionAlgebra.TraceFree (V t)) ∧
  (∀ t ∈ D, ∀ a : Fin 2,
    HasDerivAt (fun s => κ s a) (-((U t).mulVec (κ t)) a) t ∧
    HasDerivAt (fun s => π s a) (-((V t).mulVec (π t)) a) t)

/-- Constant standard basis sections of `(𝒯_{LT})_x ⊗ 𝒪_{Q_x}` on the complete sky `Q_x = ℙ¹ × ℙ¹`. -/
def j2SkyTrivialBasis (m : Fin 4) : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ :=
  fun _ _ _ => Pi.single m 1

/-- Nowhere-vanishing `(0, 1)`-twisted generator section of `ℓ|_{Q_x}` on `ℙ¹ × ℙ¹`, realizing
`ℓ|_{Q_x} = 𝒪(0, -1)` (`eq:gg-ward-flag-lines`). -/
def j2SkyFlagLineSec : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ :=
  fun _ b z => j2FlagVec (p1Spinor b z.2)

/-- Nowhere-vanishing `(1, 0)`-twisted generator section of `Ann(h)|_{Q_x}` on `ℙ¹ × ℙ¹`, realizing
`Ann(h)|_{Q_x} = 𝒪(-1, 0)` (`eq:gg-ward-flag-lines`). -/
def j2SkyFlagAnnSec : Bool → Bool → ℂ × ℂ → Fin 4 → ℂ :=
  fun a _ z => j2FlagCovec (p1Spinor a z.1)

/-- Induced `(1, 1)`-twisted tautological null-covector section on `ℙ¹ × ℙ¹`, realizing
`ℓ ⊗ Ann(h) ≃ 𝒪(-1, -1) ≃ ℒ⁻¹` (`eq:gg-ward-flag-lines`). -/
def j2SkyNullCovecSec : Bool → Bool → ℂ × ℂ → MPt → ℂ :=
  fun a b z v => j2FlagLinePairing (j2SkyFlagLineSec a b z) (j2SkyFlagAnnSec a b z) v

/-! ### 2. Regular Affine Domain and Raywise Descent Predicates for Alternating Forms -/

/-- Regular affine domain before the projective-extension predicate of Definition H.1 / 5.6
(Theorem J.2, manuscript L5119): first-unit affine torsor, complete sky incidence with ordered
central rulings, holomorphic affine torsor and unique lifted skies, root calibration `(e0, beta0)`,
and central isometric marking. -/
def J2IsRegularAffineDomain {ι : Type} (D : I2ProjectiveInfinityData ι) : Prop :=
  let C := i2ToCalibratedAffine D
  I2HasFirstUnitAffineTorsor D ∧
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
      ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u)

/-- Raywise null-direction parallelism `D_v I = 0` along all `g`-null tangent vectors `v` at `x`. -/
def J2IsNullRayParallelAt (g : MetricField) (I : Point → Fin 6 → ℂ) (x : Point) : Prop :=
  ∀ v : Point, metricPair (g x) v v = 0 → normalTractorD g I x v = 0

/-- Raywise descent condition `D_q I = 0` along all vertical null-ray tangent directions `(v, w) ∈ ker dq`
of the complete compact sky `Q_x` of `C` at `x`. -/
def J2IsSkyRayParallelAt {ι : Type} (C : CalibratedAffineTuple ι)
    (g : MetricField) (I : Point → Fin 6 → ℂ) (x : Point) : Prop :=
  ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
    ∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
      normalTractorD g I x v = 0

/-- Raywise vanishing of the rank-four exterior-square covariant derivative `D_v^∧ ℱ(σ, μ, ρ) = 0`
along all `η`-null directions `v` for trace-free spin connection forms `(U, V)` at a point. -/
def J2IsExtSquareNullParallelAt (c : ℂ)
    (U V : Index → Matrix (Fin 2) (Fin 2) ℂ)
    (σ ρ : ℂ) (dσ dρ : Index → ℂ) (μ : Point) (dμ : Index → Point) : Prop :=
  ∀ v : Point, metricPair FixedTangent.metric v v = 0 →
    i3CovExtDeriv
        (i3FullLTConn c (∑ a : Index, v a • U a) (∑ a : Index, v a • V a) (i3SolderMat v))
        (i3ExteriorSquareMap (∑ a : Index, v a * dσ a)
          (i3SolderMat (∑ a : Index, v a • dμ a)) (∑ a : Index, v a * dρ a))
        (i3ExteriorSquareMap σ (i3SolderMat μ) ρ) = 0

/-! ### 3. Raywise Naturality Comparison, Affine Shift, and Actual Associators (Proposition J.3) -/

/-- Induced rank-four local-twistor spin comparison matrix `L(comp.spin) = diag(A, B⁻ᵀ)` of a
physical operator comparison `comp`. -/
def j3InducedLTMatrix {ι κ : Type} (comp : OpPhysicalComparison ι κ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  i3FullSpinMatrix comp.spin

/-- Relative rank-four local-twistor comparison matrix `L(c₂.spin) L(c₁.spin)⁻¹` between two
physical operator comparisons `c₁, c₂`. -/
def j3RelativeLTMatrix {ι κ : Type} (c₁ c₂ : OpPhysicalComparison ι κ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  j3InducedLTMatrix c₂ * (j3InducedLTMatrix c₁)⁻¹

/-- Conjugation action `L * M * L⁻¹` of a rank-four local-twistor frame comparison `L` on
connection or transport matrices. -/
def j3ConjugateLTMatrix (L M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  L * M * L⁻¹

/-- Induced action `(L⁻¹)ᵀ K L⁻¹` of a rank-four frame comparison `L` on covariant alternating
`2`-forms `K ∈ ∧² 𝒯_{LT}^*`. -/
def j3PullbackTwoForm (L K : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (L⁻¹).transpose * K * L⁻¹

/-- Induced action `L K Lᵀ` of a rank-four frame comparison `L` on contravariant alternating
`2`-forms `K ∈ ∧² 𝒯_{LT}`. -/
def j3PushforwardContraTwoForm (L K : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  L * K * L.transpose

/-- Affine-line torsor fiber map `τ ↦ c⁻¹ τ + a` combining the translation-sheaf multiplier `c`
and the supplied torsor shift `a` (Proposition J.3, manuscript L5170). -/
def j3AffineFiberMap (c a τ : ℂ) : ℂ :=
  c⁻¹ * τ + a

/-- Perturb a calibrated affine comparison `h` by a constant torsor shift `a₀` while keeping
`base`, `f`, `fInv`, and the translation-sheaf multiplier `unit` literally unchanged. -/
def j3ShiftAffHom {ι κ : Type} (h : CalibratedAffineHom ι κ) (a0 : ℂ) :
    CalibratedAffineHom ι κ where
  base := h.base
  Vsrc := h.Vsrc
  Vtgt := h.Vtgt
  f := h.f
  fInv := h.fInv
  unit := h.unit
  shift := fun i j y => h.shift i j y + a0

/-- Actual operator and point-module associator equations of Proposition J.3
(`eq:gg-ward-actual-associators`, manuscript L5164–5167), retained with NO neutralization `C = 1`. -/
def J3ActualOpAssociators {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  (∀ i j k, f1FirstUnitClass (O.O3Op i j k) (O.COp i j k)) ∧
  (∀ i j k m P, f1ZIsAnalytic m (O.UOp k) P →
    f1ZEqOn (O.O3Op i j k) (O.phiOp i j (O.phiOp j k P))
      (f1ZProd m 0 (f1ZProd 0 m (O.COp i j k) (O.phiOp i k P)) (f1ZAdjoint 0 (O.COp i j k)))) ∧
  (∀ i j k l,
    f1ZEqOn (O.O4Op i j k l)
      (f1ZProd 0 0 (O.COp i j k) (O.COp i k l))
      (f1ZProd 0 0 (O.phiOp i j (O.COp j k l)) (O.COp i j l))) ∧
  (∀ᶠ x in 𝓝 (0 : MPt),
    ∀ i j k W_k W_3,
      (IsOpen W_k ∧ ∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_k) →
      W_k ⊆ opModDomOv O x k j ∩ opModDomOv O x k i →
      (IsOpen W_3 ∧ ∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_3) →
      W_3 ⊆ opModDom3 O x i j k →
      (∀ pt ∈ W_3, (p1p1Coord (O.modPatch i) (O.modPatch k) pt.1, pt.2) ∈ W_k) →
      ∀ d v, opModIsAnalytic d W_k v →
        opModEqOn W_3
          (O.tauMod x i j (O.tauMod x j k v))
          (O.modAct x i (O.COp i j k) (O.tauMod x i k v)))

/-! ### 4. Optical 2-Plane `V_γ`, Projective Optical Pencil over Local Rings, and Affine Slice `A_s` -/

/-- Pullback of the normal standard-tractor derivative `D_k` along a holomorphic curve `η : ℂ → Point`
in an arbitrary auxiliary metric `g` (no Einstein assumption; `eq:gg-same-optical-plane`). -/
def j4CurveTractorD (g : MetricField) (η : ℂ → Point) (U : ℂ → Fin 6 → ℂ) (t : ℂ) : Fin 6 → ℂ :=
  trVec
    (deriv (fun s => U s 0) t - metricPair (g (η t)) (deriv η t) (trMu (U t)))
    (deriv (fun s => trMu (U s)) t + christoffelAction g (η t) (deriv η t) (trMu (U t)) +
      U t 0 • (normalSchoutenSharp g (η t)).mulVec (deriv η t) + U t 5 • deriv η t)
    (deriv (fun s => U s 5) t - metricPair (normalSchouten g (η t)) (deriv η t) (trMu (U t)))

/-- Optical two-plane `V_γ = span(X, D_k X) ⊂ ℂ⁶` spanned by `trX = (0, 0, 1)` and
`trTheta k = (0, k, 0)` along a null direction `k` (`eq:gg-same-optical-plane`). -/
def j4OpticalPlane (k : Point) : Submodule ℂ (Fin 6 → ℂ) :=
  Submodule.span ℂ {trX, trTheta k}

/-- Parallel linear functional `λ ∈ V_γ^*` along a ray with optical potential `κ`, represented by
its coordinate pair `t ↦ (λ(X(t)), λ(D_k X(t)))` satisfying `λ_X' = λ_K` and `λ_K' = -κ λ_X`. -/
def J4IsParallelOpticalFunctional (κ : ℂ → ℂ) (D : Set ℂ) (lam : ℂ → Fin 2 → ℂ) : Prop :=
  IsOpen D ∧ ∀ t ∈ D,
    HasDerivAt (fun s => lam s 0) (lam t 1) t ∧
    HasDerivAt (fun s => lam s 1) (-(κ t * lam t 0)) t

/-- First-jet Cauchy transformation matrix `[[r, 0], [r', r f']]` under stored clock
reparametrization `t = f(u)` with half-density factor `r = (f')^{-1/2}` (`r² f' = 1`). -/
def j4ClockChangeMatrix (r f : ℂ → ℂ) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![r u, 0; deriv r u, r u * deriv f u]

/-- Nonzero null `2 × 2` matrix over a commutative ring `R`: determinant zero with at least one
unit entry (avoiding nilpotent-determinant ambiguity over finite Artin rings). -/
def j4IsNullWithUnit {R : Type} [CommRing R] (μ : Matrix (Fin 2) (Fin 2) R) : Prop :=
  μ.det = 0 ∧ ∃ i j : Fin 2, IsUnit (μ i j)

/-- Primitive homogeneous pair `[a : b] ∈ ℙ¹(R)` over a local commutative ring `R`. -/
def j4IsPrimitivePair {R : Type} [CommRing R] (a b : R) : Prop :=
  IsUnit a ∨ IsUnit b

/-- Primitive two-component spinor over a commutative ring `R` (having a unit entry). -/
def j4IsPrimitiveVec2 {R : Type} [CommRing R] (v : Fin 2 → R) : Prop :=
  IsUnit (v 0) ∨ IsUnit (v 1)

/-- Rank-one outer product matrix `(k ⊗ α)_{a b} = k_a α_b` over a commutative ring `R`. -/
def j4Outer2 {R : Type} [CommRing R] (k α : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun a b => k a * α b

/-- Linear pencil matrix `a ℱ_spin(X) + b ℱ_spin(D_k X)` over any commutative `ℂ`-algebra `R`
(zero division by `Λ`, curvature, or `a, b`; Proposition J.4, `eq:gg-same-point-pencil-matrices`). -/
def j4PencilMat {R : Type} [CommRing R] [Algebra ℂ R]
    (μ : Matrix (Fin 2) (Fin 2) R) (a b : R) : Matrix (Fin 4) (Fin 4) R :=
  a • i3ExteriorSquareMapOver (0 : R) 0 (1 : R) +
    b • i3ExteriorSquareMapOver (0 : R) μ (0 : R)

/-- Kernel plane `K_{[a:b]} = ker(a ℱ_spin(X) + b ℱ_spin(D_k X)) ⊂ R⁴` of the optical pencil over
any commutative `ℂ`-algebra `R` (`eq:gg-same-point-plane`). -/
def j4PencilKer {R : Type} [CommRing R] [Algebra ℂ R]
    (μ : Matrix (Fin 2) (Fin 2) R) (a b : R) : Submodule R (Fin 4 → R) :=
  LinearMap.ker (Matrix.toLin' (j4PencilMat μ a b))

/-- Point plane `S'_x = 0 ⊕ R² ⊂ R⁴` over a commutative ring `R` (the `[1 : 0]` fiber `ker ℱ_spin(X)`). -/
def j4PointPlaneOver (R : Type) [CommRing R] : Submodule R (Fin 4 → R) :=
  Submodule.span R {j2Vec4Over (0 : Fin 2 → R) ![1, 0], j2Vec4Over (0 : Fin 2 → R) ![0, 1]}

/-- First canonical generator `(0, e) ∈ ℓ_γ` of `K_{[a:b]}` for `μ = k α` with `α · e = 0`. -/
def j4PencilGen1 {R : Type} [CommRing R] (e : Fin 2 → R) : Fin 4 → R :=
  j2Vec4Over 0 e

/-- Second canonical generator `(i b k, a w)` of `K_{[a:b]}` for `μ = k α` with `α · w = 1`. -/
def j4PencilGen2 {R : Type} [CommRing R] [Algebra ℂ R]
    (k w : Fin 2 → R) (a b : R) : Fin 4 → R :=
  j2Vec4Over ((algebraMap ℂ R Complex.I * b) • k) (a • w)

/-- Common flag line `ℓ_γ = 0 ⊕ R e = 0 ⊕ ker α ⊂ R⁴` of the optical pencil over `R`. -/
def j4PencilLineOver {R : Type} [CommRing R] (e : Fin 2 → R) : Submodule R (Fin 4 → R) :=
  Submodule.span R {j4PencilGen1 e}

/-- Common flag hyperplane `h_γ = R k ⊕ S' ⊂ R⁴` spanned by the optical pencil over `R`. -/
def j4PencilHyperplaneOver {R : Type} [CommRing R] (k e w : Fin 2 → R) :
    Submodule R (Fin 4 → R) :=
  Submodule.span R {j2Vec4Over k 0, j2Vec4Over 0 e, j2Vec4Over 0 w}

/-- Predicate characterizing intermediate rank-2 direct-summand planes `ℓ_γ ⊂ K ⊂ h_γ` of the
completed projective optical pencil over a local commutative ring `R`. -/
def j4IsIntermediatePencilPlane {R : Type} [CommRing R] (k e w : Fin 2 → R)
    (K : Submodule R (Fin 4 → R)) : Prop :=
  ∃ c1 c2 : R, j4IsPrimitivePair c1 c2 ∧
    K = Submodule.span R {j2Vec4Over 0 e, j2Vec4Over (c1 • k) (c2 • w)}

/-- Affine slice `A_s = {v ∈ V_γ : H(I, v) = 1}` in the optical two-plane `V_γ`
(`eq:gg-same-infinity-affine-slice`, manuscript L5226). -/
def j4AffineSlice (gmat : Matrix Index Index ℂ) (Ivec : Fin 6 → ℂ) (k : Point) :
    Set (Fin 6 → ℂ) :=
  {v | v ∈ j4OpticalPlane k ∧ trFormAt gmat Ivec v = 1}

/-- Compact evaluation vector `j_s = X / σ ∈ A_s` (`eq:gg-same-infinity-affine-slice`). -/
def j4EvalSlicePt (σ : ℂ) : Fin 6 → ℂ :=
  σ⁻¹ • trX

/-- Wronskian `W(y₁, y₂)(u) = y₁(u) y₂'(u) - y₁'(u) y₂(u)` of two optical solutions along a ray. -/
def j4Wronskian (y₁ y₂ : ℂ → ℂ) (u : ℂ) : ℂ :=
  y₁ u * deriv y₂ u - deriv y₁ u * y₂ u

/-- Wronskian translation functional `v ↦ ν (s ∧ v)` in `Ann(s) ⊂ ℰ_J^*` (manuscript L5230–5231). -/
def j4WronskianTrans (ν : ℂ) (s v : Fin 2 → ℂ) : ℂ :=
  ν * opticalJetWedge s v

/-- Evaluation of `j_s = ε_u / σ(u)` on a linear combination `c_s s + c_t t` in the calibrated
optical basis `(s, t)` (`j_s(s) = 1`, `j_s(t) = t(u) / σ(u)`). -/
def j4AffineEvalOnBasis (σ t : ℂ → ℂ) (u c_s c_t : ℂ) : ℂ :=
  (σ u)⁻¹ * (c_s * σ u + c_t * t u)

/-- Entrywise finite Taylor truncation `j^N M` of a `2 × 2` holomorphic matrix family into
`Matrix (Fin 2) (Fin 2) (JetAlgebra N)`. -/
def j4JetMat (N : ℕ) (M : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) (Amplitude.JetAlgebra N) :=
  Matrix.of fun a b => jetTrunc N (fun ε => M ε a b)

end ProjectiveTwistorEinsteinGerms.Cards

end
