module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualSpinConnection
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definition I.2 and Proposition I.3 Pure Definitions: Projective Infinity Structure and Rank-Four Local-Twistor Spin Algebra (`D_i_2_projective_infinity_structure_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) formalizing
Definition I.2 (manuscript L4833–4837) and the rank-four local-twistor spin structures of
Proposition I.3 (manuscript L4853–4986):

1. **Intrinsic Projective Infinity Structure (Definition I.2, L4833–4837):**
   - `I2ProjectiveInfinityData ι`, `i2OfOperator`, `i2ToCalibratedAffine`: primitive holomorphic
     data extracted from an operator presentation before Einstein recognition (first-unit affine
     torsor `u1Torsor`/`u1Shift`, induced projective optical extension, optical density root and
     central calibration `e0, beta0`).
   - `I2HasFirstUnitAffineTorsor`, `I2IsAdmittedProjectiveInfinity`, `I2IsCompactPointObject`:
     whole-neighborhood holomorphic admission predicate of Definition H.1 / 5.6 with its derived
     numerical scalar `Λ`, and compact supported simple point object (`OpIsLocallyStandardModuleV2`).
   - `I3IsCalibratedParallelNormalTractor`, `i3FlatMetric`, `i3FlatTestDensity`: calibrated
     nonvanishing parallel normal tractor of norm `-Λ/3` retaining `(e0, beta0)` and flat test
     density `σ_C(x) = 1 + C η(x, x)`.
2. **Rank-Four Local-Twistor Spin Matrices (Proposition I.3, L4853–4894; zero division by `Λ`):**
   - `i3Block4`, `i3Adjugate2`, `i3SolderMat`, `i3PointOfMat`, `i3MatPair`;
   - `i3SympJOver`, `i3SympJ` (`J = [[0, 1], [-1, 0]]`);
   - `i3SpinConnBlockOver`, `i3SpinConnBlock` (`Ω_v = [[0, i θ], [i c adj(θ), 0]]`),
     `i3DiagSpinConn`, `i3FullLTConn`, `i3CovExtDeriv`;
   - `i3ExteriorSquareMapOver`, `i3ExteriorSquareMap`, `i3ExteriorSquareOfTractor`
     (`ℱ(σ, μ, ρ) = [[ρ J, -i J μ], [-i μᵀ J, σ J]]`);
   - `i3Pfaffian4Over`, `i3Pfaffian4` (`2 Pf(ℱ(σ, μ, ρ)) = 2 σ ρ + g(μ, μ)`);
   - `i3InfinityCovOver`, `i3InfinityContraOver`, `i3InfinityCov`, `i3InfinityContra`
     (`I_cov = diag(-c J, J)`, `I_contra = diag(J, -c J)`).
3. **Comparison Spinor Dictionary `ε_P` (Proposition I.3, L4895–4968):**
   - `i3LeviCivita4`, `i3VolumeDual4`, `i3ExtEpsLower`, `i3ExtEpsUpper`, `i3ExtRaise`,
     `i3ExtLower`, `i3ExtBasisMap`, `i3ExtLambdaP`, `i3ExtInfinityCov`, `i3ExtInfinityContra`,
     `i3ExtSchoutenSpinor`, `i3TwistorCol`, `i3ExtTransportRHS`.
4. **Full-Spin Action on Rank-Four Local Twistors:**
   - `i3FullSpinMatrix (g : FullSpinGroup.Spin) := blockDiag(A, B⁻ᵀ)`.
5. **Lorentz Slice Primed Spinor Momentum and Celestial Sphere (L4983–4986):**
   - `i3LorentzNullMom` (`P_{ab} = conj(π_a) π_b`), `i3LorentzTrace`, `i3IsPosNullMom`,
     `i3CelestialVec`, `i3IsUnitSphere3`, `i3MomOfCelestial`, and `i3ProjCollinear`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-! ### 1. Definition I.2: Intrinsic Projective Infinity Structure and Calibrated Parallel Tractor -/

/-- Primitive holomorphic projective infinity structure on an operator presentation
(Definition I.2, manuscript L4833–4837): separated contact atlas and sky family, phase-space
overlap algebroid transitions, actual first-unit affine torsor `(u1Torsor, u1Shift)`, induced
projective lifted skies `tau`, and optical density root with central calibration `(e0, beta0)`.
No metric, Einstein equation, or rank-six tractor bundle is included. -/
structure I2ProjectiveInfinityData (ι : Type) where
  UOp : ι → Set F1PhasePt
  OOp : ι → ι → Set F1PhasePt
  O3Op : ι → ι → ι → Set F1PhasePt
  phiOp : ι → ι → F1ZSym → F1ZSym
  UY : ι → Set (Fin 5 → ℂ)
  OY : ι → ι → Set (Fin 5 → ℂ)
  phiY : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)
  alphaY : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)
  cY : ι → ι → (Fin 5 → ℂ) → ℂ
  u1Torsor : ι → ι → F1ZSym
  u1Shift : ι → ι → (Fin 5 → ℂ) → ℂ
  Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)
  tau : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ
  e0 : ℂ
  beta0 : ℂ

/-- Extract the primitive projective infinity structure from an independent operator presentation. -/
def i2OfOperator {ι : Type} (O : IndependentOperatorTuple ι) : I2ProjectiveInfinityData ι where
  UOp := O.UOp
  OOp := O.OOp
  O3Op := O.O3Op
  phiOp := O.phiOp
  UY := O.UY
  OY := O.OY
  phiY := O.phiY
  alphaY := O.alphaY
  cY := O.cY
  u1Torsor := O.u1Torsor
  u1Shift := O.u1Shift
  Q := O.Q
  tau := O.tau
  e0 := O.e0
  beta0 := O.beta0

/-- Underlying independent calibrated affine tuple of a projective infinity structure
(definitionally equal to `opToCalibratedAffine O` on `i2OfOperator O`). -/
def i2ToCalibratedAffine {ι : Type} (D : I2ProjectiveInfinityData ι) : CalibratedAffineTuple ι where
  U := D.UY
  O := D.OY
  phi := D.phiY
  alpha := D.alphaY
  c := D.cY
  Q := D.Q
  a := D.u1Shift
  tau := D.tau
  e0 := D.e0
  beta0 := D.beta0

/-- Intrinsic first-unit affine torsor cocycle linking `u1Torsor` modulo `F_{-2}` to `u1Shift`
via `f1UnitLog`, together with conic open phase-space domain compatibility, sheaf-local overlap
operator maps `phiOp`, and whole-neighborhood sky-covering non-emptiness of `UOp`, `OOp`, `O3Op`
(Definition H.1 / Definition I.2). -/
def I2HasFirstUnitAffineTorsor {ι : Type} (D : I2ProjectiveInfinityData ι) : Prop :=
  (∀ i, IsOpen (D.UOp i) ∧ f1IsConic (D.UOp i) ∧
    D.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (D.UOp i) (D.UY i)) ∧
  (∀ i j, IsOpen (D.OOp i j) ∧ f1IsConic (D.OOp i j) ∧ D.OOp i j ⊆ D.UOp i ∧
    Set.MapsTo f1PhaseToContact (D.OOp i j) (D.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (D.phiY i j) (D.cY i j)) (D.OOp i j) (D.OOp j i)) ∧
  (∀ i j k, IsOpen (D.O3Op i j k) ∧ f1IsConic (D.O3Op i j k) ∧
    D.O3Op i j k ⊆ D.OOp i j ∧ D.O3Op i j k ⊆ D.OOp i k ∧
    Set.MapsTo (f1ContactSymplect (D.phiY i j) (D.cY i j)) (D.O3Op i j k) (D.OOp j k)) ∧
  (∀ i j,
    f1IsSheafLocalOpMap (D.UOp j) (D.OOp i j) (D.phiOp i j)
      (f1ContactSymplect (D.phiY i j) (D.cY i j))) ∧
  (∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
    (∀ i, AtlasInChart D.OY (D.Q x ab1 ab2 z) i →
      f1ContactToPhase (atlasCoord D.phiY (D.Q x ab1 ab2 z) i) t ∈ D.UOp i) ∧
    (∀ i j, AtlasInChart D.OY (D.Q x ab1 ab2 z) i → AtlasInChart D.OY (D.Q x ab1 ab2 z) j →
      f1ContactToPhase (atlasCoord D.phiY (D.Q x ab1 ab2 z) i) t ∈ D.OOp i j) ∧
    (∀ i j k, AtlasInChart D.OY (D.Q x ab1 ab2 z) i →
      AtlasInChart D.OY (D.Q x ab1 ab2 z) j → AtlasInChart D.OY (D.Q x ab1 ab2 z) k →
      f1ContactToPhase (atlasCoord D.phiY (D.Q x ab1 ab2 z) i) t ∈ D.O3Op i j k)) ∧
  (∀ i j,
    f1ZIsAnalytic 0 (D.OOp i j) (D.u1Torsor i j) ∧
    f1FirstUnitClass (D.OOp i j) (D.u1Torsor i j) ∧
    ∀ q ∈ D.OOp i j,
      f1UnitLog (D.u1Torsor i j) q =
        D.cY i j (f1PhaseToContact q) * (q.2 0)⁻¹ * D.u1Shift i j (f1PhaseToContact q)) ∧
  (∀ i, f1ModFNeg2 (D.OOp i i) (D.u1Torsor i i) f1ZOne) ∧
  (∀ i j k,
    f1ModFNeg2 (D.O3Op i j k) (D.u1Torsor i k)
      (f1ZProd 0 0 (D.phiOp i j (D.u1Torsor j k)) (D.u1Torsor i j)))

/-- Whole-neighborhood holomorphic admission predicate of Definition I.2 (manuscript L4835),
combining the actual first-unit affine torsor with Definition 5.6's whole-neighborhood projective
extension, optical root calibration, and derived numerical scalar `Λ`. -/
def I2IsAdmittedProjectiveInfinity {ι : Type} (Λ : ℂ) (D : I2ProjectiveInfinityData ι) : Prop :=
  I2HasFirstUnitAffineTorsor D ∧ IsCalibratedAffineObject Λ (i2ToCalibratedAffine D)

/-- Compact point object of Definition I.2 (manuscript L4835): the calibrated locally standard
supported simple module family of H.1–H.3. -/
def I2IsCompactPointObject {ι : Type} (O : IndependentOperatorTuple ι) : Prop :=
  OpIsLocallyStandardModuleV2 O

/-- Calibrated nonvanishing parallel normal tractor `(I, e0, beta0)` of norm `-Λ/3` on a
holomorphic nondegenerate auxiliary metric germ `g_aux` (Proposition I.3, L4841–4852),
retaining the actual optical density root `e0` and central calibration `beta0 * e0² = 1`
with `g_aux 0 = e0² • η` and `I 0 0 = e0` (so `g_E = σ⁻² g_aux` has `g_E 0 = η`). -/
def I3IsCalibratedParallelNormalTractor (Λ : ℂ) (g_aux : MetricField)
    (I : Point → Fin 6 → ℂ) (e0 beta0 : ℂ) : Prop :=
  (∀ i j : Index, AnalyticAt ℂ (fun y => g_aux y i j) 0) ∧
  (∀ᶠ y in 𝓝 (0 : Point), ∀ i j : Index, g_aux y i j = g_aux y j i) ∧
  (g_aux 0).det ≠ 0 ∧
  e0 ≠ 0 ∧ beta0 ≠ 0 ∧ beta0 * e0 ^ 2 = 1 ∧
  g_aux 0 = (e0 ^ 2) • FixedTangent.metric ∧
  AnalyticAt ℂ I 0 ∧
  I 0 0 = e0 ∧
  (∀ᶠ x in 𝓝 (0 : Point), ∀ v : Point, normalTractorD g_aux I x v = 0) ∧
  (∀ᶠ x in 𝓝 (0 : Point), trFormAt (g_aux x) (I x) (I x) = -Λ / 3)

/-- Constant flat metric field `η = FixedTangent.metric` on `Point`. -/
def i3FlatMetric : MetricField :=
  fun _ => FixedTangent.metric

/-- Flat normalization test density `σ_C(x) = 1 + C η(x, x)` (Proposition I.3, L4972–4979). -/
def i3FlatTestDensity (C : ℂ) (x : Point) : ℂ :=
  1 + C * metricPair FixedTangent.metric x x

/-! ### 2. Rank-Four Local-Twistor Spin Matrices (Proposition I.3, L4853–4894) -/

/-- Explicit `4 × 4` block matrix `[[A, B], [C, D]]` from four `2 × 2` blocks over any type `R`. -/
def i3Block4 {R : Type} (A B C D : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  !![A 0 0, A 0 1, B 0 0, B 0 1;
     A 1 0, A 1 1, B 1 0, B 1 1;
     C 0 0, C 0 1, D 0 0, D 0 1;
     C 1 0, C 1 1, D 1 0, D 1 1]

/-- Explicit `2 × 2` adjugate matrix `M^♯ = adj(M) = [[M₁₁, -M₀₁], [-M₁₀, M₀₀]]` over any
commutative ring `R`, defined with zero division. -/
def i3Adjugate2 {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

/-- Tangent soldering matrix `θ_v` (`(θ_v)_{AA'} = v^{(A, A')}`) of a tangent vector `v : Point`. -/
def i3SolderMat (v : Point) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => v (a, b)

/-- Inverse identification from a `2 × 2` spinor soldering matrix to `Point`. -/
def i3PointOfMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Point :=
  fun p => M p.1 p.2

/-- Symmetric matrix pairing `tr(A * adj(B))` over any commutative ring `R`, matching `g(v, w)`
with `i3MatPair M M = 2 det M`. -/
def i3MatPair {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) : R :=
  (A * i3Adjugate2 B).trace

/-- Standard `2 × 2` symplectic matrix `J = [[0, 1], [-1, 0]]` over any commutative ring `R`. -/
def i3SympJOver (R : Type) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, 0]

/-- Standard `2 × 2` symplectic matrix `J = [[0, 1], [-1, 0]]` over `ℂ`. -/
def i3SympJ : Matrix (Fin 2) (Fin 2) ℂ :=
  i3SympJOver ℂ

/-- Off-diagonal local-twistor spin connection block `Ω_v = [[0, i θ], [i c adj(θ), 0]]`
over any commutative `ℂ`-algebra `R` (`c = Λ / 6`, zero division by `Λ` or `c`). -/
def i3SpinConnBlockOver {R : Type} [CommRing R] [Algebra ℂ R]
    (c : R) (θ : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  i3Block4 0 (algebraMap ℂ R Complex.I • θ)
    ((algebraMap ℂ R Complex.I * c) • i3Adjugate2 θ) 0

/-- Off-diagonal local-twistor spin connection block `Ω_v = [[0, i θ], [i c adj(θ), 0]]` over `ℂ`
(Proposition I.3, `eq:gg-original-infinity-spin-connection`, L4857). -/
def i3SpinConnBlock (c : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3SpinConnBlockOver c θ

/-- Diagonal Levi-Civita spin connection block `Γ = diag(U, -Vᵀ)` acting on `(ω^A, π_{A'})ᵀ`
for trace-free `sl_2` spin connection factors `(U, V)` (matching `ActualSpinConnection`). -/
def i3DiagSpinConn (U V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3Block4 U 0 0 (-V.transpose)

/-- Full rank-four local-twistor connection matrix `Γ_tot = diag(U, -Vᵀ) + Ω_v` in a marked
orthonormal spin frame with Einstein scale parameter `c = Λ / 6`. -/
def i3FullLTConn (c : ℂ) (U V θ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3DiagSpinConn U V + i3SpinConnBlock c θ

/-- Induced covariant exterior-square derivative `D^∧ K = dK - Γᵀ K - K Γ` on covariant
alternating `4 × 4` forms (Proposition I.3, L4867). -/
def i3CovExtDeriv (Γ dK K : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  dK - Γ.transpose * K - K * Γ

/-- Covariant alternating exterior-square map `ℱ(σ, μ, ρ) = [[ρ J, -i J μ], [-i μᵀ J, σ J]]`
over any commutative `ℂ`-algebra `R` (`eq:gg-original-infinity-spin-connection`, L4860). -/
def i3ExteriorSquareMapOver {R : Type} [CommRing R] [Algebra ℂ R]
    (σ : R) (μ : Matrix (Fin 2) (Fin 2) R) (ρ : R) : Matrix (Fin 4) (Fin 4) R :=
  let iR : R := algebraMap ℂ R Complex.I
  let J := i3SympJOver R
  i3Block4 (ρ • J) ((-iR) • (J * μ)) ((-iR) • (μ.transpose * J)) (σ • J)

/-- Covariant alternating exterior-square map `ℱ(σ, μ, ρ) = [[ρ J, -i J μ], [-i μᵀ J, σ J]]`
over `ℂ` (Proposition I.3, L4860). -/
def i3ExteriorSquareMap (σ : ℂ) (μ : Matrix (Fin 2) (Fin 2) ℂ) (ρ : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  i3ExteriorSquareMapOver σ μ ρ

/-- Read a rank-six tractor vector `u = (σ, μ, ρ) : Fin 6 → ℂ` directly as a covariant
alternating `4 × 4` form `ℱ(σ, θ_μ, ρ)` on rank-four local twistors. -/
def i3ExteriorSquareOfTractor (u : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3ExteriorSquareMap (u 0) (i3SolderMat (trMu u)) (u 5)

/-- Explicit `4 × 4` antisymmetric Pfaffian `K₀₁ K₂₃ - K₀₂ K₁₃ + K₀₃ K₁₂` over any commutative
ring `R`, satisfying `2 Pf(ℱ(σ, μ, ρ)) = 2 σ ρ + 2 det μ = 2 σ ρ + g(μ, μ)`. -/
def i3Pfaffian4Over {R : Type} [CommRing R] (K : Matrix (Fin 4) (Fin 4) R) : R :=
  K 0 1 * K 2 3 - K 0 2 * K 1 3 + K 0 3 * K 1 2

/-- Explicit `4 × 4` antisymmetric Pfaffian over `ℂ`. -/
def i3Pfaffian4 (K : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  i3Pfaffian4Over K

/-- Covariant infinity twistor `I_{αβ} = diag(-c J, J)` over any commutative ring `R`
(with zero division by `c`; works uniformly at `c = 0` and over finite Taylor rings). -/
def i3InfinityCovOver (R : Type) [CommRing R] (c : R) : Matrix (Fin 4) (Fin 4) R :=
  i3Block4 ((-c) • i3SympJOver R) 0 0 (i3SympJOver R)

/-- Contravariant infinity twistor `I^{αβ} = diag(J, -c J)` over any commutative ring `R`
(with zero division by `c`; works uniformly at `c = 0` and over finite Taylor rings). -/
def i3InfinityContraOver (R : Type) [CommRing R] (c : R) : Matrix (Fin 4) (Fin 4) R :=
  i3Block4 (i3SympJOver R) 0 0 ((-c) • i3SympJOver R)

/-- Covariant infinity twistor `I_{αβ} = diag(-c J, J)` over `ℂ` (`eq:gg-original-infinity-product`). -/
def i3InfinityCov (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3InfinityCovOver ℂ c

/-- Contravariant infinity twistor `I^{αβ} = diag(J, -c J)` over `ℂ` (`eq:gg-original-infinity-product`). -/
def i3InfinityContra (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3InfinityContraOver ℂ c

/-! ### 3. Comparison Spinor Dictionary `ε_P` and Primary Transport (L4895–4968) -/

/-- Completely antisymmetric four-index Levi-Civita volume tensor `ε_{abcd}` normalized by
`ε_{0123} = 1` (manuscript L4925). -/
def i3LeviCivita4 (a b c d : Fin 4) : ℂ :=
  if a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d then 0
  else
    (if a < b then (1 : ℂ) else -1) *
    (if a < c then (1 : ℂ) else -1) *
    (if a < d then (1 : ℂ) else -1) *
    (if b < c then (1 : ℂ) else -1) *
    (if b < d then (1 : ℂ) else -1) *
    (if c < d then (1 : ℂ) else -1)

/-- Volume dual `(1/2) ∑_{ρ,σ} ε_{αβρσ} K_{ρσ}` on `4 × 4` alternating forms (manuscript L4943). -/
def i3VolumeDual4 (K : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun α β => (1 / 2 : ℂ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, i3LeviCivita4 α β ρ σ * K ρ σ

/-- Primary comparison lower two-spinor array `[ε^P_{AB}] = [ε^P_{A'B'}] = J` (manuscript L4899). -/
def i3ExtEpsLower : Matrix (Fin 2) (Fin 2) ℂ :=
  i3SympJ

/-- Primary comparison upper two-spinor array `[ε_P^{AB}] = [ε_P^{A'B'}] = J` (manuscript L4900,
opposite in sign to `FixedTangent.epsilonUpper = -J`). -/
def i3ExtEpsUpper : Matrix (Fin 2) (Fin 2) ℂ :=
  i3SympJ

/-- Primary comparison raising operation on the left: `u^A = ε_P^{AB} u_B` (manuscript L4903). -/
def i3ExtRaise (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  i3ExtEpsUpper.mulVec u

/-- Primary comparison lowering operation on the right: `u_A = u^B ε^P_{BA}` (manuscript L4904). -/
def i3ExtLower (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  i3ExtEpsLower.transpose.mulVec u

/-- Calibrated rank-four basis comparison matrix `[C] = Id_4` carrying `(ω^0, ω^1, π_{0'}, π_{1'})ᵀ`
to `(b_0, b_1, b_{0'}, b_{1'})` (manuscript L4919–4924). -/
def i3ExtBasisMap : Matrix (Fin 4) (Fin 4) ℂ :=
  1

/-- Primary cosmological parameter `λ_P = Λ_P / 6 = -Λ / 6 = -c` (manuscript L4895, L4928). -/
def i3ExtLambdaP (Λ : ℂ) : ℂ :=
  -Λ / 6

/-- Primary covariant infinity matrix `I^P_{αβ} = diag(λ_P ε^P_{AB}, ε_P^{A'B'})` (manuscript L4932). -/
def i3ExtInfinityCov (lamP : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3Block4 (lamP • i3ExtEpsLower) 0 0 i3ExtEpsUpper

/-- Primary contravariant infinity matrix `I_P^{αβ} = diag(ε_P^{AB}, λ_P ε^P_{A'B'})` (manuscript L4937). -/
def i3ExtInfinityContra (lamP : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3Block4 i3ExtEpsUpper 0 0 (lamP • i3ExtEpsLower)

/-- Lower spinor components of the Einstein Schouten tensor `P^P_{AA'BB'} = c ε^P_{AB} ε^P_{A'B'}`
(manuscript L4954). -/
def i3ExtSchoutenSpinor (c : ℂ) (A A' B B' : Fin 2) : ℂ :=
  c * i3ExtEpsLower A B * i3ExtEpsLower A' B'

/-- Ordered rank-four local-twistor column `(ω^0, ω^1, π_{0'}, π_{1'})ᵀ` (manuscript L4916). -/
def i3TwistorCol (ω π : Fin 2 → ℂ) : Fin 4 → ℂ :=
  ![ω 0, ω 1, π 0, π 1]

/-- Right-hand side of the primary local-twistor transport equations
`(-i t^{BB'} π_{B'}, -i t^{AA'} P^P_{AA'BB'} ω^B)` (manuscript L4965–4968). -/
def i3ExtTransportRHS (c : ℂ) (t : Matrix (Fin 2) (Fin 2) ℂ) (ω π : Fin 2 → ℂ) : Fin 4 → ℂ :=
  i3TwistorCol
    (fun B => -Complex.I * ∑ B' : Fin 2, t B B' * π B')
    (fun B' => -Complex.I * ∑ B : Fin 2,
      (∑ A : Fin 2, ∑ A' : Fin 2, t A A' * i3ExtSchoutenSpinor c A A' B B') * ω B)

/-! ### 4. Full-Spin Representation on Rank-Four Local Twistors -/

/-- Faithful rank-four local-twistor representation `L(A, B) = diag(A, B⁻ᵀ)` of `FullSpinGroup.Spin`
acting on columns `(ω^A, π_{A'})ᵀ`, retaining `L(FullSpinGroup.central) = -1_4 ≠ 1_4`. -/
def i3FullSpinMatrix (g : FullSpinGroup.Spin) : Matrix (Fin 4) (Fin 4) ℂ :=
  i3Block4 g.1.val 0 0 (g.2⁻¹.val).transpose

/-! ### 5. Lorentz Slice Primed Spinor Null Momentum and Celestial Sphere (L4983–4986) -/

/-- Lorentz-slice Hermitian null momentum matrix `P_{ab} = conj(π_a) π_b` of a primed spinor `π`
(Proposition I.3, manuscript L4983–4985). -/
def i3LorentzNullMom (π : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => star (π a) * π b

/-- Real trace `h = Re(P₀₀ + P₁₁)` of a `2 × 2` momentum matrix (`h > 0` on the positive null cone). -/
def i3LorentzTrace (P : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (P 0 0 + P 1 1).re

/-- Predicate defining the positive future null-momentum cone `𝒫_+`: Hermitian, determinant zero,
and strictly positive trace. -/
def i3IsPosNullMom (P : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  P.conjTranspose = P ∧ P.det = 0 ∧ 0 < i3LorentzTrace P

/-- Celestial sphere projection `n(P) = (2 Re P₀₁, 2 Im P₀₁, Re P₀₀ - Re P₁₁) / tr(P) ∈ S² ⊂ ℝ³`. -/
def i3CelestialVec (P : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  let h := i3LorentzTrace P
  ![(2 * (P 0 1).re) / h, (2 * (P 0 1).im) / h, ((P 0 0).re - (P 1 1).re) / h]

/-- Unit two-sphere predicate `n₀² + n₁² + n₂² = 1` in `ℝ³`. -/
def i3IsUnitSphere3 (n : Fin 3 → ℝ) : Prop :=
  (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1

/-- Unit-trace section `S² → 𝒫_+` reconstructing `P` with `tr P = 1` from `n ∈ S²`:
`P₀₀ = (1 + n₂)/2`, `P₁₁ = (1 - n₂)/2`, `P₀₁ = (n₀ + i n₁)/2`, `P₁₀ = (n₀ - i n₁)/2`. -/
def i3MomOfCelestial (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + n 2) / 2 : ℝ) : ℂ), (((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) / 2);
     (((n 0 : ℂ) - (n 1 : ℂ) * Complex.I) / 2), (((1 - n 2) / 2 : ℝ) : ℂ)]

/-! ### 6. Projective Fiber Collinearity over Commutative Rings (Finite-Jet Gluing) -/

/-- Projective collinearity of two columns `u, v ∈ R²` over a commutative ring `R`, expressed
without division as vanishing of their `2 × 2` determinant `u₀ v₁ - u₁ v₀ = 0`. -/
def i3ProjCollinear {R : Type} [CommRing R] (u v : Fin 2 → R) : Prop :=
  u 0 * v 1 - u 1 * v 0 = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
