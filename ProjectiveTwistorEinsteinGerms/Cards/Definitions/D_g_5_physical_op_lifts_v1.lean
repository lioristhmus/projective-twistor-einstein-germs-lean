module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

/-!
# Appendix G.5 & Proposition 9.9 Pure Definitions: Physical Operator Lifts,
Module Comparisons, Full-Spin Hom Bijection, and Coupled Lorentz Reality
(`D_g_5_physical_op_lifts_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms; uses ONLY the
immutable data types `IndependentOperatorTuple` and `OpPhysicalComparison` from `D_h_1` and
ZERO Section-2 predicates from `D_h_1_independent_operator_v1`) extending
`D_f_4_analytic_transport_v1`, `D_g_1_relative_sky_modules_v1`, and `D_h_1_independent_operator_v1`
with the shared interfaces for Theorem G.5 and Proposition 9.9
(the v1.1 manuscript, L1955–1962 and L4454–4535):

1. **Nonlinear physical amplitude family & flat `ε = 0` reference lift
   (`eq:gg-op-physical-amplitude`, L4464–4479)**:
   `g5ScaleFreeLists`, `g5IsPhysicalAmplitudeFamily`, `g5FlatTwistorMatrix` (exact `det = 1`
   homogeneous twistor action of `(a, A) ∈ Point × (SL_2 × SL_2)` retaining `central ↦ -I_4`),
   `g5FlatTransMatrix`, `g5FlatTransVec`, `g5FlatSpinPlusMatrix`, `g5UnimodAffinePhase`, and
   `g5UnimodAffineOpLift`.
2. **Sheaf-local operator maps, unitary normalized conjugation, and physical overlap descent
   (`eq:gg-op-physical-descent`, L4480–4492)**:
   `g5IsSheafLocalOpMap`, `g5Ad`, `g5IsNormalizedUnitary`, `g5SatisfiesOpPhysicalDescent`,
   `g5SatisfiesBothAssocDescent`, and the explicit normalized unitary exponential `g5ExpInvP0`.
3. **Physical module descent & full-spin comparison constructors
   (`eq:gg-op-physical-module-descent`, L4493–4506)**:
   `g5IsModPhysicalDescent`, `g5IdOpPhysicalComparison`, and `g5SpinTwistOpComp`.
4. **Coupled Lorentz antilinear lift, compatible root phase, and Real module square
   (`eq:gg-op-real-square`, `eq:gg-op-real-module-square`, L4508–4532)**:
   `g5ConjPhasePt`, `g5ModFormConj`, `g5ModFormConjDom`, `g5RulingSwapMatrix`,
   `g5IsCompatibleLorentzPhase`, `g5RealConeLocus`, `g5SingleFactorAntipodal`,
   `g5SingleFactorSpinorAntipodal`, `g5SatisfiesRealSquare`, and `g5SatisfiesRealModSquare`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-! ### 1. Nonlinear Physical Amplitude Family and Flat `ε = 0` Reference Lift -/

/-- Linear amplitude scaling `(ε U)` of a complete free curvature record list `U`. -/
def g5ScaleFreeLists (eps : ℂ) (U : Spinor.FreeLists ℂ) : Spinor.FreeLists ℂ :=
  fun r => (eps • (U r).1, eps • (U r).2)

/-- Nonlinear physical amplitude family `U_ε = (ε U; ε Λ)`, `V_ε = R_{a, A}(U_ε)`
(`eq:gg-op-physical-amplitude`, manuscript L4469–4474). In general `V_ε ≠ ε R_{a, A}(U)`. -/
def g5IsPhysicalAmplitudeFamily (Lam : ℂ) (U : Spinor.FreeLists ℂ)
    (a : Point) (A : FullSpinGroup.Spin) (D_eps : Set ℂ)
    (V : ℂ → Spinor.FreeLists ℂ) : Prop :=
  ∀ eps ∈ D_eps, IsSourceArrow (eps * Lam) (g5ScaleFreeLists eps U) a A (V eps)

/-- `2 × 2` spinor-index matrix `T_a i j = a (i, j)` representing a flat spacetime translation `a`. -/
def g5PointMatrix (a : Point) : Matrix SpinIndex SpinIndex ℂ :=
  fun i j => a (i, j)

/-- Exact `4 × 4` homogeneous twistor matrix of a flat translation `a` and full spin lift
`A = (A_+, A_-) ∈ SL_2 × SL_2` on `(ω⁰, ω¹, π_{0'}, π_{1'})`: block upper-triangular
`[[A_+, T_a (A_-⁻¹)ᵀ], [0, (A_-⁻¹)ᵀ]]` of determinant `1`, mapping `(0, central) ↦ -I_4 ≠ I_4`
(manuscript L4478). -/
def g5FlatTwistorMatrix (a : Point) (A : FullSpinGroup.Spin) : Matrix (Fin 4) (Fin 4) ℂ :=
  let B : Matrix SpinIndex SpinIndex ℂ := ((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose
  let T : Matrix SpinIndex SpinIndex ℂ := g5PointMatrix a * B
  !![A.1 0 0, A.1 0 1, T 0 0, T 0 1;
     A.1 1 0, A.1 1 1, T 1 0, T 1 1;
     0,       0,       B 0 0, B 0 1;
     0,       0,       B 1 0, B 1 1]

/-- Unimodular `3 × 3` matrix for flat spacetime translation `a` on affine twistor coordinates
`(w⁰, w¹, ζ) ↦ (w⁰ + a_{00} + a_{01} ζ, w¹ + a_{10} + a_{11} ζ, ζ)`. -/
def g5FlatTransMatrix (a : Point) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, a (0, 1);
     0, 1, a (1, 1);
     0, 0, 1]

/-- Translation vector `(a_{00}, a_{10}, 0)` for flat spacetime translation `a` on `(w⁰, w¹, ζ)`. -/
def g5FlatTransVec (a : Point) : F1Coord :=
  ![a (0, 0), a (1, 0), 0]

/-- Unimodular `3 × 3` matrix for the unprimed spin factor `A_+ ∈ SL_2(ℂ)` on `(w⁰, w¹, ζ)`. -/
def g5FlatSpinPlusMatrix (A : FullSpinGroup.Factor) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![A 0 0, A 0 1, 0;
     A 1 0, A 1 1, 0;
     0,     0,     1]

/-- Exact cotangent lift `(y, p) ↦ (M y + b, (M⁻¹)ᵀ p)` of a unimodular affine base map `y ↦ M y + b`. -/
def g5UnimodAffinePhase (M : Matrix (Fin 3) (Fin 3) ℂ) (b : F1Coord) (q : F1PhasePt) : F1PhasePt :=
  (M.mulVec q.1 + b, M⁻¹.transpose.mulVec q.2)

/-- Exact half-density reference quantum lift of a unimodular affine base substitution `y ↦ M y + b`
(`det M = 1`) on `ℤ`-graded total symbols (manuscript L4478). -/
def g5UnimodAffineOpLift (M : Matrix (Fin 3) (Fin 3) ℂ) (b : F1Coord) (P : F1ZSym) : F1ZSym :=
  fun d y p =>
    let q' := g5UnimodAffinePhase M b (y, p)
    P d q'.1 q'.2

/-! ### 2. Sheaf-Local Operator Maps, Unitary Inner Conjugation, and Physical Overlap Descent -/

/-- Sheaf-local analytic microdifferential operator morphism `(φ, Φ)` on `(U_src, U_tgt)`:
for every pair of conic open subsets `A ⊆ U_src` and `B ⊆ U_tgt` with `Φ(B) ⊆ A`, `φ` restricts
to `f1IsLocalOpMap A B φ (f4ClassicalPullback Φ)`. -/
def g5IsSheafLocalOpMap (U_src U_tgt : Set F1PhasePt)
    (φ : F1ZSym → F1ZSym) (Φ : F1PhasePt → F1PhasePt) : Prop :=
  IsOpen U_src ∧ f1IsConic U_src ∧ IsOpen U_tgt ∧ f1IsConic U_tgt ∧
  (∀ q ∈ U_tgt, Φ q ∈ U_src) ∧
  ∀ (A B : Set F1PhasePt),
    IsOpen A → f1IsConic A → A ⊆ U_src →
    IsOpen B → f1IsConic B → B ⊆ U_tgt →
    (∀ q ∈ B, Φ q ∈ A) →
    f1IsLocalOpMap A B φ (f4ClassicalPullback Φ)

/-- Unitary inner conjugation `Ad(T)(P) = T ∘ P ∘ T^*` on order-`m` symbols. -/
def g5Ad (T : F1ZSym) (m : ℤ) (P : F1ZSym) : F1ZSym :=
  f1ZProd m 0 (f1ZProd 0 m T P) (f1ZAdjoint 0 T)

/-- Analytic normalized unitary order-zero unit predicate (`T ∈ 1 + F_{-1}`, `T^* T = T T^* = 1`). -/
def g5IsNormalizedUnitary (U : Set F1PhasePt) (T : F1ZSym) : Prop :=
  f1ZIsAnalytic 0 U T ∧
  f1FirstUnitClass U T ∧
  f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 T) T) f1ZOne ∧
  f1ZEqOn U (f1ZProd 0 0 T (f1ZAdjoint 0 T)) f1ZOne

/-- First overlap descent equation `k_i ∘ φ^V_{ij} = Ad(T_{ij}) ∘ φ^U_{ij} ∘ k_j`
(`eq:gg-op-physical-descent`, manuscript L4484–4485). -/
def g5SatisfiesOpPhysicalDescent (U_Vj W_ij : Set F1PhasePt)
    (k_i k_j φV_ij φU_ij : F1ZSym → F1ZSym) (T_ij : F1ZSym) : Prop :=
  ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_Vj P →
    f1ZEqOn W_ij (k_i (φV_ij P)) (g5Ad T_ij m (φU_ij (k_j P)))

/-- Second overlap descent / associator coherence equation
`T_{ij} φ^U_{ij}(T_{jk}) C^U_{ijk} = k_i(C^V_{ijk}) T_{ik}` retaining BOTH original associators
`C^U_{ijk}` and `C^V_{ijk}` (`eq:gg-op-physical-descent`, manuscript L4486–4487). -/
def g5SatisfiesBothAssocDescent (W_ijk : Set F1PhasePt)
    (k_i φU_ij : F1ZSym → F1ZSym) (T_ij T_jk T_ik C_U C_V : F1ZSym) : Prop :=
  f1ZEqOn W_ijk
    (f1ZProd 0 0 (f1ZProd 0 0 T_ij (φU_ij T_jk)) C_U)
    (f1ZProd 0 0 (k_i C_V) T_ik)

/-- Explicit normalized unitary analytic exponential `exp(c / p₀)` on `f1ConicSector`
(`(exp(c / p₀))_{-r} = (r!)⁻¹ (c / p₀)^r`), yielding concrete non-central witnesses for
`T_{ij} ≠ 1`, `C^U, C^V ≠ 1`, and `Z_U ≠ 1`. -/
def g5ExpInvP0 (c : ℂ) : F1ZSym :=
  fun d _ p =>
    if d ≤ 0 then (((0 - d).toNat.factorial : ℂ))⁻¹ * (c / p 0) ^ (0 - d).toNat else 0

/-! ### 3. Framed Module Comparison Descent and Full-Spin Comparison Constructors -/

/-- Exact module overlap descent equation `F_i ∘ τ^V_{ij} = T_{ij} · τ^U_{ij} ∘ F_j`
(`eq:gg-op-physical-module-descent`, manuscript L4502–4504). -/
def g5IsModPhysicalDescent (W_Vj W_Ui : Set G1ModPt) (T_ij : F1ZSym)
    (F_i F_j τV_ij τU_ij : G1ModForm → G1ModForm) : Prop :=
  ∀ (d : ℤ) (f : G1ModForm), g1ModIsAnalytic d W_Vj f →
    g1ModEqOn W_Ui (F_i (τV_ij f)) (g3ActDeg0 T_ij (τU_ij (F_j f)))

/-- Canonical identity physical operator comparison on an operator tuple `O` carrying an
arbitrary full spin lift `A ∈ SL_2 × SL_2` (in particular `1` or `FullSpinGroup.central`),
with `kOp i j = O.phiOp j i`, `TOp i1 i2 j1 j2 = O.COp j1 i1 i2 ∘ (O.COp j1 j2 i2)^*`,
and `FMod i j = O.tauMod 0 j i`. -/
def g5IdOpPhysicalComparison {ι : Type} (O : IndependentOperatorTuple ι)
    (A : FullSpinGroup.Spin) : OpPhysicalComparison ι ι where
  affHom := idCalibratedAffineHom (opToCalibratedAffine O)
  spin := A
  kOp := fun i j => O.phiOp j i
  TOp := fun i1 i2 j1 j2 => f1ZProd 0 0 (O.COp j1 i1 i2) (f1ZAdjoint 0 (O.COp j1 j2 i2))
  FMod := fun i j => O.tauMod 0 j i

/-- Multiply the full spin label of an `OpPhysicalComparison` on the left by `S ∈ SL_2 × SL_2`
(in particular `FullSpinGroup.central`), leaving the contact/affine and operator data unchanged. -/
def g5SpinTwistOpComp {ι κ : Type} (S : FullSpinGroup.Spin)
    (c : OpPhysicalComparison ι κ) : OpPhysicalComparison ι κ :=
  { c with spin := S * c.spin }

/-! ### 4. Coupled Lorentz Antilinear Lift, Compatible Root Phase, and Real Module Square -/

/-- Antilinear phase-space involution `(y, p) ↦ (conjVec y, conjVec p)`. -/
def g5ConjPhasePt (q : F1PhasePt) : F1PhasePt :=
  (conjVec q.1, conjVec q.2)

/-- Antilinear conjugation on `ℳ_0` normal forms swapping the two `ℙ¹` rulings
`(q¹, q²) ↦ (star q², star q¹)` and conjugating `t` (matching `opModSecConj` and `conjAngular`). -/
def g5ModFormConj (m : G1ModForm) : G1ModForm :=
  fun r q t => star (m r ![star (q 1), star (q 0)] (star t))

/-- Ruling-swapped conjugate cone domain `{(q, t) : ((star q², star q¹), star t) ∈ W}`. -/
def g5ModFormConjDom (W : Set G1ModPt) : Set G1ModPt :=
  {qt | (![star (qt.1 1), star (qt.1 0)], star qt.2) ∈ W}

/-- `2 × 2` ruling-exchange Jacobian matrix `[[0, 1], [1, 0]]` whose determinant `-1` reflects
the reversal of the top-form wedge `dq¹ ∧ dq² ↦ dq² ∧ dq¹ = -dq¹ ∧ dq²` (manuscript L4520). -/
def g5RulingSwapMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Compatible Lorentz half-form phase `η ∈ U(1)` compensating the ruling-exchange wedge minus
sign (`η² = -1`) while preserving antilinear square `+1` (`η * star η = 1`; manuscript L4520). -/
def g5IsCompatibleLorentzPhase (eta : ℂ) : Prop :=
  eta ^ 2 = -1 ∧ eta * star eta = 1

/-- Real null-direction locus `{x ∈ 𝒬̂ : conjQuadricPt x = x}` inside the complete-sky cone
`𝒬̂ = 𝒪(-1,-1)^\times` (manuscript L4520). -/
def g5RealConeLocus : Set F1QuadricPt :=
  {x ∈ f1SkyConeSet | conjQuadricPt x = x}

/-- Single-factor antipodal involution `(z₁, z₂) ↦ (-1 / z̄₁, z₂)` on affine `ℙ¹ × ℙ¹`,
contrasted against the ruling-exchanging coupled Lorentz operation `conjAngular` (L4530). -/
def g5SingleFactorAntipodal (z : ℂ × ℂ) : ℂ × ℂ :=
  (-(star z.1)⁻¹, z.2)

/-- Homogeneous single-factor antipodal map `(u₀, u₁) ↦ (-ū₁, ū₀)` on `ℂ²`, whose antilinear
square is `-id` (contrasted against the coupled Lorentz square `+1`, L4520 & L4530). -/
def g5SingleFactorSpinorAntipodal (u : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![-star (u 1), star (u 0)]

/-- Exact operator Real-structure square equations `J_{𝔠U} ∘ J̄_U = Ad(Z_U)` and
`J_U(Z̄_U) = Z_{𝔠U}` (`eq:gg-op-real-square`, manuscript L4512–4516). -/
def g5SatisfiesRealSquare (U_src D_sq D_sqSwap : Set F1PhasePt)
    (J_U J_cU : F1ZSym → F1ZSym) (Z_U Z_cU : F1ZSym) : Prop :=
  g5IsNormalizedUnitary D_sq Z_U ∧
  g5IsNormalizedUnitary D_sqSwap Z_cU ∧
  (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
    f1ZEqOn D_sq (J_cU (f1ZConj (J_U (f1ZConj P)))) (g5Ad Z_U m P)) ∧
  f1ZEqOn D_sqSwap (J_U (f1ZConj Z_U)) Z_cU

/-- Exact framed Real-module square equation `j_{𝔠U} ∘ j̄_U = Z_U · (-)`
(`eq:gg-op-real-module-square`, manuscript L4526–4528). -/
def g5SatisfiesRealModSquare (W_src W_sq : Set G1ModPt)
    (j_U j_cU : G1ModForm → G1ModForm) (Z_U : F1ZSym) : Prop :=
  ∀ (d : ℤ) (m : G1ModForm), g1ModIsAnalytic d W_src m →
    g1ModEqOn W_sq (j_cU (g5ModFormConj (j_U (g5ModFormConj m)))) (g3ActDeg0 Z_U m)

end ProjectiveTwistorEinsteinGerms.Cards

end
