module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_1_normal_spin_and_lorentz_duality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1
public import Mathlib.Analysis.Convex.Basic

/-!
# Proposition J.7: Typed Lorentz Antilinear Duality on Rank-4 Local Twistors, Finite Jets,
and Coupled Operator/Module Structures (`T_j_7_lorentz_antilinear_duality_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
**Appendix J.6 / Proposition J.7** (the v1.1 manuscript, L5326–5366)
with ZERO division by `c = Λ / 6` (valid for all `c ∈ ℂ` including `c = 0`, and for arbitrary
pre-admission Schouten endomorphisms):

1. **Algebraic Hermitian local-twistor duality `H_LT` & `J_LT` (L5339–5344)**:
   `H_LT^† = H_LT`, `H_LT^2 = 1_4`, `det H_LT = 1`, antilinearity of `J_LT(Z) = Z^† H_LT`,
   involutive companion square `J_LT^* ∘ J_LT = id` in compatible normalized spin frames, and
   Hermitian symmetry of the pairing `⟨J_LT(Z₁), Z₂⟩`.
2. **Full-spin equivariance for arbitrary complex paired objects & central sign retention (L5344, L5366)**:
   For arbitrary `g = (A, B) ∈ SL_2(ℂ) × SL_2(ℂ)` and `ι g = spinConj g = (conj B, conj A)`,
   `L(g) = g5FlatTwistorMatrix 0 g = diag(A, B⁻ᵀ)` satisfies `L(g)^† H_LT L(ι g) = H_LT` and
   `J_LT(L(g) Z) = J_LT(Z) L(ι g)⁻¹`, specializing to `L(g)^† H_LT L(g) = H_LT` for real Lorentz
   `IsRealLorentzSpin g`, and explicitly retaining `L(central) = -1_4 ≠ 1_4` (acting by `-1` on both
   `T_LT` and `T_LT^*` and commuting with `J_LT`).
3. **Pre-admission & Einstein connection compatibility and paired ODE parallel transport (L5346–5350)**:
   `Ω_1^† H_LT + H_LT Ω_2 = 0` for arbitrary pre-admission paired Schouten blocks `(P₁, θ₁)` /
   `(P₁^†, θ₁^†)` and trace-free Levi-Civita spin connections `(U₁, V₁)` / `(conj V₁, conj U₁)`,
   specializing to Einstein `P₁ = c θ₁` for ALL `c ∈ ℂ` (including `c = 0` and real `c ∈ ℝ`),
   yielding exact preservation `G_1(t)^† H_LT G_2(t) = H_LT` along paired real-time ODE paths and
   `G_1(t)^† H_LT G_2(conj t) = H_LT` along paired holomorphic complex-time ODE paths.
4. **Flag exchange, point-plane duality, and infinity-form duality (L5352–5366)**:
   `J_LT(0, π) = (π^†, 0)` exchanging `ℓ` with `Ann(h)`, exact annihilator characterization
   `j7PointPlaneAnn X = Ann(U_X)` and `J_LT(U_X) = Ann(U_{X^†})` (self-dual on the real slice
   `X^† = X`), and `H_LT⁻¹ conj(I_cov(c)) H_LT⁻ᵀ = I_contra(conj c)` for ALL `c ∈ ℂ` (including
   real `c ∈ ℝ` and `c = 0`, where `I_cov(0) * I_contra(0) = 0`).
5. **Finite jet-ring antilinear conjugation `j7JetConj` on `JetAlgebra M = ℂ[ε] / (ε^{M+1})`**:
   Involutive `ℂ`-antilinear ring automorphism fixing `parameter M`, matching
   `j^M f(ε) ↦ j^M conj(f(conj ε))` on every analytic germ `f` at `0` without forcing `ε` real, and
   commuting with infinity-form duality, full-spin equivariance (`det A = det B = 1`), and
   pre-admission connection compatibility over `JetAlgebra M`.
6. **Coupled compatibility with `T_8_4_real_spin_arrows_v1`, `T_h_4c2d_real_structure_transport_v1`,
   and `T_g_5d_coupled_lorentz_op_lift_v1`**:
   Real Lorentz spin arrows (`IsRealLorentzSpin A ↔ spinConj A = A`, `IsSourceArrow` conjugation
   equivariance, separation of `central` on `T_LT` vs kernel `{1, central}` on `SO⁺(1,3)`),
   transport of operator real-structure square `(Z1, Z1_c) ↦ (k Z1, k_c Z1_c)`, and explicit
   coupled operator/module Real-structure witness with local `ℂ`-linear analyticity-preserving
   module maps `(j_U, j_cU)` satisfying exact antilinear semilinearity over `(J_U, J_cU)` (ruling
   swap `q¹ ↔ q²`), contrasting the nontrivial module-level unitary square `Z_U ≠ 1` (and
   antilinear `J_U ∘ conj ≠ ^*`) against the normalized rank-4 geometric duality square
   `J_LT^* ∘ J_LT = id`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators Matrix

/-- Proposition J.7 (manuscript L5326–5366): typed antilinear local-twistor duality `J_LT`,
full-spin equivariance, pre-admission/Einstein connection & ODE compatibility, flag/point-plane/
infinity duality (valid at `c = 0`), finite-jet antilinear conjugation, and coupled H.4/G.5/8.4
compatibility. -/
def T_j_7_lorentz_antilinear_duality_v1 : Prop :=
  -- (1) Algebraic Hermitian local-twistor duality H_LT and antilinear J_LT
  (j7HermitianH.conjTranspose = j7HermitianH ∧
   j7HermitianH * j7HermitianH = 1 ∧
   j7HermitianH.det = 1 ∧
   j7HermitianH⁻¹ = j7HermitianH ∧
   (∀ Z₁ Z₂ : Fin 4 → ℂ, j7AntilinearDual (Z₁ + Z₂) = j7AntilinearDual Z₁ + j7AntilinearDual Z₂) ∧
   (∀ (a : ℂ) (Z : Fin 4 → ℂ), j7AntilinearDual (a • Z) = star a • j7AntilinearDual Z) ∧
   (∀ Z : Fin 4 → ℂ, j7AntilinearDualComp (j7AntilinearDual Z) = Z) ∧
   (∀ W : Fin 4 → ℂ, j7AntilinearDual (j7AntilinearDualComp W) = W) ∧
   (∀ Z₁ Z₂ : Fin 4 → ℂ,
     star (dotProduct (j7AntilinearDual Z₁) Z₂) = dotProduct (j7AntilinearDual Z₂) Z₁)) ∧
  -- (2) Full-spin equivariance on arbitrary complex paired objects, real Lorentz specialization,
  --     and central Spin element (-1, -1) ↦ -1_4 ≠ 1_4
  ((∀ g : FullSpinGroup.Spin,
      j7FullSpinMatrix g = g5FlatTwistorMatrix 0 g ∧
      (j7FullSpinMatrix g).det = 1 ∧
      (j7FullSpinMatrix g).conjTranspose * j7HermitianH * j7FullSpinMatrix (spinConj g) =
        j7HermitianH ∧
      ∀ Z : Fin 4 → ℂ,
        j7AntilinearDual ((j7FullSpinMatrix g).mulVec Z) =
          Matrix.vecMul (j7AntilinearDual Z) (j7FullSpinMatrix (spinConj g)⁻¹)) ∧
   j7FullSpinMatrix 1 = 1 ∧
   (∀ g₁ g₂ : FullSpinGroup.Spin,
      j7FullSpinMatrix (g₁ * g₂) = j7FullSpinMatrix g₁ * j7FullSpinMatrix g₂) ∧
   (∀ g : FullSpinGroup.Spin, IsRealLorentzSpin g →
      (j7FullSpinMatrix g).conjTranspose * j7HermitianH * j7FullSpinMatrix g = j7HermitianH) ∧
   j7FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
   j7FullSpinMatrix FullSpinGroup.central ≠ 1 ∧
   (∀ Z : Fin 4 → ℂ,
      j7AntilinearDual ((j7FullSpinMatrix FullSpinGroup.central).mulVec Z) = -j7AntilinearDual Z ∧
      Matrix.vecMul (j7AntilinearDual Z) (j7FullSpinMatrix (spinConj FullSpinGroup.central)⁻¹) =
        -j7AntilinearDual Z)) ∧
  -- (3) Pre-admission & Einstein connection compatibility and paired ODE parallel transport
  ((∀ v : Point, j1PointToMat (LorentzWavePair.sigma v) = (j1PointToMat v).conjTranspose) ∧
   (∀ (U₁ V₁ P₁ θ₁ : Matrix (Fin 2) (Fin 2) ℂ),
      (j1SpinConnBlock P₁ θ₁).conjTranspose * j7HermitianH +
        j7HermitianH * j1SpinConnBlock P₁.conjTranspose θ₁.conjTranspose = 0 ∧
      (j1FullSpinConn U₁ V₁ P₁ θ₁).conjTranspose * j7HermitianH +
        j7HermitianH * j1FullSpinConn (V₁.map (starRingEnd ℂ)) (U₁.map (starRingEnd ℂ))
          P₁.conjTranspose θ₁.conjTranspose = 0) ∧
   (∀ (c : ℂ) (θ : Matrix (Fin 2) (Fin 2) ℂ),
      (j1SpinConnBlock (c • θ) θ).conjTranspose * j7HermitianH +
        j7HermitianH * j1SpinConnBlock (star c • θ.conjTranspose) θ.conjTranspose = 0) ∧
   (∀ (U P θ : Matrix (Fin 2) (Fin 2) ℂ), P.conjTranspose = P → θ.conjTranspose = θ →
      (j1FullSpinConn U (U.map (starRingEnd ℂ)) P θ).conjTranspose * j7HermitianH +
        j7HermitianH * j1FullSpinConn U (U.map (starRingEnd ℂ)) P θ = 0) ∧
   (∀ (I : Set ℝ) (G₁ G₂ A₁ A₂ : ℝ → Matrix (Fin 4) (Fin 4) ℂ),
      Convex ℝ I → (0 : ℝ) ∈ I →
      G₁ 0 = 1 → G₂ 0 = 1 →
      (∀ t ∈ I, ∀ i j : Fin 4, HasDerivAt (fun s => G₁ s i j) (-(A₁ t * G₁ t) i j) t) →
      (∀ t ∈ I, ∀ i j : Fin 4, HasDerivAt (fun s => G₂ s i j) (-(A₂ t * G₂ t) i j) t) →
      (∀ t ∈ I, (A₁ t).conjTranspose * j7HermitianH + j7HermitianH * A₂ t = 0) →
      ∀ t ∈ I,
        (G₁ t).conjTranspose * j7HermitianH * G₂ t = j7HermitianH ∧
        ∀ Z Z' : Fin 4 → ℂ,
          dotProduct (j7AntilinearDual ((G₁ t).mulVec Z)) ((G₂ t).mulVec Z') =
            dotProduct (j7AntilinearDual Z) Z') ∧
   (∀ {r : ℝ}, 0 < r →
      ∀ (G₁ G₂ A₁ A₂ : ℂ → Matrix (Fin 4) (Fin 4) ℂ),
        G₁ 0 = 1 → G₂ 0 = 1 →
        (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ i j : Fin 4,
          HasDerivAt (fun s => G₁ s i j) (-(A₁ t * G₁ t) i j) t) →
        (∀ t ∈ Metric.ball (0 : ℂ) r, ∀ i j : Fin 4,
          HasDerivAt (fun s => G₂ s i j) (-(A₂ t * G₂ t) i j) t) →
        (∀ t ∈ Metric.ball (0 : ℂ) r,
          (A₁ t).conjTranspose * j7HermitianH + j7HermitianH * A₂ (star t) = 0) →
        ∀ t ∈ Metric.ball (0 : ℂ) r,
          (G₁ t).conjTranspose * j7HermitianH * G₂ (star t) = j7HermitianH ∧
          ∀ Z Z' : Fin 4 → ℂ,
            dotProduct (j7AntilinearDual ((G₁ t).mulVec Z)) ((G₂ (star t)).mulVec Z') =
              dotProduct (j7AntilinearDual Z) Z')) ∧
  -- (4) Flag exchange, point-plane duality, and infinity-form duality (all c ∈ ℂ, including c = 0)
  ((∀ π : Fin 2 → ℂ, j7AntilinearDual (j1Vec4 0 π) = j1Vec4 (fun i => star (π i)) 0) ∧
   (∀ κ : Fin 2 → ℂ, j7AntilinearDual (j1Vec4 κ 0) = j1Vec4 0 (fun i => star (κ i))) ∧
   (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      j7PointPlaneAnn X = {W : Fin 4 → ℂ | ∀ Z ∈ j7PointPlane X, dotProduct W Z = 0} ∧
      j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X.conjTranspose ∧
      (X.conjTranspose = X → j7AntilinearDual '' j7PointPlane X = j7PointPlaneAnn X)) ∧
   (∀ c : ℂ,
      j7HermitianH⁻¹ * (j7InfinityCov c).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose =
        j7InfinityContra (star c) ∧
      j7InfinityCov c * j7InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      2 * j1Pfaffian4 (j7InfinityCov c) = -2 * c) ∧
   (∀ c : ℝ,
      j7HermitianH⁻¹ * (j7InfinityCov (c : ℂ)).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose =
        j7InfinityContra (c : ℂ)) ∧
   (j7HermitianH⁻¹ * (j7InfinityCov (0 : ℂ)).map (starRingEnd ℂ) * j7HermitianH⁻¹.transpose =
      j7InfinityContra (0 : ℂ) ∧
    j7InfinityCov (0 : ℂ) * j7InfinityContra (0 : ℂ) = 0)) ∧
  -- (5) Finite jet-ring antilinear conjugation j7JetConj on JetAlgebra M = ℂ[ε]/(ε^{M+1})
  ((∀ (M : ℕ),
      j7JetConj M 0 = 0 ∧
      j7JetConj M 1 = 1 ∧
      j7JetConj M (parameter M) = parameter M ∧
      (∀ x y : JetAlgebra M, j7JetConj M (x + y) = j7JetConj M x + j7JetConj M y) ∧
      (∀ x y : JetAlgebra M, j7JetConj M (x * y) = j7JetConj M x * j7JetConj M y) ∧
      (∀ x : JetAlgebra M, j7JetConj M (j7JetConj M x) = x) ∧
      (∀ z : ℂ, j7JetConj M (algebraMap ℂ (JetAlgebra M) z) =
        algebraMap ℂ (JetAlgebra M) (star z))) ∧
   (∀ (M : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
      j7JetConj M (jetTrunc M f) = jetTrunc M (fun ε => star (f (star ε)))) ∧
   (∀ (M : ℕ) (c : JetAlgebra M),
      j7HermitianHOver (JetAlgebra M) * j7JetMatConj M (j7InfinityCov c) *
          (j7HermitianHOver (JetAlgebra M)).transpose =
        j7InfinityContra (j7JetConj M c) ∧
      j7InfinityCov c * j7InfinityContra c = c • (1 : Matrix (Fin 4) (Fin 4) (JetAlgebra M))) ∧
   (∀ (M : ℕ) (A B : Matrix (Fin 2) (Fin 2) (JetAlgebra M)),
      A.det = 1 → B.det = 1 →
      let L := j7SpinFactorOver (JetAlgebra M) A B
      let L_conj := j7SpinFactorOver (JetAlgebra M) (j7JetMatConj M B) (j7JetMatConj M A)
      j7JetMatConjTranspose M L * j7HermitianHOver (JetAlgebra M) * L_conj =
        j7HermitianHOver (JetAlgebra M)) ∧
   (∀ (M : ℕ) (P₁ θ₁ : Matrix (Fin 2) (Fin 2) (JetAlgebra M)),
      let I_M : JetAlgebra M := algebraMap ℂ (JetAlgebra M) Complex.I
      let Ω₁ := j1Block4 0 (I_M • θ₁) (I_M • j1Adj2 P₁) 0
      let Ω₂ := j1Block4 0 (I_M • j7JetMatConjTranspose M θ₁)
        (I_M • j1Adj2 (j7JetMatConjTranspose M P₁)) 0
      j7JetMatConjTranspose M Ω₁ * j7HermitianHOver (JetAlgebra M) +
        j7HermitianHOver (JetAlgebra M) * Ω₂ = 0)) ∧
  -- (6) Coupled compatibility with T_8_4_real_spin_arrows_v1, T_h_4c2d_real_structure_transport_v1,
  --     and T_g_5d_coupled_lorentz_op_lift_v1 (distinguishing rank-4 geometric square id from
  --     module-level normalized unitary square Z_U and complex-linear formal adjoint)
  ((∀ A : FullSpinGroup.Spin,
      (IsRealLorentzSpin A ↔ spinConj A = A) ∧
      spinConj (spinConj A) = A ∧
      (IsRealLorentzSpin A →
        (realLorentzMatrix A = 1 ↔ A = 1 ∨ A = FullSpinGroup.central))) ∧
   realLorentzMatrix FullSpinGroup.central = 1 ∧
   j7FullSpinMatrix FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
   (∀ (Λ : ℂ) (U V : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin),
      IsSourceArrow Λ U a A V →
      IsSourceArrow (star Λ) (recordConjFreeLists U)
        (LorentzWavePair.sigma a) (spinConj A) (recordConjFreeLists V)) ∧
   (∀ (U1 U1c U2 U2c : Set F1PhasePt)
      (ΦJ1 ΦJ1c Φk ΦkInv Φkc : F1PhasePt → F1PhasePt)
      (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 Z1_c : F1ZSym),
      Set.MapsTo ΦJ1c U1 (f1ConjPhaseSet U1c) →
      Set.MapsTo Φk U2 U1 →
      Set.MapsTo Φkc U2c U1c →
      f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)) →
      f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)) →
      f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)) →
      f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)) →
      f1IsLocalOpMap U1c U2c k_c (fun f q => f (Φkc q)) →
      g5SatisfiesRealSquare U1 U1 U1c J1 J1_c Z1 Z1_c →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1c Q → f1ZEqOn U1c (k_cInv (k_c Q)) Q) →
      (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P → f1ZEqOn U2 (k (kInv P)) P) →
      (∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1 Q → f1ZEqOn U1 (kInv (k Q)) Q) →
      let J2 : F1ZSym → F1ZSym := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P))))
      let J2_c : F1ZSym → F1ZSym := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
      g5SatisfiesRealSquare U2 U2 U2c J2 J2_c (k Z1) (k_c Z1_c)) ∧
   (∃ (J_U J_cU : F1ZSym → F1ZSym)
      (EJ_U EJ_cU : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Z_U Z_cU : F1ZSym) (j_U j_cU : G1ModForm → G1ModForm),
      let W := g1ConeDom Set.univ
      f1IsLocalOpMap f1ConicSector f1ConicSector J_U EJ_U ∧
      f1IsLocalOpMap f1ConicSector f1ConicSector J_cU EJ_cU ∧
      g5SatisfiesRealSquare f1ConicSector f1ConicSector f1ConicSector J_U J_cU Z_U Z_cU ∧
      g5SatisfiesRealModSquare W W j_U j_cU Z_U ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_U f) (j_U g)) ∧
       (∀ f g, g1ModEqOn W (j_U (g1ModAdd f g)) (g1ModAdd (j_U f) (j_U g))) ∧
       (∀ c f, g1ModEqOn W (j_U (g1ModSmul c f)) (g1ModSmul c (j_U f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_U f)) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_U (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_U (f1ZConj P)) (j_U (g5ModFormConj f))))) ∧
      ((∀ f g, g1ModEqOn W f g → g1ModEqOn W (j_cU f) (j_cU g)) ∧
       (∀ f g, g1ModEqOn W (j_cU (g1ModAdd f g)) (g1ModAdd (j_cU f) (j_cU g))) ∧
       (∀ c f, g1ModEqOn W (j_cU (g1ModSmul c f)) (g1ModSmul c (j_cU f))) ∧
       (∀ d f, g1ModIsAnalytic d W f → g1ModIsAnalytic d W (j_cU f)) ∧
       (∀ (m d : ℤ) (P : F1ZSym) (f : G1ModForm),
         f1ZIsAnalytic m f1ConicSector P → g1ModIsAnalytic d W f →
         g1ModEqOn W (j_cU (g5ModFormConj (g1Act m P f)))
           (g1Act m (J_cU (f1ZConj P)) (j_cU (g5ModFormConj f))))) ∧
      ∃ q ∈ f1ConicSector,
        Z_U (-1) q.1 q.2 ≠ 0 ∧
        g5Ad Z_U 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 ∧
        J_U (f1ZConj (f1ZSmul Complex.I f1ZOne)) 0 q.1 q.2 ≠
          f1ZAdjoint 0 (f1ZSmul Complex.I f1ZOne) 0 q.1 q.2 ∧
        j_U g1ModGen 1 ![0, 0] 1 ≠ 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
