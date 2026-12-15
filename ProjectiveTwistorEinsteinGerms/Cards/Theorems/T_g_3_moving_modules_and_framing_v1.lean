module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.3 & G.4: Moving Modules, Exact Algebroid Descent, and Whole-Parameter Framing
(`T_g_3_moving_modules_and_framing_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
**Theorem G.3** (manuscript lines 4374–4436) and **Proposition G.4** (manuscript lines 4439–4451)
parameterized cleanly over any analytic coherent operator descent on `D_f_1_microdiff_algebra_v1`,
with buffered nested domains, distinct/nested transverse radii across source and target tubes,
non-unit radial multipliers (`f1IsHomog 0`), `q`-dependent half-root normalization along moving
calibrated sections, an end-to-end Theorem G.3 assembly conjunct, an analytic-guarded Schur lemma,
a Prop G.4 bridge to buffered framed module comparisons, and concrete nontrivial witnesses:

1. **Relative canonical-line comparison, cone half-form descent, and base-line twist contrast
   (`eq:gg-module-relative-canonical-base`)**:
   Block-triangular submersion Jacobian determinant `det (g3SubmersionJac A B D) = det A * det D`
   giving `K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}`; cone volume radial invariance
   `det (g3ConeFormMatrix J a0 a1) = det J` showing `ρ_0 = √(dq¹ dq² dt/t)` descends to the
   relative half-canonical root `R^2 = K_{F/S}`; and an explicit nontrivial base-line twist
   witness (`g3IsBaseLineTwist`) confirming that fiberwise bidegree alone does not identify
   relative lines.
2. **Moving sky graph flattening and tangent flattened overlap generator
   (`eq:gg-module-actual-flat-generator`)**:
   Exact bijection, inverse `g3FlattenPhase (-f)`, and contact 1-form preservation for the moving
   sky graph flattener `g3FlattenPhase f`; exact skew-adjointness of the order-1 flattening
   generator `g3FlattenGen df_da`; exact flattened overlap generator identity
   `B^{flat}_{ij} = A_i + L_i(B_{ij}) - ψ_{ij}(A_j)` across distinct source/target transverse
   radii `(rZ_i, rTheta_i)` and `(rZ_j, rTheta_j)`, its skew-adjointness, and its tangency
   (`g2IsTangentSkewOp`) deduced constructively from `Λ_0`-preservation via Euler's identity.
3. **Two-stage joint Hom generator construction (buffered forward & inverse), rank-1 freeness
   over `𝒪_S`, `q`-dependent projective half-form symbol normalization, finite parameter-jet
   compatibility, and analytic-guarded Schur lemma (`eq:gg-module-symbol-normalization`)**:
   Two-stage relative tangent transport on strictly acyclic buffered nested domains
   (`V_src0 ⊆ V_src`, `V_0 ⊆ V_1 ⊆ V_2 ⊆ V_3 ⊆ V_4 ⊆ V_5 ⊆ V_6 ⊆ V_B`) and distinct source,
   target, and reverse-flow radii `(rZ_in, rTheta_in) ≤ (rZ, rTheta)` yielding jointly
   holomorphic semilinear intertwiners `τRaw` and semilinear reverse inverses `τRawInv` (with
   joint holomorphy and uniform Gevrey-1 bounds on compacts for both `τRaw` and `SInv`);
   buffered local `Hom` free of rank 1 over `𝒪_S`; unique projective half-form symbol
   normalization `τ_{ij} = (s_{ij}(pt₀) / e_{ij}(pt₀)) · τ^{raw}_{ij}` along moving calibrated
   sections `pt₀(s)` with full-`W_tgt0` `q`-dependent symbol identification
   `τNorm s u_0 0 q t = s_{ij}(s, q)`; finite parameter-jet compatibility; and the standalone
   analytic-guarded Schur lemma.
4. **Exact associator-compatible triple module equation, generator law, buffered literal inverses,
   order-zero lattice gluing to `R`, common finite-cover estimates, non-ring-equality & unitary
   Cayley witnesses, and thin end-to-end Theorem G.3 assembly
   (`eq:gg-module-actual-triple`, `eq:gg-module-generator-triple`)**:
   Buffered exact module descent `τ_{ij} τ_{jk} = C_{ijk} τ_{ik}` across distinct/nested tubes
   and general degree-0 homogeneous contact pullbacks `Eij` (no `λ_{ij} = 1` forcing), exact
   generator law `φ_{ij}(b_{jk}) b_{ij} u_i = C_{ijk} b_{ik} u_i`, buffered literal inverses
   `τ_{ji} τ_{ij} = id`, order-zero lattice gluing to `R`, common bounded-family Gevrey-1
   constants across a finite cover, non-ring-equality witness, nontrivial Cayley unitary-associator
   witness, and an end-to-end Theorem G.3 assembly conjunct composing (3a) + (3b) + (4a) from
   `g2TangentEvol` directly to `τNorm_{ij} τNorm_{jk} = C_{ijk} τNorm_{ik}`.
5. **Global rank-1 `𝒪_S` Hom on `𝒬̂ = 𝒪(-1,-1)^\times`, whole-parameter framing uniqueness,
   Prop G.4 framed-module-comparison bridge, and single-point framing contrast (Proposition G.4)**:
   Every holomorphic family of flat rank-1 local systems on the 8-chart slit cover of `𝒬̂` over
   an open parameter domain `S` is holomorphically trivializable via `g4ConeBridgePt`; global
   `Aut ≅ 𝒪_S^\times`; whole-parameter calibrated framing existence and uniqueness; buffered
   uniqueness of framed module comparisons `F¹_I, F²_I` satisfying
   `F^a_I ∘ τ^V_{IJ} = T_{IJ} ∘ τ^U_{IJ} ∘ F^a_J` with normalized `T_{IJ}` (`σ_0(T_{IJ}) = 1`);
   and the explicit nonconstant single-point framing contrast `exp s`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Theorem G.3 and Proposition G.4 (Paper v1.1, L4374–4451): relative canonical-line comparison
and half-form descent, moving-sky graph flattening and tangent flattened overlap generator,
buffered two-stage joint Hom generators (forward & inverse, free rank 1 over `𝒪_S`), `q`-dependent
symbol normalization along moving sections, analytic-guarded Schur lemma, buffered exact
associator-compatible triple module descent `τ_{ij} τ_{jk} = C_{ijk} τ_{ik}` without `λ = 1`
forcing, generator law, buffered literal inverses, order-zero lattice gluing to `R`, common
bounded-family estimates, nontrivial witnesses, end-to-end Theorem G.3 assembly, global rank-1
`𝒪_S` Hom and whole-parameter framing uniqueness on `𝒬̂ = 𝒪(-1,-1)^\times`, and the Prop G.4
bridge to buffered framed module comparisons. -/
def T_g_3_moving_modules_and_framing_v1 : Prop :=
  let g3Semi : Set F1PhasePt → Set G1ModPt → Set G1ModPt →
      (F1ZSym → F1ZSym) → (G1ModForm → G1ModForm) → Prop :=
    fun U_src W_src W_tgt φ τ =>
      (∀ f g, g1ModEqOn W_src f g → g1ModEqOn W_tgt (τ f) (τ g)) ∧
      (∀ d f, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_tgt (τ f)) ∧
      (∀ d f g, g1ModIsAnalytic d W_src f → g1ModIsAnalytic d W_src g →
        g1ModEqOn W_tgt (τ (g1ModAdd f g)) (g1ModAdd (τ f) (τ g))) ∧
      (∀ d c f, g1ModIsAnalytic d W_src f →
        g1ModEqOn W_tgt (τ (g1ModSmul c f)) (g1ModSmul c (τ f))) ∧
      (∀ m d P f, f1ZIsAnalytic m U_src P → g1ModIsAnalytic d W_src f →
        g1ModEqOn W_tgt (τ (g1Act m P f)) (g1Act m (φ P) (τ f)))
  -- (1) Relative canonical-line comparison K_{F/B} ≃ K_{F/S} ⊗ p^* K_{S/B}, cone half-form
  --     radial invariance, and explicit base-line twist contrast (eq:gg-module-relative-canonical-base).
  ((∀ (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ)
      (D : Matrix (Fin n) (Fin n) ℂ),
      (g3SubmersionJac A B D).det = A.det * D.det) ∧
   (∀ (J : Matrix (Fin 2) (Fin 2) ℂ) (a0 a1 : ℂ),
      (g3ConeFormMatrix J a0 a1).det = J.det) ∧
   (∀ (ι X S : Type) (p : X → S) (O : ι → ι → Set X) (O3 : ι → ι → ι → Set X)
      (s κFS : ι → ι → X → ℂ) (κSB : ι → ι → S → ℂ),
      g3IsRelativeHalfRoot O O3 s κFS →
      (∀ i j, ∀ x ∈ O i j, κSB i j (p x) ≠ 0) →
      (∀ i, ∀ x ∈ O i i, κSB i i (p x) = 1) →
      (∀ i j k, ∀ x ∈ O3 i j k, κSB i j (p x) * κSB j k (p x) = κSB i k (p x)) →
      let κFB : ι → ι → X → ℂ := fun i j x => κFS i j x * κSB i j (p x)
      g3IsCocycle O O3 κFB ∧ g3HasCanonicalBaseComp p O κFB κFS κSB) ∧
   (∃ (ι X S : Type) (p : X → S) (O : ι → ι → Set X) (O3 : ι → ι → ι → Set X)
      (s cInv κFS : ι → ι → X → ℂ) (β : ι → ι → S → ℂ),
      g3IsRelativeHalfRoot O O3 s κFS ∧
      g3IsCocycle O O3 cInv ∧
      g3IsBaseLineTwist p O s cInv β ∧
      ∃ i j x, x ∈ O i j ∧ β i j (p x) ≠ 1 ∧ s i j x ≠ cInv i j x)) ∧
  -- (2) Moving sky graph flattening (bijection, exact inverse, contact 1-form preservation),
  --     exact skew-adjointness of g3FlattenGen, and flattened overlap generator
  --     B^{flat}_{ij} = A_i + L_i(B_{ij}) - ψ_{ij}(A_j) (eq:gg-module-actual-flat-generator)
  --     across distinct source/target transverse radii with constructive tangency from Λ_0.
  ((∀ (V : Set G1Q) (f : G1Q → ℂ),
      IsOpen V → AnalyticOnNhd ℂ f V →
      (∀ pt ∈ g3GraphSet V f, g3FlattenPhase f pt ∈ g1Lambda0Set ∧ g1BaseQ (g3FlattenPhase f pt) ∈ V) ∧
      (∀ pt : F1PhasePt, g1BaseQ pt ∈ V →
        g3FlattenPhase (-f) (g3FlattenPhase f pt) = pt ∧
        g3FlattenPhase f (g3FlattenPhase (-f) pt) = pt) ∧
      (∀ pt ∈ g1Lambda0Set, g1BaseQ pt ∈ V → g3FlattenPhase (-f) pt ∈ g3GraphSet V f) ∧
      (∀ pt : F1PhasePt, g1BaseQ pt ∈ V → ∀ dz dq0 dq1 : ℂ,
        let pt' := g3FlattenPhase f pt
        let dz' := dz - g1ModDq 0 (fun qt => f qt.1) (g1BaseQ pt, 1) * dq0 -
          g1ModDq 1 (fun qt => f qt.1) (g1BaseQ pt, 1) * dq1
        pt'.2 0 * dz' + pt'.2 1 * dq0 + pt'.2 2 * dq1 =
          pt.2 0 * dz + pt.2 1 * dq0 + pt.2 2 * dq1)) ∧
   (∀ (V : Set G1Q) (rZ rTheta : ℝ) (df_da : G1Q → ℂ),
      IsOpen V → 0 < rZ → 0 < rTheta → AnalyticOnNhd ℂ df_da V →
      let U := g1Tube V rZ rTheta
      f1ZIsAnalytic 1 U (g3FlattenGen df_da) ∧
      f1ZEqOn U (f1ZAdjoint 1 (g3FlattenGen df_da)) (f1ZSmul (-1) (g3FlattenGen df_da))) ∧
   (∀ (D_a : Set ℂ) (V_i V_j : Set G1Q) (rZ_i rTheta_i rZ_j rTheta_j : ℝ)
      (U_jCurv U_iCurv : Set F1PhasePt)
      (L_i L_jInv φ_ij : ℂ → F1ZSym → F1ZSym)
      (EL_i EL_jInv Eφ_ij : ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (A_i A_j B_ij : ℂ → F1ZSym),
      IsOpen D_a → IsOpen V_i → IsOpen V_j →
      0 < rZ_i → 0 < rTheta_i → 0 < rZ_j → 0 < rTheta_j →
      let U_i := g1Tube V_i rZ_i rTheta_i
      let U_j := g1Tube V_j rZ_j rTheta_j
      let ψ : ℂ → F1ZSym → F1ZSym := fun a => g3FlattenedMap (L_i a) (L_jInv a) (φ_ij a)
      let Bflat : ℂ → F1ZSym := fun a => g3FlatGenerator (A_i a) (A_j a) (B_ij a) (L_i a) (ψ a)
      (∀ a ∈ D_a,
        f1IsLocalOpMap U_j U_jCurv (L_jInv a) (EL_jInv a) ∧
        f1IsLocalOpMap U_jCurv U_iCurv (φ_ij a) (Eφ_ij a) ∧
        f1IsLocalOpMap U_iCurv U_i (L_i a) (EL_i a) ∧
        f1ZIsAnalytic 1 U_i (A_i a) ∧ f1ZEqOn U_i (f1ZAdjoint 1 (A_i a)) (f1ZSmul (-1) (A_i a)) ∧
        f1ZIsAnalytic 1 U_j (A_j a) ∧ f1ZEqOn U_j (f1ZAdjoint 1 (A_j a)) (f1ZSmul (-1) (A_j a)) ∧
        f1ZIsAnalytic 1 U_iCurv (B_ij a) ∧ f1ZEqOn U_iCurv (f1ZAdjoint 1 (B_ij a)) (f1ZSmul (-1) (B_ij a))) →
      (∀ a ∈ D_a,
        f1ZIsAnalytic 1 U_i (Bflat a) ∧
        f1ZEqOn U_i (f1ZAdjoint 1 (Bflat a)) (f1ZSmul (-1) (Bflat a))) ∧
      (∀ a ∈ D_a, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_j P →
        let Q1 : ℂ → F1ZSym := fun u => L_jInv u P
        let Q2 : ℂ → F1ZSym := fun u => φ_ij u (Q1 u)
        (∀ deg, ∀ pt ∈ U_jCurv,
          deriv (fun u => Q1 u deg pt.1 pt.2) a =
            f1ZSmul (-1) (L_jInv a (f1ZComm 1 m (A_j a) P)) deg pt.1 pt.2) →
        (∀ deg, ∀ pt ∈ U_iCurv,
          deriv (fun u => Q2 u deg pt.1 pt.2) a =
            f1ZAdd (f1ZComm 1 m (B_ij a) (Q2 a))
              (φ_ij a (fun d y p => deriv (fun u => Q1 u d y p) a)) deg pt.1 pt.2) →
        (∀ deg, ∀ pt ∈ U_i,
          deriv (fun u => L_i u (Q2 u) deg pt.1 pt.2) a =
            f1ZAdd (f1ZComm 1 m (A_i a) (L_i a (Q2 a)))
              (L_i a (fun d y p => deriv (fun u => Q2 u d y p) a)) deg pt.1 pt.2) →
        ∀ deg, ∀ pt ∈ U_i,
          deriv (fun u => ψ u P deg pt.1 pt.2) a =
            f1ZComm 1 m (Bflat a) (ψ a P) deg pt.1 pt.2) ∧
      (∀ a ∈ D_a, ∀ (ψ_rel : ℂ → F1ZSym → F1ZSym),
        (∀ u ∈ D_a, ∀ pt ∈ U_i ∩ g1Lambda0Set, f1Principal 0 (ψ_rel u g1OpZ) pt = 0) →
        f1ZEqOn U_i (ψ_rel a g1OpZ) g1OpZ →
        (∀ pt ∈ U_i ∩ g1Lambda0Set,
          deriv (fun u => ψ_rel u g1OpZ 0 pt.1 pt.2) a =
            f1ZComm 1 0 (Bflat a) (ψ_rel a g1OpZ) 0 pt.1 pt.2) →
        g2IsTangentSkewOp U_i (Bflat a)))) ∧
  -- (3) Buffered two-stage joint Hom generator construction (forward & inverse), buffered
  --     local Hom free of rank 1 over 𝒪_S, q-dependent projective half-form symbol
  --     normalization along moving calibrated sections (eq:gg-module-symbol-normalization),
  --     finite parameter-jet compatibility, and analytic-guarded Schur lemma.
  (-- (3a) Buffered two-stage Hom generator construction with distinct/nested source, target,
   --      and reverse-flow radii, strictly acyclic 6-step nested spatial chain V_0 ⊆ ... ⊆ V_6 ⊆ V_B,
   --      and full semilinearity / holomorphy / uniform Gevrey bounds for forward & reverse flows.
   (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ)
      (V_src0 V_src : Set G1Q) (rZ_src0 rTheta_src0 rZ_src rTheta_src : ℝ)
      (V_0 V_1 V_2 V_3 V_4 V_5 V_6 V_B : Set G1Q) (rZ_in rTheta_in rZ rTheta : ℝ)
      (B : E_μ → ℂ → F1ZSym)
      (χ χInv : E_μ → ℂ → G1Q → G1Q) (lam J : E_μ → ℂ → G1Q → ℂ)
      (φ : E_μ → ℂ → F1ZSym → F1ZSym)
      (φ0Inv : E_μ → F1ZSym → F1ZSym) (φBInv : E_μ → ℂ → F1ZSym → F1ZSym)
      (τ0 τ0Inv : E_μ → G1ModForm → G1ModForm),
      IsOpen S_μ → Convex ℝ D_a →
      IsOpen V_src0 → IsOpen V_src → V_src0 ⊆ V_src →
      0 < rZ_src0 → 0 < rTheta_src0 → rZ_src0 ≤ rZ_src → rTheta_src0 ≤ rTheta_src →
      0 < rZ_in → 0 < rTheta_in → rZ_in ≤ rZ → rTheta_in ≤ rTheta →
      let U_src := g1Tube V_src rZ_src rTheta_src
      let W_src0 := g1ConeDom V_src0
      let W_src := g1ConeDom V_src
      let U_B := g1Tube V_B rZ rTheta
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp U_B (B μ a)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((S_μ ×ˢ D_a) ×ˢ U_B)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
        IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ U_B →
        ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_1 V_2 V_3 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_2 V_3 V_4 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_3 V_4 V_5 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ) ∧
        g2IsTangentConeFlow D_a V_4 V_5 V_6 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      (∀ μ ∈ S_μ,
        g3Semi U_src W_src (g1ConeDom V_6) (φ μ 0) (τ0 μ) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn (g1ConeDom V_1) (τ0 μ f) (τ0 μ g))) →
      (∀ μ ∈ S_μ,
        g3Semi (g1Tube V_2 rZ_in rTheta_in) (g1ConeDom V_2) W_src0 (φ0Inv μ) (τ0Inv μ) ∧
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τ0Inv μ (τ0 μ f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_4) g → g1ModEqOn (g1ConeDom V_1) (τ0 μ (τ0Inv μ g)) g)) →
      (∀ μ ∈ S_μ, ∀ mOp P, f1ZIsAnalytic mOp U_src P →
        f1ZIsAnalytic mOp (g1Tube V_6 rZ rTheta) (φ μ 0 P) ∧
        (∀ a ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_5 rZ rTheta) (φ μ a P)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => φ μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
          (D_a ×ˢ g1Tube V_5 rZ rTheta)) ∧
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_5 rZ rTheta,
          deriv (fun u => φ μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 mOp (B μ a) (φ μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ mOp Q, f1ZIsAnalytic mOp (g1Tube V_5 rZ rTheta) Q →
        f1ZIsAnalytic mOp (g1Tube V_4 rZ_in rTheta_in) (φBInv μ a Q) ∧
        ∃ ψ : ℂ → F1ZSym,
          (∀ u ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_3 rZ_in rTheta_in) (ψ u)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => ψ p.1 (mOp - (l : ℤ)) p.2.1 p.2.2)
            (D_a ×ˢ g1Tube V_3 rZ_in rTheta_in)) ∧
          f1ZEqOn (g1Tube V_3 rZ_in rTheta_in) (ψ 0) (φBInv μ a Q) ∧
          f1ZEqOn (g1Tube V_3 rZ_in rTheta_in) (ψ a) Q ∧
          (∀ u ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_3 rZ_in rTheta_in,
            deriv (fun w => ψ w (mOp - (l : ℤ)) pt.1 pt.2) u =
              f1ZComm 1 mOp (B μ u) (ψ u) (mOp - (l : ℤ)) pt.1 pt.2)) →
      let SInv : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a g
      let τRaw : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) (τ0 μ f) a
      let τRawInv : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => τ0Inv μ (SInv μ a g)
      let φInv : E_μ → ℂ → F1ZSym → F1ZSym :=
        fun μ a Q => φ0Inv μ (φBInv μ a Q)
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        g3Semi U_src W_src (g1ConeDom V_5) (φ μ a) (τRaw μ a) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn (g1ConeDom V_0) (τRaw μ a f) (τRaw μ a g)) ∧
        g3Semi (g1Tube V_5 rZ rTheta) (g1ConeDom V_5) W_src0 (φInv μ a) (τRawInv μ a)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τRawInv μ a (τRaw μ a f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_5) g → g1ModEqOn (g1ConeDom V_0) (τRaw μ a (τRawInv μ a g)) g)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ qt ∈ g1ConeDom V_5,
        τRaw μ a g1ModGen 0 qt.1 qt.2 =
          g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece (τ0 μ g1ModGen) 0) qt) ∧
      ((∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × G1ModPt => τ0 p.1 g1ModGen r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_6)) →
       (∀ (K_μ : Set E_μ) (K_W6 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W6 → K_W6 ⊆ g1ConeDom V_6 →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W6 (fun μ => τ0 μ g1ModGen) M A) →
       (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => τRaw p.1.1 p.1.2 g1ModGen r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_5)) ∧
       (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W5 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
          IsCompact K_W5 → K_W5 ⊆ g1ConeDom V_5 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W5
            (fun p => τRaw p.1 p.2 g1ModGen) M' A')) ∧
      (∀ (d : ℤ) (n : E_μ → G1ModForm),
        (∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_5) (n μ)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × G1ModPt => n p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_5)) →
        (∀ (K_μ : Set E_μ) (K_W5 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W5 → K_W5 ⊆ g1ConeDom V_5 →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W5 n M A) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => SInv p.1.1 p.1.2 (n p.1.1) r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_4)) ∧
        (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W4 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a →
          IsCompact K_W4 → K_W4 ⊆ g1ConeDom V_4 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W4
            (fun p => SInv p.1 p.2 (n p.1)) M' A'))) ∧
   -- (3b) Buffered rank-1 freeness over 𝒪_S and q-dependent projective half-form symbol
   --      normalization along a moving calibrated section pt₀ : E_S → G1ModPt.
   (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] [FiniteDimensional ℂ E_S]
      (S : Set E_S) (V_src0 V_src V_tgt0 V_tgt : Set G1Q)
      (rZ_src0 rTheta_src0 rZ_src rTheta_src rZ_tgt rTheta_tgt : ℝ)
      (φ φInv : E_S → F1ZSym → F1ZSym)
      (τRaw τRawInv : E_S → G1ModForm → G1ModForm)
      (pt₀ : E_S → G1ModPt) (s_ij : E_S → G1Q → ℂ),
      IsOpen S → IsOpen V_src0 → IsPreconnected V_src0 → V_src0.Nonempty →
      IsOpen V_src → V_src0 ⊆ V_src →
      IsOpen V_tgt0 → IsOpen V_tgt → V_tgt0 ⊆ V_tgt →
      0 < rZ_src0 → 0 < rTheta_src0 → rZ_src0 ≤ rZ_src → rTheta_src0 ≤ rTheta_src →
      0 < rZ_tgt → 0 < rTheta_tgt →
      (∀ s ∈ S, pt₀ s ∈ g1ConeDom V_tgt0) →
      let U_src0 := g1Tube V_src0 rZ_src0 rTheta_src0
      let U_src := g1Tube V_src rZ_src rTheta_src
      let U_tgt := g1Tube V_tgt rZ_tgt rTheta_tgt
      let W_src0 := g1ConeDom V_src0
      let W_src := g1ConeDom V_src
      let W_tgt0 := g1ConeDom V_tgt0
      let W_tgt := g1ConeDom V_tgt
      (∀ s ∈ S,
        g3Semi U_src W_src W_tgt (φ s) (τRaw s) ∧
        (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn W_tgt0 (τRaw s f) (τRaw s g)) ∧
        g3Semi U_tgt W_tgt W_src0 (φInv s) (τRawInv s) ∧
        (∀ m P, f1ZIsAnalytic m U_src P →
          f1ZIsAnalytic m U_tgt (φ s P) ∧ f1ZEqOn U_src0 (φInv s (φ s P)) P) ∧
        (∀ d f, g1ModIsAnalytic d W_tgt f → g1ModEqOn W_tgt0 (τRaw s (τRawInv s f)) f) ∧
        (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τRawInv s (τRaw s f)) f)) →
      (∀ s ∈ S, g3LeadingCoeff (τRaw s) (pt₀ s) ≠ 0) →
      AnalyticOnNhd ℂ (fun s => g3LeadingCoeff (τRaw s) (pt₀ s)) S →
      (∀ s ∈ S, s_ij s (pt₀ s).1 ≠ 0) →
      AnalyticOnNhd ℂ (fun s => s_ij s (pt₀ s).1) S →
      -- (3b.i) Local Hom is free of rank 1 over 𝒪_S on buffered domains.
      (∀ τ' : E_S → G1ModForm → G1ModForm,
        (∀ s ∈ S, g3Semi U_src W_src W_tgt (φ s) (τ' s)) →
        (∀ r : ℕ, ∀ qt ∈ W_src0, AnalyticOnNhd ℂ (fun s => τRawInv s (τ' s g1ModGen) r qt.1 qt.2) S) →
        ∃ c : E_S → ℂ,
          AnalyticOnNhd ℂ c S ∧
          (∀ s ∈ S, ∀ d f, g1ModIsAnalytic d W_src f →
            g1ModEqOn W_tgt0 (τ' s f) (g1ModSmul (c s) (τRaw s f))) ∧
          (∀ c' : E_S → ℂ,
            (∀ s ∈ S, ∀ d f, g1ModIsAnalytic d W_src f →
              g1ModEqOn W_tgt0 (τ' s f) (g1ModSmul (c' s) (τRaw s f))) →
            ∀ s ∈ S, c' s = c s)) ∧
      -- (3b.ii) Projective half-form symbol normalization τ_{ij} = (s_{ij}(pt₀) / e_{ij}(pt₀)) τ^{raw}_{ij}
      --         with full-W_tgt0 q-dependent leading-symbol identification.
      (let e_ij : E_S → ℂ := fun s => g3LeadingCoeff (τRaw s) (pt₀ s)
       let s0_ij : E_S → ℂ := fun s => s_ij s (pt₀ s).1
       let τNorm : E_S → G1ModForm → G1ModForm :=
         fun s => g3NormalizeIntertwiner (s0_ij s) (e_ij s) (τRaw s)
       let τNormInv : E_S → G1ModForm → G1ModForm :=
         fun s => g3NormalizeIntertwiner (e_ij s) (s0_ij s) (τRawInv s)
       AnalyticOnNhd ℂ (fun s => e_ij s / s0_ij s) S ∧
       (∀ s ∈ S, e_ij s / s0_ij s ≠ 0) ∧
       (∀ s ∈ S,
         g3Semi U_src W_src W_tgt (φ s) (τNorm s) ∧
         (∀ f g, g1ModEqOn W_src0 f g → g1ModEqOn W_tgt0 (τNorm s f) (τNorm s g)) ∧
         g3Semi U_tgt W_tgt W_src0 (φInv s) (τNormInv s) ∧
         g3LeadingCoeff (τNorm s) (pt₀ s) = s0_ij s ∧
         ((∀ q ∈ V_tgt0, τRaw s g1ModGen 0 q 1 * s0_ij s = e_ij s * s_ij s q) →
           ∀ qt ∈ W_tgt0, τNorm s g1ModGen 0 qt.1 qt.2 = s_ij s qt.1) ∧
         (∀ d f, g1ModIsAnalytic d W_tgt f → g1ModEqOn W_tgt0 (τNorm s (τNormInv s f)) f) ∧
         (∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_src0 (τNormInv s (τNorm s f)) f) ∧
         (∀ τ' : G1ModForm → G1ModForm,
           g3Semi U_src W_src W_tgt (φ s) τ' →
           g3LeadingCoeff τ' (pt₀ s) = s0_ij s →
           ∀ d f, g1ModIsAnalytic d W_src f → g1ModEqOn W_tgt0 (τ' f) (τNorm s f))))) ∧
   -- (3c) Finite parameter-jet compatibility of normalized intertwiners along moving pt₀ (E_S = ℂ).
   (∀ (S : Set ℂ) (μ0 : ℂ) (N : ℕ) (pt₀ : ℂ → G1ModPt)
      (s₁ s₂ : ℂ → ℂ) (τ₁ τ₂ : ℂ → G1ModForm → G1ModForm),
      IsOpen S → μ0 ∈ S →
      AnalyticOnNhd ℂ s₁ S → AnalyticOnNhd ℂ s₂ S →
      g2ParamJetEq N μ0 s₁ s₂ →
      AnalyticOnNhd ℂ (fun μ => g3LeadingCoeff (τ₁ μ) (pt₀ μ)) S →
      AnalyticOnNhd ℂ (fun μ => g3LeadingCoeff (τ₂ μ) (pt₀ μ)) S →
      g3LeadingCoeff (τ₁ μ0) (pt₀ μ0) ≠ 0 →
      g2ParamJetEq N μ0 (fun μ => g3LeadingCoeff (τ₁ μ) (pt₀ μ))
        (fun μ => g3LeadingCoeff (τ₂ μ) (pt₀ μ)) →
      ∀ (f₁ f₂ : ℂ → G1ModForm) (r : ℕ) (qt : G1ModPt),
        AnalyticAt ℂ (fun μ => τ₁ μ (f₁ μ) r qt.1 qt.2) μ0 →
        AnalyticAt ℂ (fun μ => τ₂ μ (f₂ μ) r qt.1 qt.2) μ0 →
        g2ParamJetEq N μ0 (fun μ => τ₁ μ (f₁ μ) r qt.1 qt.2) (fun μ => τ₂ μ (f₂ μ) r qt.1 qt.2) →
        g2ParamJetEq N μ0
          (fun μ => g3NormalizeIntertwiner (s₁ μ) (g3LeadingCoeff (τ₁ μ) (pt₀ μ)) (τ₁ μ) (f₁ μ) r qt.1 qt.2)
          (fun μ => g3NormalizeIntertwiner (s₂ μ) (g3LeadingCoeff (τ₂ μ) (pt₀ μ)) (τ₂ μ) (f₂ μ) r qt.1 qt.2)) ∧
   -- (3d) Analytic-guarded Schur lemma: kernel of (P_0, D_{q^i}) on any preconnected open V
   --      is ℂ · u_0, and every analytic-guarded self-intertwiner of ℳ_0 is a unique scalar.
   ((∀ (V : Set G1Q) (h : G1ModForm),
      IsOpen V → IsPreconnected V → V.Nonempty →
      g1ModIsAnalytic 0 (g1ConeDom V) h →
      g1ModEqOn (g1ConeDom V) (g1Act 1 g1OpP0 h) g1ModZero →
      (∀ i : Fin 2, g1ModEqOn (g1ConeDom V) (g1Act 1 (g1OpDq i) h) g1ModZero) →
      ∃ c : ℂ, g1ModEqOn (g1ConeDom V) h (g1ModSmul c g1ModGen)) ∧
    (∀ (V : Set G1Q) (rZ rTheta : ℝ) (T : G1ModForm → G1ModForm),
      IsOpen V → IsPreconnected V → V.Nonempty → 0 < rZ → 0 < rTheta →
      g3Semi (g1Tube V rZ rTheta) (g1ConeDom V) (g1ConeDom V) id T →
      ∃! c : ℂ, ∀ d f, g1ModIsAnalytic d (g1ConeDom V) f →
        g1ModEqOn (g1ConeDom V) (T f) (g1ModSmul c f)))) ∧
  -- (4) Buffered exact associator-compatible triple equation τ_{ij} τ_{jk} = C_{ijk} τ_{ik}
  --     (eq:gg-module-actual-triple), generator law (eq:gg-module-generator-triple), buffered
  --     literal inverses, order-zero lattice gluing to R, common finite-cover Gevrey-1 bounds,
  --     non-ring-equality witness, nontrivial Cayley unitary-associator witness, and thin
  --     end-to-end Theorem G.3 assembly from g2TangentEvol.
  (-- (4a) Buffered exact associator-compatible triple equation across distinct/nested radii
   --      and degree-0 homogeneous contact pullback Eij (no λ_{ij} = 1 forcing).
   (∀ (V_i0 V_i V_j V_k0 V_k : Set G1Q)
      (rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j rTheta_j rZ_k0 rTheta_k0 rZ_k rTheta_k : ℝ)
      (φij φjk φik φikInv : F1ZSym → F1ZSym)
      (Eij Ejk Eik EikInv : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Cijk : F1ZSym)
      (τij τjk τik τikInv : G1ModForm → G1ModForm)
      (pt₀ : G1ModPt) (q_j : G1Q) (s_ij s_jk s_ik : ℂ),
      IsOpen V_i0 → IsOpen V_i → V_i0 ⊆ V_i →
      IsOpen V_j →
      IsOpen V_k0 → IsPreconnected V_k0 → V_k0.Nonempty → IsOpen V_k → V_k0 ⊆ V_k →
      0 < rZ_i0 → 0 < rTheta_i0 → rZ_i0 ≤ rZ_i → rTheta_i0 ≤ rTheta_i →
      0 < rZ_j → 0 < rTheta_j →
      0 < rZ_k0 → 0 < rTheta_k0 → rZ_k0 ≤ rZ_k → rTheta_k0 ≤ rTheta_k →
      pt₀ ∈ g1ConeDom V_i0 → q_j ∈ V_j →
      let U_i := g1Tube V_i rZ_i rTheta_i
      let U_j := g1Tube V_j rZ_j rTheta_j
      let U_k0 := g1Tube V_k0 rZ_k0 rTheta_k0
      let U_k := g1Tube V_k rZ_k rTheta_k
      let W_i0 := g1ConeDom V_i0
      let W_i := g1ConeDom V_i
      let W_j := g1ConeDom V_j
      let W_k0 := g1ConeDom V_k0
      let W_k := g1ConeDom V_k
      f1IsLocalOpMap U_j U_i φij Eij →
      f1IsLocalOpMap U_k U_j φjk Ejk →
      f1IsLocalOpMap U_k U_i φik Eik →
      f1IsLocalOpMap U_i U_k0 φikInv EikInv →
      (∀ m P, f1ZIsAnalytic m U_k P → f1ZEqOn U_k0 (φikInv (φik P)) P) →
      f1ZIsAnalytic 0 U_i Cijk →
      f1FirstUnitClass U_i Cijk →
      f1ZEqOn U_i (f1ZProd 0 0 (f1ZAdjoint 0 Cijk) Cijk) f1ZOne →
      f1ZEqOn U_i (f1ZProd 0 0 Cijk (f1ZAdjoint 0 Cijk)) f1ZOne →
      (∀ m P, f1ZIsAnalytic m U_k P →
        f1ZEqOn U_i (φij (φjk P))
          (f1ZProd m 0 (f1ZProd 0 m Cijk (φik P)) (f1ZAdjoint 0 Cijk))) →
      g3Semi U_j W_j W_i φij τij →
      g3Semi U_k W_k W_j φjk τjk →
      g3Semi U_k W_k W_i φik τik →
      (∀ f g, g1ModEqOn W_k0 f g → g1ModEqOn W_i0 (τik f) (τik g)) →
      g3Semi U_i W_i W_k0 φikInv τikInv →
      (∀ d f, g1ModIsAnalytic d W_i f → g1ModEqOn W_i0 (τik (τikInv f)) f) →
      (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j g →
        Eij g (![0, pt₀.1 0, pt₀.1 1], ![1, 0, 0]) = g (![0, q_j 0, q_j 1], ![1, 0, 0])) →
      s_ij ≠ 0 → s_jk ≠ 0 → s_ij * s_jk = s_ik →
      g3LeadingCoeff τij pt₀ = s_ij →
      g3LeadingCoeff τjk (q_j, 1) = s_jk →
      g3LeadingCoeff τik pt₀ = s_ik →
      g3SatisfiesTripleEq W_k W_i0 Cijk τij τjk τik ∧
      g3SatisfiesGenTripleEq W_i0 φij Cijk
        (g1FormToSym 0 (τij g1ModGen))
        (g1FormToSym 0 (τjk g1ModGen))
        (g1FormToSym 0 (τik g1ModGen)) ∧
      (∀ f, g3InOrderZeroLattice W_k f →
        g3InOrderZeroLattice W_i (τij (τjk f)) ∧
        g3InOrderZeroLattice W_i (τik f) ∧
        g3Gr0EqOn W_i0 (g3ActDeg0 Cijk (τik f)) (τik f) ∧
        g3Gr0EqOn W_i0 (τij (τjk f)) (τik f))) ∧
   -- (4b) Acyclic buffered literal inverse laws τ_{ij} ∘ τ_{ji} = id and τ_{ji} ∘ τ_{ij} = id
   --      as two independent acyclic buffered chains (U_i → U_j1 → U_i0 and U_j → U_i1 → U_j0)
   --      with independent intermediate tubes and degree-0 homogeneous Eij, Eji (no 2-cycle or λ = 1 forcing).
   ((∀ (V_i0 V_i V_j1 : Set G1Q)
       (rZ_i0 rTheta_i0 rZ_i rTheta_i rZ_j1 rTheta_j1 : ℝ)
       (φij φji : F1ZSym → F1ZSym) (Eij Eji : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
       (τij τji : G1ModForm → G1ModForm)
       (pt_i : G1ModPt) (q_j : G1Q) (s_ij s_ji : ℂ),
       IsOpen V_i0 → IsPreconnected V_i0 → V_i0.Nonempty → IsOpen V_i → V_i0 ⊆ V_i →
       IsOpen V_j1 →
       0 < rZ_i0 → 0 < rTheta_i0 → rZ_i0 ≤ rZ_i → rTheta_i0 ≤ rTheta_i →
       0 < rZ_j1 → 0 < rTheta_j1 →
       pt_i ∈ g1ConeDom V_i0 → q_j ∈ V_j1 →
       let U_i0 := g1Tube V_i0 rZ_i0 rTheta_i0
       let U_i := g1Tube V_i rZ_i rTheta_i
       let U_j1 := g1Tube V_j1 rZ_j1 rTheta_j1
       let W_i0 := g1ConeDom V_i0
       let W_i := g1ConeDom V_i
       let W_j1 := g1ConeDom V_j1
       f1IsLocalOpMap U_j1 U_i0 φij Eij →
       f1IsLocalOpMap U_i U_j1 φji Eji →
       (∀ m P, f1ZIsAnalytic m U_i P → f1ZEqOn U_i0 (φij (φji P)) P) →
       g3Semi U_j1 W_j1 W_i0 φij τij →
       g3Semi U_i W_i W_j1 φji τji →
       (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j1 g →
         Eij g (![0, pt_i.1 0, pt_i.1 1], ![1, 0, 0]) = g (![0, q_j 0, q_j 1], ![1, 0, 0])) →
       s_ij ≠ 0 → s_ij * s_ji = 1 →
       g3LeadingCoeff τij pt_i = s_ij →
       g3LeadingCoeff τji (q_j, 1) = s_ji →
       ∀ d f, g1ModIsAnalytic d W_i f → g1ModEqOn W_i0 (τij (τji f)) f) ∧
    (∀ (V_j0 V_j V_i1 : Set G1Q)
       (rZ_j0 rTheta_j0 rZ_j rTheta_j rZ_i1 rTheta_i1 : ℝ)
       (φji φij : F1ZSym → F1ZSym) (Eji Eij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
       (τji τij : G1ModForm → G1ModForm)
       (pt_j : G1ModPt) (q_i : G1Q) (s_ji s_ij : ℂ),
       IsOpen V_j0 → IsPreconnected V_j0 → V_j0.Nonempty → IsOpen V_j → V_j0 ⊆ V_j →
       IsOpen V_i1 →
       0 < rZ_j0 → 0 < rTheta_j0 → rZ_j0 ≤ rZ_j → rTheta_j0 ≤ rTheta_j →
       0 < rZ_i1 → 0 < rTheta_i1 →
       pt_j ∈ g1ConeDom V_j0 → q_i ∈ V_i1 →
       let U_j0 := g1Tube V_j0 rZ_j0 rTheta_j0
       let U_j := g1Tube V_j rZ_j rTheta_j
       let U_i1 := g1Tube V_i1 rZ_i1 rTheta_i1
       let W_j0 := g1ConeDom V_j0
       let W_j := g1ConeDom V_j
       let W_i1 := g1ConeDom V_i1
       f1IsLocalOpMap U_i1 U_j0 φji Eji →
       f1IsLocalOpMap U_j U_i1 φij Eij →
       (∀ m P, f1ZIsAnalytic m U_j P → f1ZEqOn U_j0 (φji (φij P)) P) →
       g3Semi U_i1 W_i1 W_j0 φji τji →
       g3Semi U_j W_j W_i1 φij τij →
       (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_i1 g →
         Eji g (![0, pt_j.1 0, pt_j.1 1], ![1, 0, 0]) = g (![0, q_i 0, q_i 1], ![1, 0, 0])) →
       s_ji ≠ 0 → s_ji * s_ij = 1 →
       g3LeadingCoeff τji pt_j = s_ji →
       g3LeadingCoeff τij (q_i, 1) = s_ij →
       ∀ d f, g1ModIsAnalytic d W_j f → g1ModEqOn W_j0 (τji (τij f)) f)) ∧
   -- (4c) Common bounded-family Gevrey-1 estimates across a finite cover of compact Q.
   (∀ (N : ℕ) (E_S : Type) (K_S : Set E_S) (K : Fin N → Set G1ModPt)
      (F : Fin N → E_S → G1ModForm),
      (∀ i : Fin N, ∃ M A : ℝ, g1ModHasUniformGevrey K_S (K i) (F i) M A) →
      ∃ M A : ℝ, ∀ i : Fin N, g1ModHasUniformGevrey K_S (K i) (F i) M A) ∧
   -- (4d) Non-ring-equality witness: φ_{ij}(b_{jk}) b_{ij} u_i = C_{ijk} b_{ik} u_i holds
   --      in ℳ_0 while φ_{ij}(b_{jk}) b_{ij} ≠ C_{ijk} b_{ik} in ℰ.
   (∃ C : F1ZSym,
      f1ZIsAnalytic 0 (g1Tube Set.univ 1 1) C ∧
      f1FirstUnitClass (g1Tube Set.univ 1 1) C ∧
      g3SatisfiesGenTripleEq (g1ConeDom Set.univ) id C f1ZOne f1ZOne f1ZOne ∧
      ¬ f1ZEqOn (g1Tube Set.univ 1 1) (f1ZProd 0 0 f1ZOne f1ZOne) (f1ZProd 0 0 C f1ZOne)) ∧
   -- (4e) Concrete nontrivial Theorem G.3 witness: unitary non-central normalized associator
   --      C ≠ 1 (C^* C = C C^* = 1, σ_0(C) = 1, Ad(C) ≠ id), nontrivial root cocycle 2 · 3 = 6,
   --      exact triple equation τ_{ij} τ_{jk} = C τ_{ik} and generator law, with gr_0 gluing
   --      trivializing C while drop-1 is genuinely nonzero!
   (∃ (C : F1ZSym) (φij φjk φik : F1ZSym → F1ZSym)
      (τij τjk τik : G1ModForm → G1ModForm),
      let U := g1Tube Set.univ 1 1
      let W := g1ConeDom Set.univ
      f1ZIsAnalytic 0 U C ∧
      f1FirstUnitClass U C ∧
      f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 C) C) f1ZOne ∧
      f1ZEqOn U (f1ZProd 0 0 C (f1ZAdjoint 0 C)) f1ZOne ∧
      (∀ m P, f1ZIsAnalytic m U P →
        f1ZEqOn U (φij (φjk P)) (f1ZProd m 0 (f1ZProd 0 m C (φik P)) (f1ZAdjoint 0 C))) ∧
      g3Semi U W W φij τij ∧
      g3Semi U W W φjk τjk ∧
      g3Semi U W W φik τik ∧
      g3SatisfiesTripleEq W W C τij τjk τik ∧
      g3SatisfiesGenTripleEq W φij C
        (g1FormToSym 0 (τij g1ModGen))
        (g1FormToSym 0 (τjk g1ModGen))
        (g1FormToSym 0 (τik g1ModGen)) ∧
      (∀ f, g3InOrderZeroLattice W f → g3Gr0EqOn W (τij (τjk f)) (τik f)) ∧
      ¬ f1ZEqOn U (φjk g1OpZ) g1OpZ ∧
      τij (τjk g1ModGen) 1 ![0, 0] 1 ≠ τik g1ModGen 1 ![0, 0] 1) ∧
   -- (4f) Thin end-to-end Theorem G.3 assembly: composing (3a) + (3b) + (4a) directly from
   --      g2TangentEvol paths (ij, jk, ik) + symbol normalization on strictly acyclic nested
   --      spatial domains V_i0 ⊆ ... ⊆ V_i6 ⊆ V_iB and nested reverse-flow radii (rZ_iIn, rTheta_iIn)
   --      to exact triple descent τNorm_{ij} τNorm_{jk} = C_{ijk} τNorm_{ik}, generator law, and order-zero gluing.
   (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ)
      (V_k0 V_k : Set G1Q) (rZ_k0 rTheta_k0 rZ_k rTheta_k : ℝ)
      (V_j2 V_j3 V_j4 V_jB : Set G1Q) (rZ_j rTheta_j : ℝ)
      (V_i0 V_i1 V_i2 V_i3 V_i4 V_i5 V_i6 V_iB : Set G1Q) (rZ_iIn rTheta_iIn rZ_i rTheta_i : ℝ)
      (B_ij B_jk B_ik : E_μ → ℂ → F1ZSym)
      (χ_ij χInv_ij χ_jk χInv_jk χ_ik χInv_ik : E_μ → ℂ → G1Q → G1Q)
      (lam_ij J_ij lam_jk J_jk lam_ik J_ik : E_μ → ℂ → G1Q → ℂ)
      (φ_ij φ_jk φ_ik : E_μ → ℂ → F1ZSym → F1ZSym)
      (E_ij E_jk E_ik EInv_ik : E_μ → ℂ → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (φ0Inv_ik : E_μ → F1ZSym → F1ZSym) (φBInv_ik : E_μ → ℂ → F1ZSym → F1ZSym)
      (τ0_ij τ0_jk τ0_ik τ0Inv_ik : E_μ → G1ModForm → G1ModForm)
      (C_ijk : E_μ → ℂ → F1ZSym)
      (pt₀ pt_jk : E_μ → ℂ → G1ModPt) (q_j : E_μ → ℂ → G1Q)
      (s_ij s_jk s_ik : E_μ → ℂ → G1Q → ℂ),
      IsOpen S_μ → Convex ℝ D_a →
      IsOpen V_k0 → IsPreconnected V_k0 → V_k0.Nonempty → IsOpen V_k → V_k0 ⊆ V_k →
      0 < rZ_k0 → 0 < rTheta_k0 → rZ_k0 ≤ rZ_k → rTheta_k0 ≤ rTheta_k →
      0 < rZ_j → 0 < rTheta_j →
      0 < rZ_iIn → 0 < rTheta_iIn → rZ_iIn ≤ rZ_i → rTheta_iIn ≤ rTheta_i →
      let U_k0 := g1Tube V_k0 rZ_k0 rTheta_k0
      let U_k := g1Tube V_k rZ_k rTheta_k
      let U_j3 := g1Tube V_j3 rZ_j rTheta_j
      let U_i5 := g1Tube V_i5 rZ_i rTheta_i
      let W_k0 := g1ConeDom V_k0
      let W_k := g1ConeDom V_k
      let W_j3 := g1ConeDom V_j3
      let W_i0 := g1ConeDom V_i0
      let W_i5 := g1ConeDom V_i5
      -- Forward (3a) data for ij (W_j3 → W_i5) and jk (W_k → W_j3), and two-sided (3a) data for ik (W_k ↔ W_i5)
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        g2IsTangentSkewOp (g1Tube V_iB rZ_i rTheta_i) (B_ij μ a) ∧
        g2IsTangentSkewOp (g1Tube V_jB rZ_j rTheta_j) (B_jk μ a) ∧
        g2IsTangentSkewOp (g1Tube V_iB rZ_i rTheta_i) (B_ik μ a)) →
      (∀ l : ℕ,
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_ij p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_iB rZ_i rTheta_i) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_jk p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_jB rZ_j rTheta_j) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × F1PhasePt => B_ik p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1Tube V_iB rZ_i rTheta_i)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ), IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a →
        (∀ K_U, IsCompact K_U → K_U ⊆ g1Tube V_iB rZ_i rTheta_i →
          (∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_ij p.1 p.2)) M A) ∧
          (∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_ik p.1 p.2)) M A)) ∧
        (∀ K_U, IsCompact K_U → K_U ⊆ g1Tube V_jB rZ_j rTheta_j →
          ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B_jk p.1 p.2)) M A)) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_i4 V_i5 V_i6 V_iB (B_ij μ) (χ_ij μ) (χInv_ij μ) (lam_ij μ) (J_ij μ) ∧
        g2IsTangentConeFlow D_a V_j2 V_j3 V_j4 V_jB (B_jk μ) (χ_jk μ) (χInv_jk μ) (lam_jk μ) (J_jk μ) ∧
        g2IsTangentConeFlow D_a V_i0 V_i1 V_i2 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i1 V_i2 V_i3 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i2 V_i3 V_i4 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i3 V_i4 V_i5 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) ∧
        g2IsTangentConeFlow D_a V_i4 V_i5 V_i6 V_iB (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ)) →
      (∀ i : Fin 2,
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_ij p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_ij p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_jk p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_jk p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χ_ik p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
        AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => χInv_ik p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_iB)) →
      (AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_ij p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_ij p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_jk p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_jk p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_jB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam_ik p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB) ∧
       AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J_ik p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_iB)) →
      (∀ μ ∈ S_μ,
        g3Semi U_j3 W_j3 (g1ConeDom V_i6) (φ_ij μ 0) (τ0_ij μ) ∧
        g3Semi U_k W_k (g1ConeDom V_j4) (φ_jk μ 0) (τ0_jk μ) ∧
        g3Semi U_k W_k (g1ConeDom V_i6) (φ_ik μ 0) (τ0_ik μ) ∧
        (∀ f g, g1ModEqOn W_k0 f g → g1ModEqOn (g1ConeDom V_i1) (τ0_ik μ f) (τ0_ik μ g)) ∧
        g3Semi (g1Tube V_i2 rZ_iIn rTheta_iIn) (g1ConeDom V_i2) W_k0 (φ0Inv_ik μ) (τ0Inv_ik μ) ∧
        (∀ d f, g1ModIsAnalytic d W_k f → g1ModEqOn W_k0 (τ0Inv_ik μ (τ0_ik μ f)) f) ∧
        (∀ d g, g1ModIsAnalytic d (g1ConeDom V_i4) g → g1ModEqOn (g1ConeDom V_i1) (τ0_ik μ (τ0Inv_ik μ g)) g)) →
      (∀ μ ∈ S_μ,
        (∀ mOp P, f1ZIsAnalytic mOp U_j3 P →
          f1ZIsAnalytic mOp (g1Tube V_i6 rZ_i rTheta_i) (φ_ij μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_i5 (φ_ij μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_ij μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_i5)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_i5,
            deriv (fun u => φ_ij μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_ij μ a) (φ_ij μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ mOp P, f1ZIsAnalytic mOp U_k P →
          f1ZIsAnalytic mOp (g1Tube V_j4 rZ_j rTheta_j) (φ_jk μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_j3 (φ_jk μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_jk μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_j3)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_j3,
            deriv (fun u => φ_jk μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_jk μ a) (φ_jk μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ mOp P, f1ZIsAnalytic mOp U_k P →
          f1ZIsAnalytic mOp (g1Tube V_i6 rZ_i rTheta_i) (φ_ik μ 0 P) ∧
          (∀ a ∈ D_a, f1ZIsAnalytic mOp U_i5 (φ_ik μ a P)) ∧
          (∀ l : ℕ, AnalyticOnNhd ℂ
            (fun p : ℂ × F1PhasePt => φ_ik μ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2) (D_a ×ˢ U_i5)) ∧
          (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_i5,
            deriv (fun u => φ_ik μ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
              f1ZComm 1 mOp (B_ik μ a) (φ_ik μ a P) (mOp - (l : ℤ)) pt.1 pt.2)) ∧
        (∀ a ∈ D_a, ∀ mOp Q, f1ZIsAnalytic mOp U_i5 Q →
          f1ZIsAnalytic mOp (g1Tube V_i4 rZ_iIn rTheta_iIn) (φBInv_ik μ a Q) ∧
          ∃ ψ : ℂ → F1ZSym,
            (∀ u ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ u)) ∧
            (∀ l : ℕ, AnalyticOnNhd ℂ
              (fun p : ℂ × F1PhasePt => ψ p.1 (mOp - (l : ℤ)) p.2.1 p.2.2)
              (D_a ×ˢ g1Tube V_i3 rZ_iIn rTheta_iIn)) ∧
            f1ZEqOn (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ 0) (φBInv_ik μ a Q) ∧
            f1ZEqOn (g1Tube V_i3 rZ_iIn rTheta_iIn) (ψ a) Q ∧
            (∀ u ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_i3 rZ_iIn rTheta_iIn,
              deriv (fun w => ψ w (mOp - (l : ℤ)) pt.1 pt.2) u =
                f1ZComm 1 mOp (B_ik μ u) (ψ u) (mOp - (l : ℤ)) pt.1 pt.2))) →
      let φInv_ik : E_μ → ℂ → F1ZSym → F1ZSym := fun μ a Q => φ0Inv_ik μ (φBInv_ik μ a Q)
      let τRaw_ij : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_ij μ) (χ_ij μ) (χInv_ij μ) (lam_ij μ) (J_ij μ) (τ0_ij μ f) a
      let τRaw_jk : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_jk μ) (χ_jk μ) (χInv_jk μ) (lam_jk μ) (J_jk μ) (τ0_jk μ f) a
      let τRaw_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a f => g2TangentEvol (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) (τ0_ik μ f) a
      let τRawInv_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a g => τ0Inv_ik μ (g2TangentEvolInv (B_ik μ) (χ_ik μ) (χInv_ik μ) (lam_ik μ) (J_ik μ) a g)
      -- Coherent operator descent and root-cocycle normalization at each (μ, a) ∈ S_μ × D_a
      (∀ μ ∈ S_μ, ∀ a ∈ D_a,
        pt₀ μ a ∈ W_i0 ∧ pt_jk μ a ∈ W_j3 ∧ q_j μ a ∈ V_j3 ∧
        f1IsLocalOpMap U_j3 U_i5 (φ_ij μ a) (E_ij μ a) ∧
        f1IsLocalOpMap U_k U_j3 (φ_jk μ a) (E_jk μ a) ∧
        f1IsLocalOpMap U_k U_i5 (φ_ik μ a) (E_ik μ a) ∧
        f1IsLocalOpMap U_i5 U_k0 (φInv_ik μ a) (EInv_ik μ a) ∧
        (∀ m P, f1ZIsAnalytic m U_k P → f1ZEqOn U_k0 (φInv_ik μ a (φ_ik μ a P)) P) ∧
        f1ZIsAnalytic 0 U_i5 (C_ijk μ a) ∧
        f1FirstUnitClass U_i5 (C_ijk μ a) ∧
        f1ZEqOn U_i5 (f1ZProd 0 0 (f1ZAdjoint 0 (C_ijk μ a)) (C_ijk μ a)) f1ZOne ∧
        f1ZEqOn U_i5 (f1ZProd 0 0 (C_ijk μ a) (f1ZAdjoint 0 (C_ijk μ a))) f1ZOne ∧
        (∀ m P, f1ZIsAnalytic m U_k P →
          f1ZEqOn U_i5 (φ_ij μ a (φ_jk μ a P))
            (f1ZProd m 0 (f1ZProd 0 m (C_ijk μ a) (φ_ik μ a P)) (f1ZAdjoint 0 (C_ijk μ a)))) ∧
        (∀ g : F1PhasePt → ℂ, f1IsHomog 0 U_j3 g →
          E_ij μ a g (![0, (pt₀ μ a).1 0, (pt₀ μ a).1 1], ![1, 0, 0]) =
            g (![0, (q_j μ a) 0, (q_j μ a) 1], ![1, 0, 0])) ∧
        g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a) ≠ 0 ∧
        g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a) ≠ 0 ∧
        g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a) ≠ 0 ∧
        τRaw_jk μ a g1ModGen 0 (q_j μ a) 1 * s_jk μ a (pt_jk μ a).1 =
          g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a) * s_jk μ a (q_j μ a) ∧
        s_ij μ a (pt₀ μ a).1 ≠ 0 ∧ s_jk μ a (q_j μ a) ≠ 0 ∧
        s_ij μ a (pt₀ μ a).1 * s_jk μ a (q_j μ a) = s_ik μ a (pt₀ μ a).1) →
      let τNorm_ij : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_ij μ a (pt₀ μ a).1)
          (g3LeadingCoeff (τRaw_ij μ a) (pt₀ μ a)) (τRaw_ij μ a)
      let τNorm_jk : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_jk μ a (pt_jk μ a).1)
          (g3LeadingCoeff (τRaw_jk μ a) (pt_jk μ a)) (τRaw_jk μ a)
      let τNorm_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (s_ik μ a (pt₀ μ a).1)
          (g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a)) (τRaw_ik μ a)
      let τNormInv_ik : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a => g3NormalizeIntertwiner (g3LeadingCoeff (τRaw_ik μ a) (pt₀ μ a))
          (s_ik μ a (pt₀ μ a).1) (τRawInv_ik μ a)
      ∀ μ ∈ S_μ, ∀ a ∈ D_a,
        g3Semi U_j3 W_j3 W_i5 (φ_ij μ a) (τNorm_ij μ a) ∧
        g3Semi U_k W_k W_j3 (φ_jk μ a) (τNorm_jk μ a) ∧
        g3Semi U_k W_k W_i5 (φ_ik μ a) (τNorm_ik μ a) ∧
        g3Semi U_i5 W_i5 W_k0 (φInv_ik μ a) (τNormInv_ik μ a) ∧
        g3SatisfiesTripleEq W_k W_i0 (C_ijk μ a) (τNorm_ij μ a) (τNorm_jk μ a) (τNorm_ik μ a) ∧
        g3SatisfiesGenTripleEq W_i0 (φ_ij μ a) (C_ijk μ a)
          (g1FormToSym 0 (τNorm_ij μ a g1ModGen))
          (g1FormToSym 0 (τNorm_jk μ a g1ModGen))
          (g1FormToSym 0 (τNorm_ik μ a g1ModGen)) ∧
        (∀ f, g3InOrderZeroLattice W_k f →
          g3InOrderZeroLattice W_i5 (τNorm_ij μ a (τNorm_jk μ a f)) ∧
          g3InOrderZeroLattice W_i5 (τNorm_ik μ a f) ∧
          g3Gr0EqOn W_i0 (g3ActDeg0 (C_ijk μ a) (τNorm_ik μ a f)) (τNorm_ik μ a f) ∧
          g3Gr0EqOn W_i0 (τNorm_ij μ a (τNorm_jk μ a f)) (τNorm_ik μ a f)))) ∧
  -- (5) Proposition G.4: Global rank-1 𝒪_S Hom on 𝒬̂ = 𝒪(-1,-1)^\times, whole-parameter
  --     framing existence & uniqueness, Prop G.4 bridge to buffered framed module comparisons,
  --     and single-point framing insufficiency contrast.
  ((∀ I : F1ConeCoverIdx,
      g4ConeBridgePt I ∈ f1SkyConeSlitDom ((false, false), false) ∩ f1SkyConeSlitDom I) ∧
   (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] (S : Set E_S),
      IsOpen S →
      g4IsRelConeLocalSystem S (g4TrivialRelConeLocalSystem (E_S := E_S)) ∧
      (∀ g : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystem S g →
        ∃ h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g g4TrivialRelConeLocalSystem h) ∧
      (∀ g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
        ∃ h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g₁ g₂ h) ∧
      (∀ u : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
        g4IsRelConeLocalSystemIso S g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem u →
        ∃ f : E_S → ℂ,
          AnalyticOnNhd ℂ f S ∧
          (∀ s ∈ S, f s ≠ 0) ∧
          (∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, u s I x = f s) ∧
          (∀ f' : E_S → ℂ,
            (∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, u s I x = f' s) →
            ∀ s ∈ S, f' s = f s)) ∧
      (∀ f : E_S → ℂ, AnalyticOnNhd ℂ f S → (∀ s ∈ S, f s ≠ 0) →
        g4IsRelConeLocalSystemIso S g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem
          (fun s _ _ => f s)) ∧
      (∀ (g₁ g₂ : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v₁ v₂ : E_S → ℂ),
        g4IsRelConeLocalSystem S g₁ → g4IsRelConeLocalSystem S g₂ →
        g4IsWholeParamFrame S I_σ σ v₁ → g4IsWholeParamFrame S I_σ σ v₂ →
        (∀ s ∈ S, ∀ᶠ s' in nhds s, I_σ s' = I_σ s) →
        (∃ h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g₁ g₂ h ∧
          g4PreservesWholeFrame S I_σ σ v₁ v₂ h) ∧
        (∀ h₁ h₂ : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ,
          g4IsRelConeLocalSystemIso S g₁ g₂ h₁ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₁ →
          g4IsRelConeLocalSystemIso S g₁ g₂ h₂ → g4PreservesWholeFrame S I_σ σ v₁ v₂ h₂ →
          ∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h₁ s I x = h₂ s I x)) ∧
      (∀ (g : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ)
        (I_σ : E_S → F1ConeCoverIdx) (σ : E_S → F1QuadricPt) (v : E_S → ℂ)
        (h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ),
        g4IsRelConeLocalSystem S g →
        g4IsWholeParamFrame S I_σ σ v →
        g4IsRelConeLocalSystemIso S g g h →
        g4PreservesWholeFrame S I_σ σ v v h →
        ∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h s I x = 1)) ∧
   -- (5.3) Prop G.4 bridge to buffered framed module comparisons F₁, F₂ on 𝒬̂ = 𝒪(-1,-1)^\times
   --       with genuine open overlap subdomains avoiding chart-transition poles (q^i = 0).
   (∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S] (S : Set E_S)
      (V_V0 V_V V_U0 V_U : F1ConeCoverIdx → Set G1Q)
      (rZ_V0 rTheta_V0 rZ_V rTheta_V rZ_U0 rTheta_U0 rZ_U rTheta_U : F1ConeCoverIdx → ℝ)
      (ψ ψInv : E_S → F1ConeCoverIdx → F1ZSym → F1ZSym)
      (τV τU : E_S → F1ConeCoverIdx → F1ConeCoverIdx → G1ModForm → G1ModForm)
      (T_op : E_S → F1ConeCoverIdx → F1ConeCoverIdx → F1ZSym)
      (F₁ F₂ F₁Inv : E_S → F1ConeCoverIdx → G1ModForm → G1ModForm)
      (I_σ : E_S → F1ConeCoverIdx) (pt_σ : E_S → G1ModPt) (d_fr : ℤ) (r_fr : ℕ)
      (v_src : E_S → G1ModForm),
      IsOpen S →
      (∀ I : F1ConeCoverIdx,
        IsOpen (V_V0 I) ∧ IsPreconnected (V_V0 I) ∧ (V_V0 I).Nonempty ∧
        IsOpen (V_V I) ∧ V_V0 I ⊆ V_V I ∧
        IsOpen (V_U0 I) ∧ IsOpen (V_U I) ∧ V_U0 I ⊆ V_U I ∧
        0 < rZ_V0 I ∧ 0 < rTheta_V0 I ∧ rZ_V0 I ≤ rZ_V I ∧ rTheta_V0 I ≤ rTheta_V I ∧
        0 < rZ_U0 I ∧ 0 < rTheta_U0 I ∧ rZ_U0 I ≤ rZ_U I ∧ rTheta_U0 I ≤ rTheta_U I) →
      (∀ s ∈ S, ∀ I : F1ConeCoverIdx,
        let U_V0 := g1Tube (V_V0 I) (rZ_V0 I) (rTheta_V0 I)
        let U_V := g1Tube (V_V I) (rZ_V I) (rTheta_V I)
        let U_U := g1Tube (V_U I) (rZ_U I) (rTheta_U I)
        let W_V0 := g1ConeDom (V_V0 I)
        let W_V := g1ConeDom (V_V I)
        let W_U0 := g1ConeDom (V_U0 I)
        let W_U := g1ConeDom (V_U I)
        g3Semi U_V W_V W_U (ψ s I) (F₁ s I) ∧
        (∀ f g, g1ModEqOn W_V0 f g → g1ModEqOn W_U0 (F₁ s I f) (F₁ s I g)) ∧
        g3Semi U_V W_V W_U (ψ s I) (F₂ s I) ∧
        g3Semi U_U W_U W_V0 (ψInv s I) (F₁Inv s I) ∧
        (∀ m P, f1ZIsAnalytic m U_V P →
          f1ZIsAnalytic m U_U (ψ s I P) ∧ f1ZEqOn U_V0 (ψInv s I (ψ s I P)) P) ∧
        (∀ d f, g1ModIsAnalytic d W_U f → g1ModEqOn W_U0 (F₁ s I (F₁Inv s I f)) f)) →
      (∀ s ∈ S, ∀ I J : F1ConeCoverIdx,
        (f1SkyConeSlitDom I ∩ f1SkyConeSlitDom J).Nonempty →
        ∃ (V_Vov0 V_Vov V_Uov0 V_Uov : Set G1Q)
          (rZ_Vov0 rTheta_Vov0 rZ_Vov rTheta_Vov rZ_Uov0 rTheta_Uov0 rZ_Uov rTheta_Uov : ℝ),
          IsOpen V_Vov0 ∧ IsPreconnected V_Vov0 ∧ V_Vov0.Nonempty ∧
          IsOpen V_Vov ∧ V_Vov0 ⊆ V_Vov ∧ V_Vov ⊆ V_V I ∧
          IsOpen V_Uov0 ∧ IsOpen V_Uov ∧ V_Uov0 ⊆ V_Uov ∧ V_Uov0 ⊆ V_U0 I ∧ V_Uov ⊆ V_U I ∧
          0 < rZ_Vov0 ∧ 0 < rTheta_Vov0 ∧ rZ_Vov0 ≤ rZ_Vov ∧ rTheta_Vov0 ≤ rTheta_Vov ∧
          0 < rZ_Uov0 ∧ 0 < rTheta_Uov0 ∧ rZ_Uov0 ≤ rZ_Uov ∧ rTheta_Uov0 ≤ rTheta_Uov ∧
          let U_Vov0 := g1Tube V_Vov0 rZ_Vov0 rTheta_Vov0
          let U_Vov := g1Tube V_Vov rZ_Vov rTheta_Vov
          let U_Uov0 := g1Tube V_Uov0 rZ_Uov0 rTheta_Uov0
          let U_Uov := g1Tube V_Uov rZ_Uov rTheta_Uov
          let W_Vov0 := g1ConeDom V_Vov0
          let W_Vov := g1ConeDom V_Vov
          let W_Uov0 := g1ConeDom V_Uov0
          let W_Uov := g1ConeDom V_Uov
          g3Semi U_Vov W_Vov W_Uov (ψ s I) (F₁ s I) ∧
          (∀ f g, g1ModEqOn W_Vov0 f g → g1ModEqOn W_Uov0 (F₁ s I f) (F₁ s I g)) ∧
          g3Semi U_Vov W_Vov W_Uov (ψ s I) (F₂ s I) ∧
          g3Semi U_Uov W_Uov W_Vov0 (ψInv s I) (F₁Inv s I) ∧
          (∀ m P, f1ZIsAnalytic m U_Vov P →
            f1ZIsAnalytic m U_Uov (ψ s I P) ∧ f1ZEqOn U_Vov0 (ψInv s I (ψ s I P)) P) ∧
          (∀ d f, g1ModIsAnalytic d W_Uov f → g1ModEqOn W_Uov0 (F₁ s I (F₁Inv s I f)) f) ∧
          f1ZIsAnalytic 0 U_Uov0 (T_op s I J) ∧
          f1FirstUnitClass U_Uov0 (T_op s I J) ∧
          g1ModIsAnalytic 0 W_Vov (τV s I J g1ModGen) ∧
          g1ModIsAnalytic 0 W_Uov0 (τU s I J (F₁ s J g1ModGen)) ∧
          (∀ f g, g1ModEqOn (g1ConeDom (V_U0 J)) f g →
            g1ModEqOn W_Uov0 (τU s I J f) (τU s I J g)) ∧
          (∀ c : ℂ, g1ModEqOn W_Uov0
            (τU s I J (g1ModSmul c (F₁ s J g1ModGen)))
            (g1ModSmul c (τU s I J (F₁ s J g1ModGen)))) ∧
          g1ModEqOn W_Uov0
            (F₁ s I (τV s I J g1ModGen))
            (g3ActDeg0 (T_op s I J) (τU s I J (F₁ s J g1ModGen))) ∧
          g1ModEqOn W_Uov0
            (F₂ s I (τV s I J g1ModGen))
            (g3ActDeg0 (T_op s I J) (τU s I J (F₂ s J g1ModGen))) ∧
          (∃ pt ∈ W_Uov0, F₁ s I g1ModGen 0 pt.1 pt.2 ≠ 0) ∧
          (∃ qt ∈ W_Uov0, τU s I J (F₁ s J g1ModGen) 0 qt.1 qt.2 ≠ 0)) →
      (∀ s ∈ S,
        pt_σ s ∈ g1ConeDom (V_U0 (I_σ s)) ∧
        g1ModIsAnalytic d_fr (g1ConeDom (V_V (I_σ s))) (v_src s) ∧
        F₁ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2 ≠ 0 ∧
        F₂ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2 =
          F₁ s (I_σ s) (v_src s) r_fr (pt_σ s).1 (pt_σ s).2) →
      ∀ s ∈ S, ∀ I : F1ConeCoverIdx, ∀ d f, g1ModIsAnalytic d (g1ConeDom (V_V I)) f →
        g1ModEqOn (g1ConeDom (V_U0 I)) (F₂ s I f) (F₁ s I f)) ∧
   -- (5.4) Single-point framing insufficiency contrast.
   (∃ h : ℂ → F1ConeCoverIdx → F1QuadricPt → ℂ,
      g4IsRelConeLocalSystemIso Set.univ g4TrivialRelConeLocalSystem g4TrivialRelConeLocalSystem h ∧
      g4PreservesSinglePointFrame (0 : ℂ) ((false, false), false) f1CalibratedConePt 1 h ∧
      h 1 ((false, false), false) f1CalibratedConePt ≠ 1))

end ProjectiveTwistorEinsteinGerms.Cards
