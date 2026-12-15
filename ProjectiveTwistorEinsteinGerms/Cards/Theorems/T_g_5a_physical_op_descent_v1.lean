module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_5_physical_op_lifts_v1

/-!
# Appendix G.5 (Part A): Physical Amplitude Family, Initialized Analytic Operator Lifts,
and Both-Associator Overlap Descent (`T_g_5a_physical_op_descent_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Clauses (1)–(4) of Theorem G.5 (the v1.1 manuscript,
L4460–4492):

1. **Nonlinear physical amplitude family (`eq:gg-op-physical-amplitude`, L4469–4474) and
   flat `ε = 0` `det = 1` reference lift (L4478)**:
   - Explicit concrete witness for `IsSourceArrow` demonstrating `V_ε ≠ ε R_{a, A} U` for
     `U_ε = (ε U; ε Λ)`, `V_ε = R_{a, A}(U_ε)` (`g5IsPhysicalAmplitudeFamily`).
   - Exact `det = 1` flat homogeneous twistor matrix `g5FlatTwistorMatrix a A` (retaining
     `g5FlatTwistorMatrix 0 central = -I_4 ≠ I_4` and exact `Point ⋊ (SL_2 × SL_2)` composition),
     and exact sheaf-local analytic unimodular affine reference quantum lift
     `g5UnimodAffineOpLift M b` (covering flat translations and `SL_2` spin actions).
2. **Initialized analytic physical operator lifts `k_i : ℰ^V_i → ℰ^U_i` (L4464–4479)**:
   - Upgrading Theorem F.4 (`T_f_4` Clauses 6 & 8) + reference map `k_0` to a genuine
     sheaf-local analytic operator map `g5IsSheafLocalOpMap` quantizing `(K^{-1})^*` in the
     covariant map direction `ℰ^V_i → ℰ^U_i`, with joint holomorphy, uniform Gevrey-1 bounds,
     and acyclic reverse-evolution two-sided inverse.
   - Independent internal construction amplitude evaluated at `s = 1` vs passive physical
     amplitude `ε` via Theorem F.6 (`T_f_6`).
3. **Overlap descent, BOTH-associator coherence, and coherent composition/identity/inverse
   (`eq:gg-op-physical-descent`, L4480–4492)**:
   - Unique jointly holomorphic normalized unitary `T_{ij} ∈ 1 + F_{-1}` via Lemma F.8 Clause (7)
     obeying `k_i ∘ φ^V_{ij} = Ad(T_{ij}) ∘ φ^U_{ij} ∘ k_j`, with uniform Gevrey-1 bounds for
     `T_{ij}` and `T_{ij}^* = T_{ij}^{-1}`, restriction commutation, and finite-jet commutation.
   - Exact triple associator coherence `T_{ij} φ^U_{ij}(T_{jk}) C^U_{ijk} = k_i(C^V_{ijk}) T_{ik}`
     retaining BOTH original associators `C^U_{ijk}` and `C^V_{ijk}`.
   - Coherent composition, identity, inverse, and contractible comparison groupoid coherence
     (`P23 ∘ P12 = P13`, `P11 = 1`, `P21 = P12^*`).
4. **Concrete nontrivial witness (`T_{ij} ≠ 1`, `C^U_{012} ≠ 1`, `C^V_{012} ≠ 1`)** obeying
   both equations of `eq:gg-op-physical-descent` with non-central unitary operators.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Theorem G.5 (Part A, manuscript L4460–4492): nonlinear physical amplitude family
(`V_ε ≠ ε R_{a,A} U`), flat `ε = 0` `det = 1` reference lift, initialized analytic operator
lifts `k_i : ℰ^V_i → ℰ^U_i` via Theorem F.4 with independent internal amplitude evaluated at `1`,
unique normalized unitary overlap descent `T_{ij}` retaining BOTH associators `C^U_{ijk}, C^V_{ijk}`,
coherent composition/identity/inverse comparisons, and concrete nontrivial witnesses. -/
def T_g_5a_physical_op_descent_v1 : Prop :=
  -- (1a) Nonlinear physical amplitude contrast (eq:gg-op-physical-amplitude):
  --      concrete witness with U_ε = (ε U; ε Λ), V_ε = R_{a,A}(U_ε), and V_ε ≠ ε R_{a,A}(U).
  (∃ (Lam : ℂ) (U : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin)
      (eps : ℂ) (V1 V_eps : Spinor.FreeLists ℂ),
      IsSourceArrow Lam U a A V1 ∧
      IsSourceArrow (eps * Lam) (g5ScaleFreeLists eps U) a A V_eps ∧
      V_eps ≠ g5ScaleFreeLists eps V1) ∧
  -- (1b) Flat ε = 0 det = 1 homogeneous twistor action and exact unimodular affine reference lift.
  ((∀ (a b : Point) (A B : FullSpinGroup.Spin),
      (g5FlatTwistorMatrix a A).det = 1 ∧
      g5FlatTwistorMatrix 0 1 = 1 ∧
      g5FlatTwistorMatrix (a + FullSpinGroup.vectorAction A b) (A * B) =
        g5FlatTwistorMatrix a A * g5FlatTwistorMatrix b B ∧
      g5FlatTwistorMatrix 0 FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      g5FlatTwistorMatrix 0 FullSpinGroup.central ≠ 1) ∧
   (∀ (a : Point) (A : FullSpinGroup.Factor),
      (g5FlatTransMatrix a).det = 1 ∧ (g5FlatSpinPlusMatrix A).det = 1) ∧
   (∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (b : F1Coord) (U_src U_tgt : Set F1PhasePt),
      M.det = 1 →
      IsOpen U_src → f1IsConic U_src → IsOpen U_tgt → f1IsConic U_tgt →
      (∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) →
      g5IsSheafLocalOpMap U_src U_tgt (g5UnimodAffineOpLift M b) (g5UnimodAffinePhase M b) ∧
      f4IsAnalyticLocalOpMap U_src U_tgt (g5UnimodAffineOpLift M b)
        (f4ClassicalPullback (g5UnimodAffinePhase M b)) ∧
      (∀ q : F1PhasePt,
        g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) (g5UnimodAffinePhase M b q) = q ∧
        g5UnimodAffinePhase M b (g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) q) = q) ∧
      (∀ P : F1ZSym,
        g5UnimodAffineOpLift M⁻¹ (-(M⁻¹.mulVec b)) (g5UnimodAffineOpLift M b P) = P ∧
        g5UnimodAffineOpLift M b (g5UnimodAffineOpLift M⁻¹ (-(M⁻¹.mulVec b)) P) = P))) ∧
  -- (2a) Initialized analytic physical operator lift k : ℰ^V → ℰ^U quantizing (K^{-1})^*
  --      from Theorem F.4 + flat reference map k0, with sheaf-locality, joint Gevrey-1
  --      holomorphy, and acyclic reverse-evolution two-sided inverse.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_V_ref U_V_src U_U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1ZSym)
      (k0 : F1ZSym → F1ZSym) (Φ0 : F1PhasePt → F1PhasePt),
      f4IsClassicalTubeFlow D_t Ω_μ U_V_src ∅ U_U_big H Φ Ψ →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_U_big, Φ t μ q ∈ U_V_src → Ψ t μ (Φ t μ q) = q) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_U_big (fun x : ℂ × E => B x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_U_big, f1Principal 1 (B t μ) q = H t μ q) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U_U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) →
      g5IsSheafLocalOpMap U_V_ref U_V_src k0 Φ0 →
      f4IsAnalyticLocalOpMap U_V_ref U_V_src k0 (f4ClassicalPullback Φ0) →
      ContinuousOn Φ0 U_V_src →
      (∀ q ∈ U_V_src, ∀ c : ℂ, c ≠ 0 → Φ0 (q.1, c • q.2) = ((Φ0 q).1, c • (Φ0 q).2)) →
      let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
        f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m (k0 P) t
      -- Fixed-endpoint sheaf-local lift k : ℰ^V → ℰ^U
      (∀ (t0 : ℂ) (μ0 : E) (W_U : Set F1PhasePt),
        t0 ∈ D_t → μ0 ∈ Ω_μ →
        IsOpen W_U → f1IsConic W_U → W_U ⊆ U_U_big →
        (∀ q ∈ W_U, Φ t0 μ0 q ∈ U_V_src) →
        ∃ k : F1ZSym → F1ZSym,
          g5IsSheafLocalOpMap U_V_ref W_U k (fun q => Φ0 (Φ t0 μ0 q)) ∧
          (∀ m P, f1ZIsAnalytic m U_V_ref P → f1ZEqOn W_U (k P) (Q m μ0 P t0))) ∧
      -- Joint holomorphy and uniform Gevrey-1 bounds along any holomorphic parameter slice
      (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (m : ℤ) (Ω' : Set E') (τ : E' → ℂ) (g : E' → E) (W_U : Set F1PhasePt) (P : E → F1ZSym),
        IsOpen Ω' → AnalyticOnNhd ℂ τ Ω' → AnalyticOnNhd ℂ g Ω' →
        (∀ y ∈ Ω', τ y ∈ D_t ∧ g y ∈ Ω_μ) →
        IsOpen W_U → f1IsConic W_U → W_U ⊆ U_U_big →
        (∀ y ∈ Ω', ∀ q ∈ W_U, Φ (τ y) (g y) q ∈ U_V_src) →
        f4FamilyIsAnalytic m Ω_μ U_V_ref P →
        f4FamilyIsAnalytic m Ω' W_U (fun y : E' => Q m (g y) (P (g y)) (τ y))) ∧
      -- Acyclic reverse-evolution two-sided inverse when k0 has an analytic-guarded inverse k0Inv
      (∀ (t0 : ℂ) (μ0 : E) (U_src_big O_mid W_U W_rev W_inv U_V_rev : Set F1PhasePt)
        (k0Inv : F1ZSym → F1ZSym) (Ψ0 : F1PhasePt → F1PhasePt),
        t0 ∈ D_t → μ0 ∈ Ω_μ →
        f4IsClassicalTubeFlow D_t Ω_μ U_src_big O_mid U_U_big H Φ Ψ →
        f4IsClassicalTubeFlow D_t Ω_μ U_V_src W_U U_U_big H Φ Ψ →
        W_U ⊆ O_mid →
        IsOpen W_rev → f1IsConic W_rev → W_rev ⊆ U_V_src → W_rev ⊆ O_mid →
        (∀ τ ∈ D_t, ∀ z ∈ U_V_src, Ψ τ μ0 z ∈ O_mid) →
        IsOpen W_inv → f1IsConic W_inv → W_inv ⊆ W_U →
        IsOpen U_V_rev → f1IsConic U_V_rev → U_V_rev ⊆ U_V_ref →
        (∀ q ∈ W_rev, Ψ t0 μ0 q ∈ W_U) →
        (∀ q ∈ W_inv, Φ t0 μ0 q ∈ W_rev) →
        (∀ z ∈ U_V_rev, Ψ0 z ∈ W_rev ∧ Φ0 (Ψ0 z) = z) →
        (∀ q ∈ W_rev, Φ0 q ∈ U_V_ref → Ψ0 (Φ0 q) = q) →
        f1IsLocalOpMap W_rev U_V_rev k0Inv (f4ClassicalPullback Ψ0) →
        (∀ m P, f1ZIsAnalytic m U_V_ref P → f1ZEqOn U_V_rev (k0Inv (k0 P)) P) →
        (∀ m S, f1ZIsAnalytic m W_rev S →
          (∀ q ∈ W_rev, Φ0 q ∈ U_V_rev) → f1ZEqOn W_rev (k0 (k0Inv S)) S) →
        let Qrev : ℤ → F1ZSym → F1ZSym := fun m R =>
          k0Inv (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ0))
            (f4RevPhi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0)
            (f4RevPsi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0) m R t0)
        (∀ m P, f1ZIsAnalytic m U_V_ref P → f1ZEqOn U_V_rev (Qrev m (Q m μ0 P t0)) P) ∧
        (∀ m R, f1ZIsAnalytic m W_U R →
          f1ZIsAnalytic m U_V_rev (Qrev m R) ∧
          ((∀ q ∈ W_rev, Φ0 q ∈ U_V_rev) →
            f1ZEqOn W_inv (Q m μ0 (Qrev m R) t0) R)))) ∧
  -- (2b) Independent internal construction amplitude evaluated at s = 1 vs passive physical
  --      amplitude ε ∈ D_eps (manuscript L4476).
  (∀ (ι E_fam : Type) [DecidableEq ι]
      [NormedAddCommGroup E_fam] [NormedSpace ℂ E_fam] [FiniteDimensional ℂ E_fam]
      (R_s : ℝ) (D_eps : Set ℂ) (Ω_fam : Set E_fam) (isFwd : ι → ι → Bool)
      (U : ι → Set F1PhasePt)
      (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
      (O3_par O3 : ι → ι → ι → Set F1PhasePt)
      (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym)
      (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (H : ι → ι → ℂ → (ℂ × E_fam) → F1PhasePt → ℂ)
      (Φ Ψ : ι → ι → ℂ → (ℂ × E_fam) → F1PhasePt → F1PhasePt),
      IsOpen D_eps → IsOpen Ω_fam →
      f4IsBoundedContactOverlapFamily R_s (D_eps ×ˢ Ω_fam) isFwd U
        O_big O_src_big O_src O_mid O_tgt O_par O O3_par O3 O4 φ0 E0 H Φ Ψ →
      let B_fwd : ι → ι → ℂ → (ℂ × E_fam) → F1ZSym := fun i j s μ =>
        f1OfDrop 1 (f1SkewLift (H i j s μ))
      let φ : ι → ι → ℂ → (ℂ × E_fam) → ℤ → F1ZSym → F1ZSym := fun i j s μ =>
        f4OrientedOverlapMap isFwd φ0 (fun u v τ => B_fwd u v τ μ)
          (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j s
      let B_act : ι → ι → ℂ → (ℂ × E_fam) → F1ZSym := fun i j s μ =>
        f4OrientedGen isFwd φ0 (fun u v τ => B_fwd u v τ μ)
          (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j s
      let E_cl : ι → ι → ℂ → (ℂ × E_fam) → (F1PhasePt → ℂ) → (F1PhasePt → ℂ) := fun i j s μ =>
        f4OrientedClassicalAction isFwd E0
          (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ) i j s
      let R_tr : ι → ι → ι → ℂ → (ℂ × E_fam) → F1ZSym := fun i j k s μ =>
        f4TripleGen (φ i j s μ 1) (φ j k s μ 1) (φ k i s μ 1)
          (B_act i j s μ) (B_act j k s μ) (B_act i k s μ)
      let C : ι → ι → ι → ℂ → (ℂ × E_fam) → F1ZSym := fun i j k s μ =>
        f4NegUnitZ (fun τ => R_tr i j k τ μ) s
      (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_s ∧
      f4IsAnalyticRelativeDescent R_s (D_eps ×ˢ Ω_fam) U O_par O O3_par O3 O4 φ0 φ B_act C E_cl ∧
      (∀ i j k,
        f4FamilyIsAnalytic 0 (D_eps ×ˢ Ω_fam) (O3 i j k) (fun μ => C i j k 1 μ) ∧
        ∀ μ ∈ D_eps ×ˢ Ω_fam, g5IsNormalizedUnitary (O3 i j k) (C i j k 1 μ)) ∧
      (∀ i j k m μ P, μ ∈ D_eps ×ˢ Ω_fam → f1ZIsAnalytic m (U k) P →
        f1ZEqOn (O3 i j k) (φ i j 1 μ m (φ j k 1 μ m P))
          (g5Ad (C i j k 1 μ) m (φ i k 1 μ m P))) ∧
      (∀ i j k l μ, μ ∈ D_eps ×ˢ Ω_fam →
        f1ZEqOn (O4 i j k l)
          (f1ZProd 0 0 (C i j k 1 μ) (C i k l 1 μ))
          (f1ZProd 0 0 (φ i j 1 μ 0 (C j k l 1 μ)) (C i j l 1 μ)))) ∧
  -- (3a) Overlap descent T_{ij} (eq:gg-op-physical-descent, first equation) via Lemma F.8 Clause (7):
  --      sheaf-local overlap quotient lemma, joint holomorphy, uniform Gevrey-1 bounds for
  --      T_{ij} and T_{ij}^*, uniqueness, restriction commutation, and finite-jet commutation.
  ((∀ (U_Vi U_Vj U_Uj W_ij : Set F1PhasePt)
      (k_i φV_ij k_jInv φU_ji : F1ZSym → F1ZSym)
      (Φk_i ΦV_ij Ψk_j ΦU_ji : F1PhasePt → F1PhasePt),
      g5IsSheafLocalOpMap U_Vi W_ij k_i Φk_i →
      g5IsSheafLocalOpMap U_Vj U_Vi φV_ij ΦV_ij →
      g5IsSheafLocalOpMap U_Uj U_Vj k_jInv Ψk_j →
      g5IsSheafLocalOpMap W_ij U_Uj φU_ji ΦU_ji →
      ContinuousOn Φk_i W_ij → ContinuousOn ΦV_ij U_Vi →
      ContinuousOn Ψk_j U_Vj → ContinuousOn ΦU_ji U_Uj →
      (∀ q ∈ W_ij, ∀ c : ℂ, c ≠ 0 → Φk_i (q.1, c • q.2) = ((Φk_i q).1, c • (Φk_i q).2)) →
      (∀ q ∈ U_Vi, ∀ c : ℂ, c ≠ 0 → ΦV_ij (q.1, c • q.2) = ((ΦV_ij q).1, c • (ΦV_ij q).2)) →
      (∀ q ∈ U_Vj, ∀ c : ℂ, c ≠ 0 → Ψk_j (q.1, c • q.2) = ((Ψk_j q).1, c • (Ψk_j q).2)) →
      (∀ q ∈ U_Uj, ∀ c : ℂ, c ≠ 0 → ΦU_ji (q.1, c • q.2) = ((ΦU_ji q).1, c • (ΦU_ji q).2)) →
      (∀ q ∈ W_ij, ΦU_ji (Ψk_j (ΦV_ij (Φk_i q))) = q) →
      ∀ V : Set F1PhasePt, V ⊆ W_ij → IsOpen V → f1IsConic V →
        f1IsLocalOpMap V V (fun P => k_i (φV_ij (k_jInv (φU_ji P)))) id) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω_μ : Set E) (U_Vj W_ij : Set F1PhasePt)
      (k_i k_j φV_ij φU_ij : E → F1ZSym → F1ZSym)
      (k_jInv φU_ji : E → F1ZSym → F1ZSym),
      IsOpen Ω_μ → IsOpen U_Vj → f1IsConic U_Vj →
      IsOpen W_ij → f1IsConic W_ij → W_ij ⊆ f1ConicSector →
      (∀ μ ∈ Ω_μ, ∀ V : Set F1PhasePt, V ⊆ W_ij → IsOpen V → f1IsConic V →
        f1IsLocalOpMap V V (fun P => k_i μ (φV_ij μ (k_jInv μ (φU_ji μ P)))) id) →
      (∀ μ ∈ Ω_μ, ∀ m P, f1ZIsAnalytic m U_Vj P →
        f1ZEqOn W_ij
          (k_i μ (φV_ij μ (k_jInv μ (φU_ji μ (φU_ij μ (k_j μ P))))))
          (k_i μ (φV_ij μ P)) ∧
        f1ZIsAnalytic m W_ij (φU_ij μ (k_j μ P))) →
      (∀ a : Fin 3,
        f4FamilyIsAnalytic 0 Ω_μ W_ij
          (fun μ => f4CoordDiff (fun ν P => k_i ν (φV_ij ν (k_jInv ν (φU_ji ν P)))) μ a)) →
      let ψ : E → F1ZSym → F1ZSym := fun μ P => k_i μ (φV_ij μ (k_jInv μ (φU_ji μ P)))
      let T_ij : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff ψ μ)
      -- Joint holomorphy and uniform Gevrey-1 bounds for T_{ij} and T_{ij}^*
      f4FamilyIsAnalytic 0 Ω_μ W_ij T_ij ∧
      f4FamilyIsAnalytic 0 Ω_μ W_ij (fun μ => f1ZAdjoint 0 (T_ij μ)) ∧
      -- Normalization, unitarity, exact overlap descent k_i φ^V_{ij} = Ad(T_{ij}) φ^U_{ij} k_j,
      -- and uniqueness among analytic normalized units on W_ij
      (∀ μ ∈ Ω_μ,
        g5IsNormalizedUnitary W_ij (T_ij μ) ∧
        f1ZEqOn W_ij (f1ZAdjoint 0 (T_ij μ)) (f1NormUnitInv (T_ij μ)) ∧
        g5SatisfiesOpPhysicalDescent U_Vj W_ij (k_i μ) (k_j μ) (φV_ij μ) (φU_ij μ) (T_ij μ) ∧
        (∀ T' : F1ZSym, f1ZIsAnalytic 0 W_ij T' → f1FirstUnitClass W_ij T' →
          (∀ a : Fin 3,
            f1ZEqOn W_ij (ψ μ (f1ZCoordY a))
              (f1ZProd 0 0 (f1ZProd 0 0 T' (f1ZCoordY a)) (f1NormUnitInv T'))) →
          f1ZEqOn W_ij T' (T_ij μ))) ∧
      -- Commutation with spatial/parameter restrictions and finite parameter jets
      (∀ (Ω' : Set E) (V : Set F1PhasePt) (ψ' : E → F1ZSym → F1ZSym),
        Ω' ⊆ Ω_μ → IsOpen V → V ⊆ W_ij →
        (∀ μ ∈ Ω', ∀ a : Fin 3, f1ZEqOn V (ψ' μ (f1ZCoordY a)) (ψ μ (f1ZCoordY a))) →
        ∀ μ ∈ Ω', f1ZEqOn V (f1EulerInnerUnit (f4CoordDiff ψ' μ)) (T_ij μ)) ∧
      (∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
        0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
        (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω_μ) →
        f1JetEqOn N W_ij
          (f4ParamJet N a0 (fun a => T_ij (γ a)))
          (f4JetEulerInnerUnit N (fun a => f4ParamJet N a0 (fun s => f4CoordDiff ψ (γ s) a)))))) ∧
  -- (3b) Triple associator coherence retaining BOTH original associators C^U_{ijk} and C^V_{ijk}
  --      (eq:gg-op-physical-descent, second equation: T_{ij} φ^U_{ij}(T_{jk}) C^U_{ijk} = k_i(C^V_{ijk}) T_{ik}).
  (∀ (U_Vk O_Vjk O3_Vijk U_Uk W_jk W_ijk : Set F1PhasePt)
      (k_i k_j k_k φV_ij φV_jk φV_ik φU_ij φU_jk φU_ik : F1ZSym → F1ZSym)
      (Ek_i Ek_k EV_ij EV_jk EV_ik EU_ij EU_jk EU_ik : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (T_ij T_jk T_ik C_U C_V : F1ZSym),
      IsOpen W_ijk → f1IsConic W_ijk → W_ijk ⊆ f1ConicSector →
      f1IsLocalOpMap O3_Vijk W_ijk k_i Ek_i →
      f1IsLocalOpMap U_Vk U_Uk k_k Ek_k →
      f1IsLocalOpMap W_jk W_ijk φU_ij EU_ij →
      f1IsLocalOpMap U_Uk W_jk φU_jk EU_jk →
      f1IsLocalOpMap U_Uk W_ijk φU_ik EU_ik →
      f1IsLocalOpMap U_Vk O_Vjk φV_jk EV_jk →
      f1IsLocalOpMap O_Vjk O3_Vijk φV_ij EV_ij →
      f1IsLocalOpMap U_Vk O3_Vijk φV_ik EV_ik →
      g5IsNormalizedUnitary W_ijk T_ij →
      g5IsNormalizedUnitary W_jk T_jk →
      g5IsNormalizedUnitary W_ijk T_ik →
      g5IsNormalizedUnitary W_ijk C_U →
      g5IsNormalizedUnitary O3_Vijk C_V →
      (∀ m P, f1ZIsAnalytic m O_Vjk P →
        f1ZEqOn W_ijk (k_i (φV_ij P)) (g5Ad T_ij m (φU_ij (k_j P)))) →
      (∀ m P, f1ZIsAnalytic m U_Vk P →
        f1ZEqOn W_jk (k_j (φV_jk P)) (g5Ad T_jk m (φU_jk (k_k P))) ∧
        f1ZIsAnalytic m W_jk (k_j (φV_jk P))) →
      (∀ m P, f1ZIsAnalytic m U_Vk P →
        f1ZEqOn W_ijk (k_i (φV_ik P)) (g5Ad T_ik m (φU_ik (k_k P)))) →
      (∀ m P, f1ZIsAnalytic m U_Uk P →
        f1ZEqOn W_ijk (φU_ij (φU_jk P)) (g5Ad C_U m (φU_ik P))) →
      (∀ m P, f1ZIsAnalytic m U_Vk P →
        f1ZEqOn O3_Vijk (φV_ij (φV_jk P)) (g5Ad C_V m (φV_ik P))) →
      (∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 U_Vk P_a ∧ f1ZEqOn W_ijk (φU_ik (k_k P_a)) (f1ZCoordY a)) →
      g5SatisfiesBothAssocDescent W_ijk k_i φU_ij T_ij T_jk T_ik C_U C_V) ∧
  -- (3c) Coherent composition, identity, inverse, and contractible comparison groupoid coherence.
  ((∀ (U_Wj U_Vj W_ij W_j : Set F1PhasePt)
      (k12_i k12_j k23_i k23_j k13_i k13_j φW_ij φV_ij φU_ij : F1ZSym → F1ZSym)
      (Ek23_i EU_ij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (T12_ij T23_ij T13_ij P_i P_j : F1ZSym),
      IsOpen W_ij → f1IsConic W_ij → W_ij ⊆ f1ConicSector →
      f1IsLocalOpMap U_Vj W_ij k23_i Ek23_i →
      f1IsLocalOpMap W_j W_ij φU_ij EU_ij →
      g5IsNormalizedUnitary U_Vj T12_ij →
      g5IsNormalizedUnitary W_ij T23_ij →
      g5IsNormalizedUnitary W_ij T13_ij →
      g5IsNormalizedUnitary W_ij P_i →
      g5IsNormalizedUnitary W_j P_j →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn U_Vj (k12_i (φW_ij P)) (g5Ad T12_ij m (φV_ij (k12_j P))) ∧
        f1ZIsAnalytic m U_Vj (k12_i (φW_ij P)) ∧
        f1ZIsAnalytic m U_Vj (φV_ij (k12_j P))) →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn W_ij (k23_i (φV_ij (k12_j P))) (g5Ad T23_ij m (φU_ij (k23_j (k12_j P)))) ∧
        f1ZIsAnalytic m W_j (k23_j (k12_j P))) →
      (∀ m P, f1ZIsAnalytic m U_Wj P →
        f1ZEqOn W_ij (k13_i (φW_ij P)) (g5Ad T13_ij m (φU_ij (k13_j P))) ∧
        f1ZEqOn W_ij (k13_i (φW_ij P)) (g5Ad P_i m (k23_i (k12_i (φW_ij P)))) ∧
        f1ZEqOn W_j (k13_j P) (g5Ad P_j m (k23_j (k12_j P)))) →
      (∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 U_Wj P_a ∧ f1ZEqOn W_ij (φU_ij (k13_j P_a)) (f1ZCoordY a)) →
      f1ZEqOn W_ij
        (f1ZProd 0 0 T13_ij (φU_ij P_j))
        (f1ZProd 0 0 (f1ZProd 0 0 P_i (k23_i T12_ij)) T23_ij)) ∧
   -- Identity lift has T_{ij} = 1; normalized comparison groupoid obeys P23 * P12 = P13, P11 = 1, P21 = P12^*
   (∀ (U_j W_ij W_ijk : Set F1PhasePt) (φ_ij : F1ZSym → F1ZSym) (E_ij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (C_ijk : F1ZSym),
      f1IsLocalOpMap U_j W_ij φ_ij E_ij →
      W_ijk ⊆ W_ij →
      g5IsNormalizedUnitary W_ijk C_ijk →
      g5SatisfiesOpPhysicalDescent U_j W_ij id id φ_ij φ_ij f1ZOne ∧
      g5SatisfiesBothAssocDescent W_ijk id φ_ij f1ZOne f1ZOne f1ZOne C_ijk C_ijk) ∧
   (∀ (U_src W_tgt : Set F1PhasePt) (k1 k2 k3 : F1ZSym → F1ZSym)
      (P12 P23 P13 : F1ZSym),
      IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ f1ConicSector →
      g5IsNormalizedUnitary W_tgt P12 →
      g5IsNormalizedUnitary W_tgt P23 →
      g5IsNormalizedUnitary W_tgt P13 →
      (∀ m P, f1ZIsAnalytic m U_src P →
        f1ZIsAnalytic m W_tgt (k1 P) ∧
        f1ZEqOn W_tgt (k2 P) (g5Ad P12 m (k1 P)) ∧
        f1ZEqOn W_tgt (k3 P) (g5Ad P23 m (k2 P)) ∧
        f1ZEqOn W_tgt (k3 P) (g5Ad P13 m (k1 P))) →
      (∀ a : Fin 3, ∃ P_a : F1ZSym,
        f1ZIsAnalytic 0 U_src P_a ∧ f1ZEqOn W_tgt (k1 P_a) (f1ZCoordY a)) →
      f1ZEqOn W_tgt (f1ZProd 0 0 P23 P12) P13 ∧
      (∀ m P, f1ZIsAnalytic m U_src P → f1ZEqOn W_tgt (k1 P) (g5Ad (f1ZAdjoint 0 P12) m (k2 P))))) ∧
  -- (4) Concrete nontrivial witness: 3-chart normalized unitary physical descent with
  --     C^U_{012} ≠ 1, C^V_{012} ≠ 1, C^U_{012} ≠ C^V_{012}, T_{01} ≠ 1, T_{12} ≠ 1,
  --     and nontrivial inner action Ad(T_{01})(y_0) ≠ y_0, obeying BOTH equations of
  --     eq:gg-op-physical-descent on f1ConicSector.
  (∃ (k : Fin 3 → F1ZSym → F1ZSym)
      (φV φU : Fin 3 → Fin 3 → F1ZSym → F1ZSym)
      (T : Fin 3 → Fin 3 → F1ZSym)
      (CU CV : Fin 3 → Fin 3 → Fin 3 → F1ZSym),
      (∀ i, f1IsLocalOpMap f1ConicSector f1ConicSector (k i) id) ∧
      (∀ i j, f1IsLocalOpMap f1ConicSector f1ConicSector (φV i j) id ∧
        f1IsLocalOpMap f1ConicSector f1ConicSector (φU i j) id ∧
        g5IsNormalizedUnitary f1ConicSector (T i j) ∧
        g5SatisfiesOpPhysicalDescent f1ConicSector f1ConicSector (k i) (k j) (φV i j) (φU i j) (T i j)) ∧
      (∀ i j k',
        g5IsNormalizedUnitary f1ConicSector (CU i j k') ∧
        g5IsNormalizedUnitary f1ConicSector (CV i j k') ∧
        (∀ m P, f1ZIsAnalytic m f1ConicSector P →
          f1ZEqOn f1ConicSector (φU i j (φU j k' P)) (g5Ad (CU i j k') m (φU i k' P)) ∧
          f1ZEqOn f1ConicSector (φV i j (φV j k' P)) (g5Ad (CV i j k') m (φV i k' P))) ∧
        g5SatisfiesBothAssocDescent f1ConicSector (k i) (φU i j)
          (T i j) (T j k') (T i k') (CU i j k') (CV i j k')) ∧
      ∃ q ∈ f1ConicSector,
        T 0 1 (-1) q.1 q.2 ≠ 0 ∧
        T 1 2 (-1) q.1 q.2 ≠ 0 ∧
        CU 0 1 2 (-1) q.1 q.2 ≠ 0 ∧
        CV 0 1 2 (-1) q.1 q.2 ≠ 0 ∧
        CU 0 1 2 (-1) q.1 q.2 ≠ CV 0 1 2 (-1) q.1 q.2 ∧
        g5Ad (T 0 1) 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
