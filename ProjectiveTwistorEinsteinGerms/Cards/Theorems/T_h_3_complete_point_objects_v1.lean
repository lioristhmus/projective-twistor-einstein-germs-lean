module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_independent_operator_v1

/-!
# Proposition H.3: Complete 4D Support Germ, Segre First-Jet Evaluation, Local Classifying-Map
Uniqueness, Calibrated Supported-Module Family, and Framed Hom Uniqueness
(`T_h_3_complete_point_objects_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Proposition H.3 (the v1.1 manuscript, L4647–4696):

1. **Contact normal sequence, parameterized total normal sequence cohomology, and nonlinear
   relative 4D support family via IFT (`eq:gg-independent-op-normal-sequence`, L4651–4665)**:
   - `(1a)` `H^0(Ω_Q^1 ⊗ 𝓛) = H^1(Ω_Q^1 ⊗ 𝓛) = 0`;
   - `(1b)` Contact normal sequence `h^0(N_{Q/Y}) = 4`, `H^1(N_{Q/Y}) = 0`;
   - `(1c)` Parameterized total normal sequence `h^0(N_{Q/Y_tot}) = 4 + d`, `H^1 = 0`, submersion
     `H^0(N_{Q/Y_tot}) → ℂ^d`;
   - `(1d)` Fiberwise constancy on compact skies `Q = ℙ¹ × ℙ¹` (`H^0(𝒪_Q) = ℂ`) and finite
     implicit/inverse function theorem straightening any holomorphic submersion `ℂ^{4+d} → ℂ^d`
     at `0` into a smooth relative 4D family `S → B` with 4D fibers matching `H^0(N_{Q/Y_0})`.
2. **Exact rank-3 Segre first-jet evaluation matrix, nondegenerate Segre quadric, and relative/total
   incidence evaluation rank (`eq:gg-independent-op-jet-evaluation`, L4667–4679)**.
3. **4-grid-point evaluation of `H⁰(𝒪(1,1))` and local classifying-map uniqueness (L4691)**.
4. **Moving-sky graph flattener, flattened tangent generator, Schur's lemma on `ℳ_0`, non-vacuous
   calibrated supported-module descent `τ_{ij} τ_{jk} = C_{ijk} τ_{ik}`, holomorphic global cone
   framed rigidity, unconditional framed semilinear module comparison uniqueness (for Thm H.4),
   and strengthened nontrivial witnesses (L4680–4696)**.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators Matrix

/-- Proposition H.3 (manuscript L4647–4696): contact and parameterized total normal cohomology,
nonlinear relative 4D support family via IFT, Segre 3×4 first-jet matrix and incidence rank,
4-grid-point classifying-map uniqueness, moving-sky graph flattener and flattened tangent
generator, Schur's lemma on `ℳ_0`, non-vacuous invertible root-normalized module descent
`τ_{ij} τ_{jk} = C_{ijk} τ_{ik}`, holomorphic global cone framed rigidity, framed semilinear
module comparison uniqueness, and strengthened nontrivial witnesses. -/
def T_h_3_complete_point_objects_v1 : Prop :=
  -- (1a) H^0(Ω_Q^1 ⊗ 𝓛) = H^1(Ω_Q^1 ⊗ 𝓛) = 0 for Ω_Q^1 ⊗ 𝓛 = 𝒪(-1,1) ⊕ 𝒪(1,-1).
  ((∀ (R : ℝ) (f1 f2 : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
      IsP1P1Cochain0 R f1 → IsP1P1Cocycle0 (-1) 1 R f1 →
      IsP1P1Cochain0 R f2 → IsP1P1Cocycle0 1 (-1) R f2 →
      ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f1 σ p = 0 ∧ f2 σ p = 0) ∧
   (∀ (R R' : ℝ) (c1 c2 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ), 1 < R' → R' < R →
      IsP1P1Cochain1 R c1 → IsP1P1Cocycle1 (-1) 1 R c1 →
      IsP1P1Cochain1 R c2 → IsP1P1Cocycle1 1 (-1) R c2 →
      IsP1P1Coboundary1 (-1) 1 R' c1 ∧ IsP1P1Coboundary1 1 (-1) R' c2)) ∧
  -- (1b) Contact normal sequence 0 → Ω_Q^1 ⊗ 𝓛 → N_{Q/Y} → 𝒪(1,1) → 0:
  --      h^0(N_{Q/Y}) = 4 (exact bijection with ℂ^4) and H^1(N_{Q/Y}) = 0.
  (∀ (R R' : ℝ) (E : H3ContactNormalExt), 1 < R' → R' < R → IsH3ContactNormalExt R E →
      (∀ c : Fin 4 → ℂ,
        let C : ℕ → ℕ → ℂ := fun m n =>
          if m = 0 ∧ n = 0 then c 0
          else if m = 1 ∧ n = 0 then c 1
          else if m = 0 ∧ n = 1 then c 2
          else if m = 1 ∧ n = 1 then c 3
          else 0
        ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ,
          IsH3NormalSection R' E v1 v2 (p1p1PolyChart 1 1 C)) ∧
      (∀ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ, IsH3NormalSection R E v1 v2 v3 →
        ∃! c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := fun m n =>
            if m = 0 ∧ n = 0 then c 0
            else if m = 1 ∧ n = 0 then c 1
            else if m = 0 ∧ n = 1 then c 2
            else if m = 1 ∧ n = 1 then c 3
            else 0
          ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = p1p1PolyChart 1 1 C σ p) ∧
      (∀ v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ,
        IsH3NormalSection R E v1 v2 v3 → IsH3NormalSection R E v1' v2' v3' →
        (∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v3 σ p = v3' σ p) →
        ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, v1 σ p = v1' σ p ∧ v2 σ p = v2' σ p) ∧
      (∀ c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ,
        IsH3NormalCocycle1 R E c1 c2 c3 → IsH3NormalCoboundary1 R' E c1 c2 c3)) ∧
  -- (1c) Parameterized total normal sequence 0 → N_{Q/Y_0} → N_{Q/Y_tot} → 𝒪_Q^d → 0:
  --      h^0 = 4 + d, H^1 = 0, and submersion H^0(N_{Q/Y_tot}) → ℂ^d.
  (∀ (d : ℕ) (R R' : ℝ) (ET : H3TotalNormalExt d),
      1 < R' → R' < R → IsH3TotalNormalExt d R ET →
      (∀ b : Fin d → ℂ,
        ∃ v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ,
          IsH3TotalNormalSection d R' ET v1 v2 v3 (fun k _ _ => b k)) ∧
      (∀ (v1b v2b v3b : P1P1Chart → ℂ × ℂ → ℂ) (b : Fin d → ℂ),
        IsH3TotalNormalSection d R ET v1b v2b v3b (fun k _ _ => b k) →
        ∀ c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := fun m n =>
            if m = 0 ∧ n = 0 then c 0
            else if m = 1 ∧ n = 0 then c 1
            else if m = 0 ∧ n = 1 then c 2
            else if m = 1 ∧ n = 1 then c 3
            else 0
          ∃ v1 v2 : P1P1Chart → ℂ × ℂ → ℂ,
            IsH3TotalNormalSection d R' ET v1 v2
              (fun σ p => v3b σ p + p1p1PolyChart 1 1 C σ p) (fun k _ _ => b k)) ∧
      (∀ (v1 v2 v3 : P1P1Chart → ℂ × ℂ → ℂ) (w : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalSection d R ET v1 v2 v3 w →
        ∃! b : Fin d → ℂ, ∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = b k) ∧
      (∀ (v1 v2 v3 v1' v2' v3' : P1P1Chart → ℂ × ℂ → ℂ)
          (w w' : Fin d → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalSection d R ET v1 v2 v3 w →
        IsH3TotalNormalSection d R ET v1' v2' v3' w' →
        (∀ k : Fin d, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, w k σ p = w' k σ p) →
        ∃! c : Fin 4 → ℂ,
          let C : ℕ → ℕ → ℂ := fun m n =>
            if m = 0 ∧ n = 0 then c 0
            else if m = 1 ∧ n = 0 then c 1
            else if m = 0 ∧ n = 1 then c 2
            else if m = 1 ∧ n = 1 then c 3
            else 0
          ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R,
            v3 σ p - v3' σ p = p1p1PolyChart 1 1 C σ p) ∧
      (∀ (c1 c2 c3 : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
          (cw : Fin d → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
        IsH3TotalNormalCocycle1 d R ET c1 c2 c3 cw →
        IsH3TotalNormalCoboundary1 d R' ET c1 c2 c3 cw)) ∧
  -- (1d) Compact-sky fiber constancy H^0(𝒪_Q) = ℂ and nonlinear relative 4D support family
  --      S → B via finite implicit/inverse function theorem (Prop H.3, L4663–4665).
  ((∀ (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
      IsP1P1Cochain0 R f → IsP1P1Cocycle0 0 0 R f →
      ∃! c : ℂ, ∀ σ : P1P1Chart, ∀ p ∈ p1p1ChartDomain R, f σ p = c) ∧
   (∀ (d : ℕ) (piTot : (Fin (4 + d) → ℂ) → (Fin d → ℂ)),
      AnalyticAt ℂ piTot 0 → piTot 0 = 0 →
      Function.Surjective (fderiv ℂ piTot 0) →
      ∃ (U_S : Set ((Fin 4 → ℂ) × (Fin d → ℂ))) (U_tot : Set (Fin (4 + d) → ℂ))
        (Psi : (Fin 4 → ℂ) × (Fin d → ℂ) → (Fin (4 + d) → ℂ))
        (PsiInv : (Fin (4 + d) → ℂ) → (Fin 4 → ℂ) × (Fin d → ℂ)),
        IsOpen U_S ∧ ((0 : Fin 4 → ℂ), (0 : Fin d → ℂ)) ∈ U_S ∧
        IsOpen U_tot ∧ (0 : Fin (4 + d) → ℂ) ∈ U_tot ∧
        AnalyticAt ℂ Psi (0, 0) ∧ AnalyticAt ℂ PsiInv 0 ∧
        Psi (0, 0) = 0 ∧ PsiInv 0 = (0, 0) ∧
        (∀ xb ∈ U_S, Psi xb ∈ U_tot ∧ PsiInv (Psi xb) = xb ∧ piTot (Psi xb) = xb.2) ∧
        (∀ z ∈ U_tot, PsiInv z ∈ U_S ∧ Psi (PsiInv z) = z) ∧
        (∀ v : Fin 4 → ℂ, fderiv ℂ piTot 0 (fderiv ℂ Psi (0, 0) (v, 0)) = 0) ∧
        (∀ w : Fin (4 + d) → ℂ, fderiv ℂ piTot 0 w = 0 →
          ∃! v : Fin 4 → ℂ, fderiv ℂ Psi (0, 0) (v, 0) = w))) ∧
  -- (2) Segre 3×4 first-jet evaluation matrix (eq:gg-independent-op-jet-evaluation),
  --     nondegenerate Segre quadric, and relative rank-5 / total rank-(5+d) incidence evaluation.
  ((∀ rho zeta : ℂ,
      (∀ y : Fin 3 → ℂ, ∃ v : Fin 4 → ℂ, (h3SegreJetMatrix rho zeta).mulVec v = y) ∧
      (∀ v : Fin 4 → ℂ,
        (h3SegreJetMatrix rho zeta).mulVec v = 0 ↔ ∃ c : ℂ, v = c • h3SegreKernelVec rho zeta) ∧
      h3SegreKernelVec rho zeta ≠ 0 ∧
      h3SegreQuadricForm (h3SegreKernelVec rho zeta) = 0 ∧
      (∀ y : (Fin 3 → ℂ) × (ℂ × ℂ), ∃ v, h3RelIncidenceDiff rho zeta v = y) ∧
      (∀ v, h3RelIncidenceDiff rho zeta v = 0 ↔
        ∃ c : ℂ, v = (c • h3SegreKernelVec rho zeta, (0, 0))) ∧
      ∀ (d : ℕ),
        (∀ y : (Fin d → ℂ) × (Fin 3 → ℂ) × (ℂ × ℂ),
          ∃ v, h3TotIncidenceDiff (d := d) rho zeta v = y) ∧
        (∀ v, h3TotIncidenceDiff (d := d) rho zeta v = 0 ↔
          ∃ c : ℂ, v = (0, c • h3SegreKernelVec rho zeta, (0, 0)))) ∧
   h3SegreQuadricMatrix.det = (1 / 16 : ℂ) ∧
   (∀ v : Fin 4 → ℂ, dotProduct v (h3SegreQuadricMatrix.mulVec v) = h3SegreQuadricForm v) ∧
   (∀ v : Fin 4 → ℂ, h3SegreQuadricForm v = 0 → v 3 ≠ 0 →
      v = (v 3) • h3SegreKernelVec (-(v 2 / v 3)) (-(v 1 / v 3))) ∧
   (∀ v : Fin 4 → ℂ, v ≠ 0 → h3SegreQuadricForm v = 0 →
      ∃ a b : Fin 2 → ℂ, a ≠ 0 ∧ b ≠ 0 ∧ v = ![a 0 * b 0, a 0 * b 1, a 1 * b 0, a 1 * b 1])) ∧
  -- (3) 4-grid-point evaluation of H⁰(𝒪(1,1)) and local classifying-map uniqueness (L4691).
  ((∀ rho0 rho1 zeta0 zeta1 : ℂ,
      (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det =
        -((rho1 - rho0) ^ 2 * (zeta1 - zeta0) ^ 2) ∧
      (IsUnit (h3GridEvalMatrix rho0 rho1 zeta0 zeta1).det ↔ rho0 ≠ rho1 ∧ zeta0 ≠ zeta1)) ∧
   (h3GridEvalMatrix 0 1 0 1).det = -1 ∧
   (∀ (d : ℕ) (rho0 rho1 zeta0 zeta1 : ℂ) (G : (Fin 4 → ℂ) → (ℂ × ℂ) → ℂ)
      (M : Matrix (Fin 4) (Fin 4) ℂ),
      rho0 ≠ rho1 → zeta0 ≠ zeta1 → IsUnit M.det →
      AnalyticAt ℂ (h3GridEval4 G rho0 rho1 zeta0 zeta1) 0 →
      HasFDerivAt (h3GridEval4 G rho0 rho1 zeta0 zeta1)
        (Matrix.toLin' (h3GridEvalMatrix rho0 rho1 zeta0 zeta1 * M)).toContinuousLinearMap 0 →
      ∃ W ∈ 𝓝 (0 : Fin 4 → ℂ),
        Set.InjOn (h3GridEval4 G rho0 rho1 zeta0 zeta1) W ∧
        ∀ c1 c2 : (Fin d → ℂ) → (Fin 4 → ℂ),
          c1 0 = 0 → c2 0 = 0 → ContinuousAt c1 0 → ContinuousAt c2 0 →
          (∀ᶠ b in 𝓝 (0 : Fin d → ℂ), ∀ p : ℂ × ℂ, G (c1 b) p = G (c2 b) p) →
          c1 =ᶠ[𝓝 (0 : Fin d → ℂ)] c2)) ∧
  -- (4a) Moving-sky graph flattener, skew flattening generator, and flattened tangent generator
  --      B^{flat}_{ij} = A_i + L_i(B_{ij}) - ψ_{ij}(A_j) vanishing on Λ_0 (L4680–4686).
  ((∀ (V : Set H3ModQ) (f df_da : H3ModQ → ℂ) (U : Set F1PhasePt),
      IsOpen V → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      AnalyticOnNhd ℂ f V → AnalyticOnNhd ℂ df_da V →
      (∀ pt ∈ U, h3BaseQ pt ∈ V) →
      (∀ pt ∈ h3GraphSet V f,
        h3FlattenPhase f pt ∈ h3Lambda0Set ∧ h3BaseQ (h3FlattenPhase f pt) = h3BaseQ pt) ∧
      (∀ pt ∈ h3Lambda0Set, h3BaseQ pt ∈ V →
        h3FlattenPhase (fun q => -f q) pt ∈ h3GraphSet V f ∧
        h3FlattenPhase f (h3FlattenPhase (fun q => -f q) pt) = pt) ∧
      f1ZIsAnalytic 1 U (h3FlattenGen df_da) ∧
      f1ZEqOn U (f1ZAdjoint 1 (h3FlattenGen df_da)) (f1ZSmul (-1) (h3FlattenGen df_da)) ∧
      (∀ pt ∈ U, f1Principal 1 (h3FlattenGen df_da) pt = -df_da (h3BaseQ pt) * pt.2 0)) ∧
   (∀ (U : Set F1PhasePt)
      (Li LjInv phiij : F1ZSym → F1ZSym)
      (Ei EjInv Eij : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Ai Aj Bij : F1ZSym),
      IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      f1IsLocalOpMap U U Li Ei →
      f1IsLocalOpMap U U LjInv EjInv →
      f1IsLocalOpMap U U phiij Eij →
      (∀ f g : F1PhasePt → ℂ, Set.EqOn f g U → Set.EqOn (Ei f) (Ei g) U) →
      (∀ f g : F1PhasePt → ℂ, Set.EqOn f g U → Set.EqOn (Eij f) (Eij g) U) →
      f1ZIsAnalytic 1 U Ai → f1ZEqOn U (f1ZAdjoint 1 Ai) (f1ZSmul (-1) Ai) →
      f1ZIsAnalytic 1 U Aj → f1ZEqOn U (f1ZAdjoint 1 Aj) (f1ZSmul (-1) Aj) →
      f1ZIsAnalytic 1 U Bij → f1ZEqOn U (f1ZAdjoint 1 Bij) (f1ZSmul (-1) Bij) →
      let psiij := h3FlattenedComp Li LjInv phiij
      let Bflat := h3FlattenedGen Li psiij Ai Aj Bij
      f1ZIsAnalytic 1 U Bflat ∧
      f1ZEqOn U (f1ZAdjoint 1 Bflat) (f1ZSmul (-1) Bflat) ∧
      (∀ q ∈ U, f1Principal 1 Bflat q =
        f1Principal 1 Ai q + Ei (f1Principal 1 Bij) q -
          Ei (Eij (EjInv (f1Principal 1 Aj))) q) ∧
      ((∀ q ∈ U ∩ h3Lambda0Set,
          f1Principal 1 Ai q + Ei (f1Principal 1 Bij) q =
            Ei (Eij (EjInv (f1Principal 1 Aj))) q) →
        h3IsTangentSkewOp U Bflat) ∧
      (f1ZEqOn U Bij f1ZZero → f1ZEqOn U Bflat (f1ZSub Ai (psiij Aj))) ∧
      ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U P →
        f1ZEqOn U
          (f1ZSub
            (f1ZAdd (f1ZComm 1 m Ai (psiij P))
              (Li (f1ZComm 1 m Bij (phiij (LjInv P)))))
            (psiij (f1ZComm 1 m Aj P)))
          (f1ZComm 1 m Bflat (psiij P)))) ∧
  -- (4b) Unconditional Schur's lemma End_ℰ(ℳ_0) = ℂ on connected domains, plus non-vacuous
  --      invertible root-normalized calibrated supported-module descent τ_{ij} τ_{jk} = C_{ijk} τ_{ik}
  --      via H3TangentModContract (T_g_1 / T_g_2, L4687–4689).
  ((∀ (V_0 V_3 : Set H3ModQ) (rZ rTheta : ℝ) (T : H3ModForm → H3ModForm),
      IsOpen V_0 → IsPreconnected V_0 → V_0.Nonempty → IsOpen V_3 → V_0 ⊆ V_3 →
      0 < rZ → 0 < rTheta →
      (∀ f g, h3ModEqOn (h3ConeDom V_3) f g → h3ModEqOn (h3ConeDom V_0) (T f) (T g)) →
      (∀ c f, h3ModEqOn (h3ConeDom V_0) (T (h3ModSmul c f)) (h3ModSmul c (T f))) →
      (∀ d f, h3ModIsAnalytic d (h3ConeDom V_3) f → h3ModIsAnalytic d (h3ConeDom V_0) (T f)) →
      (∀ m d P f, f1ZIsAnalytic m (h3Tube V_3 rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom V_3) f →
        h3ModEqOn (h3ConeDom V_0) (T (h3Act m P f)) (h3Act m P (T f))) →
      ∃! c : ℂ, ∀ d f, h3ModIsAnalytic d (h3ConeDom V_3) f →
        h3ModEqOn (h3ConeDom V_0) (T f) (h3ModSmul c f)) ∧
   (H3TangentModContract →
    ∀ (ι E_μ : Type) [DecidableEq ι]
      [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (W : Set E_μ) (D_a : Set ℂ) (V : Fin 7 → Set H3ModQ) (V_B : Set H3ModQ) (rZ rTheta : ℝ)
      (pt0 : H3ModPt)
      (Bflat : ι → ι → E_μ → ℂ → F1ZSym)
      (χ χInv : ι → ι → E_μ → ℂ → H3ModQ → H3ModQ)
      (lam J : ι → ι → E_μ → ℂ → H3ModQ → ℂ)
      (ψ : ι → ι → E_μ → ℂ → F1ZSym → F1ZSym)
      (COp : ι → ι → ι → E_μ → F1ZSym)
      (τ0 τ0Inv : ι → ι → H3ModForm → H3ModForm)
      (rootTrans : ι → ι → E_μ → H3ModQ → ℂ),
      IsOpen W → Convex ℝ D_a → (0 : ℂ) ∈ D_a → (1 : ℂ) ∈ D_a →
      (∀ a ∈ D_a, (1 : ℂ) - a ∈ D_a) →
      (∀ n : Fin 7, IsOpen (V n)) → IsOpen V_B →
      IsPreconnected (V 1) → pt0 ∈ h3ConeDom (V 0) →
      (∀ n : Fin 6, V n.castSucc ⊆ V n.succ) → V 6 ⊆ V_B →
      0 < rZ → 0 < rTheta →
      (∀ i j,
        (∀ s ∈ W, ∀ a ∈ D_a, h3IsTangentSkewOp (h3Tube V_B rZ rTheta) (Bflat i j s a)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × F1PhasePt => Bflat i j p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
          ((W ×ˢ D_a) ×ˢ h3Tube V_B rZ rTheta)) ∧
        (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
          IsCompact K_μ → K_μ ⊆ W → IsCompact K_a → K_a ⊆ D_a →
          IsCompact K_U → K_U ⊆ h3Tube V_B rZ rTheta →
          ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U
            (fun p => f1ToDrop 1 (Bflat i j p.1 p.2)) M A) ∧
        (∀ s ∈ W, ∀ n : Fin 5,
          h3IsTangentConeFlow D_a (V n.castSucc.castSucc) (V n.succ.castSucc) (V n.succ.succ) V_B
            (Bflat i j s) (χ i j s) (χInv i j s) (lam i j s) (J i j s) ∧
          h3IsTangentConeFlow D_a (V n.castSucc.castSucc) (V n.succ.castSucc) (V n.succ.succ) V_B
            (h3RevOp (Bflat i j s) 1)
            (h3RevChi (χ i j s) (χInv i j s) 1) (h3RevChiInv (χ i j s) (χInv i j s) 1)
            (h3RevLam (χ i j s) (χInv i j s) (lam i j s) 1)
            (h3RevJ (χ i j s) (χInv i j s) (J i j s) 1)) ∧
        (∀ k : Fin 2, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => χ i j p.1.1 p.1.2 p.2 k) ((W ×ˢ D_a) ×ˢ V_B)) ∧
        (∀ k : Fin 2, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => χInv i j p.1.1 p.1.2 p.2 k) ((W ×ˢ D_a) ×ˢ V_B)) ∧
        AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => lam i j p.1.1 p.1.2 p.2) ((W ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × H3ModQ => J i j p.1.1 p.1.2 p.2) ((W ×ˢ D_a) ×ˢ V_B)) →
      -- Diagonal triviality on i = j
      (∀ i, ∀ s ∈ W, ∀ a ∈ D_a,
        f1ZEqOn (h3Tube V_B rZ rTheta) (Bflat i i s a) f1ZZero ∧
        (∀ q ∈ V_B, χ i i s a q = q ∧ lam i i s a q = 1 ∧ J i i s a q = 1)) →
      -- Overlap algebra evolution ψ driven by Bflat and associators COp
      (∀ i j, ∀ s ∈ W, ∀ (n : Fin 6) (mOp : ℤ) (P : F1ZSym),
        f1ZIsAnalytic mOp (h3Tube (V n.succ) rZ rTheta) P →
        (∀ a ∈ D_a, f1ZIsAnalytic mOp (h3Tube (V n.castSucc) rZ rTheta) (ψ i j s a P)) ∧
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => ψ i j s p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
          (D_a ×ˢ h3Tube (V n.castSucc) rZ rTheta)) ∧
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ h3Tube (V n.castSucc) rZ rTheta,
          deriv (fun u => ψ i j s u P (mOp - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 mOp (Bflat i j s a) (ψ i j s a P) (mOp - (l : ℤ)) pt.1 pt.2)) →
      (∀ i j k, ∀ s ∈ W,
        f1ZIsAnalytic 0 (h3Tube V_B rZ rTheta) (COp i j k s) ∧
        f1FirstUnitClass (h3Tube V_B rZ rTheta) (COp i j k s) ∧
        f1ZEqOn (h3Tube V_B rZ rTheta)
          (f1ZProd 0 0 (f1ZAdjoint 0 (COp i j k s)) (COp i j k s)) f1ZOne ∧
        f1ZEqOn (h3Tube V_B rZ rTheta)
          (f1ZProd 0 0 (COp i j k s) (f1ZAdjoint 0 (COp i j k s))) f1ZOne ∧
        ∀ (mOp : ℤ) (P : F1ZSym), f1ZIsAnalytic mOp (h3Tube (V 6) rZ rTheta) P →
          f1ZEqOn (h3Tube (V 4) rZ rTheta)
            (ψ i j s 1 (ψ j k s 1 P))
            (f1ZProd mOp 0 (f1ZProd 0 mOp (COp i j k s) (ψ i k s 1 P))
              (f1ZAdjoint 0 (COp i j k s)))) →
      -- Initial (a = 0) invertible ℂ-linear filtered analytic intertwiners τ0 i j
      (∀ i j,
        (∀ n : Fin 7,
          (∀ f g, h3ModEqOn (h3ConeDom (V n)) f g →
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j f) (τ0 i j g) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j f) (τ0Inv i j g)) ∧
          (∀ f g, (∀ qt ∈ h3ConeDom (V n), f 0 qt.1 qt.2 = g 0 qt.1 qt.2) →
            ∀ qt ∈ h3ConeDom (V n), τ0 i j f 0 qt.1 qt.2 = τ0 i j g 0 qt.1 qt.2) ∧
          (∀ f g,
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j (h3ModAdd f g)) (h3ModAdd (τ0 i j f) (τ0 i j g)) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j (h3ModAdd f g))
              (h3ModAdd (τ0Inv i j f) (τ0Inv i j g))) ∧
          (∀ (c : ℂ) f,
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j (h3ModSmul c f)) (h3ModSmul c (τ0 i j f)) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j (h3ModSmul c f))
              (h3ModSmul c (τ0Inv i j f))) ∧
          (∀ d f, h3ModIsAnalytic d (h3ConeDom (V n)) f →
            h3ModIsAnalytic d (h3ConeDom (V n)) (τ0 i j f) ∧
            h3ModIsAnalytic d (h3ConeDom (V n)) (τ0Inv i j f) ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0Inv i j (τ0 i j f)) f ∧
            h3ModEqOn (h3ConeDom (V n)) (τ0 i j (τ0Inv i j f)) f)) ∧
        (∀ s ∈ W, ∀ n : Fin 7, ∀ mOp d P f,
          f1ZIsAnalytic mOp (h3Tube (V n) rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom (V n)) f →
          h3ModEqOn (h3ConeDom (V n)) (τ0 i j (h3Act mOp P f))
            (h3Act mOp (ψ i j s 0 P) (τ0 i j f))) ∧
        (∀ qt ∈ h3ConeDom (V 6), τ0 i j h3ModGen 0 qt.1 qt.2 ≠ 0) ∧
        (∀ f, h3ModEqOn (h3ConeDom (V 6)) (τ0 i i f) f)) →
      -- q-dependent relative half-canonical root cocycle rootTrans with moving-argument cocycle,
      -- q-independent ratio τ^{raw}_{ij}(u_0)_0 / rootTrans i j s, and moving leading-symbol law
      (∀ i j, AnalyticOnNhd ℂ (fun p : E_μ × H3ModQ => rootTrans i j p.1 p.2) (W ×ˢ V 5)) →
      (∀ i j, ∀ s ∈ W, ∀ q ∈ V 5, rootTrans i j s q ≠ 0) →
      (∀ i, ∀ s ∈ W, ∀ q ∈ V 5, rootTrans i i s q = 1) →
      (∀ i j k, ∀ s ∈ W, ∀ q ∈ V 4,
        rootTrans i j s q * rootTrans j k s (χ i j s 1 q) = rootTrans i k s q) →
      (∀ i j, ∀ s ∈ W,
        let ept0 : ℂ := h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
          (h3ModPiece (τ0 i j h3ModGen) 0) pt0
        ept0 ≠ 0 ∧
        ∀ qt ∈ h3ConeDom (V 5),
          h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
            (h3ModPiece (τ0 i j h3ModGen) 0) qt * rootTrans i j s pt0.1 =
          ept0 * rootTrans i j s qt.1) →
      (∀ i j k, ∀ s ∈ W,
        let eij : ℂ := h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
          (h3ModPiece (τ0 i j h3ModGen) 0) pt0
        let ejk_mov : ℂ := h3HalfFormPull (χ j k s 1) (lam j k s 1) (J j k s 1)
          (h3ModPiece (τ0 j k h3ModGen) 0) (χ i j s 1 pt0.1, lam i j s 1 pt0.1 * pt0.2)
        h3HalfFormPull (χ i j s 1) (lam i j s 1) (J i j s 1)
          (h3ModPiece (τ0 i j (fun r q t =>
            h3HalfFormPull (χ j k s 1) (lam j k s 1) (J j k s 1)
              (h3ModPiece (τ0 j k h3ModGen) r) (q, t))) 0) pt0 = eij * ejk_mov) →
      ∃ (tau tauInv : ι → ι → E_μ → H3ModForm → H3ModForm),
        (∀ s ∈ W,
          (∀ i j d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModIsAnalytic d (h3ConeDom (V 5)) (tau i j s f) ∧
            h3ModIsAnalytic d (h3ConeDom (V 4)) (tau i j s f) ∧
            h3ModIsAnalytic d (h3ConeDom (V 3)) (tauInv i j s f) ∧
            h3ModEqOn (h3ConeDom (V 0)) (tauInv i j s (tau i j s f)) f ∧
            h3ModEqOn (h3ConeDom (V 0)) (tau i j s (tauInv i j s f)) f) ∧
          (∀ i j d c f g, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModIsAnalytic d (h3ConeDom (V 6)) g →
            h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3ModAdd f g))
              (h3ModAdd (tau i j s f) (tau i j s g)) ∧
            h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3ModSmul c f))
              (h3ModSmul c (tau i j s f))) ∧
          (∀ i d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModEqOn (h3ConeDom (V 5)) (tau i i s f) f) ∧
          (∀ i j, ∀ qt ∈ h3ConeDom (V 5), tau i j s h3ModGen 0 qt.1 qt.2 = rootTrans i j s qt.1) ∧
          (∀ i j mOp d P f, f1ZIsAnalytic mOp (h3Tube (V 6) rZ rTheta) P →
            h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModEqOn (h3ConeDom (V 5)) (tau i j s (h3Act mOp P f))
              (h3Act mOp (ψ i j s 1 P) (tau i j s f))) ∧
          (∀ i j k d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
            h3ModEqOn (h3ConeDom (V 0)) (tau i j s (tau j k s f))
              (h3Act 0 (COp i j k s) (tau i k s f)))) ∧
        -- Joint passive holomorphy in (s, q, t) and uniform Gevrey-1 factorial bounds on compacts
        (∀ i j d f, h3ModIsAnalytic d (h3ConeDom (V 6)) f →
          (∀ r : ℕ, AnalyticOnNhd ℂ
            (fun p : E_μ × H3ModPt => tau i j p.1 f r p.2.1 p.2.2) (W ×ˢ h3ConeDom (V 5))) ∧
          (∀ (K_μ : Set E_μ) (K_W : Set H3ModPt),
            IsCompact K_μ → K_μ ⊆ W → IsCompact K_W → K_W ⊆ h3ConeDom (V 5) →
            ∃ M A : ℝ, h3ModHasUniformGevrey K_μ K_W (fun s => tau i j s f) M A)))) ∧
  -- (4c) Holomorphic global cone local system framed rigidity (L4693–4695) AND unconditional
  --      framed semilinear module comparison uniqueness (Prop H.3 L4649/L4693, Thm H.4 L4748/L4756).
  ((∀ (E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S]
      (W : Set E_S) (h : E_S → F1ConeCoverIdx → F1QuadricPt → ℂ),
      IsOpen W →
      (∀ s ∈ W, f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem (h s)) →
      (∀ I, ∀ x ∈ f1SkyConeSlitDom I, AnalyticOnNhd ℂ (fun s => h s I x) W) →
      (∃ f : E_S → ℂ, AnalyticOnNhd ℂ f W ∧
        ∀ s ∈ W, f s ≠ 0 ∧ ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h s I x = f s) ∧
      (∀ v : E_S → ℂ, (∀ s ∈ W, v s ≠ 0) →
        (∀ s ∈ W, f1PreservesConeFrame ((false, false), false) f1CalibratedConePt (v s) (h s)) →
        ∀ s ∈ W, ∀ I : F1ConeCoverIdx, ∀ x ∈ f1SkyConeSlitDom I, h s I x = 1)) ∧
   (∀ e : ℂ, e ≠ 0 →
      let h2 : F1ConeCoverIdx → F1QuadricPt → ℂ := fun _ _ => 2
      f1IsConeLocalSystemIso f1TrivialConeLocalSystem f1TrivialConeLocalSystem h2 ∧
      h2 ((false, false), false) f1CalibratedConePt * e = 2 * e ∧
      h2 ((false, false), false) f1CalibratedConePt ≠ 1) ∧
   (∃ f : ℂ → ℂ, f 0 = 1 ∧ (∀ s ∈ Metric.ball (0 : ℂ) (1 / 2), f s ≠ 0) ∧
      ∃ s ∈ Metric.ball (0 : ℂ) (1 / 2), f s ≠ 1) ∧
   (∀ (W : Set ℂ) (r : ℂ → ℂ),
      IsPreconnected W → ContinuousOn r W → (0 : ℂ) ∈ W → r 0 = 1 →
      (∀ s ∈ W, r s ^ 2 = 1) → ∀ s ∈ W, r s = 1) ∧
   -- Unconditional framed semilinear module comparison uniqueness over connected chartwise
   -- overlap chains Relation.ReflTransGen Ov i0 i (needed by Thm H.4 L4748/L4756).
   (∀ (ι E_S : Type) [NormedAddCommGroup E_S] [NormedSpace ℂ E_S]
      (W : Set E_S) (V : ι → Set H3ModQ) (Ov : ι → ι → Prop) (Vov : ι → ι → Set H3ModQ)
      (rZ rTheta : ℝ) (pt0 : H3ModPt) (ptOv : ι → ι → H3ModPt) (i0 : ι)
      (k : ι → E_S → F1ZSym → F1ZSym)
      (T : ι → ι → E_S → F1ZSym)
      (τs τt : ι → ι → E_S → H3ModForm → H3ModForm)
      (F1 F2 F1Inv : ι → E_S → H3ModForm → H3ModForm)
      (vSrc vTgt : E_S → ℂ),
      IsOpen W →
      (∀ i, IsOpen (V i) ∧ IsPreconnected (V i) ∧ (V i).Nonempty) →
      (∀ i j, Ov i j → IsOpen (Vov i j) ∧ Vov i j ⊆ V i ∩ V j ∧ ptOv i j ∈ h3ConeDom (Vov i j)) →
      (∀ i : ι, Relation.ReflTransGen Ov i0 i) →
      0 < rZ → 0 < rTheta → pt0 ∈ h3ConeDom (V i0) →
      -- Invertible ℂ-linear filtered k-semilinear comparisons F1, F2 on each chart V i & open subsets
      (∀ i, ∀ s ∈ W,
        (∀ U : Set H3ModQ, IsOpen U → U ⊆ V i →
          (∀ f g, h3ModEqOn (h3ConeDom U) f g →
            h3ModEqOn (h3ConeDom U) (F1 i s f) (F1 i s g) ∧
            h3ModEqOn (h3ConeDom U) (F2 i s f) (F2 i s g) ∧
            h3ModEqOn (h3ConeDom U) (F1Inv i s f) (F1Inv i s g)) ∧
          (∀ mOp d P f, f1ZIsAnalytic mOp (h3Tube U rZ rTheta) P → h3ModIsAnalytic d (h3ConeDom U) f →
            h3ModEqOn (h3ConeDom U) (F1 i s (h3Act mOp P f)) (h3Act mOp (k i s P) (F1 i s f)) ∧
            h3ModEqOn (h3ConeDom U) (F2 i s (h3Act mOp P f)) (h3Act mOp (k i s P) (F2 i s f)))) ∧
        (∀ (c : ℂ) f,
          h3ModEqOn (h3ConeDom (V i)) (F1 i s (h3ModSmul c f)) (h3ModSmul c (F1 i s f)) ∧
          h3ModEqOn (h3ConeDom (V i)) (F2 i s (h3ModSmul c f)) (h3ModSmul c (F2 i s f)) ∧
          h3ModEqOn (h3ConeDom (V i)) (F1Inv i s (h3ModSmul c f)) (h3ModSmul c (F1Inv i s f))) ∧
        (∀ d f, h3ModIsAnalytic d (h3ConeDom (V i)) f →
          h3ModIsAnalytic d (h3ConeDom (V i)) (F1 i s f) ∧
          h3ModIsAnalytic d (h3ConeDom (V i)) (F2 i s f) ∧
          h3ModIsAnalytic d (h3ConeDom (V i)) (F1Inv i s f) ∧
          h3ModEqOn (h3ConeDom (V i)) (F1Inv i s (F1 i s f)) f ∧
          h3ModEqOn (h3ConeDom (V i)) (F1 i s (F1Inv i s f)) f)) →
      -- Overlap descent F_a j ∘ τ^s j i = T j i · τ^t j i ∘ F_a i on Vov i j when Ov i j
      (∀ i j, Ov i j → ∀ s ∈ W,
        f1FirstUnitClass (h3Tube (Vov i j) rZ rTheta) (T j i s) ∧
        h3ModIsAnalytic 0 (h3ConeDom (Vov i j)) (τs j i s h3ModGen) ∧
        (∀ g1 g2, h3ModEqOn (h3ConeDom (V i)) g1 g2 →
          h3ModEqOn (h3ConeDom (Vov i j)) (τt j i s g1) (τt j i s g2)) ∧
        (∀ (c : ℂ) f, h3ModEqOn (h3ConeDom (Vov i j)) (τt j i s (h3ModSmul c f))
          (h3ModSmul c (τt j i s f))) ∧
        (∀ d f, h3ModIsAnalytic d (h3ConeDom (V i)) f →
          h3ModEqOn (h3ConeDom (Vov i j)) (F1 j s (τs j i s f))
            (h3Act 0 (T j i s) (τt j i s (F1 i s f))) ∧
          h3ModEqOn (h3ConeDom (Vov i j)) (F2 j s (τs j i s f))
            (h3Act 0 (T j i s) (τt j i s (F2 i s f)))) ∧
        (τt j i s (F1 i s h3ModGen)) 0 (ptOv i j).1 (ptOv i j).2 ≠ 0) →
      -- Both F1 and F2 carry the same whole-parameter nonzero cone framing at (i0, pt0)
      (∀ s ∈ W, vSrc s ≠ 0 ∧ vTgt s ≠ 0 ∧
        (F1 i0 s (h3ModSmul (vSrc s) h3ModGen)) 0 pt0.1 pt0.2 = vTgt s ∧
        (F2 i0 s (h3ModSmul (vSrc s) h3ModGen)) 0 pt0.1 pt0.2 = vTgt s) →
      ∀ i, ∀ s ∈ W, ∀ d f, h3ModIsAnalytic d (h3ConeDom (V i)) f →
        h3ModEqOn (h3ConeDom (V i)) (F2 i s f) (F1 i s f))) ∧
  -- (4d) Strengthened nontrivial witnesses: (i) associator-descent witness with full module-action
  --      axioms, invertible ℂ-linear filtered tauMod, tauMod i i = id, and COp ≠ 1;
  --      (ii) 2-chart proper-overlap sanity witness that opCompDtgt/Dov/D3 are nonempty for id.
  ((∃ (COp : Bool → Bool → Bool → F1ZSym)
      (modAct : Bool → F1ZSym → OpModSec → OpModSec)
      (tauMod tauModInv : Bool → Bool → OpModSec → OpModSec),
      let W : Set ((ℂ × ℂ) × ℂ) := Set.univ ×ˢ {t : ℂ | t ≠ 0}
      (∀ i j k,
        f1ZIsAnalytic 0 f1ConicSector (COp i j k) ∧
        f1FirstUnitClass f1ConicSector (COp i j k) ∧
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (f1ZAdjoint 0 (COp i j k)) (COp i j k)) f1ZOne ∧
        f1ZEqOn f1ConicSector (f1ZProd 0 0 (COp i j k) (f1ZAdjoint 0 (COp i j k))) f1ZOne) ∧
      (∀ i j k l,
        f1ZEqOn f1ConicSector
          (f1ZProd 0 0 (COp i j k) (COp i k l))
          (f1ZProd 0 0 (COp j k l) (COp i j l))) ∧
      (∀ i,
        (∀ v, opModInFiltration 0 W v → opModEqOn W (modAct i f1ZOne v) v) ∧
        (∀ P Q v, f1ZIsAnalytic 0 f1ConicSector P → f1ZIsAnalytic 0 f1ConicSector Q →
          (∀ d y1 y2 p, P d y1 p = P d y2 p) → (∀ d y1 y2 p, Q d y1 p = Q d y2 p) →
          opModInFiltration 0 W v →
          opModEqOn W (modAct i (f1ZProd 0 0 P Q) v) (modAct i P (modAct i Q v))) ∧
        (∀ P v1 v2, opModEqOn W (modAct i P (opModAdd v1 v2))
          (opModAdd (modAct i P v1) (modAct i P v2))) ∧
        (∀ (c : ℂ) P v, opModEqOn W (modAct i P (opModSmul c v)) (opModSmul c (modAct i P v))) ∧
        (∀ k P v, f1ZIsAnalytic 0 f1ConicSector P → opModInFiltration k W v →
          opModInFiltration k W (modAct i P v))) ∧
      (∀ i j,
        (∀ v1 v2, opModEqOn W (tauMod i j (opModAdd v1 v2))
          (opModAdd (tauMod i j v1) (tauMod i j v2))) ∧
        (∀ (c : ℂ) v, opModEqOn W (tauMod i j (opModSmul c v)) (opModSmul c (tauMod i j v))) ∧
        (∀ k v, opModInFiltration k W v → opModInFiltration k W (tauMod i j v)) ∧
        (∀ v, opModInFiltration 0 W v →
          opModEqOn W (tauModInv i j (tauMod i j v)) v ∧
          opModEqOn W (tauMod i j (tauModInv i j v)) v)) ∧
      (∀ i v, opModInFiltration 0 W v → opModEqOn W (tauMod i i v) v) ∧
      (∀ i j k v,
        opModInFiltration 0 W v →
        opModEqOn W (tauMod i j (tauMod j k v)) (modAct i (COp i j k) (tauMod i k v))) ∧
      (∃ i j k, ∃ q ∈ f1ConicSector, COp i j k (-1) q.1 q.2 ≠ 0)) ∧
   (∃ (O : IndependentOperatorTuple Bool),
      O.OY false true ⊂ O.UY false ∧
      let h := idCalibratedAffineHom (opToCalibratedAffine O)
      (opCompDtgt O O h false false).Nonempty ∧
      (opCompDov O O h false true false true).Nonempty ∧
      (opCompD3 O O h false true false false true false).Nonempty ∧
      (∀ q ∈ opCompDov O O h false true false true, q ∈ O.OOp false true)))

end ProjectiveTwistorEinsteinGerms.Cards

end
