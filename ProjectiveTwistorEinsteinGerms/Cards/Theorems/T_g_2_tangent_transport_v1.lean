module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.2: Actual Analytic Tangent Transport (`T_g_2_tangent_transport_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Lemma G.2 (Paper v1.1, manuscript lines 4322–4371):

1. **Zero-drop half-form Lie transport `L_0` (`eq:gg-module-leading-lie-transport`)**:
   For any tangent skew-adjoint order-1 symbol `B` vanishing on `Λ_0`:
   `B_0|_{Λ_0} = (b + div_q v) / 2`, `B` has no degree-raising action on `ℳ_0`, its
   zero-drop operator is literally `L_0 = v^i ∂_{q^i} - b t ∂_t + ½ div_q v` (the half-form
   Lie derivative of `v ∂_q - b t ∂_t` on `√(dq¹ dq² dt/t)`), and its full order-preserving
   action decomposes into `L_0 + ∑_{Δ ≥ 1} B^{(Δ)}`.
2. **Conjugated action bound and single-total-buffer factorial budget
   (`eq:gg-module-conjugated-action-bound`, `eq:gg-module-transport-factorial-budget`)**:
   Exact factorial inequalities `(Δ + 1 - j)! (j! / i!) ≤ 2^j (Δ + 1 - i)!`,
   `r_0! (∏ s_i!) J! ≤ (r + n)!`, and `(r + n)! / n! ≤ 2^{r + n} r!`, plus the exact
   Taylor derivative conjugation formula and Cauchy bound for `g2ConjDerivCoeff`.
3. **Analytic filtered module evolution `S_a`, reverse inverse `S_a^{-1}`, uniform Gevrey-1
   bounds, exact semilinearity `S_a(P m) = φ_a(P) S_a(m)`, locality, passive holomorphy,
   and finite parameter-jet compatibility (`eq:gg-module-transport-semilinearity`)**:
   Constructive interaction-picture evolution `g2TangentEvol` solving `S' = B S`, `S_0 = 1`
   with uniqueness, uniform Gevrey-1 factorial bounds on compacts without domain loss per
   drop, analytic reverse inverse `g2TangentEvolInv`, exact leading half-form transport,
   exact semilinearity, locality, joint passive holomorphy, finite parameter-jet
   compatibility, and a concrete nontrivial witness with nonzero `b`, `v`, and higher-drop
   interaction term.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Lemma G.2 (Paper v1.1, L4326–4371): actual analytic tangent transport `S_a` solving
`S' = B S`, `S_0 = 1` for tangent skew order-1 generators vanishing on `Λ_0`, with
leading half-form Lie transport `L_0`, conjugated factorial budgets, uniform Gevrey-1
bounds, analytic reverse inverse, exact semilinearity, locality, passive holomorphy,
finite parameter jets, and a concrete nontrivial witness. -/
def T_g_2_tangent_transport_v1 : Prop :=
  -- (1) Zero-drop leading operator L_0 = v^i ∂_{q^i} - b t ∂_t + ½ div_q v.
  (∀ (V : Set G1Q) (rZ rTheta : ℝ) (B : F1ZSym),
      IsOpen V → 0 < rZ → 0 < rTheta →
      let U := g1Tube V rZ rTheta
      let W := g1ConeDom V
      g2IsTangentSkewOp U B →
      (∀ q ∈ V,
        f1ZPiece B 0 (![0, q 0, q 1], ![1, 0, 0]) = (g2CoeffB B q + g2DivV B q) / 2) ∧
      (∀ (d : ℤ) (f : G1ModForm), g1ModIsAnalytic d W f →
        (∀ qt ∈ W, g1Act 1 B f 0 qt.1 qt.2 = 0) ∧
        g1ModIsAnalytic d W (g1TangentAct B f) ∧
        (∀ r : ℕ, ∀ qt ∈ W,
          g1TangentAct B f r qt.1 qt.2 =
            g2LeadingL0 B (g1ModPiece f r) qt +
              ∑ dIdx ∈ Finset.range r,
                g2HigherDropOp B (dIdx + 1) (g1ModPiece f (r - 1 - dIdx)) qt) ∧
        (∀ qt ∈ W, g1TangentAct B f 0 qt.1 qt.2 = g2LeadingL0 B (g1ModPiece f 0) qt)) ∧
      (∀ (g : G1ModPt → ℂ), AnalyticOnNhd ℂ g W → ∀ qt ∈ W,
        g2LeadingL0 B g qt =
          g1HalfFormLie (fun x => ![g2CoeffV B 0 x.1, g2CoeffV B 1 x.1])
            (fun x => -g2CoeffB B x.1 * x.2) g qt)) ∧
  -- (2) Conjugated action bound, single-total-buffer factorial budget, and Taylor conjugation law.
  ((∀ (Δ j i : ℕ), 1 ≤ Δ → i ≤ j → j ≤ Δ + 1 →
      (((Δ + 1 - j).factorial : ℝ) * (j.factorial : ℝ) / (i.factorial : ℝ)) ≤
        (2 : ℝ) ^ j * ((Δ + 1 - i).factorial : ℝ)) ∧
   (∀ (r0 r n : ℕ) (Δ j : Fin n → ℕ),
      (∀ k, 1 ≤ Δ k) → (∀ k, j k ≤ Δ k + 1) → r0 + ∑ k, Δ k = r →
      (r0.factorial : ℝ) * (∏ k, ((Δ k + 1 - j k).factorial : ℝ)) *
          ((∑ k, j k).factorial : ℝ) ≤ ((r + n).factorial : ℝ) ∧
      ((r + n).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 : ℝ) ^ (r + n) * (r.factorial : ℝ)) ∧
   (∀ (V1 V2 : Set G1Q) (χ : G1Q → G1Q) (lam J : G1Q → ℂ) (f : G1ModPt → ℂ),
      IsOpen V1 → IsOpen V2 →
      (∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ q i) V1) →
      AnalyticOnNhd ℂ lam V1 → AnalyticOnNhd ℂ J V1 →
      (∀ q ∈ V1, χ q ∈ V2 ∧ lam q ≠ 0) →
      AnalyticOnNhd ℂ f (g1ConeDom V2) →
      ∀ (β : Fin 2 → ℕ) (a : ℕ) (qt : G1ModPt), qt ∈ g1ConeDom V1 →
        g1ModIterQ β (g1ModIterT a (g2HalfFormPull χ lam J f)) qt =
          ∑ g0 ∈ Finset.range (β 0 + β 1 + a + 1),
            ∑ g1 ∈ Finset.range (β 0 + β 1 + a + 1 - g0),
              ∑ gT ∈ Finset.range (β 0 + β 1 + a + 1 - g0 - g1),
                g2ConjDerivCoeff χ lam J β a ![g0, g1] gT qt *
                  g1ModIterQ ![g0, g1] (g1ModIterT gT f) (χ qt.1, lam qt.1 * qt.2)) ∧
   (∀ (V1 : Set G1Q) (χ : G1Q → G1Q) (lam J : G1Q → ℂ) (qt : G1ModPt)
      (r0 M_J M_Psi : ℝ),
      IsOpen V1 → 0 < r0 → 0 ≤ M_J → 0 ≤ M_Psi →
      (∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ q i) V1) →
      AnalyticOnNhd ℂ lam V1 → AnalyticOnNhd ℂ J V1 →
      Metric.closedBall qt.1 r0 ⊆ V1 →
      (∀ w ∈ Metric.closedBall qt.1 r0 ×ˢ Metric.closedBall qt.2 r0,
        ‖J w.1‖ ≤ M_J ∧
        ‖χ w.1 0 - χ qt.1 0‖ ≤ M_Psi ∧
        ‖χ w.1 1 - χ qt.1 1‖ ≤ M_Psi ∧
        ‖lam w.1 * w.2 - lam qt.1 * qt.2‖ ≤ M_Psi) →
      ∀ (β γQ : Fin 2 → ℕ) (a γT : ℕ),
        γQ 0 + γQ 1 + γT ≤ β 0 + β 1 + a →
        let j : ℕ := β 0 + β 1 + a
        let i : ℕ := γQ 0 + γQ 1 + γT
        ‖g2ConjDerivCoeff χ lam J β a γQ γT qt‖ ≤
          M_J * ((max 1 (3 * M_Psi)) / r0) ^ j * ((j.factorial : ℝ) / (i.factorial : ℝ)))) ∧
  -- (3) Analytic filtered tangent evolution S_a, reverse inverse S_a^{-1}, uniform Gevrey-1
  --     bounds, exact semilinearity, locality, passive holomorphy, and finite parameter jets.
  (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_a : Set ℂ) (V_0 V_1 V_2 V_B : Set G1Q) (rZ rTheta : ℝ)
      (B : E_μ → ℂ → F1ZSym)
      (χ χInv : E_μ → ℂ → G1Q → G1Q) (lam J : E_μ → ℂ → G1Q → ℂ),
      IsOpen S_μ → Convex ℝ D_a → 0 < rZ → 0 < rTheta →
      let U_B := g1Tube V_B rZ rTheta
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp U_B (B μ a)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((S_μ ×ˢ D_a) ×ˢ U_B)) →
      (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_U : Set F1PhasePt),
        IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_a → K_a ⊆ D_a → IsCompact K_U → K_U ⊆ U_B →
        ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ ×ˢ K_a) K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A) →
      (∀ μ ∈ S_μ, g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B μ) (χ μ) (χInv μ) (lam μ) (J μ)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      let S : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a m => g2TangentEvol (B μ) (χ μ) (χInv μ) (lam μ) (J μ) m a
      let SInv : E_μ → ℂ → G1ModForm → G1ModForm :=
        fun μ a m => g2TangentEvolInv (B μ) (χ μ) (χInv μ) (lam μ) (J μ) a m
      -- (3a) Initial value, ODE S' = B S, leading half-form transport, and uniqueness.
      (∀ μ ∈ S_μ, ∀ (d : ℤ) (m : G1ModForm), g1ModIsAnalytic d (g1ConeDom V_2) m →
        g1ModEqOn (g1ConeDom V_1) (S μ 0 m) m ∧
        (∀ a ∈ D_a,
          g1ModIsAnalytic d (g1ConeDom V_1) (S μ a m) ∧
          (∀ qt ∈ g1ConeDom V_1,
            S μ a m 0 qt.1 qt.2 = g2HalfFormPull (χ μ a) (lam μ a) (J μ a) (g1ModPiece m 0) qt) ∧
          (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
            deriv (fun u => S μ u m r qt.1 qt.2) a =
              g1TangentAct (B μ a) (S μ a m) r qt.1 qt.2)) ∧
        (∀ F : ℂ → G1ModForm,
          (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1, AnalyticOnNhd ℂ (fun u => F u r qt.1 qt.2) D_a) →
          (∀ a ∈ D_a, g1ModIsAnalytic d (g1ConeDom V_1) (F a)) →
          g1ModEqOn (g1ConeDom V_1) (F 0) m →
          (∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
            deriv (fun u => F u r qt.1 qt.2) a = g1TangentAct (B μ a) (F a) r qt.1 qt.2) →
          ∀ a ∈ D_a, g1ModEqOn (g1ConeDom V_1) (F a) (S μ a m))) ∧
      -- (3b) Linearity of S_a for arbitrary order d.
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (c : ℂ) (m₁ m₂ : G1ModForm),
        g1ModIsAnalytic d (g1ConeDom V_2) m₁ → g1ModIsAnalytic d (g1ConeDom V_2) m₂ →
        g1ModEqOn (g1ConeDom V_1) (S μ a (g1ModAdd m₁ m₂)) (g1ModAdd (S μ a m₁) (S μ a m₂)) ∧
        g1ModEqOn (g1ConeDom V_1) (S μ a (g1ModSmul c m₁)) (g1ModSmul c (S μ a m₁))) ∧
      -- (3c) Joint passive/time holomorphy and uniform Gevrey-1 factorial bounds on compacts.
      (∀ (d : ℤ) (m : E_μ → G1ModForm),
        (∀ μ ∈ S_μ, g1ModIsAnalytic d (g1ConeDom V_2) (m μ)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2)) →
        (∀ (K_μ : Set E_μ) (K_W2 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ → IsCompact K_W2 → K_W2 ⊆ g1ConeDom V_2 →
          ∃ M A : ℝ, g1ModHasUniformGevrey K_μ K_W2 m M A) →
        (∀ r : ℕ, AnalyticOnNhd ℂ
          (fun p : (E_μ × ℂ) × G1ModPt => S p.1.1 p.1.2 (m p.1.1) r p.2.1 p.2.2)
          ((S_μ ×ˢ D_a) ×ˢ g1ConeDom V_1)) ∧
        (∀ (K_μ : Set E_μ) (K_a : Set ℂ) (K_W1 : Set G1ModPt),
          IsCompact K_μ → K_μ ⊆ S_μ →
          IsCompact K_a → K_a ⊆ D_a → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
          IsCompact K_W1 → K_W1 ⊆ g1ConeDom V_1 →
          ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W1 (fun p => S p.1 p.2 (m p.1)) M' A')) ∧
      -- (3d) Two-sided analytic reverse inverse S_a^{-1} (on V_1 → V_0 and inverses on V_0).
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (n : G1ModForm),
        g1ModIsAnalytic d (g1ConeDom V_1) n →
        g1ModIsAnalytic d (g1ConeDom V_0) (SInv μ a n)) ∧
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (d : ℤ) (m : G1ModForm),
        g1ModIsAnalytic d (g1ConeDom V_2) m →
        g1ModIsAnalytic d (g1ConeDom V_1) (SInv μ a m) ∧
        g1ModEqOn (g1ConeDom V_0) (SInv μ a (S μ a m)) m ∧
        g1ModEqOn (g1ConeDom V_0) (S μ a (SInv μ a m)) m) ∧
      -- (3e) Exact semilinearity S_a(P · m) = φ_a(P) · S_a(m) (eq:gg-module-transport-semilinearity).
      (∀ μ ∈ S_μ, ∀ (mOp d : ℤ) (P : F1ZSym) (φ : ℂ → F1ZSym → F1ZSym) (m : G1ModForm),
        f1ZIsAnalytic mOp (g1Tube V_2 rZ rTheta) P →
        g1ModIsAnalytic d (g1ConeDom V_2) m →
        (∀ a ∈ D_a, f1ZIsAnalytic mOp (g1Tube V_1 rZ rTheta) (φ a P)) →
        (∀ l : ℕ, AnalyticOnNhd ℂ
          (fun p : ℂ × F1PhasePt => φ p.1 P (mOp - (l : ℤ)) p.2.1 p.2.2)
          (D_a ×ˢ g1Tube V_1 rZ rTheta)) →
        f1ZEqOn (g1Tube V_1 rZ rTheta) (φ 0 P) P →
        (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ g1Tube V_1 rZ rTheta,
          deriv (fun u => φ u P (mOp - (l : ℤ)) pt.1 pt.2) a =
            f1ZComm 1 mOp (B μ a) (φ a P) (mOp - (l : ℤ)) pt.1 pt.2) →
        ∀ a ∈ D_a,
          g1ModEqOn (g1ConeDom V_1) (S μ a (g1Act mOp P m)) (g1Act mOp (φ a P) (S μ a m))) ∧
      -- (3f) Locality: S_a(m) at (q₀, t₀) depends only on the germ of m at (χ_a(q₀), λ_a(q₀) t₀).
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, ∀ (V_loc : Set G1Q) (m₁ m₂ : G1ModForm),
        IsOpen V_loc → V_loc ⊆ V_2 →
        g1ModEqOn (g1ConeDom V_loc) m₁ m₂ →
        ∀ qt ∈ g1ConeDom V_1, χ μ a qt.1 ∈ V_loc →
          ∀ r : ℕ, S μ a m₁ r qt.1 qt.2 = S μ a m₂ r qt.1 qt.2)) ∧
  -- (4) Finite parameter-jet compatibility for holomorphic 1-parameter families (E_μ = ℂ).
  (∀ (S_μ D_a : Set ℂ) (V_0 V_1 V_2 V_B : Set G1Q) (rZ rTheta : ℝ)
      (B₁ B₂ : ℂ → ℂ → F1ZSym)
      (χ₁ χInv₁ χ₂ χInv₂ : ℂ → ℂ → G1Q → G1Q)
      (lam₁ J₁ lam₂ J₂ : ℂ → ℂ → G1Q → ℂ)
      (m₁ m₂ : ℂ → G1ModForm) (N : ℕ) (μ0 : ℂ),
      IsOpen S_μ → μ0 ∈ S_μ → Convex ℝ D_a → 0 < rZ → 0 < rTheta →
      let U_B := g1Tube V_B rZ rTheta
      (∀ μ ∈ S_μ, ∀ a ∈ D_a, g2IsTangentSkewOp U_B (B₁ μ a) ∧ g2IsTangentSkewOp U_B (B₂ μ a)) →
      (∀ l : ℕ,
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × F1PhasePt => B₁ p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2) ((S_μ ×ˢ D_a) ×ˢ U_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × F1PhasePt => B₂ p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2) ((S_μ ×ˢ D_a) ×ˢ U_B)) →
      (∀ μ ∈ S_μ,
        g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) ∧
        g2IsTangentConeFlow D_a V_0 V_1 V_2 V_B (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ)) →
      (∀ i : Fin 2,
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ₁ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χ₂ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χInv₁ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B) ∧
        AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => χInv₂ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_a) ×ˢ V_B)) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam₁ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => lam₂ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J₁ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (ℂ × ℂ) × G1Q => J₂ p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_a) ×ˢ V_B) →
      (∀ r : ℕ,
        AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => m₁ p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × G1ModPt => m₂ p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom V_2)) →
      (∀ a ∈ D_a, ∀ l : ℕ, ∀ pt ∈ U_B,
        g2ParamJetEq N μ0 (fun μ => B₁ μ a (1 - (l : ℤ)) pt.1 pt.2)
          (fun μ => B₂ μ a (1 - (l : ℤ)) pt.1 pt.2)) →
      (∀ a ∈ D_a, ∀ q ∈ V_B,
        (∀ i : Fin 2,
          g2ParamJetEq N μ0 (fun μ => χ₁ μ a q i) (fun μ => χ₂ μ a q i) ∧
          g2ParamJetEq N μ0 (fun μ => χInv₁ μ a q i) (fun μ => χInv₂ μ a q i)) ∧
        g2ParamJetEq N μ0 (fun μ => lam₁ μ a q) (fun μ => lam₂ μ a q) ∧
        g2ParamJetEq N μ0 (fun μ => J₁ μ a q) (fun μ => J₂ μ a q)) →
      (∀ r : ℕ, ∀ qt ∈ g1ConeDom V_2,
        g2ParamJetEq N μ0 (fun μ => m₁ μ r qt.1 qt.2) (fun μ => m₂ μ r qt.1 qt.2)) →
      ∀ a ∈ D_a, ∀ r : ℕ, ∀ qt ∈ g1ConeDom V_1,
        g2ParamJetEq N μ0
          (fun μ => g2TangentEvol (B₁ μ) (χ₁ μ) (χInv₁ μ) (lam₁ μ) (J₁ μ) (m₁ μ) a r qt.1 qt.2)
          (fun μ => g2TangentEvol (B₂ μ) (χ₂ μ) (χInv₂ μ) (lam₂ μ) (J₂ μ) (m₂ μ) a r qt.1 qt.2)) ∧
  -- (5) Concrete nontrivial Lemma G.2 witness: B = f1SkewLift (z t + ξ₁ + z² t) has nonzero b, v,
  --     analytic tangent cone flow, and nonzero drop-1 interaction evolution S_a(u_0)_1 ≠ 0.
  (∃ (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ),
      (∀ a ∈ Metric.ball (0 : ℂ) 2, g2IsTangentSkewOp (g1Tube Set.univ 1 1) (B a)) ∧
      g2IsTangentConeFlow (Metric.ball (0 : ℂ) 2) Set.univ Set.univ Set.univ Set.univ
        B χ χInv lam J ∧
      (∀ q : G1Q, g2CoeffB (B 0) q = 1 ∧ g2CoeffV (B 0) 0 q = 1 ∧ g2CoeffV (B 0) 1 q = 0) ∧
      g2TangentEvol B χ χInv lam J g1ModGen 1 1 ![0, 0] 1 ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards
