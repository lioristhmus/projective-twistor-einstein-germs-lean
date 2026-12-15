module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.2a: Leading Half-Form Lie Transport `L_0` and Conjugated Factorial Budgets
(`T_g_2a_leading_and_conj_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring
Parts (1) and (2) of Lemma G.2 (`T_g_2_tangent_transport_v1`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Stage-2a of Lemma G.2: zero-drop leading operator `L_0 = v^i ∂_{q^i} - b t ∂_t + ½ div_q v`,
conjugated factorial budgets, exact Taylor conjugation law, and `g2ConjDerivCoeff` Cauchy bound. -/
def T_g_2a_leading_and_conj_v1 : Prop :=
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
          M_J * ((max 1 (3 * M_Psi)) / r0) ^ j * ((j.factorial : ℝ) / (i.factorial : ℝ))))

end ProjectiveTwistorEinsteinGerms.Cards
