module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1

/-!
# Appendix G.2b: Interaction-Picture Prefix Engine and Uniform Gevrey-1 Estimates
(`T_g_2b_inter_engine_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring the
generic `g2InteractionPrefix` / `g2InteractionEvol` analyticity, homogeneity, locality, and
uniform Nagumo-Cauchy Gevrey-1 engine used by both the forward and reverse tangent evolutions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Stage-2b of Lemma G.2: stability, Volterra recurrence, initial value, locality congruence,
joint holomorphy, `t`-homogeneity, and uniform Nagumo-Cauchy Gevrey-1 bounds for
`g2InteractionPrefix` / `g2InteractionEvol`. -/
def T_g_2b_inter_engine_v1 : Prop :=
  -- (1) Stability, Volterra recurrence, and a = 0 initial value
  ((∀ (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m : G1ModForm)
      (r k : ℕ) (a : ℂ) (qt : G1ModPt), k ≤ r →
      g2InteractionPrefix B χ χInv lam J m r k a qt =
        g2InteractionPrefix B χ χInv lam J m k k a qt) ∧
   (∀ (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m : G1ModForm)
      (r : ℕ) (a : ℂ) (qt : G1ModPt),
      g2InteractionPrefix B χ χInv lam J m (r + 1) (r + 1) a qt =
        m (r + 1) qt.1 qt.2 +
          ∫ s in (0 : ℝ)..1,
            a * ∑ d ∈ Finset.range (r + 1),
              g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                (g2HigherDropOp (B ((s : ℂ) * a)) (d + 1)
                  (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                    (g2InteractionPrefix B χ χInv lam J m (r - d) (r - d) ((s : ℂ) * a)))) qt) ∧
   (∀ (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m : G1ModForm)
      (r : ℕ) (qt : G1ModPt),
      g2InteractionPrefix B χ χInv lam J m r r 0 qt = m r qt.1 qt.2)) ∧
  -- (2) Local congruence in m on any open W_loc
  (∀ (D_t : Set ℂ) (W_loc V_B : Set G1Q)
      (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ) (m₁ m₂ : G1ModForm),
      IsOpen W_loc → IsOpen V_B →
      (∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t) →
      (∀ u ∈ D_t, ContinuousOn (χ u) V_B) →
      (∀ u ∈ D_t, ∀ q ∈ W_loc, χInv u q ∈ V_B) →
      (∀ u ∈ D_t, ∀ q ∈ W_loc, χ u (χInv u q) = q) →
      (∀ u ∈ D_t, ContinuousOn (lam u) V_B) →
      (∀ u ∈ D_t, ∀ q ∈ V_B, lam u q ≠ 0) →
      g1ModEqOn (g1ConeDom W_loc) m₁ m₂ →
      ∀ (r : ℕ) (a : ℂ), a ∈ D_t → ∀ qt ∈ g1ConeDom W_loc,
        g2InteractionPrefix B χ χInv lam J m₁ r r a qt =
          g2InteractionPrefix B χ χInv lam J m₂ r r a qt) ∧
  -- (3) Joint holomorphy in (μ, a, q, t)
  (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_t : Set ℂ) (W_dom V_B : Set G1Q) (rZ rTheta : ℝ)
      (B : E_μ → ℂ → F1ZSym) (χ χInv : E_μ → ℂ → G1Q → G1Q)
      (lam J : E_μ → ℂ → G1Q → ℂ) (m : E_μ → G1ModForm),
      IsOpen S_μ → IsOpen D_t →
      (∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t) →
      IsOpen W_dom → IsOpen V_B → 0 < rZ → 0 < rTheta →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((S_μ ×ˢ D_t) ×ˢ g1Tube V_B rZ rTheta)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom)) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χ μ a (χInv μ a q) = q) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom W_dom)) →
      ∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1ModPt =>
          g2InteractionPrefix (B p.1.1) (χ p.1.1) (χInv p.1.1) (lam p.1.1) (J p.1.1) (m p.1.1)
            r r p.1.2 p.2)
        ((S_μ ×ˢ D_t) ×ˢ g1ConeDom W_dom)) ∧
  -- (4) Exact t-homogeneity of degree d - r
  (∀ (W_dom V_B : Set G1Q) (D_t : Set ℂ)
      (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
      (d : ℤ) (m : G1ModForm),
      IsOpen W_dom → IsOpen V_B →
      (∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t) →
      (∀ u ∈ D_t, ContinuousOn (χ u) V_B) →
      (∀ u ∈ D_t, ∀ q ∈ W_dom, χInv u q ∈ V_B) →
      (∀ u ∈ D_t, ∀ q ∈ W_dom, χ u (χInv u q) = q) →
      (∀ u ∈ D_t, ∀ q ∈ V_B, lam u q ≠ 0) →
      (∀ r : ℕ, g1ModIsHomog (d - (r : ℤ)) (g1ConeDom W_dom) (g1ModPiece m r)) →
      (∀ r : ℕ, ∀ a ∈ D_t,
        AnalyticOnNhd ℂ (g2InteractionPrefix B χ χInv lam J m r r a) (g1ConeDom W_dom)) →
      (∀ u ∈ D_t, ∀ i : Fin 2, AnalyticOnNhd ℂ (fun q => χ u q i) V_B) →
      (∀ u ∈ D_t, AnalyticOnNhd ℂ (lam u) V_B) →
      (∀ u ∈ D_t, AnalyticOnNhd ℂ (J u) V_B) →
      ∀ (r : ℕ) (a : ℂ), a ∈ D_t →
        g1ModIsHomog (d - (r : ℤ)) (g1ConeDom W_dom) (g2InteractionPrefix B χ χInv lam J m r r a)) ∧
  -- (5) Uniform Nagumo-Cauchy Gevrey-1 factorial bound on compacts
  (∀ (E_μ : Type) [NormedAddCommGroup E_μ] [NormedSpace ℂ E_μ] [FiniteDimensional ℂ E_μ]
      (S_μ : Set E_μ) (D_t : Set ℂ) (W_dom V_B : Set G1Q) (rZ rTheta : ℝ)
      (B : E_μ → ℂ → F1ZSym) (χ χInv : E_μ → ℂ → G1Q → G1Q)
      (lam J : E_μ → ℂ → G1Q → ℂ) (m : E_μ → G1ModForm)
      (K_μ : Set E_μ) (K_a : Set ℂ) (K_W : Set G1ModPt),
      IsOpen S_μ → IsOpen D_t →
      (∀ a ∈ D_t, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ D_t) →
      IsOpen W_dom → IsOpen V_B → 0 < rZ → 0 < rTheta →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, f1ZIsAnalytic 1 (g1Tube V_B rZ rTheta) (B μ a)) →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × F1PhasePt => B p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
        ((S_μ ×ˢ D_t) ×ˢ g1Tube V_B rZ rTheta)) →
      (∀ (K_μ' : Set E_μ) (K_a' : Set ℂ) (K_U : Set F1PhasePt),
        IsCompact K_μ' → K_μ' ⊆ S_μ → IsCompact K_a' → K_a' ⊆ D_t →
        IsCompact K_U → K_U ⊆ g1Tube V_B rZ rTheta →
        ∃ M A : ℝ, f1DropHasUniformGevrey (K_μ' ×ˢ K_a') K_U (fun p => f1ToDrop 1 (B p.1 p.2)) M A) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χ p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ V_B)) →
      (∀ i : Fin 2, AnalyticOnNhd ℂ
        (fun p : (E_μ × ℂ) × G1Q => χInv p.1.1 p.1.2 p.2 i) ((S_μ ×ˢ D_t) ×ˢ W_dom)) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => lam p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B) →
      AnalyticOnNhd ℂ (fun p : (E_μ × ℂ) × G1Q => J p.1.1 p.1.2 p.2) ((S_μ ×ˢ D_t) ×ˢ V_B) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χInv μ a q ∈ V_B) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ W_dom, χ μ a (χInv μ a q) = q) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, lam μ a q ≠ 0) →
      (∀ μ ∈ S_μ, ∀ a ∈ D_t, ∀ q ∈ V_B, J μ a q ≠ 0) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun p : E_μ × G1ModPt => m p.1 r p.2.1 p.2.2) (S_μ ×ˢ g1ConeDom W_dom)) →
      (∀ (K_μ' : Set E_μ) (K_W' : Set G1ModPt),
        IsCompact K_μ' → K_μ' ⊆ S_μ → IsCompact K_W' → K_W' ⊆ g1ConeDom W_dom →
        ∃ M A : ℝ, g1ModHasUniformGevrey K_μ' K_W' m M A) →
      IsCompact K_μ → K_μ ⊆ S_μ →
      IsCompact K_a → K_a ⊆ D_t → (∀ a ∈ K_a, ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * a ∈ K_a) →
      IsCompact K_W → K_W ⊆ g1ConeDom W_dom →
      ∃ M' A' : ℝ, g1ModHasUniformGevrey (K_μ ×ˢ K_a) K_W
        (fun p => g2InteractionEvol (B p.1) (χ p.1) (χInv p.1) (lam p.1) (J p.1) (m p.1) p.2) M' A')

end ProjectiveTwistorEinsteinGerms.Cards
