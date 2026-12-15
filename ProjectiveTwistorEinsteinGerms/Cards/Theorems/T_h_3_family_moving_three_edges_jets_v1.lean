module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_g_1_relative_sky_modules_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

/-!
# Proposition H.3 Family-Parameterized Moving Three-Edge & Finite-Jet Export
(`T_h_3_family_moving_three_edges_jets_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) closing the
family-parameterized moving three-edge operator, normalized module, compact-uniform Gevrey,
and finite complex/real Fréchet jet export for Proposition H.3 and Theorem 9.10
(the v1.1 manuscript L4632–4696):

1. **Moving three-edge operator family, nontrivial `C_0(μ)` relative associator, and all finite
   complex & real Fréchet jets (`h5JetEq` + `iteratedFDeriv ℝ`)**:
   combines variable-edge moving-input Leibniz composition (`T_h_3_variable_edge_h2_derivative_v1`)
   and relative triple associator integration `C(t, μ) = V(t, μ) C_0(μ)` (`T_h_3_parameter_triple_associator_v1`)
   to prove joint holomorphy, compact-uniform Gevrey-1 bounds, `T_f_8` identification `C = C_sup`,
   and full finite complex (`h5JetEq`) & real (`iteratedFDeriv ℝ`) Fréchet jet equalities on
   `(D_t ×ˢ Ω) ×ˢ W_out` for arbitrary moving analytic operator inputs `P(t, μ)`.
2. **Moving three-edge normalized module comparisons (`τ₀₁, τ₁₂, τ₀₂`), exact degree-`d` associator
   descent (`τ₀₁ τ₁₂ = C τ₀₂`), compact-uniform Gevrey-1 bounds, and all finite complex & real
   Fréchet jets**:
   combines tangent module transport (`T_g_2_tangent_transport_v1`), parameter-uniform G.1 action
   (`T_g_1_family_act_uniform_v1`), parent-buffered normalized three-edge module associator
   (`T_h_3_normalized_fixed_volterra_on_parents_v1`), and finite analytic jets (`T_h_5_finite_analytic_jets_v1`)
   over an open passive-parameter neighborhood `Ω ⊆ E`.
3. **Retained compact parameter set open-neighborhood cover & uniform Gevrey / finite-jet gluing**:
   from any local open parameter cover `{Ω_α}` of a retained compact `K_param ⊆ E`, extracts a
   single open neighborhood `Ω_cov ⊇ K_param` carrying global joint holomorphy, global uniform
   Gevrey-1 bounds over `K_t ×ˢ K_param ×ˢ K_W` (for both operator and module families), and all
   finite complex (`h5JetEq`) and real (`iteratedFDeriv ℝ`) Fréchet jet equalities on
   `(D_t ×ˢ Ω_cov) ×ˢ W`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Family-parameterized moving three-edge operator & normalized module comparisons, nontrivial
initial associator `C(t, μ) = V(t, μ) C_0(μ)`, compact-uniform Gevrey-1 bounds, retained-compact
open-neighborhood gluing, and all finite complex (`h5JetEq`) and real (`iteratedFDeriv ℝ`)
Fréchet jet equalities (manuscript L4632–4696). -/
def T_h_3_family_moving_three_edges_jets_v1 : Prop :=
  -- (1) Moving three-edge operator family, nontrivial C_0(μ) associator C = V C_0, composed
  --     moving-input Leibniz rule, T_f_8 identification, and all finite complex & real jets.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (R_t : ℝ) (Ω : Set E) (W_in W_in_mid W_k_big W_k W_j W_out : Set F1PhasePt)
      (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : ℂ → E → F1PhasePt → F1PhasePt)
      (φ₀₁ φ₁₂ φ₀₂ φInv : ℂ → E → F1ZSym → F1ZSym)
      (B₀₁ B₁₂ B₀₂ : ℂ → E → F1ZSym)
      (C_0 : E → F1ZSym),
      let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
      let D : ℂ → E → F1ZSym → F1ZSym := fun t μ => f4TripleAuto (φ₀₁ t μ) (φ₁₂ t μ) (φInv t μ)
      let R : ℂ → E → F1ZSym := fun t μ =>
        f4TripleGen (φ₀₁ t μ) (φ₁₂ t μ) (φInv t μ) (B₀₁ t μ) (B₁₂ t μ) (B₀₂ t μ)
      let V : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
      let C : ℂ → E → F1ZSym := fun t μ => f1ZProd 0 0 (V t μ) (C_0 μ)
      0 < R_t → IsOpen Ω →
      IsOpen W_in → f1IsConic W_in → W_in ⊆ f1ConicSector →
      IsOpen W_in_mid → f1IsConic W_in_mid → W_in_mid ⊆ W_in →
      IsOpen W_k_big → f1IsConic W_k_big → W_k_big ⊆ f1ConicSector →
      IsOpen W_k → f1IsConic W_k → W_k ⊆ W_k_big →
      IsOpen W_j → f1IsConic W_j → W_j ⊆ f1ConicSector →
      IsOpen W_out → f1IsConic W_out → W_out ⊆ W_in_mid →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        MapsTo (Φ₀₁ t μ) W_out W_j ∧ MapsTo (Φ₁₂ t μ) W_j W_k ∧ MapsTo (ΦInv t μ) W_k W_in ∧
        ∀ q ∈ W_out, ΦInv t μ (Φ₁₂ t μ (Φ₀₁ t μ q)) = q) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1IsLocalOpMap W_j W_out (φ₀₁ t μ) (fun f q => f (Φ₀₁ t μ q)) ∧
        f1IsLocalOpMap W_k W_j (φ₁₂ t μ) (fun f q => f (Φ₁₂ t μ q)) ∧
        f1IsLocalOpMap W_in W_k_big (φInv t μ) (fun f q => f (ΦInv t μ q)) ∧
        f1IsLocalOpMap W_in_mid W_k (φInv t μ) (fun f q => f (ΦInv t μ q)) ∧
        f1IsLocalOpMap W_k_big W_in (φ₀₂ t μ) (fun f q => f (Φ₀₂ t μ q)) ∧
        (∀ m P, f1ZIsAnalytic m W_in P → f1ZEqOn W_in_mid (φ₀₂ t μ (φInv t μ P)) P) ∧
        (∀ m X, f1ZIsAnalytic m W_k_big X → f1ZEqOn W_k (φInv t μ (φ₀₂ t μ X)) X)) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_j Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out (fun x => φ₀₁ x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_j (fun x => φ₁₂ x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in P →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k_big (fun x => φInv x.1 x.2 (P x))) →
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in_mid P →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k (fun x => φInv x.1 x.2 (P x))) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => B₀₁ x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_j (fun x : ℂ × E => B₁₂ x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_in (fun x : ℂ × E => B₀₂ x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1ZEqOn W_out (f1ZAdjoint 1 (B₀₁ t μ)) (f1ZSmul (-1) (B₀₁ t μ)) ∧
        f1ZEqOn W_j (f1ZAdjoint 1 (B₁₂ t μ)) (f1ZSmul (-1) (B₁₂ t μ)) ∧
        f1ZEqOn W_in (f1ZAdjoint 1 (B₀₂ t μ)) (f1ZSmul (-1) (B₀₂ t μ))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_j Q →
        let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_out, ∀ d : ℤ,
          HasDerivAt (fun u => φ₀₁ u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (B₀₁ t μ) (φ₀₁ t μ (Q t)) d q.1 q.2 + φ₀₁ t μ (Q' t) d q.1 q.2) t) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k Q →
        let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_j, ∀ d : ℤ,
          HasDerivAt (fun u => φ₁₂ u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (B₁₂ t μ) (φ₁₂ t μ (Q t)) d q.1 q.2 + φ₁₂ t μ (Q' t) d q.1 q.2) t) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (X : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k_big X →
        let X' : ℂ → F1ZSym := fun t d y p => deriv (fun u => X u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_in_mid, ∀ d : ℤ,
          HasDerivAt (fun u => φ₀₂ u μ (X u) d q.1 q.2)
            (f1ZComm 1 m (B₀₂ t μ) (φ₀₂ t μ (X t)) d q.1 q.2 + φ₀₂ t μ (X' t) d q.1 q.2) t) →
      f4FamilyIsAnalytic 0 Ω W_in C_0 →
      f4FamilyIsAnalytic 0 Ω W_in (fun μ => f1ZAdjoint 0 (C_0 μ)) →
      (∀ μ ∈ Ω,
        f1FirstUnitClass W_in (C_0 μ) ∧
        f1ZEqOn W_in (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (C_0 μ)) f1ZOne ∧
        f1ZEqOn W_in (f1ZProd 0 0 (C_0 μ) (f1ZAdjoint 0 (C_0 μ))) f1ZOne ∧
        ∀ m P, f1ZIsAnalytic m W_in P →
          f1ZEqOn W_out (D 0 μ P)
            (f1ZProd m 0 (f1ZProd 0 m (C_0 μ) P) (f1ZAdjoint 0 (C_0 μ)))) →
      -- (1a) Composed edge φ₀₁ ∘ φ₁₂ satisfies moving-input Leibniz rule with B₀₁ + φ₀₁(B₁₂)
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k Q →
        let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        f4FamilyIsAnalytic m D_t W_out (fun t => φ₀₁ t μ (φ₁₂ t μ (Q t))) ∧
        ∀ t ∈ D_t, ∀ q ∈ W_out, ∀ d : ℤ,
          HasDerivAt (fun u => φ₀₁ u μ (φ₁₂ u μ (Q u)) d q.1 q.2)
            (f1ZComm 1 m (f1ZAdd (B₀₁ t μ) (φ₀₁ t μ (B₁₂ t μ))) (φ₀₁ t μ (φ₁₂ t μ (Q t))) d q.1 q.2 +
              φ₀₁ t μ (φ₁₂ t μ (Q' t)) d q.1 q.2) t) ∧
      -- (1b) Associator C = V C_0 is jointly analytic, unitary, starts at C_0
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => C x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (C x.1 x.2)) ∧
      (∀ μ ∈ Ω, f1ZEqOn W_out (C 0 μ) (C_0 μ)) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1FirstUnitClass W_out (C t μ) ∧
        f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
        f1ZEqOn W_out (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne) ∧
      -- (1c) Moving operator associator equality, joint holomorphy, uniform Gevrey, and finite jets
      (∀ (m : ℤ) (X : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k_big X →
        let LHS : ℂ × E → F1ZSym := fun x => φ₀₁ x.1 x.2 (φ₁₂ x.1 x.2 (X x))
        let RHS : ℂ × E → F1ZSym := fun x =>
          f1ZProd m 0 (f1ZProd 0 m (C x.1 x.2) (φ₀₂ x.1 x.2 (X x))) (f1ZAdjoint 0 (C x.1 x.2))
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out LHS ∧
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out RHS ∧
        (∀ x ∈ D_t ×ˢ Ω, f1ZEqOn W_out (LHS x) (RHS x)) ∧
        ∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω) ×ˢ W_out →
          let fL : (ℂ × E) × F1PhasePt → ℂ := fun z => LHS z.1 d z.2.1 z.2.2
          let fR : (ℂ × E) × F1PhasePt → ℂ := fun z => RHS z.1 d z.2.1 z.2.2
          h5JetEq N p fL fR ∧
          ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
            iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
      -- (1d) Identification C_sup = C via T_f_8 with full finite complex & real jets
      (∀ (W' : Set F1PhasePt) (C_sup : ℂ → E → F1ZSym),
        IsOpen W' → f1IsConic W' → W' ⊆ W_out →
        (∀ t ∈ D_t, ∀ μ ∈ Ω,
          f1ZIsAnalytic 0 W' (C_sup t μ) ∧
          f1FirstUnitClass W' (C_sup t μ) ∧
          f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_sup t μ)) (C_sup t μ)) f1ZOne ∧
          f1ZEqOn W' (f1ZProd 0 0 (C_sup t μ) (f1ZAdjoint 0 (C_sup t μ))) f1ZOne ∧
          ∀ i : Fin 3,
            f1ZEqOn W' (D t μ (f1ZCoordY i))
              (f1ZProd 0 0 (f1ZProd 0 0 (C_sup t μ) (f1ZCoordY i)) (f1ZAdjoint 0 (C_sup t μ)))) →
        (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W' (C_sup t μ) (C t μ)) ∧
        f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => C_sup x.1 x.2) ∧
        ∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω) ×ˢ W' →
          let fS : (ℂ × E) × F1PhasePt → ℂ := fun z => C_sup z.1.1 z.1.2 d z.2.1 z.2.2
          let fC : (ℂ × E) × F1PhasePt → ℂ := fun z => C z.1.1 z.1.2 d z.2.1 z.2.2
          h5JetEq N p fS fC ∧
          ∀ n ≤ N, iteratedFDeriv ℂ n fS p = iteratedFDeriv ℂ n fC p ∧
            iteratedFDeriv ℝ n fS p = iteratedFDeriv ℝ n fC p)) ∧
  -- (2) Moving three-edge normalized module comparisons τ₀₁, τ₁₂, τ₀₂, exact degree-d associator
  --     descent τ₀₁ τ₁₂ = C τ₀₂, joint holomorphy, uniform Gevrey-1 bounds, and finite jets.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (R_t : ℝ) (Ω : Set E)
      (V₀' Vₘ V₀ V₁ V₂' Vₛ V₂ Vᵦ V_B01 V_B12 V_B02 : Set G1Q)
      (rₘ sₘ r₀ s₀ r₁ s₁ r₂' s₂' rₛ sₛ r₂ s₂ rZ01 rTh01 rZ12 rTh12 rZ02 rTh02 : ℝ)
      (N₀ Nₛ : Set F1PhasePt)
      (φ₀₁ φ₁₂ φ₀₂ φInv : ℂ → E → F1ZSym → F1ZSym)
      (Φ₀₁ Φ₁₂ Φ₀₂ ΦInv : ℂ → E → F1PhasePt → F1PhasePt)
      (B₀₁ B₁₂ B₀₂ : ℂ → E → F1ZSym)
      (χ₀₁ η₀₁ χ₁₂ η₁₂ χ₀₂ η₀₂ : E → ℂ → G1Q → G1Q)
      (lam₀₁ J₀₁ lam₁₂ J₁₂ lam₀₂ J₀₂ : E → ℂ → G1Q → ℂ)
      (C : ℂ → E → F1ZSym)
      (M₀₁ M₁₂ M₀₂ MI₀₂ : E → ℤ → G1ModForm → G1ModForm)
      (pt₀ : ℂ → E → G1ModPt) (q₁ : ℂ → E → G1Q)
      (k_sc s₀₁ s₁₂ s₀₂ : ℂ → E → ℂ),
      let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
      let U₀ := g1Tube V₀ r₀ s₀
      let Uₘ := g1Tube Vₘ rₘ sₘ
      let U₁ := g1Tube V₁ r₁ s₁
      let U₂' := g1Tube V₂' r₂' s₂'
      let Uₛ := g1Tube Vₛ rₛ sₛ
      let U₂ := g1Tube V₂ r₂ s₂
      let U_B01 := g1Tube V_B01 rZ01 rTh01
      let U_B12 := g1Tube V_B12 rZ12 rTh12
      let U_B02 := g1Tube V_B02 rZ02 rTh02
      let W₀' := g1ConeDom V₀'
      let W₁ := g1ConeDom V₁
      let W₂' := g1ConeDom V₂'
      let Wₛ := g1ConeDom Vₛ
      let W₂ := g1ConeDom V₂
      let S₀₁ := fun μ t m => g2TangentEvol (fun a => B₀₁ a μ) (χ₀₁ μ) (η₀₁ μ) (lam₀₁ μ) (J₀₁ μ) m t
      let S₁₂ := fun μ t m => g2TangentEvol (fun a => B₁₂ a μ) (χ₁₂ μ) (η₁₂ μ) (lam₁₂ μ) (J₁₂ μ) m t
      let S₀₂ := fun μ t m => g2TangentEvol (fun a => B₀₂ a μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) m t
      let T₀₁ := fun t μ d f => S₀₁ μ t (M₀₁ μ d f)
      let T₁₂ := fun t μ d f => S₁₂ μ t (M₁₂ μ d f)
      let T₀₂ := fun t μ d f => S₀₂ μ t (M₀₂ μ d f)
      let e₀₁ := fun t μ => g3LeadingCoeff (T₀₁ t μ 0) (pt₀ t μ)
      let e₁₂ := fun t μ => g3LeadingCoeff (T₁₂ t μ 0) (q₁ t μ, 1)
      let e₀₂ := fun t μ => g3LeadingCoeff (T₀₂ t μ 0) (pt₀ t μ)
      let τ₀₁ := fun t μ d f => g1ModSmul (s₀₁ t μ / e₀₁ t μ) (T₀₁ t μ d f)
      let τ₁₂ := fun t μ d f => g1ModSmul (s₁₂ t μ / e₁₂ t μ) (T₁₂ t μ d f)
      let τ₀₂ := fun t μ d f => g1ModSmul (s₀₂ t μ / e₀₂ t μ) (T₀₂ t μ d f)
      IsOpen Ω →
      IsOpen V₀' → IsOpen Vₘ → IsOpen V₀ → V₀' ⊆ Vₘ → Vₘ ⊆ V₀ → IsOpen V₁ →
      IsOpen V₂' → IsPreconnected V₂' → V₂'.Nonempty →
      IsOpen Vₛ → V₂' ⊆ Vₛ → Vₛ ⊆ V₂ → IsOpen V₂ →
      Vᵦ ⊆ V₀ →
      0 < r₀ → 0 < s₀ →
      0 < rₘ → 0 < sₘ → 0 < r₁ → 0 < s₁ →
      0 < r₂' → 0 < s₂' → r₂' ≤ r₂ → s₂' ≤ s₂ →
      0 < rₛ → 0 < sₛ →
      0 < rZ01 → 0 < rTh01 → 0 < rZ12 → 0 < rTh12 → 0 < rZ02 → 0 < rTh02 →
      U₀ ⊆ N₀ → Uₛ ⊆ Nₛ →
      -- Moving operator edges, associator C, and fixed-input ODEs
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1IsLocalOpMap U₁ N₀ (φ₀₁ t μ) (fun F p => F (Φ₀₁ t μ p)) ∧
        f1IsLocalOpMap U₂ U₁ (φ₁₂ t μ) (fun F p => F (Φ₁₂ t μ p)) ∧
        f1IsLocalOpMap U₂ N₀ (φ₀₂ t μ) (fun F p => F (Φ₀₂ t μ p)) ∧
        f1IsLocalOpMap N₀ U₂' (φInv t μ) (fun F p => F (ΦInv t μ p)) ∧
        (∀ m P, f1ZIsAnalytic m U₂ P → f1ZEqOn U₂' (φInv t μ (φ₀₂ t μ P)) P) ∧
        (∀ m P, f1ZIsAnalytic m N₀ P → f1ZIsAnalytic m Nₛ (φInv t μ P) ∧
          f1ZEqOn Uₘ (φ₀₂ t μ (φInv t μ P)) P) ∧
        f1FirstUnitClass N₀ (C t μ) ∧
        f1ZEqOn N₀ (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
        f1ZEqOn N₀ (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne ∧
        (∀ m P, f1ZIsAnalytic m U₂ P →
          f1ZEqOn N₀ (φ₀₁ t μ (φ₁₂ t μ P))
            (f1ZProd m 0 (f1ZProd 0 m (C t μ) (φ₀₂ t μ P)) (f1ZAdjoint 0 (C t μ))))) →
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) N₀ (fun x : ℂ × E => C x.1 x.2) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U₁ P →
        f4FamilyIsAnalytic m D_t (g1Tube V₁ rZ01 rTh01) (fun t => φ₀₁ t μ P) ∧
        ∀ t ∈ D_t, ∀ l : ℕ, ∀ pt ∈ g1Tube V₀ rZ01 rTh01,
          deriv (fun u => φ₀₁ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
            f1ZComm 1 m (B₀₁ t μ) (φ₀₁ t μ P) (m - (l : ℤ)) pt.1 pt.2) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U₂ P →
        f4FamilyIsAnalytic m D_t (g1Tube V₂ rZ12 rTh12) (fun t => φ₁₂ t μ P) ∧
        ∀ t ∈ D_t, ∀ l : ℕ, ∀ pt ∈ g1Tube V₁ rZ12 rTh12,
          deriv (fun u => φ₁₂ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
            f1ZComm 1 m (B₁₂ t μ) (φ₁₂ t μ P) (m - (l : ℤ)) pt.1 pt.2) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U₂ P →
        f4FamilyIsAnalytic m D_t (g1Tube V₂ rZ02 rTh02) (fun t => φ₀₂ t μ P) ∧
        ∀ t ∈ D_t, ∀ l : ℕ, ∀ pt ∈ g1Tube V₀ rZ02 rTh02,
          deriv (fun u => φ₀₂ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
            f1ZComm 1 m (B₀₂ t μ) (φ₀₂ t μ P) (m - (l : ℤ)) pt.1 pt.2) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m Nₛ P →
        f4FamilyIsAnalytic m D_t (g1Tube Vₛ rZ02 rTh02) (fun t => φ₀₂ t μ P) ∧
        ∀ t ∈ D_t, ∀ l : ℕ, ∀ pt ∈ g1Tube Vₘ rZ02 rTh02,
          deriv (fun u => φ₀₂ u μ P (m - (l : ℤ)) pt.1 pt.2) t =
            f1ZComm 1 m (B₀₂ t μ) (φ₀₂ t μ P) (m - (l : ℤ)) pt.1 pt.2) →
      -- Tangent skew generators B₀₁, B₁₂, B₀₂ and tangent cone flows
      (∀ μ ∈ Ω, ∀ t ∈ D_t,
        g2IsTangentSkewOp U_B01 (B₀₁ t μ) ∧
        g2IsTangentSkewOp U_B12 (B₁₂ t μ) ∧
        g2IsTangentSkewOp U_B02 (B₀₂ t μ)) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U_B01 (fun x : ℂ × E => B₀₁ x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U_B12 (fun x : ℂ × E => B₁₂ x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U_B02 (fun x : ℂ × E => B₀₂ x.1 x.2) →
      (∀ μ ∈ Ω,
        g2IsTangentConeFlow D_t ∅ V₀ V₁ V_B01 (fun t => B₀₁ t μ) (χ₀₁ μ) (η₀₁ μ) (lam₀₁ μ) (J₀₁ μ) ∧
        g2IsTangentConeFlow D_t ∅ V₁ V₂ V_B12 (fun t => B₁₂ t μ) (χ₁₂ μ) (η₁₂ μ) (lam₁₂ μ) (J₁₂ μ) ∧
        g2IsTangentConeFlow D_t Vₛ V₀ V₂ V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) ∧
        g2IsTangentConeFlow D_t Vₘ Vₛ Vᵦ V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) ∧
        g2IsTangentConeFlow D_t V₂' Vₘ Vₛ V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ) ∧
        g2IsTangentConeFlow D_t ∅ V₀' V₂' V_B02 (fun t => B₀₂ t μ) (χ₀₂ μ) (η₀₂ μ) (lam₀₂ μ) (J₀₂ μ)) →
      ((∀ i : Fin 2,
          AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ₀₁ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B01) ∧
          AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η₀₁ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B01) ∧
          AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ₁₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B12) ∧
          AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η₁₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B12) ∧
          AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => χ₀₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B02) ∧
          AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => η₀₂ p.1.1 p.1.2 p.2 i) ((Ω ×ˢ D_t) ×ˢ V_B02)) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam₀₁ p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B01) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J₀₁ p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B01) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam₁₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B12) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J₁₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B12) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => lam₀₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B02) ∧
        AnalyticOnNhd ℂ (fun p : (E × ℂ) × G1Q => J₀₂ p.1.1 p.1.2 p.2) ((Ω ×ˢ D_t) ×ˢ V_B02)) →
      -- Central t = 0 module intertwiners M₀₁, M₁₂, M₀₂, MI₀₂ (semilinear & family-preserving)
      (∀ μ ∈ Ω,
        (∀ d f g, g1ModIsAnalytic d W₁ f → g1ModIsAnalytic d W₁ g →
          g1ModEqOn W₁ f g → g1ModEqOn W₁ (M₀₁ μ d f) (M₀₁ μ d g)) ∧
        (∀ d f, g1ModIsAnalytic d W₁ f → g1ModIsAnalytic d W₁ (M₀₁ μ d f)) ∧
        (∀ d f g, g1ModIsAnalytic d W₁ f → g1ModIsAnalytic d W₁ g →
          g1ModEqOn W₁ (M₀₁ μ d (g1ModAdd f g)) (g1ModAdd (M₀₁ μ d f) (M₀₁ μ d g))) ∧
        (∀ d c f, g1ModIsAnalytic d W₁ f →
          g1ModEqOn W₁ (M₀₁ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₁ μ d f))) ∧
        (∀ m d P f, f1ZIsAnalytic m U₁ P → g1ModIsAnalytic d W₁ f →
          g1ModEqOn W₁ (M₀₁ μ (m + d) (g1Act m P f)) (g1Act m (φ₀₁ 0 μ P) (M₀₁ μ d f))) ∧
        (∀ d f g, g1ModIsAnalytic d W₂ f → g1ModIsAnalytic d W₂ g →
          g1ModEqOn W₂ f g → g1ModEqOn W₂ (M₁₂ μ d f) (M₁₂ μ d g)) ∧
        (∀ d f, g1ModIsAnalytic d W₂ f → g1ModIsAnalytic d W₂ (M₁₂ μ d f)) ∧
        (∀ d f g, g1ModIsAnalytic d W₂ f → g1ModIsAnalytic d W₂ g →
          g1ModEqOn W₂ (M₁₂ μ d (g1ModAdd f g)) (g1ModAdd (M₁₂ μ d f) (M₁₂ μ d g))) ∧
        (∀ d c f, g1ModIsAnalytic d W₂ f →
          g1ModEqOn W₂ (M₁₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₁₂ μ d f))) ∧
        (∀ m d P f, f1ZIsAnalytic m U₂ P → g1ModIsAnalytic d W₂ f →
          g1ModEqOn W₂ (M₁₂ μ (m + d) (g1Act m P f)) (g1Act m (φ₁₂ 0 μ P) (M₁₂ μ d f))) ∧
        (∀ d f g, g1ModIsAnalytic d W₂ f → g1ModIsAnalytic d W₂ g →
          g1ModEqOn W₂ f g → g1ModEqOn W₂ (M₀₂ μ d f) (M₀₂ μ d g)) ∧
        (∀ d f, g1ModIsAnalytic d W₂ f → g1ModIsAnalytic d W₂ (M₀₂ μ d f)) ∧
        (∀ d f g, g1ModIsAnalytic d W₂ f → g1ModIsAnalytic d W₂ g →
          g1ModEqOn W₂ (M₀₂ μ d (g1ModAdd f g)) (g1ModAdd (M₀₂ μ d f) (M₀₂ μ d g))) ∧
        (∀ d c f, g1ModIsAnalytic d W₂ f →
          g1ModEqOn W₂ (M₀₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₂ μ d f))) ∧
        (∀ m d P f, f1ZIsAnalytic m U₂ P → g1ModIsAnalytic d W₂ f →
          g1ModEqOn W₂ (M₀₂ μ (m + d) (g1Act m P f)) (g1Act m (φ₀₂ 0 μ P) (M₀₂ μ d f))) ∧
        (∀ d f, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' (M₀₂ μ d f)) ∧
        (∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
          g1ModEqOn W₂' f g → g1ModEqOn W₂' (M₀₂ μ d f) (M₀₂ μ d g)) ∧
        (∀ d c f, g1ModIsAnalytic d W₂' f →
          g1ModEqOn W₂' (M₀₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₂ μ d f))) ∧
        (∀ d f g, g1ModIsAnalytic d Wₛ f → g1ModIsAnalytic d Wₛ g →
          g1ModEqOn Wₛ f g → g1ModEqOn Wₛ (M₀₂ μ d f) (M₀₂ μ d g)) ∧
        (∀ d f g, g1ModIsAnalytic d Wₛ f → g1ModIsAnalytic d Wₛ g →
          g1ModEqOn Wₛ (M₀₂ μ d (g1ModAdd f g)) (g1ModAdd (M₀₂ μ d f) (M₀₂ μ d g))) ∧
        (∀ d c f, g1ModIsAnalytic d Wₛ f →
          g1ModEqOn Wₛ (M₀₂ μ d (g1ModSmul c f)) (g1ModSmul c (M₀₂ μ d f))) ∧
        (∀ m d P f, f1ZIsAnalytic m Nₛ P → g1ModIsAnalytic d Wₛ f →
          g1ModEqOn Wₛ (M₀₂ μ (m + d) (g1Act m P f)) (g1Act m (φ₀₂ 0 μ P) (M₀₂ μ d f))) ∧
        (∀ d f, g1ModIsAnalytic d Wₛ f →
          g1ModIsAnalytic d Wₛ (M₀₂ μ d f) ∧ g1ModIsAnalytic d Wₛ (MI₀₂ μ d f) ∧
          g1ModEqOn Wₛ (MI₀₂ μ d (M₀₂ μ d f)) f ∧ g1ModEqOn Wₛ (M₀₂ μ d (MI₀₂ μ d f)) f) ∧
        (∀ d f g, g1ModIsAnalytic d W₂' f → g1ModIsAnalytic d W₂' g →
          g1ModEqOn W₂' f g → g1ModEqOn W₂' (MI₀₂ μ d f) (MI₀₂ μ d g))) →
      -- Joint family preservation of central intertwiners M₀₁, M₁₂, M₀₂
      (∀ (d : ℤ) (g : ℂ × E → G1ModForm),
        (∀ x ∈ D_t ×ˢ Ω, g1ModIsAnalytic d W₁ (g x)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => g p.1 r p.2.1 p.2.2) ((D_t ×ˢ Ω) ×ˢ W₁)) →
        (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₁ →
          ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW g M A) →
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => M₀₁ p.1.2 d (g p.1) r p.2.1 p.2.2)
          ((D_t ×ˢ Ω) ×ˢ W₁)) ∧
        (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₁ →
          ∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW (fun p => M₀₁ p.2 d (g p)) M A)) →
      (∀ (d : ℤ) (f : E → G1ModForm),
        (∀ μ ∈ Ω, g1ModIsAnalytic d W₂ (f μ)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => f p.1 r p.2.1 p.2.2) (Ω ×ˢ W₂)) →
        (∀ (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₂ →
          ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW f M A) →
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => M₁₂ p.1 d (f p.1) r p.2.1 p.2.2) (Ω ×ˢ W₂)) ∧
        (∀ (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₂ →
          ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW (fun μ => M₁₂ μ d (f μ)) M A) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => M₀₂ p.1 d (f p.1) r p.2.1 p.2.2) (Ω ×ˢ W₂)) ∧
        (∀ (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₂ →
          ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW (fun μ => M₀₂ μ d (f μ)) M A)) →
      -- Calibration points and root cocycle scalars (holomorphic in (t, μ))
      AnalyticOnNhd ℂ (fun x : ℂ × E => pt₀ x.1 x.2) (D_t ×ˢ Ω) →
      AnalyticOnNhd ℂ (fun x : ℂ × E => q₁ x.1 x.2) (D_t ×ˢ Ω) →
      AnalyticOnNhd ℂ (fun x : ℂ × E => s₀₁ x.1 x.2) (D_t ×ˢ Ω) →
      AnalyticOnNhd ℂ (fun x : ℂ × E => s₁₂ x.1 x.2) (D_t ×ˢ Ω) →
      AnalyticOnNhd ℂ (fun x : ℂ × E => s₀₂ x.1 x.2) (D_t ×ˢ Ω) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        pt₀ t μ ∈ W₀' ∧ q₁ t μ ∈ V₁ ∧ k_sc t μ ≠ 0 ∧
        Φ₀₁ t μ (![0, (pt₀ t μ).1 0, (pt₀ t μ).1 1], ![1, 0, 0]) =
          (![0, q₁ t μ 0, q₁ t μ 1], ![k_sc t μ, 0, 0]) ∧
        s₀₁ t μ ≠ 0 ∧ s₁₂ t μ ≠ 0 ∧ s₀₁ t μ * s₁₂ t μ = s₀₂ t μ ∧
        e₀₁ t μ ≠ 0 ∧ e₁₂ t μ ≠ 0 ∧ e₀₂ t μ ≠ 0) →
      -- (2a) Exact degree-d normalized triple module associator at every (t, μ)
      (∀ t ∈ D_t, ∀ μ ∈ Ω, ∀ d f, g1ModIsAnalytic d W₂ f →
        g1ModEqOn W₀' (τ₀₁ t μ d (τ₁₂ t μ d f)) (g3ActDeg0 (C t μ) (τ₀₂ t μ d f))) ∧
      -- (2b) Joint holomorphy of the leading normalization denominators e₀₁, e₁₂, e₀₂
      AnalyticOnNhd ℂ (fun x : ℂ × E => e₀₁ x.1 x.2) (D_t ×ˢ Ω) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × E => e₁₂ x.1 x.2) (D_t ×ˢ Ω) ∧
      AnalyticOnNhd ℂ (fun x : ℂ × E => e₀₂ x.1 x.2) (D_t ×ˢ Ω) ∧
      -- (2c) Moving module family: joint holomorphy, uniform Gevrey-1 bounds, and all finite jets
      ∀ (d : ℤ) (f : E → G1ModForm),
        (∀ μ ∈ Ω, g1ModIsAnalytic d W₂ (f μ)) →
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : E × G1ModPt => f p.1 r p.2.1 p.2.2) (Ω ×ˢ W₂)) →
        (∀ (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₂ →
          ∃ M A : ℝ, g1ModHasUniformGevrey Kμ KW f M A) →
        let LHS : ℂ × E → G1ModForm := fun x => τ₀₁ x.1 x.2 d (τ₁₂ x.1 x.2 d (f x.2))
        let RHS : ℂ × E → G1ModForm := fun x => g3ActDeg0 (C x.1 x.2) (τ₀₂ x.1 x.2 d (f x.2))
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => LHS p.1 r p.2.1 p.2.2)
          ((D_t ×ˢ Ω) ×ˢ W₀')) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => RHS p.1 r p.2.1 p.2.2)
          ((D_t ×ˢ Ω) ×ˢ W₀')) ∧
        (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω → IsCompact KW → KW ⊆ W₀' →
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW LHS M A) ∧
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW RHS M A)) ∧
        ∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω) ×ˢ W₀' →
          let fL : (ℂ × E) × G1ModPt → ℂ := fun z => LHS z.1 r z.2.1 z.2.2
          let fR : (ℂ × E) × G1ModPt → ℂ := fun z => RHS z.1 r z.2.1 z.2.2
          h5JetEq N p fL fR ∧
          ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
            iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
  -- (3) Retained compact parameter set open-neighborhood cover & uniform Gevrey / finite-jet gluing.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t : Set ℂ) (K_param : Set E)
      (W_op : Set F1PhasePt) (W_mod : Set G1ModPt)
      (m : ℤ) (F_op G_op : ℂ × E → F1ZSym) (F_mod G_mod : ℂ × E → G1ModForm)
      (ι : Type) (Ω_chart : ι → Set E),
      IsOpen D_t → IsCompact K_param →
      IsOpen W_op → f1IsConic W_op → IsOpen W_mod →
      (∀ α : ι, IsOpen (Ω_chart α)) → K_param ⊆ ⋃ α : ι, Ω_chart α →
      (∀ α : ι,
        f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op F_op ∧
        f4FamilyIsAnalytic m (D_t ×ˢ Ω_chart α) W_op G_op ∧
        (∀ x ∈ D_t ×ˢ Ω_chart α, f1ZEqOn W_op (F_op x) (G_op x)) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2)
          ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2)
          ((D_t ×ˢ Ω_chart α) ×ˢ W_mod)) ∧
        (∀ (Kt : Set ℂ) (Kμ : Set E) (KW : Set G1ModPt),
          IsCompact Kt → Kt ⊆ D_t → IsCompact Kμ → Kμ ⊆ Ω_chart α → IsCompact KW → KW ⊆ W_mod →
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW F_mod M A) ∧
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ Kμ) KW G_mod M A)) ∧
        (∀ x ∈ D_t ×ˢ Ω_chart α, g1ModEqOn W_mod (F_mod x) (G_mod x))) →
      ∃ (s : Finset ι),
        let Ω_cov : Set E := ⋃ α ∈ s, Ω_chart α
        IsOpen Ω_cov ∧ K_param ⊆ Ω_cov ∧
        f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op F_op ∧
        f4FamilyIsAnalytic m (D_t ×ˢ Ω_cov) W_op G_op ∧
        (∀ x ∈ D_t ×ˢ Ω_cov, f1ZEqOn W_op (F_op x) (G_op x)) ∧
        (∀ (Kt : Set ℂ) (KW : Set F1PhasePt),
          IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_op →
          (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (F_op x)) M A) ∧
          (∃ M A : ℝ, f1DropHasUniformGevrey (Kt ×ˢ K_param) KW (fun x => f1ToDrop m (G_op x)) M A)) ∧
        (∀ (d : ℤ) (N : ℕ) (p : (ℂ × E) × F1PhasePt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_op →
          let fL : (ℂ × E) × F1PhasePt → ℂ := fun z => F_op z.1 d z.2.1 z.2.2
          let fR : (ℂ × E) × F1PhasePt → ℂ := fun z => G_op z.1 d z.2.1 z.2.2
          h5JetEq N p fL fR ∧
          ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
            iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => F_mod p.1 r p.2.1 p.2.2)
          ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
        (∀ r : ℕ, AnalyticOnNhd ℂ (fun p : (ℂ × E) × G1ModPt => G_mod p.1 r p.2.1 p.2.2)
          ((D_t ×ˢ Ω_cov) ×ˢ W_mod)) ∧
        (∀ x ∈ D_t ×ˢ Ω_cov, g1ModEqOn W_mod (F_mod x) (G_mod x)) ∧
        (∀ (Kt : Set ℂ) (KW : Set G1ModPt),
          IsCompact Kt → Kt ⊆ D_t → IsCompact KW → KW ⊆ W_mod →
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW F_mod M A) ∧
          (∃ M A : ℝ, g1ModHasUniformGevrey (Kt ×ˢ K_param) KW G_mod M A)) ∧
        (∀ (r : ℕ) (N : ℕ) (p : (ℂ × E) × G1ModPt), p ∈ (D_t ×ˢ Ω_cov) ×ˢ W_mod →
          let fL : (ℂ × E) × G1ModPt → ℂ := fun z => F_mod z.1 r z.2.1 z.2.2
          let fR : (ℂ × E) × G1ModPt → ℂ := fun z => G_mod z.1 r z.2.1 z.2.2
          h5JetEq N p fL fR ∧
          ∀ n ≤ N, iteratedFDeriv ℂ n fL p = iteratedFDeriv ℂ n fR p ∧
            iteratedFDeriv ℝ n fL p = iteratedFDeriv ℝ n fR p))

end ProjectiveTwistorEinsteinGerms.Cards

end
