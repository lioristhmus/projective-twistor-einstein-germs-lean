module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Proposition H.3 Parameter-Dependent Triple Associator via `D(t) D(0)^{-1}`
(`T_h_3_parameter_triple_associator_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
the parameter-dependent triple associator integration and uniqueness bridge for Proposition H.3
and bounded families (the v1.1 manuscript L4105–4117, L4685–4689):

1. **Literal inverse-edge actual generator `B_{ki} = -φ_{ki}(B_{ik})`** (`eq:gg-op-analytic-inverse-generator`):
   derives joint analyticity, skewness, moving-input Leibniz rule, and fixed-input ODE for any
   moving two-sided inverse `φ_{ki}` of a moving edge `φ_{ik}` with generator `B_{ik}`.
2. **Relative triple associator integration via `D(t) D(0)^{-1}` when `C(0)` has principal
   symbol `1` (not necessarily `C(0) = 1`)**:
   for `D(t) = φ_{ij}(t) φ_{jk}(t) φ_{ik}(t)^{-1}`, constructs the order-`-1` skew triple
   generator `R(t) = B_{ij} + φ_{ij}(B_{jk}) - D(t)(B_{ik})`, integrates `V' = R V`, `V(0) = 1`
   via Lemma F.5 (`f4NegUnitZ`) so `V(t)` implements `D(t) D(0)^{-1}` and `C_{evol}(t) = V(t) C(0)`
   implements `D(t)` (with joint holomorphy, compact-uniform Gevrey-1 bounds, and unitarity),
   and identifies `V(t) C(0) = C_{sup}(t)` on any common shrunk overlap via `T_f_8` uniqueness
   (transferring joint holomorphy and compact-uniform Gevrey-1 bounds to `C_{sup}`).
3. **Direct sheaf-local `T_f_8` Clause (7) comparison for bounded families on a common triple parent**:
   constructs `C_{F8}(μ) = f1EulerInnerUnit (f4CoordDiff D μ)` directly from sheaf-locality and
   jointly analytic coordinate images, identifies any fiberwise normalized unitary `C_{old}(μ)`
   sharing the three coordinate actions on a common shrunk overlap `W'`, and transfers joint
   holomorphy, compact-uniform Gevrey-1 bounds, and finite parameter jets (`f4ParamJet`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Parameter-dependent triple associator via `D(t) D(0)^{-1}`, reverse-edge generator law,
`T_f_8` uniqueness identification `V(t) C(0) = C(t)`, and direct bounded-family sheaf-local
`T_f_8` Clause (7) comparison (manuscript L4105–4117, L4685–4689). -/
def T_h_3_parameter_triple_associator_v1 : Prop :=
  -- (1) Actual generator B_{ki} = -φ_{ki}(B_{ik}) of a moving two-sided inverse edge φ_{ki}
  --     (eq:gg-op-analytic-inverse-generator) with moving-input Leibniz rule.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t : Set ℂ) (Ω : Set E) (W_in W_in_mid W_k_big W_k : Set F1PhasePt)
      (φ_ik φ_ki : ℂ → E → F1ZSym → F1ZSym)
      (E_ik E_ki : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (B_ik : ℂ → E → F1ZSym),
      IsOpen D_t → IsOpen Ω →
      IsOpen W_in → f1IsConic W_in → W_in ⊆ f1ConicSector →
      IsOpen W_in_mid → f1IsConic W_in_mid → W_in_mid ⊆ W_in →
      IsOpen W_k_big → f1IsConic W_k_big → W_k_big ⊆ f1ConicSector →
      IsOpen W_k → f1IsConic W_k → W_k ⊆ W_k_big →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1IsLocalOpMap W_in W_k_big (φ_ki t μ) (E_ki t μ) ∧
        f1IsLocalOpMap W_in_mid W_k (φ_ki t μ) (E_ki t μ) ∧
        f1IsLocalOpMap W_k_big W_in_mid (φ_ik t μ) (E_ik t μ) ∧
        (∀ m P, f1ZIsAnalytic m W_in P → f1ZEqOn W_in_mid (φ_ik t μ (φ_ki t μ P)) P) ∧
        (∀ m X, f1ZIsAnalytic m W_k_big X → f1ZEqOn W_k (φ_ki t μ (φ_ik t μ X)) X)) →
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in P →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k_big (fun x => φ_ki x.1 x.2 (P x))) →
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in_mid P →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k (fun x => φ_ki x.1 x.2 (P x))) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_in_mid (fun x : ℂ × E => B_ik x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_in_mid (f1ZAdjoint 1 (B_ik t μ)) (f1ZSmul (-1) (B_ik t μ))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (X : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k_big X →
        let X' : ℂ → F1ZSym := fun t d y p => deriv (fun u => X u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_in_mid, ∀ d : ℤ,
          HasDerivAt (fun u => φ_ik u μ (X u) d q.1 q.2)
            (f1ZComm 1 m (B_ik t μ) (φ_ik t μ (X t)) d q.1 q.2 + φ_ik t μ (X' t) d q.1 q.2) t) →
      let B_ki : ℂ → E → F1ZSym := fun t μ => f4ReverseGen (φ_ki t μ) (B_ik t μ)
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_k (fun x : ℂ × E => B_ki x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_k (f1ZAdjoint 1 (B_ki t μ)) (f1ZSmul (-1) (B_ki t μ))) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_in P →
        let P' : ℂ → F1ZSym := fun t d y p => deriv (fun u => P u d y p) t
        f4FamilyIsAnalytic m D_t W_k (fun t => φ_ki t μ (P t)) ∧
        ∀ t ∈ D_t, ∀ q ∈ W_k, ∀ d : ℤ,
          HasDerivAt (fun u => φ_ki u μ (P u) d q.1 q.2)
            (f1ZComm 1 m (B_ki t μ) (φ_ki t μ (P t)) d q.1 q.2 + φ_ki t μ (P' t) d q.1 q.2) t) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
        f4FamilyIsAnalytic m D_t W_k (fun t => φ_ki t μ P) ∧
        ∀ t ∈ D_t, ∀ q ∈ W_k, ∀ d : ℤ,
          HasDerivAt (fun u => φ_ki u μ P d q.1 q.2)
            (f1ZComm 1 m (B_ki t μ) (φ_ki t μ P) d q.1 q.2) t)) ∧
  -- (2) Relative triple associator integration via D(t) D(0)^{-1} for nontrivial C_0(μ)
  --     (principal symbol 1, NOT requiring C_0 = 1) + identification V(t) C_0 = C_sup(t) via T_f_8.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (R_t : ℝ) (Ω : Set E) (W_in W_k W_j W_out : Set F1PhasePt)
      (Φ_ij Φ_jk Φ_ki : ℂ → E → F1PhasePt → F1PhasePt)
      (φ_ij φ_jk φ_ki : ℂ → E → F1ZSym → F1ZSym)
      (B_ij B_jk B_ik : ℂ → E → F1ZSym)
      (C_0 : E → F1ZSym),
      let D_t : Set ℂ := Metric.ball (0 : ℂ) R_t
      let D : ℂ → E → F1ZSym → F1ZSym := fun t μ => f4TripleAuto (φ_ij t μ) (φ_jk t μ) (φ_ki t μ)
      let R : ℂ → E → F1ZSym := fun t μ =>
        f4TripleGen (φ_ij t μ) (φ_jk t μ) (φ_ki t μ) (B_ij t μ) (B_jk t μ) (B_ik t μ)
      let V : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
      let C_evol : ℂ → E → F1ZSym := fun t μ => f1ZProd 0 0 (V t μ) (C_0 μ)
      0 < R_t → IsOpen Ω →
      IsOpen W_in → f1IsConic W_in → W_in ⊆ f1ConicSector →
      IsOpen W_k → f1IsConic W_k → W_k ⊆ f1ConicSector →
      IsOpen W_j → f1IsConic W_j → W_j ⊆ f1ConicSector →
      IsOpen W_out → f1IsConic W_out → W_out ⊆ W_in →
      -- Classical contact maps forming the identity cocycle on W_out
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        MapsTo (Φ_ij t μ) W_out W_j ∧ MapsTo (Φ_jk t μ) W_j W_k ∧ MapsTo (Φ_ki t μ) W_k W_in ∧
        ∀ q ∈ W_out, Φ_ki t μ (Φ_jk t μ (Φ_ij t μ q)) = q) →
      -- Local algebra morphisms and joint family preservation
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1IsLocalOpMap W_j W_out (φ_ij t μ) (fun f q => f (Φ_ij t μ q)) ∧
        f1IsLocalOpMap W_k W_j (φ_jk t μ) (fun f q => f (Φ_jk t μ q)) ∧
        f1IsLocalOpMap W_in W_k (φ_ki t μ) (fun f q => f (Φ_ki t μ q))) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_j Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_out (fun x => φ_ij x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_j (fun x => φ_jk x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_in Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) W_k (fun x => φ_ki x.1 x.2 (Q x))) →
      -- Skew order-1 generators and Leibniz / ODE laws
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => B_ij x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_j (fun x : ℂ × E => B_jk x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) W_in (fun x : ℂ × E => B_ik x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1ZEqOn W_out (f1ZAdjoint 1 (B_ij t μ)) (f1ZSmul (-1) (B_ij t μ)) ∧
        f1ZEqOn W_j (f1ZAdjoint 1 (B_jk t μ)) (f1ZSmul (-1) (B_jk t μ)) ∧
        f1ZEqOn W_in (f1ZAdjoint 1 (B_ik t μ)) (f1ZSmul (-1) (B_ik t μ))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_j Q →
        let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_out, ∀ d : ℤ,
          HasDerivAt (fun u => φ_ij u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (B_ij t μ) (φ_ij t μ (Q t)) d q.1 q.2 + φ_ij t μ (Q' t) d q.1 q.2) t) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t W_k Q →
        let Q' : ℂ → F1ZSym := fun t d y p => deriv (fun u => Q u d y p) t
        ∀ t ∈ D_t, ∀ q ∈ W_j, ∀ d : ℤ,
          HasDerivAt (fun u => φ_jk u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (B_jk t μ) (φ_jk t μ (Q t)) d q.1 q.2 + φ_jk t μ (Q' t) d q.1 q.2) t) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
        ∀ t ∈ D_t, ∀ q ∈ W_k, ∀ d : ℤ,
          HasDerivAt (fun u => φ_ki u μ P d q.1 q.2)
            (f1ZComm 1 m (f4ReverseGen (φ_ki t μ) (B_ik t μ)) (φ_ki t μ P) d q.1 q.2) t) →
      -- Initial normalized unitary associator C_0(μ) at t = 0 (σ_0(C_0) = 1, C_0 ≠ 1 allowed!)
      f4FamilyIsAnalytic 0 Ω W_in C_0 →
      f4FamilyIsAnalytic 0 Ω W_in (fun μ => f1ZAdjoint 0 (C_0 μ)) →
      (∀ μ ∈ Ω,
        f1FirstUnitClass W_in (C_0 μ) ∧
        f1ZEqOn W_in (f1ZProd 0 0 (f1ZAdjoint 0 (C_0 μ)) (C_0 μ)) f1ZOne ∧
        f1ZEqOn W_in (f1ZProd 0 0 (C_0 μ) (f1ZAdjoint 0 (C_0 μ))) f1ZOne ∧
        ∀ m P, f1ZIsAnalytic m W_in P →
          f1ZEqOn W_out (D 0 μ P)
            (f1ZProd m 0 (f1ZProd 0 m (C_0 μ) P) (f1ZAdjoint 0 (C_0 μ)))) →
      -- (2a) Triple generator R has order ≤ -1, is skew-adjoint, and drives D(t)
      f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω) W_out (fun x : ℂ × E => R x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W_out (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m W_in P →
        ∀ t ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ W_out,
          HasDerivAt (fun τ => D τ μ P d q.1 q.2)
            (f1ZComm (-1) m (R t μ) (D t μ P) d q.1 q.2) t) ∧
      -- (2b) Relative unitary V(t, μ) with V(0) = 1 implementing D(t) D(0)^{-1}
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => V x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (V x.1 x.2)) ∧
      (∀ μ ∈ Ω, f1ZEqOn W_out (V 0 μ) f1ZOne) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1FirstUnitClass W_out (V t μ) ∧
        f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (V t μ)) (V t μ)) f1ZOne ∧
        f1ZEqOn W_out (f1ZProd 0 0 (V t μ) (f1ZAdjoint 0 (V t μ))) f1ZOne ∧
        (∀ d : ℤ, d ≤ 0 → ∀ q ∈ W_out,
          HasDerivAt (fun τ => V τ μ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (V t μ) d q.1 q.2) t) ∧
        ∀ m P, f1ZIsAnalytic m W_in P →
          f1ZEqOn W_out
            (D t μ (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (C_0 μ)) P) (C_0 μ)))
            (f1ZProd m 0 (f1ZProd 0 m (V t μ) P) (f1ZAdjoint 0 (V t μ)))) ∧
      -- (2c) Full associator C_evol = V(t) C_0(μ): jointly analytic, unitary, implements D(t)
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => C_evol x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W_out (fun x : ℂ × E => f1ZAdjoint 0 (C_evol x.1 x.2)) ∧
      (∀ μ ∈ Ω, f1ZEqOn W_out (C_evol 0 μ) (C_0 μ)) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω,
        f1FirstUnitClass W_out (C_evol t μ) ∧
        f1ZEqOn W_out (f1ZProd 0 0 (f1ZAdjoint 0 (C_evol t μ)) (C_evol t μ)) f1ZOne ∧
        f1ZEqOn W_out (f1ZProd 0 0 (C_evol t μ) (f1ZAdjoint 0 (C_evol t μ))) f1ZOne ∧
        ∀ m Q, f1ZIsAnalytic m W_in Q →
          f1ZEqOn W_out (D t μ Q)
            (f1ZProd m 0 (f1ZProd 0 m (C_evol t μ) Q) (f1ZAdjoint 0 (C_evol t μ)))) ∧
      -- (2d) Identification V(t) C_0 = C_sup(t) on any shrunk conic overlap W' ⊆ W_out via T_f_8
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
        (∀ t ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn W' (C_sup t μ) (C_evol t μ)) ∧
        f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => C_sup x.1 x.2) ∧
        f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) W' (fun x : ℂ × E => f1ZAdjoint 0 (C_sup x.1 x.2)))) ∧
  -- (3) Direct bounded-family sheaf-local T_f_8 Clause (7) comparison & uniqueness on common
  --     shrunk triple overlap W' ⊆ W, transferring joint analyticity, Gevrey bounds, and finite jets.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Ω : Set E) (W : Set F1PhasePt) (D : E → F1ZSym → F1ZSym),
      IsOpen Ω → IsOpen W → f1IsConic W → W ⊆ f1ConicSector →
      (∀ μ ∈ Ω, ∀ V : Set F1PhasePt, V ⊆ W → IsOpen V → f1IsConic V →
        f1IsLocalOpMap V V (D μ) id) →
      (∀ i : Fin 3, f4FamilyIsAnalytic 0 Ω W (fun μ => D μ (f1ZCoordY i))) →
      let C_F8 : E → F1ZSym := fun μ => f1EulerInnerUnit (f4CoordDiff D μ)
      f4FamilyIsAnalytic 0 Ω W C_F8 ∧
      f4FamilyIsAnalytic 0 Ω W (fun μ => f1ZAdjoint 0 (C_F8 μ)) ∧
      (∀ μ ∈ Ω,
        f1FirstUnitClass W (C_F8 μ) ∧
        f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (C_F8 μ)) (C_F8 μ)) f1ZOne ∧
        f1ZEqOn W (f1ZProd 0 0 (C_F8 μ) (f1ZAdjoint 0 (C_F8 μ))) f1ZOne ∧
        ∀ m A, f1ZIsAnalytic m W A →
          f1ZEqOn W (D μ A)
            (f1ZProd m 0 (f1ZProd 0 m (C_F8 μ) A) (f1ZAdjoint 0 (C_F8 μ)))) ∧
      ∀ (W' : Set F1PhasePt) (C_old : E → F1ZSym),
        IsOpen W' → f1IsConic W' → W' ⊆ W →
        (∀ μ ∈ Ω,
          f1ZIsAnalytic 0 W' (C_old μ) ∧
          f1FirstUnitClass W' (C_old μ) ∧
          f1ZEqOn W' (f1ZProd 0 0 (f1ZAdjoint 0 (C_old μ)) (C_old μ)) f1ZOne ∧
          f1ZEqOn W' (f1ZProd 0 0 (C_old μ) (f1ZAdjoint 0 (C_old μ))) f1ZOne ∧
          ∀ i : Fin 3,
            f1ZEqOn W' (D μ (f1ZCoordY i))
              (f1ZProd 0 0 (f1ZProd 0 0 (C_old μ) (f1ZCoordY i)) (f1ZAdjoint 0 (C_old μ)))) →
        (∀ μ ∈ Ω, f1ZEqOn W' (C_old μ) (C_F8 μ)) ∧
        f4FamilyIsAnalytic 0 Ω W' C_old ∧
        f4FamilyIsAnalytic 0 Ω W' (fun μ => f1ZAdjoint 0 (C_old μ)) ∧
        ∀ (N : ℕ) (a0 : ℂ) (r_a : ℝ) (γ : ℂ → E),
          0 < r_a → AnalyticOnNhd ℂ γ (Metric.ball a0 r_a) →
          (∀ a ∈ Metric.ball a0 r_a, γ a ∈ Ω) →
          f1JetEqOn N W'
            (f4ParamJet N a0 (fun a => C_old (γ a)))
            (f4JetEulerInnerUnit N (fun i => f4ParamJet N a0 (fun a => f4CoordDiff D (γ a) i))))

end ProjectiveTwistorEinsteinGerms.Cards

end
