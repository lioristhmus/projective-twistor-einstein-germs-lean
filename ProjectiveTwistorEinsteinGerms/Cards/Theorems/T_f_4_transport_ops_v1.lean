module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Theorem F.4 Analytic Transport Operator Properties (`T_f_4_transport_ops_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
Clauses `(6a)–(6c)` of Theorem F.4 (sheaf locality, joint holomorphy and uniform Gevrey-1 bounds,
evolution ODE, principal symbol `T_t`, filtration consistency, linearity, multiplicativity, and
formal-adjoint preservation).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Clauses `(6a)–(6c)` of Theorem F.4: analytic transport construction, holomorphy/Gevrey-1 bounds,
ODE, principal symbol, and `*`-algebra homomorphism laws. -/
def T_f_4_transport_ops_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1ZSym),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) →
      let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
        f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
      -- (6a) Sheaf locality: depends only on the germ of P at the classical endpoint Φ t μ q.
      (∀ (m : ℤ) (t : ℂ) (μ : E) (P P' : F1ZSym) (W : Set F1PhasePt) (q : F1PhasePt),
        t ∈ D_t → μ ∈ Ω_μ → IsOpen W → W ⊆ U_src → q ∈ U_tgt → Φ t μ q ∈ W →
        f1ZIsAnalytic m W P → f1ZIsAnalytic m W P' → f1ZEqOn W P P' →
        ∀ d : ℤ, Q m μ P t d q.1 q.2 = Q m μ P' t d q.1 q.2) ∧
      -- (6b) Joint holomorphy, uniform Gevrey-1 bounds, initial value, evolution ODE, principal symbol.
      (∀ (m : ℤ) (P : E → F1ZSym),
        f4FamilyIsAnalytic m Ω_μ U_src P →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω_μ) U_tgt (fun x : ℂ × E => Q m x.2 (P x.2) x.1) ∧
        (∀ μ ∈ Ω_μ, U_tgt ⊆ U_src → f1ZEqOn U_tgt (Q m μ (P μ) 0) (P μ)) ∧
        (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_tgt,
          f1Principal m (Q m μ (P μ) t) q = f4ClassicalPullback (Φ t μ) (f1Principal m (P μ)) q) ∧
        (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ d : ℤ, d ≤ m → ∀ q ∈ U_tgt,
          HasDerivAt (fun τ => Q m μ (P μ) τ d q.1 q.2)
            (f1ZComm 1 m (B t μ) (Q m μ (P μ) t) d q.1 q.2) t)) ∧
      -- (6c) Filtration consistency, linearity, multiplicativity, and adjoint preservation.
      (∀ (m m' : ℤ) (t : ℂ) (μ : E) (P : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → m ≤ m' → f1ZIsAnalytic m U_src P →
        f1ZEqOn U_tgt (Q m' μ P t) (Q m μ P t)) ∧
      (∀ (t : ℂ) (μ : E), t ∈ D_t → μ ∈ Ω_μ → f1ZEqOn U_tgt (Q 0 μ f1ZOne t) f1ZOne) ∧
      (∀ (m : ℤ) (t : ℂ) (μ : E) (c : ℂ) (P1 P2 : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic m U_src P2 →
        f1ZEqOn U_tgt (Q m μ (f1ZAdd P1 P2) t) (f1ZAdd (Q m μ P1 t) (Q m μ P2 t)) ∧
        f1ZEqOn U_tgt (Q m μ (f1ZSmul c P1) t) (f1ZSmul c (Q m μ P1 t))) ∧
      (∀ (m n : ℤ) (t : ℂ) (μ : E) (P1 P2 : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic n U_src P2 →
        f1ZEqOn U_tgt (Q (m + n) μ (f1ZProd m n P1 P2) t)
          (f1ZProd m n (Q m μ P1 t) (Q n μ P2 t))) ∧
      (∀ (m : ℤ) (t : ℂ) (μ : E) (P : F1ZSym),
        t ∈ D_t → μ ∈ Ω_μ → f1ZIsAnalytic m U_src P →
        (∀ τ ∈ D_t, f1ZEqOn U_big (f1ZAdjoint 1 (B τ μ)) (f1ZSmul (-1) (B τ μ))) →
        f1ZEqOn U_tgt (Q m μ (f1ZAdjoint m P) t) (f1ZAdjoint m (Q m μ P t)))

end ProjectiveTwistorEinsteinGerms.Cards
