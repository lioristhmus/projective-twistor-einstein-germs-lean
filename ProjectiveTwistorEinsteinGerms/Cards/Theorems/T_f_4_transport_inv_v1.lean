module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Theorem F.4 Analytic Transport Uniqueness, Inverse, and Witness (`T_f_4_transport_inv_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
Clauses `(6d)`, `(6e)`, and `(6f)` of Theorem F.4 (drop-recursive uniqueness, two-sided
reverse-evolution inverse, and concrete nontrivial witness).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Clauses `(6d)–(6f)` of Theorem F.4: drop-recursive uniqueness, reverse-evolution two-sided
inverse, and concrete nontrivial witness. -/
def T_f_4_transport_inv_v1 : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1ZSym),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) →
      let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
        f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
      -- (6d) Drop-recursive uniqueness of solutions on the tube.
      (∀ (m : ℤ) (μ : E) (P : F1ZSym) (A : ℂ → F1ZSym),
        μ ∈ Ω_μ → f1ZIsAnalytic m U_src P →
        f4FamilyIsFormalAnalytic m D_t U_big A →
        f1ZEqOn U_src (A 0) P →
        (∀ t ∈ D_t, ∀ d : ℤ, d ≤ m → ∀ q ∈ U_big,
          HasDerivAt (fun τ => A τ d q.1 q.2) (f1ZComm 1 m (B t μ) (A t) d q.1 q.2) t) →
        ∀ t ∈ D_t, f1ZEqOn U_tgt (A t) (Q m μ P t)) ∧
      -- (6e) Reverse-evolution two-sided inverse.
      (∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev : Set F1PhasePt) (P : F1ZSym),
        t0 ∈ D_t → μ ∈ Ω_μ →
        IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
        (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
        f1ZIsAnalytic m U_src P →
        f1ZEqOn U_rev
          (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
            (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            (f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
            m (Q m μ P t0) t0)
          P) ∧
      (∀ (m : ℤ) (t0 : ℂ) (μ : E) (U_rev U_inv : Set F1PhasePt) (P : F1ZSym),
        t0 ∈ D_t → μ ∈ Ω_μ →
        IsOpen U_rev → f1IsConic U_rev → U_rev ⊆ U_src →
        IsOpen U_inv → f1IsConic U_inv → U_inv ⊆ U_tgt →
        (∀ q ∈ U_rev, Ψ t0 μ q ∈ U_tgt) →
        (∀ q ∈ U_inv, Φ t0 μ q ∈ U_rev) →
        f1ZIsAnalytic m U_tgt P →
        f1ZEqOn U_inv
          (Q m μ
            (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ))
              (f4RevPhi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
              (f4RevPsi (fun τ => Φ τ μ) (fun τ => Ψ τ μ) t0)
              m P t0)
            t0)
          P)) ∧
  -- (6f) Non-vacuity witness for Theorem F.4.
  (∃ (D_t : Set ℂ) (Ω_μ : Set ℂ) (U : Set F1PhasePt)
      (H : ℂ → ℂ → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → ℂ → F1PhasePt → F1PhasePt)
      (B : ℂ → ℂ → F1ZSym),
      f4IsClassicalTubeFlow D_t Ω_μ U U U H Φ Ψ ∧
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => B x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U, f1Principal 1 (B t μ) q = H t μ q) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ))) ∧
      (1 : ℂ) ∈ D_t ∧ (1 : ℂ) ∈ Ω_μ ∧
      ∃ q ∈ U,
        f4NormalTransportZ (fun τ => B τ 1) (fun τ => Φ τ 1) (fun τ => Ψ τ 1)
          0 (f1ZCoordY 0) 1 0 q.1 q.2 ≠ q.1 0 ∧
        f4NormalTransportZ (fun τ => B τ 1) (fun τ => Φ τ 1) (fun τ => Ψ τ 1)
          0 (f1ZCoordY 0) 1 (-2) q.1 q.2 ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards
