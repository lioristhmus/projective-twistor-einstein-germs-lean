module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Analytic Tube Transport & Reverse Flow Helper (`T_f_6_tube_transport_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) factoring out
the commutator-ODE uniqueness, `f4IsAnalyticLocalOpMap` differentiation, skew-lift family
analyticity, arbitrary-endpoint tube transport engine (`f4NormalTransportZ`), and reverse
classical tube flow for Stage-1 modularity of Theorem F.6.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Stage-1 helper statement for Theorem F.6: commutator-ODE uniqueness, analytic local-op
differentiation, skew-lift family, arbitrary-endpoint tube transport, and reverse classical flow. -/
def T_f_6_tube_transport_v1 : Prop :=
  -- (1) Commutator-ODE uniqueness on `Metric.ball 0 R_a`:
  (∀ (R_a : ℝ) (W : Set F1PhasePt) (m : ℤ) (K Δ : ℂ → F1ZSym),
      0 < R_a →
      f4FamilyIsFormalAnalytic 1 (Metric.ball (0 : ℂ) R_a) W K →
      f4FamilyIsFormalAnalytic m (Metric.ball (0 : ℂ) R_a) W Δ →
      f1ZEqOn W (Δ 0) f1ZZero →
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W,
        HasDerivAt (fun τ => Δ τ d q.1 q.2) (f1ZComm 1 m (K a) (Δ a) d q.1 q.2) a) →
      ∀ a ∈ Metric.ball (0 : ℂ) R_a, f1ZEqOn W (Δ a) f1ZZero) ∧
  -- (2) Differentiation through `f4IsAnalyticLocalOpMap`:
  (∀ (D_src D_tgt : Set F1PhasePt) (φ0 : F1ZSym → F1ZSym) (E0 : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (D : Set ℂ) (m : ℤ) (P P' : ℂ → F1ZSym),
      f4IsAnalyticLocalOpMap D_src D_tgt φ0 E0 →
      f4FamilyIsAnalytic m D D_src P → f4FamilyIsAnalytic m D D_src P' →
      (∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_src, HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) →
      ∀ a ∈ D, ∀ d : ℤ, d ≤ m → ∀ q ∈ D_tgt,
        HasDerivAt (fun τ => φ0 (P τ) d q.1 q.2) (φ0 (P' a) d q.1 q.2) a) ∧
  -- (3) Skew-adjoint order-1 lift family:
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Ω : Set E) (U : Set F1PhasePt) (H : E → F1PhasePt → ℂ),
      IsOpen Ω → IsOpen U → f1IsConic U →
      AnalyticOnNhd ℂ (fun x : E × F1PhasePt => H x.1 x.2) (Ω ×ˢ U) →
      (∀ x ∈ Ω, f1IsHomog 1 U (H x)) →
      let B : E → F1ZSym := fun x => f1OfDrop 1 (f1SkewLift (H x))
      f4FamilyIsAnalytic 1 Ω U B ∧
      (∀ x ∈ Ω, ∀ q ∈ U, f1Principal 1 (B x) q = H x q) ∧
      (∀ x ∈ Ω, f1ZEqOn U (f1ZAdjoint 1 (B x)) (f1ZSmul (-1) (B x)))) ∧
  -- (4) Arbitrary-endpoint tube transport engine:
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1ZSym),
      f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, Φ t μ q ∈ U_src → Ψ t μ (Φ t μ q) = q) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2) →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, f1Principal 1 (B t μ) q = H t μ q) →
      let Q : ℤ → E → F1ZSym → ℂ → F1ZSym := fun m μ P t =>
        f4NormalTransportZ (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) m P t
      (∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℂ E']
        (m : ℤ) (Ω' : Set E') (τ : E' → ℂ) (g : E' → E) (W_tgt : Set F1PhasePt) (P : E → F1ZSym),
        IsOpen Ω' → AnalyticOnNhd ℂ τ Ω' → AnalyticOnNhd ℂ g Ω' →
        (∀ y ∈ Ω', τ y ∈ D_t ∧ g y ∈ Ω_μ) →
        IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
        (∀ y ∈ Ω', ∀ q ∈ W_tgt, Φ (τ y) (g y) q ∈ U_src) →
        f4FamilyIsAnalytic m Ω_μ U_src P →
        f4FamilyIsAnalytic m Ω' W_tgt (fun y : E' => Q m (g y) (P (g y)) (τ y))) ∧
      (∀ (m : ℤ) (t0 : ℂ) (μ0 : E) (W_tgt : Set F1PhasePt) (P : F1ZSym),
        t0 ∈ D_t → μ0 ∈ Ω_μ →
        IsOpen W_tgt → f1IsConic W_tgt → W_tgt ⊆ U_big →
        (∀ q ∈ W_tgt, Φ t0 μ0 q ∈ U_src) →
        f1ZIsAnalytic m U_src P →
        f1ZIsAnalytic m W_tgt (Q m μ0 P t0)) ∧
      (∀ (t0 : ℂ) (μ0 : E) (q0 : F1PhasePt),
        t0 ∈ D_t → μ0 ∈ Ω_μ → q0 ∈ U_big → Φ t0 μ0 q0 ∈ U_src →
        (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m U_src P →
          ∀ d : ℤ, Q m' μ0 P t0 d q0.1 q0.2 = Q m μ0 P t0 d q0.1 q0.2) ∧
        (∀ d : ℤ, Q 0 μ0 f1ZOne t0 d q0.1 q0.2 = f1ZOne d q0.1 q0.2) ∧
        (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic m U_src P2 →
          (∀ d : ℤ, Q m μ0 (f1ZAdd P1 P2) t0 d q0.1 q0.2 = f1ZAdd (Q m μ0 P1 t0) (Q m μ0 P2 t0) d q0.1 q0.2) ∧
          (∀ d : ℤ, Q m μ0 (f1ZSmul c P1) t0 d q0.1 q0.2 = f1ZSmul c (Q m μ0 P1 t0) d q0.1 q0.2)) ∧
        (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m U_src P1 → f1ZIsAnalytic n U_src P2 →
          ∀ d : ℤ, Q (m + n) μ0 (f1ZProd m n P1 P2) t0 d q0.1 q0.2 =
            f1ZProd m n (Q m μ0 P1 t0) (Q n μ0 P2 t0) d q0.1 q0.2) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
          (∀ τ ∈ D_t, f1ZEqOn U_big (f1ZAdjoint 1 (B τ μ0)) (f1ZSmul (-1) (B τ μ0))) →
          ∀ d : ℤ, Q m μ0 (f1ZAdjoint m P) t0 d q0.1 q0.2 = f1ZAdjoint m (Q m μ0 P t0) d q0.1 q0.2) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
          f1Principal m (Q m μ0 P t0) q0 = f4ClassicalPullback (Φ t0 μ0) (f1Principal m P) q0) ∧
        (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U_src P →
          ∀ d : ℤ, d ≤ m →
            HasDerivAt (fun τ => Q m μ0 P τ d q0.1 q0.2)
              (f1ZComm 1 m (B t0 μ0) (Q m μ0 P t0) d q0.1 q0.2) t0))) ∧
  -- (5) Reverse classical tube flow on the star-shaped tube around `[0, a0]`:
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (R_a : ℝ) (Ω_μ : Set E) (O_big O_src_big O_src O_mid O_tgt U_src_rev : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt) (a0 : ℂ),
      f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ O_src_big O_mid O_big H Φ Ψ →
      f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ O_src O_tgt O_big H Φ Ψ →
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ O_src, Ψ a μ z ∈ O_mid) →
      IsOpen U_src_rev → f1IsConic U_src_rev → U_src_rev ⊆ O_mid →
      (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src_rev, Φ a μ z ∈ O_src) →
      a0 ∈ Metric.ball (0 : ℂ) R_a →
      let δ_a : ℝ := (R_a - ‖a0‖) / 4
      let D_s : Set ℂ := {s : ℂ | ∃ σ ∈ Set.Icc (0 : ℝ) 1, ‖s - (σ : ℂ) * a0‖ < (R_a - ‖a0‖) / 2}
      let H_rev : ℂ → (ℂ × E) → F1PhasePt → ℂ := fun s x q => -(H (x.1 - s) x.2 q)
      let Φ_rev : ℂ → (ℂ × E) → F1PhasePt → F1PhasePt := fun s x q =>
        f4RevPhi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s q
      let Ψ_rev : ℂ → (ℂ × E) → F1PhasePt → F1PhasePt := fun s x z =>
        f4RevPsi (fun τ => Φ τ x.2) (fun τ => Ψ τ x.2) x.1 s z
      f4IsClassicalTubeFlow D_s (Metric.ball a0 δ_a ×ˢ Ω_μ) U_src_rev ∅ O_mid H_rev Φ_rev Ψ_rev ∧
      (∀ s ∈ D_s, ∀ x ∈ Metric.ball a0 δ_a ×ˢ Ω_μ, ∀ q ∈ O_mid,
        Φ_rev s x q ∈ U_src_rev → Ψ_rev s x (Φ_rev s x q) = q)) ∧
  -- (6) Difference-quotient family analyticity on `Metric.ball a0 (r / 2)`:
  (∀ (a0 : ℂ) (r : ℝ) (U : Set F1PhasePt) (m : ℤ) (P P' : ℂ → F1ZSym),
      0 < r →
      f4FamilyIsAnalytic m (Metric.ball a0 r) U P →
      f4FamilyIsAnalytic m (Metric.ball a0 r) U P' →
      (∀ a ∈ Metric.ball a0 r, ∀ d : ℤ, d ≤ m → ∀ q ∈ U,
        HasDerivAt (fun τ => P τ d q.1 q.2) (P' a d q.1 q.2) a) →
      let G : ℂ → F1ZSym := fun a d y p =>
        if a = a0 then P' a0 d y p else (a - a0)⁻¹ * (P a d y p - P a0 d y p)
      f4FamilyIsAnalytic m (Metric.ball a0 (r / 2)) U G ∧
      (∀ a ∈ Metric.ball a0 (r / 2), f1ZEqOn U (f1ZSub (P a) (P a0)) (f1ZSmul (a - a0) (G a)))) ∧
  -- (7) Joint holomorphy of `f4NormalTransportZ` on the relative open domain `Ω_rel`:
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ) (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1ZSym) (m : ℤ) (P : E → F1ZSym),
      f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ →
      f4FamilyIsFormalAnalytic 1 (D_t ×ˢ Ω_μ) U_big (fun x : ℂ × E => B x.1 x.2) →
      f4FamilyIsFormalAnalytic m Ω_μ U_src P →
      let Ω_rel : Set (ℂ × E × F1PhasePt) := {x | x.1 ∈ D_t ∧ x.2.1 ∈ Ω_μ ∧ x.2.2 ∈ U_big ∧ Φ x.1 x.2.1 x.2.2 ∈ U_src}
      IsOpen Ω_rel ∧
      ∀ d : ℤ, AnalyticOnNhd ℂ
        (fun x : ℂ × E × F1PhasePt =>
          f4NormalTransportZ (fun τ => B τ x.2.1) (fun τ => Φ τ x.2.1) (fun τ => Ψ τ x.2.1)
            m (P x.2.1) x.1 d x.2.2.1 x.2.2.2) Ω_rel)

end ProjectiveTwistorEinsteinGerms.Cards
