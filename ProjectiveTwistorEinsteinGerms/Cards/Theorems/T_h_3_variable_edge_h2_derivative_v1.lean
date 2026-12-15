module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

/-!
# Proposition H.3 Variable-Edge H.2 Derivative & `+ L_i(B_{ij})` Commutator Equation
(`T_h_3_variable_edge_h2_derivative_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) closing the
parameter-dependent / variable-algebroid H.2–H.3 derivative bridge (the v1.1 manuscript
L4632–4639, L4685–4689):

1. **Coefficientwise time derivative of a normalized unitary family `P(s, μ)`**:
   top coefficient `≡ 1` gives filtration drop to `F_{-1}`, explicit Cauchy + drop-shift Gevrey-1
   bound `(2 M A / δ, 2 A)` on any `δ`-buffered compact time set, global joint analyticity
   `f4FamilyIsAnalytic (-1)` on `D_t ×ˢ Ω`, and unitary derivative law `P' P^* + P (P')^* = 0`.
2. **Actual time-derivative generator `B_{ij} = P' P^* + Ad(P) A^k` of a moving edge
   `φ_s = Ad(P_s) k_s`** (feeding Clause 1 + `A^k` into `T_h_2` Part 4b):
   joint `f4FamilyIsAnalytic 1`, skew-adjointness, principal symbol agreement with `A^k`,
   moving-input family preservation, moving-input Leibniz rule
   `∂_s (φ_s(Q_s)) = [B_{ij}, φ_s(Q_s)] + φ_s(Q'_s)`, and fixed-input equation
   `∂_s (φ_s(Q)) = [B_{ij}, φ_s(Q)]`.
3. **Sheaf-local moving-edge instantiation**:
   constructs `P` and `B_{ij}` directly via `T_f_8` Clause (7) from a moving sheaf-local edge
   `φ` with jointly analytic coordinate images and a moving reference quantization `(k, kInv)`.
4. **Variable-edge flattened commutator equation on the evaluation window**:
   for `ψ_a = L_i(a) ∘ φ_a ∘ K_j(a)` and `B^{flat} = B_i - ψ_a(B_j) + L_i(B_{ij})`, establishes
   joint analyticity, skew-adjointness, principal symbol & tangency (`h3IsTangentSkewOp`),
   reverse-clock derivative, fixed-input commutator equation `∂_a(ψ_a P) = [B^{flat}, ψ_a P]`,
   and moving-input Leibniz rule `∂_a(ψ_a(P_a)) = [B^{flat}, ψ_a(P_a)] + ψ_a(P'_a)`.
5. **Composition of moving-input Leibniz quantizers**:
   `k_1(s) ∘ k_2(s)` has skew order-1 generator `A_1(s) + k_1(s)(A_2(s))` and satisfies the
   moving-input Leibniz rule.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Variable-edge H.2 derivative, actual moving-edge generator `B_{ij}`, sheaf-local moving-edge
instantiation, variable-edge `+ L_i(B_{ij})` commutator equation, and moving quantizer composition
for Proposition H.3 (manuscript L4632–4639, L4685–4689). -/
def T_h_3_variable_edge_h2_derivative_v1 : Prop :=
  -- (1) Coefficientwise time derivative of a holomorphic normalized unitary family P(s, μ):
  --     explicit Cauchy + drop-shift Gevrey bound (2*M*A/δ, 2*A), global f4FamilyIsAnalytic (-1),
  --     and unitary derivative identity P' P^* + P (P')^* = 0.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t : Set ℂ) (Ω : Set E) (U : Set F1PhasePt) (P : ℂ → E → F1ZSym),
      IsOpen D_t → IsOpen Ω →
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) U (fun x : ℂ × E => P x.1 x.2) →
      (∀ s ∈ D_t, ∀ μ ∈ Ω, f1FirstUnitClass U (P s μ)) →
      let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
      (∀ (S_t : Set ℂ) (S_μ : Set E) (K : Set F1PhasePt) (δ M A : ℝ),
        0 < δ → S_t ⊆ D_t → S_μ ⊆ Ω → K ⊆ U →
        (∀ s ∈ S_t, Metric.closedBall s δ ⊆ D_t) →
        f1DropHasUniformGevrey ({z : ℂ | ∃ s ∈ S_t, z ∈ Metric.closedBall s δ} ×ˢ S_μ) K
          (fun x : ℂ × E => f1ToDrop 0 (P x.1 x.2)) M A →
        f1DropHasUniformGevrey (S_t ×ˢ S_μ) K
          (fun x : ℂ × E => f1ToDrop (-1) (P' x.1 x.2)) (2 * M * A / δ) (2 * A)) ∧
      f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω) U (fun x : ℂ × E => P' x.1 x.2) ∧
      (∀ s ∈ D_t, ∀ μ ∈ Ω, ∀ d : ℤ, ∀ q ∈ U,
        HasDerivAt (fun u => P u μ d q.1 q.2) (P' s μ d q.1 q.2) s) ∧
      ((∀ s ∈ D_t, ∀ μ ∈ Ω,
          f1ZEqOn U (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P s μ))) f1ZOne) →
        ∀ s ∈ D_t, ∀ μ ∈ Ω,
          f1ZEqOn U
            (f1ZAdd (f1ZProd 0 0 (P' s μ) (f1ZAdjoint 0 (P s μ)))
              (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P' s μ))))
            f1ZZero)) ∧
  -- (2) Actual time-derivative generator B_φ = P' P^* + Ad(P) A^k of a moving edge φ_s = Ad(P_s) k_s
  --     on a common inner cone Uinv, including moving-input Leibniz rule and fixed-input ODE.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t : Set ℂ) (Ω : Set E) (Urev Uinv : Set F1PhasePt)
      (k φ : ℂ → E → F1ZSym → F1ZSym)
      (E_cl : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Ak P : ℂ → E → F1ZSym),
      IsOpen D_t → IsOpen Ω →
      IsOpen Urev → f1IsConic Urev → Urev ⊆ f1ConicSector →
      IsOpen Uinv → f1IsConic Uinv → Uinv ⊆ f1ConicSector →
      (∀ s ∈ D_t, ∀ μ ∈ Ω, f1IsLocalOpMap Urev Uinv (k s μ) (E_cl s μ)) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => k x.1 x.2 (Q x))) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Ak x.1 x.2) →
      (∀ s ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn Uinv (f1ZAdjoint 1 (Ak s μ)) (f1ZSmul (-1) (Ak s μ))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
        let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
        ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
          HasDerivAt (fun u => k u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (Ak s μ) (k s μ (Q s)) d q.1 q.2 + k s μ (Q' s) d q.1 q.2) s) →
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => P x.1 x.2) →
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => f1ZAdjoint 0 (P x.1 x.2)) →
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1FirstUnitClass Uinv (P s μ) ∧
        f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P s μ)) (P s μ)) f1ZOne ∧
        f1ZEqOn Uinv (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P s μ))) f1ZOne ∧
        ∀ m A, f1ZIsAnalytic m Urev A →
          f1ZEqOn Uinv (φ s μ A)
            (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ A)) (f1ZAdjoint 0 (P s μ)))) →
      let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
      let Bφ : ℂ → E → F1ZSym := fun s μ =>
        h2GivenCompGenerator (P s μ) (f1ZAdjoint 0 (P s μ)) (P' s μ) (Ak s μ)
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Bφ x.1 x.2) ∧
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1ZEqOn Uinv (f1ZAdjoint 1 (Bφ s μ)) (f1ZSmul (-1) (Bφ s μ)) ∧
        ∀ q ∈ Uinv, f1Principal 1 (Bφ s μ) q = f1Principal 1 (Ak s μ) q) ∧
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => φ x.1 x.2 (Q x))) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
        let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
        f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ (Q s)) ∧
        ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
          HasDerivAt (fun u => φ u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 + φ s μ (Q' s) d q.1 q.2) s) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m Urev Q →
        f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ Q) ∧
        ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
          HasDerivAt (fun u => φ u μ Q d q.1 q.2)
            (f1ZComm 1 m (Bφ s μ) (φ s μ Q) d q.1 q.2) s)) ∧
  -- (3) Sheaf-local moving-edge instantiation via T_f_8 Clause (7): constructs P and B_φ directly
  --     from a moving sheaf-local edge φ with jointly analytic coordinate images and reference (k, kInv).
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω : Set E) (Usrc Utgt Urev Uinv : Set F1PhasePt)
      (Φ_cl Ψ_cl : ℂ → E → F1PhasePt → F1PhasePt)
      (k kInv φ : ℂ → E → F1ZSym → F1ZSym)
      (Ak : ℂ → E → F1ZSym),
      IsOpen D_t → IsOpen Ω →
      IsOpen Usrc → f1IsConic Usrc → Usrc ⊆ f1ConicSector →
      IsOpen Utgt → f1IsConic Utgt → Utgt ⊆ f1ConicSector →
      IsOpen Urev → f1IsConic Urev → Urev ⊆ Usrc →
      IsOpen Uinv → f1IsConic Uinv → Uinv ⊆ Utgt →
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        ContinuousOn (Φ_cl s μ) Utgt ∧
        (∀ q ∈ Utgt, ∀ c : ℂ, c ≠ 0 →
          Φ_cl s μ (q.1, c • q.2) = ((Φ_cl s μ q).1, c • (Φ_cl s μ q).2)) ∧
        MapsTo (Φ_cl s μ) Utgt Urev ∧
        MapsTo (Ψ_cl s μ) Urev Utgt ∧
        LeftInvOn (Φ_cl s μ) (Ψ_cl s μ) Urev) →
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1IsLocalOpMap Urev Uinv (k s μ) (fun f q => f (Φ_cl s μ q)) ∧
        f1IsSheafLocalOpMap Utgt Urev (kInv s μ) (Ψ_cl s μ) ∧
        f1IsSheafLocalOpMap Usrc Utgt (φ s μ) (Φ_cl s μ) ∧
        ∀ m B, f1ZIsAnalytic m Utgt B → f1ZEqOn Uinv (k s μ (kInv s μ B)) B) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => k x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (B : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Utgt B →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev (fun x => kInv x.1 x.2 (B x))) →
      (∀ i : Fin 3,
        f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Utgt (fun x : ℂ × E => φ x.1 x.2 (f1ZCoordY i))) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Ak x.1 x.2) →
      (∀ s ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn Uinv (f1ZAdjoint 1 (Ak s μ)) (f1ZSmul (-1) (Ak s μ))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
        let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
        ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
          HasDerivAt (fun u => k u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (Ak s μ) (k s μ (Q s)) d q.1 q.2 + k s μ (Q' s) d q.1 q.2) s) →
      ∃ P : ℂ → E → F1ZSym,
        let P' : ℂ → E → F1ZSym := fun s μ d y p => deriv (fun u => P u μ d y p) s
        let Bφ : ℂ → E → F1ZSym := fun s μ =>
          h2GivenCompGenerator (P s μ) (f1ZAdjoint 0 (P s μ)) (P' s μ) (Ak s μ)
        f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => P x.1 x.2) ∧
        f4FamilyIsAnalytic 0 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => f1ZAdjoint 0 (P x.1 x.2)) ∧
        (∀ s ∈ D_t, ∀ μ ∈ Ω,
          f1FirstUnitClass Uinv (P s μ) ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (f1ZAdjoint 0 (P s μ)) (P s μ)) f1ZOne ∧
          f1ZEqOn Uinv (f1ZProd 0 0 (P s μ) (f1ZAdjoint 0 (P s μ))) f1ZOne ∧
          ∀ m A, f1ZIsAnalytic m Urev A →
            f1ZEqOn Uinv (φ s μ A)
              (f1ZProd m 0 (f1ZProd 0 m (P s μ) (k s μ A)) (f1ZAdjoint 0 (P s μ)))) ∧
        f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) Uinv (fun x : ℂ × E => Bφ x.1 x.2) ∧
        (∀ s ∈ D_t, ∀ μ ∈ Ω,
          f1ZEqOn Uinv (f1ZAdjoint 1 (Bφ s μ)) (f1ZSmul (-1) (Bφ s μ)) ∧
          ∀ q ∈ Uinv, f1Principal 1 (Bφ s μ) q = f1Principal 1 (Ak s μ) q) ∧
        (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
          f4FamilyIsAnalytic m (D_t ×ˢ Ω) Urev Q →
          f4FamilyIsAnalytic m (D_t ×ˢ Ω) Uinv (fun x => φ x.1 x.2 (Q x))) ∧
        (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t Urev Q →
          let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
          f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ (Q s)) ∧
          ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
            HasDerivAt (fun u => φ u μ (Q u) d q.1 q.2)
              (f1ZComm 1 m (Bφ s μ) (φ s μ (Q s)) d q.1 q.2 + φ s μ (Q' s) d q.1 q.2) s) ∧
        (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m Urev Q →
          f4FamilyIsAnalytic m D_t Uinv (fun s => φ s μ Q) ∧
          ∀ s ∈ D_t, ∀ q ∈ Uinv, ∀ d : ℤ,
            HasDerivAt (fun u => φ u μ Q d q.1 q.2)
              (f1ZComm 1 m (Bφ s μ) (φ s μ Q) d q.1 q.2) s)) ∧
  -- (4) Variable-edge flattened commutator equation ∂_a(ψ_a P) = [B_i - ψ_a(B_j) + L_i(B_{ij}), ψ_a P]
  --     and moving-input Leibniz rule on the evaluation window W_i.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D : Set ℂ) (Ω : Set E) (Src Big : Fin 2 → Set F1PhasePt)
      (Y_in : Set F1PhasePt)
      (H : Fin 2 → ℂ → E → F1PhasePt → ℂ) (Φ Ψ : Fin 2 → ℂ → E → F1PhasePt → F1PhasePt)
      (B : Fin 2 → ℂ → E → F1ZSym)
      (L : Fin 2 → ℂ → E → F1ZSym → F1ZSym) (K : ℂ → E → F1ZSym → F1ZSym),
      let Q := fun i a μ m P =>
        f4NormalTransportZ (fun s => B i s μ) (fun s => Φ i s μ) (fun s => Ψ i s μ) m P a
      let Qr := fun a μ m P =>
        f4NormalTransportZ (fun s => f1ZSmul (-1) (B 0 (a - s) μ))
          (f4RevPhi (fun t => Φ 0 t μ) (fun t => Ψ 0 t μ) a)
          (f4RevPsi (fun t => Φ 0 t μ) (fun t => Ψ 0 t μ) a) m P a
      (∀ i, f4IsClassicalTubeFlow D Ω (Src i) (if i = 0 then Y_in else ∅) (Big i) (H i) (Φ i) (Ψ i)) →
      (∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ q ∈ Big i, Φ i a μ q ∈ Src i → Ψ i a μ (Φ i a μ q) = q) →
      (∀ i, f4FamilyIsAnalytic 1 (D ×ˢ Ω) (Big i) (fun x : ℂ × E => B i x.1 x.2)) →
      (∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ q ∈ Big i, f1Principal 1 (B i a μ) q = H i a μ q) →
      (∀ i a, a ∈ D → ∀ μ ∈ Ω, f1IsSheafLocalOpMap (Src i) (Big i) (L i a μ) (Φ i a μ)) →
      (∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ V W : Set F1PhasePt, ∀ m P,
        IsOpen V → f1IsConic V → V ⊆ Src i → W ⊆ Big i →
        MapsTo (Φ i a μ) W V → f1ZIsAnalytic m V P → f1ZEqOn W (L i a μ P) (Q i a μ m P)) →
      (∀ i a, a ∈ D → ∀ μ ∈ Ω, ∀ V : Set F1PhasePt, ∀ m P,
        IsOpen V → f1IsConic V → V ⊆ Src i → f1ZIsAnalytic m V P →
        ∀ q ∈ Big i, Φ i a μ q ∈ V → ∀ d : ℤ,
        HasDerivAt (fun τ => L i τ μ P d q.1 q.2)
          (f1ZComm 1 m (B i a μ) (L i a μ P) d q.1 q.2) a) →
      ∀ (A : Set ℂ) (Ω' : Set E) (X_mid Y_test X_eval X_i W_i : Set F1PhasePt)
        (φ : ℂ → E → F1ZSym → F1ZSym)
        (Φ_φ : ℂ → E → F1PhasePt → F1PhasePt)
        (B_edge : ℂ → E → F1ZSym),
      IsOpen A → A ⊆ D → IsOpen Ω' → Ω' ⊆ Ω →
      (∀ W ∈ ({X_mid, Y_test, X_eval, X_i, W_i} : Set (Set F1PhasePt)), IsOpen W ∧ f1IsConic W) →
      X_mid ⊆ Src 0 → Y_test ⊆ Y_in → X_eval ⊆ X_mid → X_i ⊆ Src 1 → W_i ⊆ Big 1 →
      (∀ a ∈ D, ∀ ν ∈ Ω,
        MapsTo (Ψ 0 a ν) X_mid Y_in ∧ MapsTo (Φ 0 a ν) Y_test X_mid ∧ MapsTo (Ψ 0 a ν) X_eval Y_test) →
      (∀ a ∈ A, ∀ μ ∈ Ω', MapsTo (Φ 1 a μ) W_i X_i ∧ MapsTo (Φ_φ a μ) X_i X_eval) →
      (∀ a ∈ A, ∀ μ ∈ Ω', f1IsSheafLocalOpMap Y_in X_mid (K a μ) (Ψ 0 a μ)) →
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ V W : Set F1PhasePt, ∀ m P,
        IsOpen V → f1IsConic V → V ⊆ Y_in → W ⊆ X_mid →
        MapsTo (Ψ 0 a μ) W V → f1ZIsAnalytic m V P → f1ZEqOn W (K a μ P) (Qr a μ m P)) →
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (A ×ˢ Ω') Y_in P →
        f4FamilyIsAnalytic m (A ×ˢ Ω') X_mid (fun x => K x.1 x.2 (P x))) →
      (∀ a ∈ A, ∀ μ ∈ Ω', f1IsLocalOpMap X_eval X_i (φ a μ) (fun f q => f (Φ_φ a μ q))) →
      (∀ (m : ℤ) (R : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (A ×ˢ Ω') X_eval R →
        f4FamilyIsAnalytic m (A ×ˢ Ω') X_i (fun x => φ x.1 x.2 (R x))) →
      f4FamilyIsAnalytic 1 (A ×ˢ Ω') X_i (fun x : ℂ × E => B_edge x.1 x.2) →
      (∀ a ∈ A, ∀ μ ∈ Ω', f1ZEqOn X_i (f1ZAdjoint 1 (B_edge a μ)) (f1ZSmul (-1) (B_edge a μ))) →
      (∀ μ ∈ Ω', ∀ (m : ℤ) (R : ℂ → F1ZSym), f4FamilyIsAnalytic m A X_eval R →
        let R' : ℂ → F1ZSym := fun a d y p => deriv (fun u => R u d y p) a
        ∀ a ∈ A, ∀ q ∈ X_i, ∀ d : ℤ,
          HasDerivAt (fun s => φ s μ (R s) d q.1 q.2)
            (f1ZComm 1 m (B_edge a μ) (φ a μ (R a)) d q.1 q.2 + φ a μ (R' a) d q.1 q.2) a) →
      let ψ : ℂ → E → F1ZSym → F1ZSym := fun a μ P => L 1 a μ (φ a μ (K a μ P))
      let B_flat : ℂ → E → F1ZSym := fun a μ =>
        f1ZAdd (f1ZSub (B 1 a μ) (ψ a μ (B 0 a μ))) (L 1 a μ (B_edge a μ))
      (∀ a ∈ A, ∀ μ ∈ Ω',
        f1IsLocalOpMap Y_in W_i (ψ a μ) (fun f q => f (Ψ 0 a μ (Φ_φ a μ (Φ 1 a μ q)))) ∧
        f1ZEqOn W_i (B_flat a μ) (h3FlattenedGen (L 1 a μ) (ψ a μ) (B 1 a μ) (B 0 a μ) (B_edge a μ)) ∧
        ∀ q ∈ W_i,
          f1Principal 1 (B_flat a μ) q =
            f1Principal 1 (B 1 a μ) q - f1Principal 1 (B 0 a μ) (Ψ 0 a μ (Φ_φ a μ (Φ 1 a μ q))) +
              f1Principal 1 (B_edge a μ) (Φ 1 a μ q)) ∧
      f4FamilyIsAnalytic 1 (A ×ˢ Ω') W_i (fun x : ℂ × E => B_flat x.1 x.2) ∧
      ((∀ a ∈ A, ∀ μ ∈ Ω',
          f1ZEqOn (Big 0) (f1ZAdjoint 1 (B 0 a μ)) (f1ZSmul (-1) (B 0 a μ)) ∧
          f1ZEqOn (Big 1) (f1ZAdjoint 1 (B 1 a μ)) (f1ZSmul (-1) (B 1 a μ))) →
        ∀ a ∈ A, ∀ μ ∈ Ω',
          f1ZEqOn W_i (f1ZAdjoint 1 (B_flat a μ)) (f1ZSmul (-1) (B_flat a μ)) ∧
          ((∀ q ∈ W_i ∩ h3Lambda0Set, f1Principal 1 (B_flat a μ) q = 0) →
            h3IsTangentSkewOp W_i (B_flat a μ))) ∧
      (∀ (m : ℤ) (P : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (A ×ˢ Ω') Y_in P →
        f4FamilyIsAnalytic m (A ×ˢ Ω') W_i (fun x => ψ x.1 x.2 (P x))) ∧
      (∀ μ ∈ Ω', ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m Y_in P →
        f4FamilyIsAnalytic m A W_i (fun a => ψ a μ P) ∧
        (∀ a ∈ A, ∀ q ∈ X_eval, ∀ d : ℤ,
          HasDerivAt (fun s => K s μ P d q.1 q.2)
            (-(K a μ (f1ZComm 1 m (B 0 a μ) P) d q.1 q.2)) a) ∧
        ∀ a ∈ A, ∀ q ∈ W_i, ∀ d : ℤ,
          HasDerivAt (fun s => ψ s μ P d q.1 q.2)
            (f1ZComm 1 m (B_flat a μ) (ψ a μ P) d q.1 q.2) a) ∧
      (∀ μ ∈ Ω', ∀ (m : ℤ) (P : ℂ → F1ZSym), f4FamilyIsAnalytic m A Y_in P →
        let P' : ℂ → F1ZSym := fun a d y p => deriv (fun u => P u d y p) a
        f4FamilyIsAnalytic m A W_i (fun a => ψ a μ (P a)) ∧
        ∀ a ∈ A, ∀ q ∈ W_i, ∀ d : ℤ,
          HasDerivAt (fun s => ψ s μ (P s) d q.1 q.2)
            (f1ZComm 1 m (B_flat a μ) (ψ a μ (P a)) d q.1 q.2 + ψ a μ (P' a) d q.1 q.2) a)) ∧
  -- (5) Composition of moving-input Leibniz quantizers: k_1(s) ∘ k_2(s) has skew generator
  --     A_1(s) + k_1(s)(A_2(s)) and satisfies the moving-input Leibniz rule.
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t : Set ℂ) (Ω : Set E) (U1 U2 U3 : Set F1PhasePt)
      (k1 k2 : ℂ → E → F1ZSym → F1ZSym)
      (E1 E2 : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (A1 A2 : ℂ → E → F1ZSym),
      IsOpen D_t → IsOpen Ω →
      IsOpen U1 → f1IsConic U1 → U1 ⊆ f1ConicSector →
      IsOpen U2 → f1IsConic U2 → U2 ⊆ f1ConicSector →
      IsOpen U3 → f1IsConic U3 → U3 ⊆ f1ConicSector →
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1IsLocalOpMap U2 U3 (k1 s μ) (E1 s μ) ∧
        f1IsLocalOpMap U1 U2 (k2 s μ) (E2 s μ)) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) U2 Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) U3 (fun x => k1 x.1 x.2 (Q x))) →
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) U1 Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) U2 (fun x => k2 x.1 x.2 (Q x))) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U3 (fun x : ℂ × E => A1 x.1 x.2) →
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U2 (fun x : ℂ × E => A2 x.1 x.2) →
      (∀ s ∈ D_t, ∀ μ ∈ Ω,
        f1ZEqOn U3 (f1ZAdjoint 1 (A1 s μ)) (f1ZSmul (-1) (A1 s μ)) ∧
        f1ZEqOn U2 (f1ZAdjoint 1 (A2 s μ)) (f1ZSmul (-1) (A2 s μ))) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t U2 Q →
        let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
        ∀ s ∈ D_t, ∀ q ∈ U3, ∀ d : ℤ,
          HasDerivAt (fun u => k1 u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (A1 s μ) (k1 s μ (Q s)) d q.1 q.2 + k1 s μ (Q' s) d q.1 q.2) s) →
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t U1 Q →
        let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
        ∀ s ∈ D_t, ∀ q ∈ U2, ∀ d : ℤ,
          HasDerivAt (fun u => k2 u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (A2 s μ) (k2 s μ (Q s)) d q.1 q.2 + k2 s μ (Q' s) d q.1 q.2) s) →
      let k12 : ℂ → E → F1ZSym → F1ZSym := fun s μ Q => k1 s μ (k2 s μ Q)
      let A12 : ℂ → E → F1ZSym := fun s μ => f1ZAdd (A1 s μ) (k1 s μ (A2 s μ))
      f4FamilyIsAnalytic 1 (D_t ×ˢ Ω) U3 (fun x : ℂ × E => A12 x.1 x.2) ∧
      (∀ s ∈ D_t, ∀ μ ∈ Ω, f1ZEqOn U3 (f1ZAdjoint 1 (A12 s μ)) (f1ZSmul (-1) (A12 s μ))) ∧
      (∀ (m : ℤ) (Q : ℂ × E → F1ZSym),
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) U1 Q →
        f4FamilyIsAnalytic m (D_t ×ˢ Ω) U3 (fun x => k12 x.1 x.2 (Q x))) ∧
      (∀ μ ∈ Ω, ∀ (m : ℤ) (Q : ℂ → F1ZSym), f4FamilyIsAnalytic m D_t U1 Q →
        let Q' : ℂ → F1ZSym := fun s d y p => deriv (fun u => Q u d y p) s
        f4FamilyIsAnalytic m D_t U3 (fun s => k12 s μ (Q s)) ∧
        ∀ s ∈ D_t, ∀ q ∈ U3, ∀ d : ℤ,
          HasDerivAt (fun u => k12 u μ (Q u) d q.1 q.2)
            (f1ZComm 1 m (A12 s μ) (k12 s μ (Q s)) d q.1 q.2 + k12 s μ (Q' s) d q.1 q.2) s))

end ProjectiveTwistorEinsteinGerms.Cards

end
