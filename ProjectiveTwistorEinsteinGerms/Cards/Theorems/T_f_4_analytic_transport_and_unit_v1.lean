module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

/-!
# Theorem F.4 (Analytic Transport on the Actual Classical Tube) and
Lemma F.5 (Negative-Order Analytic Unit Evolution) (`T_f_4_analytic_transport_and_unit_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Appendix F.6–F.7 (manuscript lines 3988–4088):

1. **Weyl↔Normal Gevrey-1 preservation (Theorem F.4, L3999–4001)**:
   `r_0! * k! ≤ (r_0 + k)!`, and both `f1WeylToNormal` and `f1NormalToWeyl` preserve uniform
   Gevrey-1 factorial symbol bounds across families after a fixed polydisc buffer.
2. **Weyl commutator operators `D_{l,k}` and differential bound (`eq:gg-op-flow-differential-bound`)**:
   Exact expansion of `[B, P]_W` into drop-`Δ` operators `D_Δ` (`Δ = l + k - 1`, odd `k ≥ 1`),
   unique zero-drop term `D_{0,1} = X_H`, and uniform coefficient bound
   `‖coeff(D_{l,k})‖ ≤ M_B A_B^l l! C_B^k`.
3. **Classical change-of-variables conjugation and `\widetilde D_Δ` bound
   (`eq:gg-op-flow-interaction-bound`)**:
   `k! / j! ≤ 2^k (k - j)!`, finite Taylor composition expansion of `∂^{(α,β)}(f ∘ Φ)`,
   coefficient bound `C_flow^k k! / j!`, order bound `ord_diff \widetilde D_Δ ≤ Δ + 1`, and
   conjugated coefficient bound `‖\widetilde d_{Δ,j}‖ ≤ M_1 C_1^{Δ+1} (Δ + 1 - j)!`.
4. **Elementary factorial and time-simplex budgets
   (`eq:gg-op-flow-factorial-budget`, `eq:gg-op-flow-time-budget`)**:
   `r_0! (∏_i s_i!) J! ≤ (r + n)!` and `(r + n)! / n! = r! C(r + n, r) ≤ r! 2^{r+n}`.
5. **Theorem F.4 output Gevrey-1 bound (`eq:gg-op-flow-output-bound`, NO `q < 1` smallness)**:
   `‖V_{m-r}(t)‖ ≤ M_P r! [2 (A_P + 2 D (1 + q))]^r` with `q = 16 M_1 D T`, uniformly in `(t, μ)`.
6. **Theorem F.4 analytic transport solution**:
   Sheaf locality (depends only on endpoint germ), joint holomorphy and uniform Gevrey-1 bounds,
   evolution equation `Q̇_t = ad(B(t)) Q_t` with `Q_0 = id`, exact principal-symbol action `T_t`,
   recursive uniqueness in drop, multiplicativity, reverse-evolution inverse, formal-adjoint
   preservation when `B^* = -B`, plus a concrete nontrivial witness.
7. **Lemma F.5 negative-order unit evolution (`eq:gg-op-negative-unit-bound`)**:
   Uniform Gevrey-1 bound `‖C_{-r}‖ ≤ e^{2 M_R T} (2 D_R)^r r!`, joint holomorphy, unique
   normalized order-zero unit solution of `C' = R C`, `C(0) = 1`, analytic two-sided inverse
   solving `B' = -B R`, principal symbol `1`, unitarity `C^* C = C C^* = 1` when `R^* = -R`,
   plus a concrete nontrivial witness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Theorem F.4 (analytic quantized transport on classical tubes with Gevrey-1 factorial bounds)
and Lemma F.5 (negative-order analytic unit evolution `C' = R C`, `C(0) = 1`). -/
def T_f_4_analytic_transport_and_unit_v1 : Prop :=
  -- (1) Weyl <-> Normal conversion preserves uniform Gevrey-1 factorial bounds.
  ((∀ r0 k : ℕ, r0.factorial * k.factorial ≤ (r0 + k).factorial) ∧
   (∀ (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (P : ι → F1DropSym) (rY rP M A : ℝ),
      IsOpen U → 0 < rY → 0 < rP →
      f4Thicken K rY rP ⊆ U →
      (∀ μ ∈ S, ∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece (P μ) r) U) →
      f1DropHasUniformGevrey S (f4Thicken K rY rP) P M A →
      f1DropHasUniformGevrey S K (fun μ => f1WeylToNormal (P μ)) M (A + 3 / (2 * rY * rP)) ∧
      f1DropHasUniformGevrey S K (fun μ => f1NormalToWeyl (P μ)) M (A + 3 / (2 * rY * rP)))) ∧
  -- (2) Weyl commutator expansion D_{l,k}, unique zero-drop term D_{0,1} = X_H,
  --     and differential coefficient bound (eq:gg-op-flow-differential-bound).
  ((∀ (U : Set F1PhasePt) (B P : F1DropSym),
      IsOpen U →
      (∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece B r) U) →
      (∀ r : ℕ, AnalyticOnNhd ℂ (f1Piece P r) U) →
      (∀ q ∈ U, f1DropWeylComm B P 0 q.1 q.2 = 0) ∧
      (∀ f : F1PhasePt → ℂ, AnalyticOnNhd ℂ f U → ∀ q ∈ U,
        f4WeylDropOp B 0 f q = f1Poisson (f1Piece B 0) f q) ∧
      (∀ (r : ℕ), ∀ q ∈ U,
        f1DropWeylComm B P (r + 1) q.1 q.2 =
          ∑ Δ ∈ Finset.range (r + 1), f4WeylDropOp B Δ (f1Piece P (r - Δ)) q)) ∧
   (∀ (U K : Set F1PhasePt) (B : F1DropSym) (rB M_B A_B : ℝ),
      IsOpen U → 0 < rB → f4Thicken K rB rB ⊆ U →
      (∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece B l) U) →
      f1DropHasGevrey (f4Thicken K rB rB) B M_B A_B →
      ∀ (l k : ℕ), 1 ≤ k → ∀ q ∈ K,
        (∑ a ∈ Finset.range (k + 1),
          ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (k - a + 1), ∑ b1 ∈ Finset.range (k - a + 1 - b0),
              ‖f4WeylCommCoeff B l ![a0, a1, a - a0 - a1]
                ![b0, b1, (k - a) - b0 - b1] q‖) ≤
          M_B * A_B ^ l * (l.factorial : ℝ) * (6 / rB) ^ k)) ∧
  -- (3) Classical change-of-variables bound and conjugated interaction operator bound
  --     (eq:gg-op-flow-interaction-bound).
  ((∀ j k : ℕ, j ≤ k →
      ((k.factorial : ℝ) / (j.factorial : ℝ)) ≤ (2 : ℝ) ^ k * ((k - j).factorial : ℝ)) ∧
   (∀ (U_src U_big : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt) (f : F1PhasePt → ℂ),
      IsOpen U_src → IsOpen U_big →
      AnalyticOnNhd ℂ Φ U_big → AnalyticOnNhd ℂ f U_src →
      ∀ q ∈ U_big, Φ q ∈ U_src →
      ∀ (α β : Fin 3 → ℕ),
        f4IterYP α β (fun w => f (Φ w)) q =
          ∑ j ∈ Finset.range (f4MultiLen α + f4MultiLen β + 1),
            f4MultiSum6 j fun γY γP =>
              f4CompTaylorCoeff Φ α β γY γP q * f4IterYP γY γP f (Φ q)) ∧
   (∀ (U_big : Set F1PhasePt) (Φ : F1PhasePt → F1PhasePt) (q : F1PhasePt) (ρ M_Φ : ℝ),
      IsOpen U_big → 0 < ρ → 0 ≤ M_Φ →
      AnalyticOnNhd ℂ Φ U_big →
      f4PolyBall q ρ ρ ⊆ U_big →
      (∀ w ∈ f4PolyBall q ρ ρ,
        ‖(Φ w).1 - (Φ q).1‖ ≤ M_Φ ∧ ‖(Φ w).2 - (Φ q).2‖ ≤ M_Φ) →
      ∀ (α β γY γP : Fin 3 → ℕ),
        let k := f4MultiLen α + f4MultiLen β
        let j := f4MultiLen γY + f4MultiLen γP
        (k < j → f4CompTaylorCoeff Φ α β γY γP q = 0) ∧
        (j ≤ k →
          ‖f4CompTaylorCoeff Φ α β γY γP q‖ ≤
            (max 1 (6 * M_Φ) / ρ) ^ k * ((k.factorial : ℝ) / (j.factorial : ℝ)))) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E)
      (U_src U_tgt U_big K_src K_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1DropSym)
      (δ ρ rB M_Φ M_B A_B : ℝ),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ rB M_Φ →
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ l : ℕ, AnalyticOnNhd ℂ (f1Piece (B t μ) l) U_big) →
      f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken K_big rB rB)
        (fun x : ℂ × E => B x.1 x.2) M_B A_B →
      let C_1 : ℝ := max 1 (A_B + 72 * max 1 (6 * M_Φ) / (rB * ρ))
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ (Δ : ℕ) (f : F1PhasePt → ℂ),
        AnalyticOnNhd ℂ f U_src → ∀ z ∈ U_src,
          f4ConjDropOp (B t μ) (Φ t μ) (Ψ t μ) Δ f z =
            ∑ j ∈ Finset.range (Δ + 2),
              f4MultiSum6 j fun γY γP =>
                f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ γY γP z * f4IterYP γY γP f z) ∧
      (∀ t ∈ S_t, ∀ μ ∈ S, ∀ z ∈ f4Thicken K_src δ δ, ∀ (Δ j : ℕ), j ≤ Δ + 1 →
        (∑ a ∈ Finset.range (j + 1),
          ∑ a0 ∈ Finset.range (a + 1), ∑ a1 ∈ Finset.range (a + 1 - a0),
            ∑ b0 ∈ Finset.range (j - a + 1), ∑ b1 ∈ Finset.range (j - a + 1 - b0),
              ‖f4ConjDiffCoeff (B t μ) (Φ t μ) (Ψ t μ) Δ
                ![a0, a1, a - a0 - a1] ![b0, b1, (j - a) - b0 - b1] z‖) ≤
          M_B * C_1 ^ (Δ + 1) * ((Δ + 1 - j).factorial : ℝ)))) ∧
  -- (4) Elementary factorial and time-simplex budgets
  --     (eq:gg-op-flow-factorial-budget, eq:gg-op-flow-time-budget).
  ((∀ (r0 r n J : ℕ) (s : Fin n → ℕ),
      r0 + (∑ i : Fin n, s i) + J = r + n →
      (r0.factorial : ℝ) * (∏ i : Fin n, ((s i).factorial : ℝ)) * (J.factorial : ℝ) ≤
        ((r + n).factorial : ℝ)) ∧
   (∀ r n : ℕ,
      (((r + n).factorial : ℝ) / (n.factorial : ℝ)) =
        (r.factorial : ℝ) * ((r + n).choose r : ℝ) ∧
      (((r + n).factorial : ℝ) / (n.factorial : ℝ)) ≤
        (r.factorial : ℝ) * (2 : ℝ) ^ (r + n))) ∧
  -- (5) Theorem F.4 output Gevrey-1 bound (eq:gg-op-flow-output-bound, NO q < 1 condition).
  (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E)
      (U_src U_tgt U_big K_src K_big : Set F1PhasePt)
      (H : ℂ → E → F1PhasePt → ℂ)
      (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt)
      (B : ℂ → E → F1DropSym) (P : E → F1DropSym)
      (δ ρ rB M_Φ M_B A_B M_P A_P : ℝ),
      f4IsClassicalTubeFlow D_t Ω_μ U_src U_tgt U_big H Φ Ψ →
      f4HasTubeBuffers D_t S_t T Ω_μ S U_src U_big K_src K_big Φ Ψ δ ρ rB M_Φ →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun x : ℂ × E × F1PhasePt => B x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big)) →
      (∀ r : ℕ, AnalyticOnNhd ℂ
        (fun x : E × F1PhasePt => P x.1 r x.2.1 x.2.2) (Ω_μ ×ˢ U_src)) →
      f1DropHasUniformGevrey (S_t ×ˢ S) (f4Thicken K_big rB rB)
        (fun x : ℂ × E => B x.1 x.2) M_B A_B →
      f1DropHasUniformGevrey S (f4Thicken K_src δ δ) P M_P A_P →
      let C_1 : ℝ := max 1 (A_B + 72 * max 1 (6 * M_Φ) / (rB * ρ))
      let D : ℝ := C_1 * max 1 (Real.exp 1 / δ)
      ∀ t ∈ S_t, ∀ μ ∈ S, ∀ z ∈ K_src, ∀ r : ℕ,
        ‖f4WeylInteract (fun τ => B τ μ) (fun τ => Φ τ μ) (fun τ => Ψ τ μ) (P μ) t r z.1 z.2‖ ≤
          M_P * (r.factorial : ℝ) * (f4FlowOutputBase A_P D M_B T) ^ r) ∧
  -- (6) Theorem F.4 full analytic transport theorem: sheaf locality, joint holomorphy and
  --     Gevrey-1 bounds, evolution equation, principal symbol T_t, drop-recursive uniqueness,
  --     multiplicativity, reverse-evolution inverse, and formal-adjoint preservation.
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
        f1ZEqOn U_tgt (Q m μ (f1ZAdjoint m P) t) (f1ZAdjoint m (Q m μ P t))) ∧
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
  -- (6f) Non-vacuity witness for Theorem F.4 (nontrivial classical transport + nontrivial negative drop).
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
          0 (f1ZCoordY 0) 1 (-2) q.1 q.2 ≠ 0) ∧
  -- (7) Lemma F.5: Negative-order analytic unit evolution C' = R C, C(0) = 1
  --     (eq:gg-op-negative-unit-bound), uniqueness, inverse, unitarity, and non-vacuity witness.
  ((∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E) (U K : Set F1PhasePt)
      (R : ℂ → E → F1DropSym) (δ rP M_R A_R D_R : ℝ),
      f4IsStarTimeDom D_t → 0 ≤ T → S_t ⊆ D_t → (∀ t ∈ S_t, ‖t‖ ≤ T) →
      (∀ t ∈ S_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t) →
      IsOpen Ω_μ → S ⊆ Ω_μ → IsOpen U → 0 < δ → 0 < rP →
      0 ≤ M_R → 0 < A_R → max 1 (max A_R (Real.exp 1 * (3 / rP) / δ)) ≤ D_R →
      f4Thicken (f4Thicken K δ 0) 0 rP ⊆ U →
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun x : ℂ × E × F1PhasePt => R x.1 x.2.1 l x.2.2.1 x.2.2.2) (D_t ×ˢ Ω_μ ×ˢ U)) →
      (∀ t ∈ S_t, ∀ μ ∈ S, ∀ l : ℕ, ∀ z ∈ f4Thicken (f4Thicken K δ 0) 0 rP,
        ‖R t μ l z.1 z.2‖ ≤ M_R * A_R ^ (l + 1) * ((l + 1).factorial : ℝ)) →
      ∀ t ∈ S_t, ∀ μ ∈ S, ∀ q ∈ K, ∀ r : ℕ,
        ‖f4NegUnitDrop (fun τ => R τ μ) t r q.1 q.2‖ ≤ f4NegUnitBound M_R D_R T r) ∧
   (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (D_t : Set ℂ) (Ω_μ : Set E) (U : Set F1PhasePt) (R : ℂ → E → F1ZSym),
      f4IsStarTimeDom D_t →
      f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => R x.1 x.2) →
      let C : ℂ → E → F1ZSym := fun t μ => f4NegUnitZ (fun τ => R τ μ) t
      let B : ℂ → E → F1ZSym := fun t μ => f4NegUnitInvZ (fun τ => R τ μ) t
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => C x.1 x.2) ∧
      f4FamilyIsAnalytic 0 (D_t ×ˢ Ω_μ) U (fun x : ℂ × E => B x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ,
        f1FirstUnitClass U (C t μ) ∧ f1FirstUnitClass U (B t μ) ∧
        f1ZEqOn U (f1ZProd 0 0 (B t μ) (C t μ)) f1ZOne ∧
        f1ZEqOn U (f1ZProd 0 0 (C t μ) (B t μ)) f1ZOne) ∧
      (∀ μ ∈ Ω_μ, f1ZEqOn U (C 0 μ) f1ZOne ∧ f1ZEqOn U (B 0 μ) f1ZOne) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
        HasDerivAt (fun τ => C τ μ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C t μ) d q.1 q.2) t ∧
        HasDerivAt (fun τ => B τ μ d q.1 q.2) (-(f1ZProd 0 (-1) (B t μ) (R t μ) d q.1 q.2)) t) ∧
      (∀ μ ∈ Ω_μ, ∀ C' : ℂ → F1ZSym,
        f4FamilyIsFormalAnalytic 0 D_t U C' → f1ZEqOn U (C' 0) f1ZOne →
        (∀ t ∈ D_t, ∀ d : ℤ, d ≤ 0 → ∀ q ∈ U,
          HasDerivAt (fun τ => C' τ d q.1 q.2) (f1ZProd (-1) 0 (R t μ) (C' t) d q.1 q.2) t) →
        ∀ t ∈ D_t, f1ZEqOn U (C' t) (C t μ)) ∧
      (∀ μ ∈ Ω_μ,
        (∀ t ∈ D_t, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) →
        ∀ t ∈ D_t,
          f1ZEqOn U (f1ZAdjoint 0 (C t μ)) (B t μ) ∧
          f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
          f1ZEqOn U (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne)) ∧
   (∃ (D_t : Set ℂ) (Ω_μ : Set ℂ) (U : Set F1PhasePt) (R : ℂ → ℂ → F1ZSym),
      f4IsStarTimeDom D_t ∧
      f4FamilyIsAnalytic (-1) (D_t ×ˢ Ω_μ) U (fun x : ℂ × ℂ => R x.1 x.2) ∧
      (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U (f1ZAdjoint (-1) (R t μ)) (f1ZSmul (-1) (R t μ))) ∧
      (1 : ℂ) ∈ D_t ∧ (1 : ℂ) ∈ Ω_μ ∧
      ∃ q ∈ U, f4NegUnitZ (fun τ => R τ 1) 1 (-1) q.1 q.2 ≠ 0)) ∧
  -- (8) Theorem F.4 fixed-endpoint sheaf-map analyticity, homomorphism, and ODE (manuscript L4061).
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
              (f1ZComm 1 m (B t0 μ0) (Q m μ0 P t0) d q0.1 q0.2) t0)))

end ProjectiveTwistorEinsteinGerms.Cards
