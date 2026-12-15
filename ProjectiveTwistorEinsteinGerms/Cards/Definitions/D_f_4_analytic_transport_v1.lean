module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

/-!
# Analytic Operator Transport, Negative-Order Unit Evolution, Relative Normalized Inner Units,
Analytic Coherent Descent, and Finite Fundamental Unit Comparison (`D_f_4_analytic_transport_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms) extending
`D_f_1_microdiff_algebra_v1` with all shared interfaces for Appendix F.6–F.9 and Proposition 9.7
(manuscript lines 1935–1942 and 3988–4217), designed for direct reuse by Appendix G, Appendix H,
and Theorem 9.10:

1. **6D phase-space multiindices, polydisc buffers, and Weyl commutator operators (F.6)**:
   `f4MultiLen`, `f4MultiSum6`, `f4IterYP`, `f4PolyBall`, `f4Thicken`, `f4PhaseSub`,
   `f4PhaseMonomial`, Weyl commutator differential operators `D_{l,k}` (`f4WeylCommCoeff`,
   `f4WeylDiffOp`, `f4WeylDropOp`, `eq:gg-op-flow-differential-bound`), change-of-variables
   Taylor coefficients `f4CompTaylorCoeff`, and conjugated interaction operators `\widetilde D_Δ`
   (`f4ConjDiffCoeff`, `f4ConjDropOp`, `eq:gg-op-flow-interaction-bound`).
2. **Classical tube flow `T_t` and analytic operator transport `Q_t = T_t V(t)` (Theorem F.4)**:
   Star-shaped time-domain predicate `f4IsStarTimeDom`, holomorphic classical tube flow predicate
   `f4IsClassicalTubeFlow`, explicit Cauchy buffer predicate `f4HasTubeBuffers`, finite-drop
   recursive time-ordered interaction evolution `f4WeylInteractPrefix` / `f4WeylInteract`, Weyl
   and normal quantized transport `f4WeylTransport`, `f4NormalTransportDrop`, `f4NormalTransportZ`,
   and reverse-evolution data `f4RevGen`, `f4RevPhi`, `f4RevPsi`.
3. **Negative-order unit evolution `C' = R C`, `C(0) = 1` (Lemma F.5)**:
   Finite-drop recursive left and right unit evolutions `f4NegUnitPrefix` / `f4NegUnitDrop` /
   `f4NegUnitZ` and `f4NegUnitInvPrefix` / `f4NegUnitInvDrop` / `f4NegUnitInvZ`
   (`eq:gg-op-negative-unit-bound`).
4. **Holomorphic symbol families, relative normalized inner units, and parameter jets (Lemma F.8)**:
   Jointly analytic families `f4FamilyIsFormalAnalytic` and `f4FamilyIsAnalytic`, coordinate
   difference family `f4CoordDiff`, 1-parameter Taylor `N`-jet `f4ParamJet`, and `A_N`-valued
   Euler inner-unit recursion `f4JetEulerPrefix` / `f4JetEulerInnerUnit` (reusing `f1EulerPrefix`
   and `f1EulerInnerUnit` from `D_f_1_microdiff_algebra_v1`).
5. **Analytic relative coherent descent (Theorem F.6) and finite fundamental unit comparison
   (Proposition F.7)**:
   Reverse orientation generator `f4ReverseGen` (`eq:gg-op-analytic-inverse-generator`), triple
   automorphism `f4TripleAuto` and triple generator `f4TripleGen`
   (`eq:gg-op-analytic-triple-generator`), nested-tube edge compatibility `f4EdgeDomainCompat`,
   bounded holomorphic contact overlap family predicate `f4IsBoundedContactOverlapFamily`,
   analytic relative coherent descent predicate `f4IsAnalyticRelativeDescent`, finite fundamental
   unit `U_N(t, ε)` solving `∂_t U_N = ε B(t ε) U_N` (`f4FinitePathGen`, `f4FiniteFundCoeff`,
   `f4FiniteFundUnitAt`, `f4FiniteFundUnit`, `eq:gg-op-finite-fundamental-unit`), normalized
   filtered inner equivalence `W_N = U_N (U_N^{old})^{-1}` (`f4FiniteEquivUnit`), and exact
   triple change law `f4FiniteTripleChange` (`eq:gg-op-analytic-finite-triple-change`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-! ### 1. 6D Phase-Space Multiindices, Polydisc Buffers, and Weyl Commutator Operators -/

/-- Total length `|α| = α₀ + α₁ + α₂` of a 3-variable multiindex. -/
def f4MultiLen (α : Fin 3 → ℕ) : ℕ :=
  α 0 + α 1 + α 2

/-- Sum over all 6-variable multiindices `(α, β)` of total length `|α| + |β| = k`. -/
def f4MultiSum6 (k : ℕ) (g : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) : ℂ :=
  ∑ a ∈ Finset.range (k + 1),
    f1MultiSum a fun α => f1MultiSum (k - a) fun β => g α β

/-- Mixed 6D partial derivative `∂_p^β ∂_y^α f` on phase space `F1PhasePt`. -/
def f4IterYP (α β : Fin 3 → ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  f1IterP β (f1IterY α f)

/-- Closed phase-space polydisc `closedBall q.1 rY ×ˢ closedBall q.2 rP`. -/
def f4PolyBall (q : F1PhasePt) (rY rP : ℝ) : Set F1PhasePt :=
  Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP

/-- Polydisc thickening `{w | ∃ q ∈ K, w ∈ f4PolyBall q rY rP}` of a subset `K ⊆ F1PhasePt`. -/
def f4Thicken (K : Set F1PhasePt) (rY rP : ℝ) : Set F1PhasePt :=
  {w | ∃ q ∈ K, w ∈ f4PolyBall q rY rP}

/-- Coordinatewise difference of two phase-space points. -/
def f4PhaseSub (z w : F1PhasePt) : F1PhasePt :=
  (z.1 - w.1, z.2 - w.2)

/-- Phase-space monomial `v.1^α * v.2^β`. -/
def f4PhaseMonomial (α β : Fin 3 → ℕ) (v : F1PhasePt) : ℂ :=
  (v.1 0) ^ (α 0) * (v.1 1) ^ (α 1) * (v.1 2) ^ (α 2) *
  (v.2 0) ^ (β 0) * (v.2 1) ^ (β 1) * (v.2 2) ^ (β 2)

/-- Coefficient of `∂_y^α ∂_p^β` in the Weyl commutator operator `D_{l, |α|+|β|}`
for an order-one Weyl generator `B` (`B l = B_{1 - l}`). Nonzero only for odd `|α| + |β|`. -/
def f4WeylCommCoeff (B : F1DropSym) (l : ℕ) (α β : Fin 3 → ℕ) (q : F1PhasePt) : ℂ :=
  if (f4MultiLen α + f4MultiLen β) % 2 = 1 then
    2 * ((1 / 2 : ℂ) ^ (f4MultiLen α) * (-(1 / 2 : ℂ)) ^ (f4MultiLen β) *
      ((f1MultiFact α : ℂ) * (f1MultiFact β : ℂ))⁻¹) *
      f1IterP α (f1IterY β (f1Piece B l)) q
  else 0

/-- Differential operator `D_{l,k}` of order `k` arising from `B_{1-l}` in the Weyl commutator
`[B, ·]_W` (`eq:gg-op-flow-differential-bound`), increasing homogeneous drop by `Δ = l + k - 1`. -/
def f4WeylDiffOp (B : F1DropSym) (l k : ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => f4MultiSum6 k fun α β => f4WeylCommCoeff B l α β q * f4IterYP α β f q

/-- Total drop-`Δ` Weyl commutator differential operator `D_Δ = ∑_{l=0}^Δ D_{l, Δ + 1 - l}`.
For `Δ = 0` this equals the Hamiltonian vector field `D_{0,1} = X_H`. -/
def f4WeylDropOp (B : F1DropSym) (Δ : ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => ∑ l ∈ Finset.range (Δ + 1), f4WeylDiffOp B l (Δ + 1 - l) f q

/-- Change-of-variables Taylor coefficient `(γ!)⁻¹ ∂_w^{(α, β)}|_{w=q} ((χ(w) - χ(q))^γ)`
expanding `∂^{(α, β)}(f ∘ χ)(q)` in derivatives `(∂^γ f)(χ(q))` of orders `|γ| ≤ |α| + |β|`. -/
def f4CompTaylorCoeff (χ : F1PhasePt → F1PhasePt)
    (α β γY γP : Fin 3 → ℕ) (q : F1PhasePt) : ℂ :=
  ((f1MultiFact γY : ℂ) * (f1MultiFact γP : ℂ))⁻¹ *
    f4IterYP α β (fun w => f4PhaseMonomial γY γP (f4PhaseSub (χ w) (χ q))) q

/-- Coefficient `\widetilde d_{Δ, (γY, γP)}(z)` of the conjugated interaction operator
`\widetilde D_Δ = T⁻¹ ∘ D_Δ ∘ T` (`eq:gg-op-flow-interaction-bound`). -/
def f4ConjDiffCoeff (B : F1DropSym) (Φ Ψ : F1PhasePt → F1PhasePt)
    (Δ : ℕ) (γY γP : Fin 3 → ℕ) (z : F1PhasePt) : ℂ :=
  ∑ l ∈ Finset.range (Δ + 1),
    f4MultiSum6 (Δ + 1 - l) fun α β =>
      f4WeylCommCoeff B l α β (Ψ z) * f4CompTaylorCoeff Φ α β γY γP (Ψ z)

/-- Conjugated Weyl interaction operator `\widetilde D_Δ(f)(z) = (T⁻¹ ∘ D_Δ ∘ T)(f)(z)`
(`eq:gg-op-flow-interaction-bound`). -/
def f4ConjDropOp (B : F1DropSym) (Φ Ψ : F1PhasePt → F1PhasePt)
    (Δ : ℕ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun z => f4WeylDropOp B Δ (fun q => f (Φ q)) (Ψ z)

/-! ### 2. Classical Tube Flow `T_t` and Analytic Quantized Transport `Q_t = T_t V(t)` (Theorem F.4) -/

/-- Open complex time domain containing `0` and star-shaped around `0`.
Covers both centered disks `Metric.ball 0 R` and shifted reverse-evolution disks `Metric.ball a R`. -/
def f4IsStarTimeDom (D_t : Set ℂ) : Prop :=
  IsOpen D_t ∧ (0 : ℂ) ∈ D_t ∧
  ∀ t ∈ D_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ D_t

/-- Pullback classical transport operator `(T_Φ f)(q) = f(Φ q)`. -/
def f4ClassicalPullback (Φ : F1PhasePt → F1PhasePt) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  fun q => f (Φ q)

/-- Holomorphic classical tube flow `(Φ, Ψ)` on star-shaped time domain `D_t`, passive parameter
domain `Ω_μ`, source tube `U_src`, target tube `U_tgt`, and ambient generator tube `U_big`
solving `T_0 = id` and `Ṫ_t = X_H T_t` (Theorem F.4). -/
def f4IsClassicalTubeFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t : Set ℂ) (Ω_μ : Set E) (U_src U_tgt U_big : Set F1PhasePt)
    (H : ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt) : Prop :=
  f4IsStarTimeDom D_t ∧ IsOpen Ω_μ ∧
  IsOpen U_src ∧ f1IsConic U_src ∧
  IsOpen U_tgt ∧ f1IsConic U_tgt ∧
  IsOpen U_big ∧ f1IsConic U_big ∧
  U_tgt ⊆ U_big ∧
  AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => H x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1IsHomog 1 U_big (H t μ)) ∧
  AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Φ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_big) ∧
  AnalyticOnNhd ℂ (fun x : ℂ × E × F1PhasePt => Ψ x.1 x.2.1 x.2.2) (D_t ×ˢ Ω_μ ×ˢ U_src) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_tgt, Φ t μ q ∈ U_src ∧ Ψ t μ (Φ t μ q) = q) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src, Ψ t μ z ∈ U_big ∧ Φ t μ (Ψ t μ z) = z) ∧
  (∀ μ ∈ Ω_μ, ∀ q ∈ U_big, Φ 0 μ q = q) ∧
  (∀ μ ∈ Ω_μ, ∀ z ∈ U_src, Ψ 0 μ z = z) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, ∀ c : ℂ, c ≠ 0 →
    Φ t μ (q.1, c • q.2) = ((Φ t μ q).1, c • (Φ t μ q).2)) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ z ∈ U_src, ∀ c : ℂ, c ≠ 0 →
    Ψ t μ (z.1, c • z.2) = ((Ψ t μ z).1, c • (Ψ t μ z).2)) ∧
  (∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_big, ∀ i : Fin 3,
    HasDerivAt (fun τ => (Φ τ μ q).1 i) (f1Poisson (H t μ) (fun w => (Φ t μ w).1 i) q) t ∧
    HasDerivAt (fun τ => (Φ τ μ q).2 i) (f1Poisson (H t μ) (fun w => (Φ t μ w).2 i) q) t)

/-- Explicit uniform Cauchy buffer datum for a classical tube flow `(Φ, Ψ)` on a star-shaped
compact time subset `S_t ⊆ D_t` bounded by `T`, parameter subset `S ⊆ Ω_μ`, source set `K_src`,
and ambient set `K_big`. -/
def f4HasTubeBuffers {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D_t S_t : Set ℂ) (T : ℝ) (Ω_μ S : Set E) (U_src U_big K_src K_big : Set F1PhasePt)
    (Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt) (δ ρ rB M_Φ : ℝ) : Prop :=
  0 ≤ T ∧ S_t ⊆ D_t ∧ (∀ t ∈ S_t, ‖t‖ ≤ T) ∧
  (∀ t ∈ S_t, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (σ : ℂ) * t ∈ S_t) ∧
  S ⊆ Ω_μ ∧ 0 < δ ∧ 0 < ρ ∧ 0 < rB ∧ 0 ≤ M_Φ ∧
  f4Thicken K_src δ δ ⊆ U_src ∧
  f4Thicken K_big ρ ρ ⊆ U_big ∧
  f4Thicken K_big rB rB ⊆ U_big ∧
  (∀ t ∈ S_t, ∀ μ ∈ S, ∀ z ∈ f4Thicken K_src δ δ,
    Ψ t μ z ∈ K_big ∧
    ∀ w ∈ f4PolyBall (Ψ t μ z) ρ ρ,
      ‖(Φ t μ w).1 - (Φ t μ (Ψ t μ z)).1‖ ≤ M_Φ ∧
      ‖(Φ t μ w).2 - (Φ t μ (Ψ t μ z)).2‖ ≤ M_Φ)

/-- Drop-prefix recursion for the Weyl-symbol interaction evolution `V(t)` solving
`V_0(t) = P_0`, `∂_t V_r(t) = ∑_{Δ=1}^r \widetilde D_Δ(t) V_{r-Δ}(t)`, `V_r(0) = P_r`
(`eq:gg-op-flow-interaction-bound`). -/
def f4WeylInteractPrefix (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) : ℕ → ℂ → F1DropSym
  | 0 => fun _ k y p => if k = 0 then P 0 y p else 0
  | r + 1 =>
      let prev := f4WeylInteractPrefix B Φ Ψ P r
      fun t k y p =>
        if k ≤ r then prev t k y p
        else if k = r + 1 then
          P (r + 1) y p +
            ∫ s in (0 : ℝ)..1,
              t * ∑ Δ ∈ Finset.Icc 1 (r + 1),
                f4ConjDropOp (B ((s : ℂ) * t)) (Φ ((s : ℂ) * t)) (Ψ ((s : ℂ) * t)) Δ
                  (f1Piece (prev ((s : ℂ) * t)) (r + 1 - Δ)) (y, p)
        else 0

/-- Weyl-symbol interaction evolution `V(t)` (drop-indexed). -/
def f4WeylInteract (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (t : ℂ) : F1DropSym :=
  fun r y p => f4WeylInteractPrefix B Φ Ψ P r t r y p

/-- Weyl-symbol quantized transport `Q_t^W(P) = T_t(V(t))`. -/
def f4WeylTransport (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (t : ℂ) : F1DropSym :=
  fun r y p => f4WeylInteract B Φ Ψ P t r (Φ t (y, p)).1 (Φ t (y, p)).2

/-- Normal-symbol quantized transport `Q_t(P)` on drop-indexed symbols, via Weyl conversion. -/
def f4NormalTransportDrop (B_norm : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P_norm : F1DropSym) (t : ℂ) : F1DropSym :=
  f1WeylToNormal
    (f4WeylTransport (fun τ => f1NormalToWeyl (B_norm τ)) Φ Ψ (f1NormalToWeyl P_norm) t)

/-- Normal-symbol quantized transport `Q_t(P)` on `ℤ`-graded symbols of order `≤ m`. -/
def f4NormalTransportZ (B_norm : ℂ → F1ZSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (m : ℤ) (P : F1ZSym) (t : ℂ) : F1ZSym :=
  f1OfDrop m (f4NormalTransportDrop (fun τ => f1ToDrop 1 (B_norm τ)) Φ Ψ (f1ToDrop m P) t)

/-- Reverse-evolution generator `B^{rev}_{t0}(s) = -B(t0 - s)` (drop-indexed). -/
def f4RevGen (B : ℂ → F1DropSym) (t0 s : ℂ) : F1DropSym :=
  fun r y p => -(B (t0 - s) r y p)

/-- Reverse-evolution classical pullback map `Φ^{rev}_{t0}(s) = Ψ(t0) ∘ Φ(t0 - s)`. -/
def f4RevPhi (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (t0 s : ℂ) (q : F1PhasePt) : F1PhasePt :=
  Ψ t0 (Φ (t0 - s) q)

/-- Reverse-evolution classical inverse map `Ψ^{rev}_{t0}(s) = Ψ(t0 - s) ∘ Φ(t0)`. -/
def f4RevPsi (Φ Ψ : ℂ → F1PhasePt → F1PhasePt) (t0 s : ℂ) (z : F1PhasePt) : F1PhasePt :=
  Ψ (t0 - s) (Φ t0 z)

/-- Weyl-symbol output Gevrey-1 base constant `2 * (A_P + 2 * D * (1 + q))`
(`eq:gg-op-flow-output-bound`). -/
def f4FlowOutputBase (A_P D M_1 T : ℝ) : ℝ :=
  2 * (A_P + 2 * D * (1 + 16 * M_1 * D * T))

/-! ### 3. Negative-Order Unit Evolution `C' = R C`, `C(0) = 1` (Lemma F.5) -/

/-- Drop-prefix recursion for `C' = R ∘ C`, `C(0) = 1` (Lemma F.5), where `R t l = R_{-1-l}(t)`. -/
def f4NegUnitPrefix (R : ℂ → F1DropSym) : ℕ → ℂ → F1DropSym
  | 0 => fun _ => f1DropOne
  | r + 1 =>
      let prev := f4NegUnitPrefix R r
      fun t k y p =>
        if k ≤ r then prev t k y p
        else if k = r + 1 then
          ∫ s in (0 : ℝ)..1,
            t * f1DropProd (R ((s : ℂ) * t)) (prev ((s : ℂ) * t)) r y p
        else 0

/-- Drop-indexed normalized order-zero unit `C(t)` solving `C' = R ∘ C`, `C(0) = 1`. -/
def f4NegUnitDrop (R : ℂ → F1DropSym) (t : ℂ) : F1DropSym :=
  fun r y p => f4NegUnitPrefix R r t r y p

/-- `ℤ`-graded normalized order-zero unit `C(t) ∈ 1 + F_{-1}` solving `C' = R ∘ C`, `C(0) = 1`. -/
def f4NegUnitZ (R : ℂ → F1ZSym) (t : ℂ) : F1ZSym :=
  f1OfDrop 0 (f4NegUnitDrop (fun τ => f1ToDrop (-1) (R τ)) t)

/-- Drop-prefix recursion for the right-multiplication inverse `B' = -B ∘ R`, `B(0) = 1`. -/
def f4NegUnitInvPrefix (R : ℂ → F1DropSym) : ℕ → ℂ → F1DropSym
  | 0 => fun _ => f1DropOne
  | r + 1 =>
      let prev := f4NegUnitInvPrefix R r
      fun t k y p =>
        if k ≤ r then prev t k y p
        else if k = r + 1 then
          -(∫ s in (0 : ℝ)..1,
              t * f1DropProd (prev ((s : ℂ) * t)) (R ((s : ℂ) * t)) r y p)
        else 0

/-- Drop-indexed inverse unit `C(t)^{-1}` solving `B' = -B ∘ R`, `B(0) = 1`. -/
def f4NegUnitInvDrop (R : ℂ → F1DropSym) (t : ℂ) : F1DropSym :=
  fun r y p => f4NegUnitInvPrefix R r t r y p

/-- `ℤ`-graded inverse unit `C(t)^{-1} ∈ 1 + F_{-1}` solving `B' = -B ∘ R`, `B(0) = 1`. -/
def f4NegUnitInvZ (R : ℂ → F1ZSym) (t : ℂ) : F1ZSym :=
  f1OfDrop 0 (f4NegUnitInvDrop (fun τ => f1ToDrop (-1) (R τ)) t)

/-- Lemma F.5 Gevrey-1 factorial bound `e^{2 M_R T} * (2 D_R)^r * r!` (`eq:gg-op-negative-unit-bound`). -/
def f4NegUnitBound (M_R D_R T : ℝ) (r : ℕ) : ℝ :=
  Real.exp (2 * M_R * T) * (2 * D_R) ^ r * (r.factorial : ℝ)

/-! ### 4. Holomorphic Symbol Families, Relative Normalized Inner Units, and Parameter Jets (Lemma F.8) -/

/-- Jointly holomorphic, homogeneous formal-analytic family of `ℤ`-graded symbols of order `≤ m`
on `Ω × U`. -/
def f4FamilyIsFormalAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym) : Prop :=
  IsOpen Ω ∧ IsOpen U ∧ f1IsConic U ∧
  (∀ μ ∈ Ω, f1InFiltration m U (P μ)) ∧
  (∀ r : ℕ,
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 (m - r) x.2.1 x.2.2) (Ω ×ˢ U) ∧
    ∀ μ ∈ Ω, f1IsHomog (m - r) U (f1ZPiece (P μ) (m - r)))

/-- Jointly analytic family of `ℤ`-graded symbols of order `≤ m` on `Ω × U` with uniform
Gevrey-1 factorial bounds on all compact product subsets `S × K ⊆ Ω × U`. -/
def f4FamilyIsAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (Ω : Set E) (U : Set F1PhasePt) (P : E → F1ZSym) : Prop :=
  f4FamilyIsFormalAnalytic m Ω U P ∧
  ∀ (S : Set E) (K : Set F1PhasePt), IsCompact S → S ⊆ Ω → IsCompact K → K ⊆ U →
    ∃ M A : ℝ, f1DropHasUniformGevrey S K (fun μ => f1ToDrop m (P μ)) M A

/-- Coordinate difference family `Δ_i(μ) = ψ_μ(y_i) - y_i` for a family of local automorphisms
`ψ_μ` (Lemma F.8). -/
def f4CoordDiff {E : Type} (ψ : E → F1ZSym → F1ZSym) (μ : E) (i : Fin 3) : F1ZSym :=
  f1ZSub (ψ μ (f1ZCoordY i)) (f1ZCoordY i)

/-- Lemma F.8 final Gevrey-1 factorial bound `r! * [4 D (1 + 4 M_1 D)]^r`
(`eq:gg-op-relative-inner-final-bound`). -/
def f4RelInnerBound (M_1 D : ℝ) (r : ℕ) : ℝ :=
  (r.factorial : ℝ) * (4 * D * (1 + 4 * M_1 * D)) ^ r

/-- 1-parameter Taylor `N`-jet around `a0 : ℂ` of a family `P : ℂ → F1ZSym`,
viewed in `F1JetSym N = ℰ ⊗ A_N`. -/
def f4ParamJet (N : ℕ) (a0 : ℂ) (P : ℂ → F1ZSym) : F1JetSym N :=
  f1JetOfCoeffs N fun k d y p =>
    ((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => P a d y p) a0

/-- 1-parameter Taylor `N`-jet around `a0 : ℂ` of a scalar symbol family `f : ℂ → F1PhasePt → ℂ`. -/
def f4ParamScalarJet (N : ℕ) (a0 : ℂ) (f : ℂ → F1PhasePt → ℂ) :
    F1PhasePt → Amplitude.JetAlgebra N :=
  fun q =>
    ∑ k ∈ Finset.range (N + 1),
      (((k.factorial : ℂ))⁻¹ * iteratedDeriv k (fun a => f a q) a0) •
        (Amplitude.parameter N) ^ k

/-- `A_N`-valued Euler inner-unit prefix recursion (`eq:gg-op-relative-inner-euler` in finite jets)
for `Δ : Fin 3 → F1JetSym N` in `F_{-2} ⊗ A_N`. -/
def f4JetEulerPrefix (N : ℕ) (Δ : Fin 3 → F1JetSym N) : ℕ → F1JetSym N
  | 0 => f1JetOne N
  | r + 1 =>
      let prev := f4JetEulerPrefix N Δ r
      fun d y p =>
        if 0 < d then 0
        else if (0 - d).toNat ≤ r then prev d y p
        else if (0 - d).toNat = r + 1 then
          (-((r + 1 : ℂ))⁻¹) •
            ∑ i : Fin 3, (p i) • f1JetProd N (-2) 0 (Δ i) prev (-((r + 2 : ℕ) : ℤ)) y p
        else 0

/-- `A_N`-valued normalized inner unit constructed by the Euler recursion from `Δ ∈ F_{-2} ⊗ A_N`. -/
def f4JetEulerInnerUnit (N : ℕ) (Δ : Fin 3 → F1JetSym N) : F1JetSym N :=
  fun d y p =>
    if 0 < d then 0
    else f4JetEulerPrefix N Δ (0 - d).toNat d y p

/-! ### 5. Analytic Relative Coherent Descent (Theorem F.6) and Finite Comparison (Proposition F.7) -/

/-- Reverse overlap generator `B_{ji} = -φ_{ji}(B_{ij})` (`eq:gg-op-analytic-inverse-generator`). -/
def f4ReverseGen (φ_ji : F1ZSym → F1ZSym) (B_ij : F1ZSym) : F1ZSym :=
  f1ZSmul (-1) (φ_ji B_ij)

/-- Triple defect automorphism `D_{ijk}(P) = φ_{ij}(φ_{jk}(φ_{ki}(P)))`. -/
def f4TripleAuto (φ_ij φ_jk φ_ki : F1ZSym → F1ZSym) (P : F1ZSym) : F1ZSym :=
  φ_ij (φ_jk (φ_ki P))

/-- Triple coherence generator `R_{ijk} = B_{ij} + φ_{ij}(B_{jk}) - D_{ijk}(B_{ik})`
(`eq:gg-op-analytic-triple-generator`). -/
def f4TripleGen (φ_ij φ_jk φ_ki : F1ZSym → F1ZSym) (B_ij B_jk B_ik : F1ZSym) : F1ZSym :=
  f1ZSub (f1ZAdd B_ij (φ_ij B_jk)) (f4TripleAuto φ_ij φ_jk φ_ki B_ik)

/-- Oriented analytic overlap comparison map constructed from forward tube flow `(Φ, Ψ)` and
skew lift `B` on forward edges (`isFwd i j = true`), identity on diagonal (`i = j`), and literal
reverse evolution `φ_{ji} = φ_{ij}^{-1}` on reverse edges (`eq:gg-op-analytic-inverse-generator`). -/
def f4OrientedOverlapMap {ι : Type} [DecidableEq ι]
    (isFwd : ι → ι → Bool)
    (φ0 : ι → ι → F1ZSym → F1ZSym)
    (B : ι → ι → ℂ → F1ZSym)
    (Φ Ψ : ι → ι → ℂ → F1PhasePt → F1PhasePt)
    (i j : ι) (a : ℂ) (m : ℤ) (P : F1ZSym) : F1ZSym :=
  if i = j then φ0 i j P
  else if isFwd i j then
    f4NormalTransportZ (B i j) (Φ i j) (Ψ i j) m (φ0 i j P) a
  else
    φ0 i j
      (f4NormalTransportZ
        (fun s => f1ZSmul (-1) (B j i (a - s)))
        (f4RevPhi (Φ j i) (Ψ j i) a)
        (f4RevPsi (Φ j i) (Ψ j i) a)
        m P a)

/-- Oriented actual generator `B_{ij}(a)` equal to `0` on `i = j`, `B i j a` on forward edges,
and `-φ_{ij}(B_{ji}(a))` on reverse edges (`eq:gg-op-analytic-inverse-generator`). -/
def f4OrientedGen {ι : Type} [DecidableEq ι]
    (isFwd : ι → ι → Bool)
    (φ0 : ι → ι → F1ZSym → F1ZSym)
    (B : ι → ι → ℂ → F1ZSym)
    (Φ Ψ : ι → ι → ℂ → F1PhasePt → F1PhasePt)
    (i j : ι) (a : ℂ) : F1ZSym :=
  if i = j then f1ZZero
  else if isFwd i j then B i j a
  else f4ReverseGen (f4OrientedOverlapMap isFwd φ0 B Φ Ψ i j a 1) (B j i a)

/-- Oriented classical principal-symbol pullback `E_{ij}(a)` matching `f4OrientedOverlapMap`. -/
def f4OrientedClassicalAction {ι : Type} [DecidableEq ι]
    (isFwd : ι → ι → Bool)
    (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (Φ Ψ : ι → ι → ℂ → F1PhasePt → F1PhasePt)
    (i j : ι) (a : ℂ) (f : F1PhasePt → ℂ) : F1PhasePt → ℂ :=
  if i = j then E0 i j f
  else if isFwd i j then f4ClassicalPullback (Φ i j a) (E0 i j f)
  else E0 i j (f4ClassicalPullback (Ψ j i a) f)

/-- Analytic parameter-family compatibility for a fixed local microdifferential operator morphism
`(φ, E)` from `D_src` to `D_tgt`, extending `f1IsLocalOpMap` to jointly holomorphic Gevrey-1
families (satisfied by every fixed reference half-density transition `φ^0_{ij}`). -/
def f4IsAnalyticLocalOpMap (D_src D_tgt : Set F1PhasePt)
    (φ : F1ZSym → F1ZSym) (E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) : Prop :=
  f1IsLocalOpMap D_src D_tgt φ E ∧
  ∀ (E_p : Type) [NormedAddCommGroup E_p] [NormedSpace ℂ E_p]
    (Ω : Set E_p) (m : ℤ) (P : E_p → F1ZSym),
    f4FamilyIsAnalytic m Ω D_src P →
    f4FamilyIsAnalytic m Ω D_tgt (fun x => φ (P x))

/-- Sheaf-local nested-tube compatibility ensuring the oriented edge map `φ_{ij}(a)` maps
analytic symbols on conic open `V_src` to analytic symbols on conic open `W_tgt` without
requiring artificial global flow-invariance of bounded tubes. -/
def f4EdgeDomainCompat {ι E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
    (O_src O_tgt : ι → ι → Set F1PhasePt)
    (φ0 : ι → ι → F1ZSym → F1ZSym)
    (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt)
    (i j : ι) (V_src W_tgt : Set F1PhasePt) : Prop :=
  if i = j then
    f4IsAnalyticLocalOpMap V_src W_tgt (φ0 i j) (E0 i j)
  else if isFwd i j then
    ∃ W_mid : Set F1PhasePt,
      IsOpen W_mid ∧ f1IsConic W_mid ∧ W_mid ⊆ O_src i j ∧ W_tgt ⊆ O_tgt i j ∧
      f4IsAnalyticLocalOpMap V_src W_mid (φ0 i j) (E0 i j) ∧
      ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ W_tgt, Φ i j a μ q ∈ W_mid
  else
    ∃ W_mid : Set F1PhasePt,
      IsOpen W_mid ∧ f1IsConic W_mid ∧ W_mid ⊆ O_tgt j i ∧
      f4IsAnalyticLocalOpMap W_mid W_tgt (φ0 i j) (E0 i j) ∧
      ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ W_mid,
        Ψ j i a μ q ∈ V_src ∧ Ψ j i a μ q ∈ O_tgt j i

/-- Bounded holomorphic family of corrected contact overlaps on a common complex amplitude disk
`ball 0 R_a` containing `1` (`1 < R_a`) and passive parameter domain `Ω_μ` with an explicit
acyclic strictly-shrinking parent-restriction hierarchy
`U ⊃ O_big ⊃ O_mid ⊃ O_tgt ⊃ O_par ⊃ O ⊃ O3_par ⊃ O3 ⊃ O4` (zero 2-cycles or 3-cycles,
satisfiable on genuinely bounded contact domains; loose-coupled input to Theorem F.6 and
Proposition 9.7, instantiated by Theorem 6.3 in final assembly `T_9_10`). -/
def f4IsBoundedContactOverlapFamily {ι E : Type} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R_a : ℝ) (Ω_μ : Set E) (isFwd : ι → ι → Bool)
    (U : ι → Set F1PhasePt)
    (O_big O_src_big O_src O_mid O_tgt O_par O : ι → ι → Set F1PhasePt)
    (O3_par O3 : ι → ι → ι → Set F1PhasePt)
    (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ0 : ι → ι → F1ZSym → F1ZSym)
    (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (H : ι → ι → ℂ → E → F1PhasePt → ℂ)
    (Φ Ψ : ι → ι → ℂ → E → F1PhasePt → F1PhasePt) : Prop :=
  1 < R_a ∧ IsOpen Ω_μ ∧
  (∀ i j, i ≠ j → isFwd i j = !isFwd j i) ∧
  (∀ i, isFwd i i = false) ∧
  f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 ∧
  (∀ i, U i ⊆ f1ConicSector) ∧
  (∀ i j,
    IsOpen (O_big i j) ∧ f1IsConic (O_big i j) ∧ O_big i j ⊆ U i ∧
    IsOpen (O_src_big i j) ∧ f1IsConic (O_src_big i j) ∧
    IsOpen (O_src i j) ∧ f1IsConic (O_src i j) ∧ O_src i j ⊆ O_src_big i j ∧
    IsOpen (O_mid i j) ∧ f1IsConic (O_mid i j) ∧ O_mid i j ⊆ O_big i j ∧
    IsOpen (O_tgt i j) ∧ f1IsConic (O_tgt i j) ∧ O_tgt i j ⊆ O_mid i j ∧
    IsOpen (O_par i j) ∧ f1IsConic (O_par i j) ∧ O_par i j ⊆ O_tgt i j ∧
    O i j ⊆ O_par i j) ∧
  (∀ i j k,
    IsOpen (O3_par i j k) ∧ f1IsConic (O3_par i j k) ∧
    O3_par i j k ⊆ O_par i j ∧ O3_par i j k ⊆ O_par i k ∧
    O3 i j k ⊆ O3_par i j k) ∧
  (∀ i j, isFwd i j = true →
    f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ
      (O_src_big i j) (O_mid i j) (O_big i j) (H i j) (Φ i j) (Ψ i j) ∧
    f4IsClassicalTubeFlow (Metric.ball (0 : ℂ) R_a) Ω_μ
      (O_src i j) (O_tgt i j) (O_big i j) (H i j) (Φ i j) (Ψ i j) ∧
    (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ z ∈ O_src i j, Ψ i j a μ z ∈ O_mid i j) ∧
    (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Ω_μ, ∀ q ∈ O_par i j,
      Ψ i j a μ (Φ i j (((1 - σ : ℝ) : ℂ) * a) μ q) ∈ O_tgt i j)) ∧
  (∀ i j, f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (U j) (O_par i j)) ∧
  (∀ i j, f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (O_par j i) (O i j)) ∧
  (∀ i j k, f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (O j k) (O3_par i j k)) ∧
  (∀ i j k, f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (O3_par j k i) (O3 i j k)) ∧
  (∀ i j k l, f4EdgeDomainCompat R_a Ω_μ isFwd O_src O_tgt φ0 E0 Φ Ψ i j (O3 j k l) (O4 i j k l)) ∧
  (∀ i j, isFwd i j = true → ∀ (W : Set F1PhasePt) (m : ℤ) (Q : F1ZSym),
    IsOpen W → f1IsConic W → W ⊆ O_src i j →
    (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ O i j, Φ i j a μ q ∈ W) →
    f1ZIsAnalytic m W Q →
    f1ZEqOn W (φ0 i j (φ0 j i Q)) Q) ∧
  (∀ i j k m Q, f1ZIsAnalytic m (O_par i k) Q →
    f1ZEqOn (O3 i j k) (φ0 i j (φ0 j k (φ0 k i Q))) Q) ∧
  (∀ i j k m P, f1ZIsAnalytic m (O_par k i) P →
    f1ZEqOn (O3 i j k) (φ0 i j (φ0 j k P)) (φ0 i k P)) ∧
  (∀ i j k, ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ, ∀ q ∈ O3 i j k,
    ∀ f : F1PhasePt → ℂ, AnalyticOnNhd ℂ f (O_par k i) →
      f4OrientedClassicalAction isFwd E0 (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ)
        i j a
        (f4OrientedClassicalAction isFwd E0 (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ)
          j k a f) q =
      f4OrientedClassicalAction isFwd E0 (fun u v τ => Φ u v τ μ) (fun u v τ => Ψ u v τ μ)
        i k a f q)

/-- Full analytic edge transport map properties on a compatible source/target pair `(V_src, W_tgt)`:
joint `(a, μ)` Gevrey-1 analyticity, fixed-`μ` initial value `φ(0, μ) = φ0` and Leibniz evolution
ODE `∂_a φ(P) = [B_act, φ(P)] + φ(P')`, congruence, filtration consistency, unitality, linearity,
multiplicativity, adjoint preservation, principal-symbol action `E_cl`, and pointwise analyticity. -/
def f4IsEdgeTransportMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R_a : ℝ) (Ω_μ : Set E) (V_src W_tgt : Set F1PhasePt)
    (φ0 : F1ZSym → F1ZSym)
    (φ : ℂ → E → ℤ → F1ZSym → F1ZSym)
    (B_act : ℂ → E → F1ZSym)
    (E_cl : ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) : Prop :=
  (∀ (m : ℤ) (P : (ℂ × E) → F1ZSym),
    f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) V_src P →
    f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) W_tgt (fun x => φ x.1 x.2 m (P x))) ∧
  (∀ (m : ℤ) (μ : E) (P : ℂ → F1ZSym), μ ∈ Ω_μ →
    f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) V_src P →
    f4FamilyIsAnalytic m (Metric.ball (0 : ℂ) R_a) W_tgt (fun a => φ a μ m (P a)) ∧
    f1ZEqOn W_tgt (φ 0 μ m (P 0)) (φ0 (P 0)) ∧
    ∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ d : ℤ, d ≤ m → ∀ q ∈ W_tgt,
      HasDerivAt (fun τ => φ τ μ m (P τ) d q.1 q.2)
        (f1ZComm 1 m (B_act a μ) (φ a μ m (P a)) d q.1 q.2 +
          φ a μ m (fun e y p => deriv (fun τ => P τ e y p) a) d q.1 q.2) a) ∧
  (∀ (a : ℂ) (μ : E), a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ →
    (∀ (m : ℤ) (P1 P2 : F1ZSym), f1ZEqOn V_src P1 P2 → f1ZEqOn W_tgt (φ a μ m P1) (φ a μ m P2)) ∧
    (∀ (m m' : ℤ) (P : F1ZSym), m ≤ m' → f1ZIsAnalytic m V_src P →
      f1ZEqOn W_tgt (φ a μ m' P) (φ a μ m P)) ∧
    f1ZEqOn W_tgt (φ a μ 0 f1ZOne) f1ZOne ∧
    (∀ (m : ℤ) (c : ℂ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic m V_src P2 →
      f1ZEqOn W_tgt (φ a μ m (f1ZAdd P1 P2)) (f1ZAdd (φ a μ m P1) (φ a μ m P2)) ∧
      f1ZEqOn W_tgt (φ a μ m (f1ZSmul c P1)) (f1ZSmul c (φ a μ m P1))) ∧
    (∀ (m n : ℤ) (P1 P2 : F1ZSym), f1ZIsAnalytic m V_src P1 → f1ZIsAnalytic n V_src P2 →
      f1ZEqOn W_tgt (φ a μ (m + n) (f1ZProd m n P1 P2)) (f1ZProd m n (φ a μ m P1) (φ a μ n P2))) ∧
    (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
      f1ZEqOn W_tgt (φ a μ m (f1ZAdjoint m P)) (f1ZAdjoint m (φ a μ m P))) ∧
    (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P →
      ∀ q ∈ W_tgt, f1Principal m (φ a μ m P) q = E_cl a μ (f1Principal m P) q) ∧
    (∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m V_src P → f1ZIsAnalytic m W_tgt (φ a μ m P)))

/-- Analytic relative coherent operator descent predicate `(φ, B_act, C, E_cl)` on common amplitude
disk `ball 0 R_a` (`1 < R_a`), passive parameter domain `Ω_μ`, and acyclic parent hierarchy
`(U, O_par, O, O3_par, O3, O4)` (Theorem F.6, reused directly by Proposition F.7 and Appendices
G and H). -/
def f4IsAnalyticRelativeDescent {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R_a : ℝ) (Ω_μ : Set E)
    (U : ι → Set F1PhasePt) (O_par O : ι → ι → Set F1PhasePt)
    (O3_par O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
    (φ0 : ι → ι → F1ZSym → F1ZSym)
    (φ : ι → ι → ℂ → E → ℤ → F1ZSym → F1ZSym)
    (B_act : ι → ι → ℂ → E → F1ZSym)
    (C : ι → ι → ι → ℂ → E → F1ZSym)
    (E_cl : ι → ι → ℂ → E → (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) : Prop :=
  1 < R_a ∧ IsOpen Ω_μ ∧
  (∀ i j, f4IsEdgeTransportMap R_a Ω_μ (U j) (O_par i j) (φ0 i j) (φ i j) (B_act i j) (E_cl i j)) ∧
  (∀ i j, f4IsEdgeTransportMap R_a Ω_μ (U j) (O i j) (φ0 i j) (φ i j) (B_act i j) (E_cl i j)) ∧
  (∀ i j, f4IsEdgeTransportMap R_a Ω_μ (O_par j i) (O i j) (φ0 i j) (φ i j) (B_act i j) (E_cl i j)) ∧
  (∀ i j k, f4IsEdgeTransportMap R_a Ω_μ (O j k) (O3_par i j k) (φ0 i j) (φ i j) (B_act i j) (E_cl i j)) ∧
  (∀ i j k, f4IsEdgeTransportMap R_a Ω_μ (O3_par j k i) (O3 i j k) (φ0 i j) (φ i j) (B_act i j) (E_cl i j)) ∧
  (∀ i j k l, f4IsEdgeTransportMap R_a Ω_μ (O3 j k l) (O4 i j k l) (φ0 i j) (φ i j) (B_act i j) (E_cl i j)) ∧
  (∀ i j m a μ P, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (U i) P →
    f1ZEqOn (O i j) (φ i j a μ m (φ j i a μ m P)) P) ∧
  (∀ i j k,
    f4FamilyIsAnalytic 0 (Metric.ball (0 : ℂ) R_a ×ˢ Ω_μ) (O3 i j k)
      (fun x => C i j k x.1 x.2) ∧
    (∀ a ∈ Metric.ball (0 : ℂ) R_a, ∀ μ ∈ Ω_μ,
      f1FirstUnitClass (O3 i j k) (C i j k a μ) ∧
      f1ZEqOn (O3 i j k)
        (f1ZProd 0 0 (f1ZAdjoint 0 (C i j k a μ)) (C i j k a μ)) f1ZOne ∧
      f1ZEqOn (O3 i j k)
        (f1ZProd 0 0 (C i j k a μ) (f1ZAdjoint 0 (C i j k a μ))) f1ZOne) ∧
    (∀ μ ∈ Ω_μ, f1ZEqOn (O3 i j k) (C i j k 0 μ) f1ZOne)) ∧
  (∀ i j k m a μ P, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (U k) P →
    f1ZEqOn (O3 i j k) (φ i j a μ m (φ j k a μ m P))
      (f1ZProd m 0 (f1ZProd 0 m (C i j k a μ) (φ i k a μ m P))
        (f1ZAdjoint 0 (C i j k a μ)))) ∧
  (∀ i j k m a μ P, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ → f1ZIsAnalytic m (O_par k i) P →
    f1ZEqOn (O3 i j k) (φ i j a μ m (φ j k a μ m P))
      (f1ZProd m 0 (f1ZProd 0 m (C i j k a μ) (φ i k a μ m P))
        (f1ZAdjoint 0 (C i j k a μ)))) ∧
  (∀ i j k l a μ, a ∈ Metric.ball (0 : ℂ) R_a → μ ∈ Ω_μ →
    f1ZEqOn (O4 i j k l)
      (f1ZProd 0 0 (C i j k a μ) (C i k l a μ))
      (f1ZProd 0 0 (φ i j a μ 0 (C j k l a μ)) (C i j l a μ)))
/-- Scaled finite-jet generator `B_N(t, ε) = ε B(t ε) (mod ε^{N+1}) = ∑_{k=0}^{N-1} t^k ε^{k+1} b_k`
(`eq:gg-op-finite-fundamental-unit`). -/
def f4FinitePathGen (N : ℕ) (b : ℕ → F1ZSym) (t : ℂ) : F1JetSym N :=
  f1JetOfCoeffs N fun k =>
    if k = 0 then f1ZZero else f1ZSmul (t ^ (k - 1)) (b (k - 1))

/-- Recursive `ε^m`-coefficient `c_m` of the finite fundamental unit
`U_N(t, ε) = ∑_{m=0}^N (t ε)^m c_m`: `c_0 = 1`, `c_{m+1} = (m+1)⁻¹ ∑_{k=0}^m b_k ∘ c_{m-k}`
(`eq:gg-op-finite-fundamental-unit`). -/
def f4FiniteFundCoeff (b : ℕ → F1ZSym) : ℕ → F1ZSym
  | 0 => f1ZOne
  | m + 1 =>
      f1ZSmul (((m + 1 : ℕ) : ℂ))⁻¹
        (fun d y p =>
          ∑ k ∈ Finset.range (m + 1),
            f1ZProd 1 ((m - k : ℕ) : ℤ) (b k) (f4FiniteFundCoeff b (m - k)) d y p)

/-- Finite fundamental unit `U_N(t, ε)` solving `∂_t U_N(t, ε) = B_N(t, ε) ∘ U_N(t, ε)`,
`U_N(0, ε) = 1` over `A_N` (`eq:gg-op-finite-fundamental-unit`). -/
def f4FiniteFundUnitAt (N : ℕ) (b : ℕ → F1ZSym) (t : ℂ) : F1JetSym N :=
  f1JetOfCoeffs N fun m => f1ZSmul (t ^ m) (f4FiniteFundCoeff b m)

/-- Finite fundamental unit `U_N = U_N(1, ε)` at `t = 1` (`eq:gg-op-finite-fundamental-unit`). -/
def f4FiniteFundUnit (N : ℕ) (b : ℕ → F1ZSym) : F1JetSym N :=
  f4FiniteFundUnitAt N b 1

/-- Normalized filtered inner equivalence `W_N = U_N ∘ (U_N^{old})^{-1}` between the analytic
fundamental unit `U_N` and the auxiliary Theorem F.1 exponential `U_N^{old}` (Proposition F.7). -/
def f4FiniteEquivUnit (N : ℕ) (U_an B_old : F1JetSym N) : F1JetSym N :=
  f1JetProd N N N U_an (f1JetExp N (f1JetNeg N B_old))

/-- Exact triple change law `W_{ij} ∘ φ^{old}_{ij}(W_{jk}) ∘ C^{old}_{ijk} ∘ W_{ik}^*`
(`eq:gg-op-analytic-finite-triple-change`). -/
def f4FiniteTripleChange (N : ℕ) (φ_old_ij : F1JetSym N → F1JetSym N)
    (W_ij W_jk W_ik C_old_ijk : F1JetSym N) : F1JetSym N :=
  f1JetProd N 0 0
    (f1JetProd N 0 0
      (f1JetProd N 0 0 W_ij (φ_old_ij W_jk))
      C_old_ijk)
    (f1JetAdjoint N 0 W_ik)

end ProjectiveTwistorEinsteinGerms.Cards
