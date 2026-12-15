module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

/-!
# Appendix F.1 Local Half-Density Operator Model and Theorem F.1 Finite-Amplitude Descent
(`T_f_1_local_model_and_finite_descent_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Appendix F.1 and Theorem F.1 (manuscript lines 3776–3868):

1. **Normal symbol algebra and principal commutator (§F.1, `eq:gg-op-symbol-product`)**:
   Unitality, associativity, Gevrey-1 analytic closure of the normal symbol product `P ∘ Q`,
   order-bound independence on `F_m`, and `σ_{m+n-1}[P, Q] = {σ_m P, σ_n Q}_can`.
2. **Formal complex-linear adjoint and Weyl conversion (§F.1, `eq:gg-op-adjoint-bound`)**:
   Product reversal `(P ∘ Q)^* = Q^* ∘ P^*`, involutivity `(P^*)^* = P`, `1^* = 1`,
   principal symbol sign `σ_m(P^*) = (-1)^m σ_m(P)`, mutual inversion of the Weyl conversions
   `exp(± ½ ∑ ∂_{y_i} ∂_{p_i})`, and momentum-negation adjoint in Weyl symbols.
3. **Skew order-one lift `B(H)` and uniform analytic factorial Cauchy bound (§F.1)**:
   `B(H)^* = -B(H)`, `σ_1 B(H) = H`, analytic Gevrey-1 bound `‖B(H)_{1-k}‖ ≤ M (3/(rY rP))^k k!`
   uniform across bounded holomorphic families of `H`.
4. **Positive and negative source operator lifts (§F.1, `eq:gg-op-general-negative`,
   `eq:gg-op-negative-example`) and skew commutator**:
   Positive source symbol `p₀ F_{w¹} - p₁ F_{w⁰}`, general negative source mode identity
   matching `f1HomLift (p9NegLift (f1NegDualMode U r a j))`, explicit example `F_{-6} = 24/ζ ↦
   H_- = -4 ζ K³ / (p₀ p₁)`, and `σ_1[B(h), B(k)] = t {h, k}`.
5. **Theorem F.1 (Coherent finite-amplitude overlaps over `A_N = JetAlgebra N`,
   `eq:gg-op-finite-comparisons`, `eq:gg-op-coherence`)**:
   At every amplitude order `N`, for any reference half-density atlas and corrected overlap
   Hamiltonian logs in `ε A_N` obeying the classical contact cocycle, `U_{ij} = exp(B_{ij})`,
   `φ_{ij} = Ad(U_{ij}) φ^0_{ij}`, and `C_{ijk} = U_{ij} φ^0_{ij}(U_{jk}) U_{ik}^{-1}` satisfy
   filtration preservation, unitarity and adjoint preservation, principal symbol = classical
   contact action, `C_{ijk} ∈ 1 + F_{-1} ⊗ A_N`, `C_{ijk}^* C_{ijk} = 1`, exact triple and
   quadruple coherence, exact inverse orientation, exact commutation with amplitude truncation
   `N + 1 → N`, and a concrete non-vacuity witness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Appendix F.1 (fixed local half-density operator model) and Theorem F.1 (coherent
finite-amplitude overlaps over `A_N = JetAlgebra N` with exact truncation compatibility). -/
def T_f_1_local_model_and_finite_descent_v1 : Prop :=
  -- (1) Normal symbol product: unitality, associativity, analytic closure, order-bound
  --     independence, and principal commutator σ_{m+n-1}[P, Q] = {σ_m P, σ_n Q}_can.
  (∀ (U : Set F1PhasePt) (m n l : ℤ) (P Q R : F1DropSym),
      f1DropIsAnalytic m U P → f1DropIsAnalytic n U Q → f1DropIsAnalytic l U R →
      (∀ k, ∀ q ∈ U, f1DropProd f1DropOne P k q.1 q.2 = P k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U, f1DropProd P f1DropOne k q.1 q.2 = P k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U,
        f1DropProd (f1DropProd P Q) R k q.1 q.2 =
          f1DropProd P (f1DropProd Q R) k q.1 q.2) ∧
      f1DropIsAnalytic (m + n) U (f1DropProd P Q)) ∧
  (∀ (U : Set F1PhasePt) (m m' n n' : ℤ) (P Q : F1ZSym),
      m ≤ m' → n ≤ n' → f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q →
      f1ZEqOn U (f1ZProd m' n' P Q) (f1ZProd m n P Q) ∧
      f1ZEqOn U (f1ZAdjoint m' P) (f1ZAdjoint m P) ∧
      f1InFiltration (m + n - 1) U (f1ZComm m n P Q) ∧
      ∀ q ∈ U,
        f1Principal (m + n - 1) (f1ZComm m n P Q) q =
          f1Poisson (f1Principal m P) (f1Principal n Q) q) ∧
  -- (2) Formal complex-linear adjoint and Weyl conversion.
  (∀ (U : Set F1PhasePt) (m n : ℤ) (P Q : F1DropSym),
      f1DropIsAnalytic m U P → f1DropIsAnalytic n U Q →
      f1DropIsAnalytic m U (f1DropAdjoint P) ∧
      (∀ k, ∀ q ∈ U, f1DropAdjoint f1DropOne k q.1 q.2 = f1DropOne k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U, f1DropAdjoint (f1DropAdjoint P) k q.1 q.2 = P k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U,
        f1DropAdjoint (f1DropProd P Q) k q.1 q.2 =
          f1DropProd (f1DropAdjoint Q) (f1DropAdjoint P) k q.1 q.2) ∧
      (∀ q ∈ U, f1DropAdjoint P 0 q.1 q.2 = (-1 : ℂ) ^ m * P 0 q.1 q.2) ∧
      (∀ k, ∀ q ∈ U, f1NormalToWeyl (f1WeylToNormal P) k q.1 q.2 = P k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U, f1WeylToNormal (f1NormalToWeyl P) k q.1 q.2 = P k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U,
        f1NormalToWeyl (f1DropAdjoint (f1WeylToNormal P)) k q.1 q.2 = P k q.1 (-q.2))) ∧
  -- (3) Skew order-one lift B(H) and uniform analytic factorial Cauchy bound.
  (∀ (U : Set F1PhasePt) (H : F1PhasePt → ℂ),
      IsOpen U → f1IsConic U → AnalyticOnNhd ℂ H U → f1IsHomog 1 U H →
      f1DropIsAnalytic 1 U (f1SkewLift H) ∧
      (∀ q ∈ U, f1SkewLift H 0 q.1 q.2 = H q) ∧
      (∀ k, ∀ q ∈ U, f1DropAdjoint (f1SkewLift H) k q.1 q.2 = -f1SkewLift H k q.1 q.2)) ∧
  (∀ (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (H : ι → F1PhasePt → ℂ) (rY rP M : ℝ),
      IsOpen U → f1IsConic U → 0 < rY → 0 < rP → 0 ≤ M →
      (∀ μ ∈ S, AnalyticOnNhd ℂ (H μ) U ∧ f1IsHomog 1 U (H μ)) →
      (∀ q ∈ K, Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP ⊆ U) →
      (∀ μ ∈ S, ∀ q ∈ K, ∀ z ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP,
        ‖H μ z‖ ≤ M) →
      f1DropHasUniformGevrey S K (fun μ => f1SkewLift (H μ)) M (3 / (rY * rP))) ∧
  -- (4) Positive source operator, general negative source symbol (eq:gg-op-general-negative),
  --     explicit example F_{-6} = 24/ζ (eq:gg-op-negative-example), and skew commutator.
  (∀ (V : Set F1Coord) (F : F1Coord → ℂ),
      IsOpen V → AnalyticOnNhd ℂ F V →
      let U : Set F1PhasePt := {q ∈ f1ConicSector | q.1 ∈ V}
      f1IsHomog 1 U (f1PosSourceSym F) ∧
      (∀ q ∈ U, f1PosSourceSym F q = f1HomLift (p9PosLift F) q) ∧
      f1DropIsAnalytic 1 U (f1SkewLift (f1PosSourceSym F)) ∧
      (∀ q ∈ U, f1SkewLift (f1PosSourceSym F) 0 q.1 q.2 = f1PosSourceSym F q) ∧
      (∀ k, ∀ q ∈ U,
        f1DropAdjoint (f1SkewLift (f1PosSourceSym F)) k q.1 q.2 =
          -f1SkewLift (f1PosSourceSym F) k q.1 q.2)) ∧
  (∀ (Uarr : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ), a ≤ r → j ≤ r + 4 →
      let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
      f1IsHomog 1 S (f1NegSourceMode Uarr r a j) ∧
      ∀ q ∈ S, f1NegSourceMode Uarr r a j q = f1HomLift (p9NegLift (f1NegDualMode Uarr r a j)) q) ∧
  (let Uex : ℕ → ℕ → ℕ → ℂ := fun r a j => if r = 0 ∧ a = 0 ∧ j = 0 then 24 else 0
   let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
   (∀ q ∈ S, f1NegSourcePartialSum Uex 0 q = f1NegExampleSym q) ∧
   f1DropIsAnalytic 1 S (f1SkewLift f1NegExampleSym) ∧
   (∀ q ∈ S, f1SkewLift f1NegExampleSym 0 q.1 q.2 = f1NegExampleSym q) ∧
   (∀ k, ∀ q ∈ S,
     f1DropAdjoint (f1SkewLift f1NegExampleSym) k q.1 q.2 =
       -f1SkewLift f1NegExampleSym k q.1 q.2)) ∧
  (∀ (V : Set P9Pt) (h k : P9Pt → ℂ),
      IsOpen V → AnalyticOnNhd ℂ h V → AnalyticOnNhd ℂ k V →
      ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ V →
        f1Principal 1
          (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift h)))
            (f1OfDrop 1 (f1SkewLift (f1HomLift k)))) q =
          f1HomLift (p9Bracket h k) q) ∧
  -- (5) Theorem F.1: Coherent finite-amplitude overlaps over A_N = JetAlgebra N,
  --     exact inverse orientation, exact truncation N + 1 → N, and non-vacuity witness.
  (∀ (ι : Type)
      (U : ι → Set F1PhasePt) (O : ι → ι → Set F1PhasePt)
      (O3 : ι → ι → ι → Set F1PhasePt) (O4 : ι → ι → ι → ι → Set F1PhasePt)
      (φ0 : ι → ι → F1ZSym → F1ZSym) (E0 : ι → ι → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Hlog : ι → ι → ℕ → F1PhasePt → ℂ),
      f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 →
      (∀ i j k, AnalyticOnNhd ℂ (Hlog i j k) (O i j) ∧ f1IsHomog 1 (O i j) (Hlog i j k)) →
      (∀ i j, ∀ q ∈ O i j, Hlog i j 0 q = 0) →
      (∀ i k, ∀ q ∈ O i i, Hlog i i k q = 0) →
      (∀ (N : ℕ) (i j k : ι) (a : Fin 3),
        let H_N : ι → ι → F1PhasePt → Amplitude.JetAlgebra N := fun u v q =>
          ∑ r ∈ Finset.range (N + 1),
            (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
        let E_ijHjk : F1PhasePt → Amplitude.JetAlgebra N :=
          f1JetExtendScalar N (E0 i j) (H_N j k)
        let ya : F1PhasePt → Amplitude.JetAlgebra N := fun q => (q.1 a) • (1 : Amplitude.JetAlgebra N)
        ∀ q ∈ O3 i j k,
          f1JetClassicalExp N (H_N i j)
            (f1JetClassicalExp N E_ijHjk
              (f1JetClassicalExp N (fun w => -H_N i k w) ya)) q = ya q) →
      (∀ N : ℕ,
        let H_N : ι → ι → F1PhasePt → Amplitude.JetAlgebra N := fun u v q =>
          ∑ r ∈ Finset.range (N + 1),
            (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
        let B_N : ι → ι → F1JetSym N := fun u v =>
          f1JetOfCoeffs N fun r =>
            if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
        let U_N : ι → ι → F1JetSym N := fun u v => f1JetExp N (B_N u v)
        let φ_N : ι → ι → ℤ → F1JetSym N → F1JetSym N := fun u v =>
          f1FiniteOverlapMap N (φ0 u v) (B_N u v)
        let C_N : ι → ι → ι → F1JetSym N := fun u v w =>
          f1FiniteTripleUnit N (φ0 u v) (B_N u v) (B_N v w) (B_N u w)
        let E_N : ι → ι → (F1PhasePt → Amplitude.JetAlgebra N) → (F1PhasePt → Amplitude.JetAlgebra N) :=
          fun u v => f1FiniteClassicalAction N (E0 u v) (H_N u v)
        f1IsFiniteCoherentDescent N U O O3 O4 φ_N C_N E_N ∧
        (∀ i j, f1JetIsUnitary N N (O i j) (U_N i j)) ∧
        (∀ i j,
          f1JetEqOn N (O3 i j i) (f1JetExtend N (φ0 i j) (B_N j i)) (f1JetNeg N (B_N i j)) →
          (∀ m P, (∀ r ≤ N, f1ZIsAnalytic m (U i) (f1JetCoeff N r P)) →
            f1JetEqOn N (O3 i j i) (φ_N i j m (φ_N j i m P)) P) ∧
          f1JetEqOn N (O3 i j i) (C_N i j i) (f1JetOne N))) ∧
      -- Exact commutation with amplitude truncation N + 1 → N
      (∀ N : ℕ,
        let B_lo : ι → ι → F1JetSym N := fun u v =>
          f1JetOfCoeffs N fun r =>
            if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
        let B_hi : ι → ι → F1JetSym (N + 1) := fun u v =>
          f1JetOfCoeffs (N + 1) fun r =>
            if r = 0 then f1ZZero else f1OfDrop 1 (f1SkewLift (Hlog u v r))
        (∀ i j, f1JetEqOn N (O i j) (f1JetTrunc N (f1JetExp (N + 1) (B_hi i j)))
          (f1JetExp N (B_lo i j))) ∧
        (∀ i j m P, (∀ r ≤ N + 1, f1ZIsAnalytic m (U j) (f1JetCoeff (N + 1) r P)) →
          f1JetEqOn N (O i j)
            (f1JetTrunc N (f1FiniteOverlapMap (N + 1) (φ0 i j) (B_hi i j) m P))
            (f1FiniteOverlapMap N (φ0 i j) (B_lo i j) m (f1JetTrunc N P))) ∧
        (∀ i j k,
          f1JetEqOn N (O3 i j k)
            (f1JetTrunc N (f1FiniteTripleUnit (N + 1) (φ0 i j) (B_hi i j) (B_hi j k) (B_hi i k)))
            (f1FiniteTripleUnit N (φ0 i j) (B_lo i j) (B_lo j k) (B_lo i k))))) ∧
  -- Non-vacuity witness for Theorem F.1: 2-chart reference atlas with genuinely nonzero Hamiltonian log
  (∃ (U : Bool → Set F1PhasePt) (O : Bool → Bool → Set F1PhasePt)
      (O3 : Bool → Bool → Bool → Set F1PhasePt) (O4 : Bool → Bool → Bool → Bool → Set F1PhasePt)
      (φ0 : Bool → Bool → F1ZSym → F1ZSym) (E0 : Bool → Bool → (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
      (Hlog : Bool → Bool → ℕ → F1PhasePt → ℂ),
      f1IsRefHalfDensityAtlas U O O3 O4 φ0 E0 ∧
      (∀ i j k, AnalyticOnNhd ℂ (Hlog i j k) (O i j) ∧ f1IsHomog 1 (O i j) (Hlog i j k)) ∧
      (∀ i j, ∀ q ∈ O i j, Hlog i j 0 q = 0) ∧
      (∀ i k, ∀ q ∈ O i i, Hlog i i k q = 0) ∧
      (∀ (N : ℕ) (i j k : Bool) (a : Fin 3),
        let H_N : Bool → Bool → F1PhasePt → Amplitude.JetAlgebra N := fun u v q =>
          ∑ r ∈ Finset.range (N + 1),
            (if r = 0 then (0 : ℂ) else Hlog u v r q) • (Amplitude.parameter N) ^ r
        let E_ijHjk : F1PhasePt → Amplitude.JetAlgebra N :=
          f1JetExtendScalar N (E0 i j) (H_N j k)
        let ya : F1PhasePt → Amplitude.JetAlgebra N := fun q => (q.1 a) • (1 : Amplitude.JetAlgebra N)
        ∀ q ∈ O3 i j k,
          f1JetClassicalExp N (H_N i j)
            (f1JetClassicalExp N E_ijHjk
              (f1JetClassicalExp N (fun w => -H_N i k w) ya)) q = ya q) ∧
      (∃ q ∈ O false true, Hlog false true 1 q ≠ 0))

end ProjectiveTwistorEinsteinGerms.Cards
