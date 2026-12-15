module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

/-!
# Appendix F.1 Local Half-Density Operator Model (`T_f_1_local_model_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) formalizing
Appendix F.1 (manuscript lines 3776–3825) together with the local `ℤ`-indexed analytic symbol
algebra laws (`f1ZIsAnalytic`, `f1ZProd`, `f1ZAdjoint`, `f1ZComm`, Euler homogeneity identity):

1. Normal symbol product: unitality, associativity, Gevrey-1 analytic closure, order-bound
   independence, and principal commutator `σ_{m+n-1}[P, Q] = {σ_m P, σ_n Q}_can`.
2. Formal complex-linear adjoint and Weyl conversion: analytic closure, `1^* = 1`, involutivity,
   product reversal, principal sign `(-1)^m`, mutual inversion of `exp(± ½ ∑ ∂_{y_i} ∂_{p_i})`,
   and momentum-negation adjoint in Weyl symbols.
3. Skew order-one lift `B(H)` and uniform analytic factorial Cauchy bound `‖B(H)_{1-k}‖ ≤ M (3/(rY rP))^k k!`.
4. Positive source operator, general negative source symbol (`eq:gg-op-general-negative`),
   explicit example `F_{-6} = 24/ζ` (`eq:gg-op-negative-example`), and `σ_1[B(h), B(k)] = t {h, k}`.
5. Local `ℤ`-indexed symbol closure and algebraic laws (`f1ZIsAnalytic`, `f1ZProd`, `f1ZAdjoint`,
   general filtration order-independence, general `f1ZComm` principal symbol, and Euler's
   homogeneity identity).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators

/-- Appendix F.1 fixed local half-density operator model and `ℤ`-indexed analytic symbol algebra. -/
def T_f_1_local_model_v1 : Prop :=
  -- (1a) Normal symbol product: unitality, associativity, analytic closure.
  (∀ (U : Set F1PhasePt) (m n l : ℤ) (P Q R : F1DropSym),
      f1DropIsAnalytic m U P → f1DropIsAnalytic n U Q → f1DropIsAnalytic l U R →
      (∀ k, ∀ q ∈ U, f1DropProd f1DropOne P k q.1 q.2 = P k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U, f1DropProd P f1DropOne k q.1 q.2 = P k q.1 q.2) ∧
      (∀ k, ∀ q ∈ U,
        f1DropProd (f1DropProd P Q) R k q.1 q.2 =
          f1DropProd P (f1DropProd Q R) k q.1 q.2) ∧
      f1DropIsAnalytic (m + n) U (f1DropProd P Q)) ∧
  -- (1b) Order-bound independence and principal commutator.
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
  -- (3a) Skew order-one lift B(H).
  (∀ (U : Set F1PhasePt) (H : F1PhasePt → ℂ),
      IsOpen U → f1IsConic U → AnalyticOnNhd ℂ H U → f1IsHomog 1 U H →
      f1DropIsAnalytic 1 U (f1SkewLift H) ∧
      (∀ q ∈ U, f1SkewLift H 0 q.1 q.2 = H q) ∧
      (∀ k, ∀ q ∈ U, f1DropAdjoint (f1SkewLift H) k q.1 q.2 = -f1SkewLift H k q.1 q.2)) ∧
  -- (3b) Uniform analytic factorial Cauchy bound for B(H).
  (∀ (ι : Type) (S : Set ι) (U K : Set F1PhasePt) (H : ι → F1PhasePt → ℂ) (rY rP M : ℝ),
      IsOpen U → f1IsConic U → 0 < rY → 0 < rP → 0 ≤ M →
      (∀ μ ∈ S, AnalyticOnNhd ℂ (H μ) U ∧ f1IsHomog 1 U (H μ)) →
      (∀ q ∈ K, Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP ⊆ U) →
      (∀ μ ∈ S, ∀ q ∈ K, ∀ z ∈ Metric.closedBall q.1 rY ×ˢ Metric.closedBall q.2 rP,
        ‖H μ z‖ ≤ M) →
      f1DropHasUniformGevrey S K (fun μ => f1SkewLift (H μ)) M (3 / (rY * rP))) ∧
  -- (4a) Positive source operator.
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
  -- (4b) General negative source mode.
  (∀ (Uarr : ℕ → ℕ → ℕ → ℂ) (r a j : ℕ), a ≤ r → j ≤ r + 4 →
      let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
      f1IsHomog 1 S (f1NegSourceMode Uarr r a j) ∧
      ∀ q ∈ S, f1NegSourceMode Uarr r a j q = f1HomLift (p9NegLift (f1NegDualMode Uarr r a j)) q) ∧
  -- (4c) Explicit negative source example F_{-6} = 24 / ζ.
  (let Uex : ℕ → ℕ → ℕ → ℂ := fun r a j => if r = 0 ∧ a = 0 ∧ j = 0 then 24 else 0
   let S : Set F1PhasePt := {q | q.2 0 ≠ 0 ∧ q.2 1 ≠ 0}
   (∀ q ∈ S, f1NegSourcePartialSum Uex 0 q = f1NegExampleSym q) ∧
   f1DropIsAnalytic 1 S (f1SkewLift f1NegExampleSym) ∧
   (∀ q ∈ S, f1SkewLift f1NegExampleSym 0 q.1 q.2 = f1NegExampleSym q) ∧
   (∀ k, ∀ q ∈ S,
     f1DropAdjoint (f1SkewLift f1NegExampleSym) k q.1 q.2 =
       -f1SkewLift f1NegExampleSym k q.1 q.2)) ∧
  -- (4d) Skew commutator σ_1[B(h), B(k)] = t {h, k}.
  (∀ (V : Set P9Pt) (h k : P9Pt → ℂ),
      IsOpen V → AnalyticOnNhd ℂ h V → AnalyticOnNhd ℂ k V →
      ∀ q ∈ f1ConicSector, f1PhaseToContact q ∈ V →
        f1Principal 1
          (f1ZComm 1 1 (f1OfDrop 1 (f1SkewLift (f1HomLift h)))
            (f1OfDrop 1 (f1SkewLift (f1HomLift k)))) q =
          f1HomLift (p9Bracket h k) q) ∧
  -- (5) General filtration order-independence, commutator principal symbol, and Euler identity.
  ((∀ (U : Set F1PhasePt), IsOpen U → ∀ (m m' n n' : ℤ), m ≤ m' → n ≤ n' →
      ∀ (P Q : F1ZSym), f1InFiltration m U P → f1InFiltration n U Q →
        f1ZEqOn U (f1ZProd m' n' P Q) (f1ZProd m n P Q)) ∧
   (∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (m m' : ℤ), m ≤ m' →
      ∀ (P : F1ZSym), f1InFiltration m U P →
        f1ZEqOn U (f1ZAdjoint m' P) (f1ZAdjoint m P)) ∧
   (∀ (U : Set F1PhasePt) (m n : ℤ) (P Q : F1ZSym),
      f1InFiltration (m + n - 1) U (f1ZComm m n P Q) ∧
      ∀ q ∈ U, f1Principal (m + n - 1) (f1ZComm m n P Q) q =
        f1Poisson (f1Principal m P) (f1Principal n Q) q) ∧
   (∀ (d : ℤ) (U : Set F1PhasePt), f1IsConic U → ∀ (f : F1PhasePt → ℂ),
      AnalyticOnNhd ℂ f U → f1IsHomog d U f → ∀ q ∈ U,
        ∑ i : Fin 3, q.2 i * f1DP i f q = (d : ℂ) * f q) ∧
   (∀ (k : ℕ) (q : F1PhasePt), f1DropAdjoint f1DropOne k q.1 q.2 = f1DropOne k q.1 q.2)) ∧
  -- (6) `f1ZIsAnalytic` closure laws.
  ((∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ m : ℤ, f1ZIsAnalytic m U f1ZZero) ∧
   (∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → f1ZIsAnalytic 0 U f1ZOne) ∧
   (∀ (U : Set F1PhasePt) (m m' : ℤ), m ≤ m' → ∀ P : F1ZSym,
      f1ZIsAnalytic m U P → f1ZIsAnalytic m' U P) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m U Q → f1ZIsAnalytic m U (f1ZAdd P Q)) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (c : ℂ) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m U (f1ZSmul c P)) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m U Q → f1ZIsAnalytic m U (f1ZSub P Q)) ∧
   (∀ (α : Type) (s : Finset α) (U : Set F1PhasePt), IsOpen U → f1IsConic U →
      ∀ (m : ℤ) (F : α → F1ZSym), (∀ a ∈ s, f1ZIsAnalytic m U (F a)) →
        f1ZIsAnalytic m U (fun d y p => ∑ a ∈ s, F a d y p)) ∧
   (∀ (U : Set F1PhasePt) (m n : ℤ) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q → f1ZIsAnalytic (m + n) U (f1ZProd m n P Q)) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic m U (f1ZAdjoint m P)) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZEqOn U P Q → f1ZIsAnalytic m U Q) ∧
   (∀ (U : Set F1PhasePt) (m n : ℤ) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q →
        f1ZIsAnalytic (m + n - 1) U (f1ZComm m n P Q))) ∧
  -- (7) `f1ZProd` and `f1ZAdjoint` algebraic laws.
  ((∀ (U : Set F1PhasePt), IsOpen U → ∀ (m n : ℤ) (P P' Q Q' : F1ZSym),
      f1ZEqOn U P P' → f1ZEqOn U Q Q' →
        f1ZEqOn U (f1ZProd m n P Q) (f1ZProd m n P' Q')) ∧
   (∀ (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (m : ℤ) (P P' : F1ZSym),
      f1ZEqOn U P P' → f1ZEqOn U (f1ZAdjoint m P) (f1ZAdjoint m P')) ∧
   (∀ (U : Set F1PhasePt) (m n l : ℤ) (P Q R : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q → f1ZIsAnalytic l U R →
        f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
          (f1ZProd m (n + l) P (f1ZProd n l Q R))) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZEqOn U (f1ZProd 0 m f1ZOne P) P) ∧
   (∀ (U : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
      f1ZIsAnalytic m U P → f1ZEqOn U (f1ZProd m 0 P f1ZOne) P) ∧
   (∀ (m n : ℤ) (U : Set F1PhasePt), IsOpen U → ∀ (P1 P2 Q : F1ZSym),
      (∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P1) r) U) →
      (∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P2) r) U) →
        f1ZEqOn U (f1ZProd m n (f1ZAdd P1 P2) Q) (f1ZAdd (f1ZProd m n P1 Q) (f1ZProd m n P2 Q))) ∧
   (∀ (m n : ℤ) (U : Set F1PhasePt), IsOpen U → ∀ (P Q1 Q2 : F1ZSym),
      (∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q1) s) U) →
      (∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q2) s) U) →
        f1ZEqOn U (f1ZProd m n P (f1ZAdd Q1 Q2)) (f1ZAdd (f1ZProd m n P Q1) (f1ZProd m n P Q2))) ∧
   (∀ (m n : ℤ) (U : Set F1PhasePt), IsOpen U → ∀ (c : ℂ) (P Q : F1ZSym),
      (∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) →
        f1ZEqOn U (f1ZProd m n (f1ZSmul c P) Q) (f1ZSmul c (f1ZProd m n P Q))) ∧
   (∀ (m n : ℤ) (U : Set F1PhasePt), IsOpen U → ∀ (c : ℂ) (P Q : F1ZSym),
      (∀ s, AnalyticOnNhd ℂ (f1Piece (f1ToDrop n Q) s) U) →
        f1ZEqOn U (f1ZProd m n P (f1ZSmul c Q)) (f1ZSmul c (f1ZProd m n P Q))) ∧
   (∀ (ι : Type) (s : Finset ι) (m n : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U →
      ∀ (F : ι → F1ZSym) (Q : F1ZSym), (∀ a ∈ s, f1ZIsAnalytic m U (F a)) →
        f1ZEqOn U (f1ZProd m n (fun d y p => ∑ a ∈ s, F a d y p) Q)
          (fun d y p => ∑ a ∈ s, f1ZProd m n (F a) Q d y p)) ∧
   (∀ (ι : Type) (s : Finset ι) (m n : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U →
      ∀ (P : F1ZSym) (G : ι → F1ZSym), (∀ a ∈ s, f1ZIsAnalytic n U (G a)) →
        f1ZEqOn U (f1ZProd m n P (fun d y p => ∑ a ∈ s, G a d y p))
          (fun d y p => ∑ a ∈ s, f1ZProd m n P (G a) d y p)) ∧
   (∀ (U : Set F1PhasePt) (m n : ℤ) (P Q : F1ZSym),
      f1ZIsAnalytic m U P → f1ZIsAnalytic n U Q →
        f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
          (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P))) ∧
   (∀ (m : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (P Q : F1ZSym),
      (∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) →
      (∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m Q) r) U) →
        f1ZEqOn U (f1ZAdjoint m (f1ZAdd P Q)) (f1ZAdd (f1ZAdjoint m P) (f1ZAdjoint m Q))) ∧
   (∀ (m : ℤ) (U : Set F1PhasePt), IsOpen U → f1IsConic U → ∀ (c : ℂ) (P : F1ZSym),
      (∀ r, AnalyticOnNhd ℂ (f1Piece (f1ToDrop m P) r) U) →
        f1ZEqOn U (f1ZAdjoint m (f1ZSmul c P)) (f1ZSmul c (f1ZAdjoint m P))))

end ProjectiveTwistorEinsteinGerms.Cards
