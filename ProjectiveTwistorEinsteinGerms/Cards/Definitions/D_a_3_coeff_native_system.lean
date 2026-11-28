module

public import ProjectiveTwistorEinsteinGerms.Paper.Lemma32

/-!
# The native completion system over a commutative complex coefficient algebra

Manuscript: Proposition A.3 (2363–2379), Proposition A.4 (2385–2405, esp. 2400
"over every commutative complex coefficient algebra"), 530 ("works formally over
parameter coefficient rings"), Theorem 6.3 proof (1300).

The complex system of Proposition A.3 at order `r` is the constant finite matrix
`FiniteCurvature.coefficientMap r` (algebraic symmetries, Ricci rows, innermost
Bianchi rows, ordered commutator rows, free projection rows) with right-hand side
`FiniteCurvature.rightHandSide`. Over a commutative `ℂ`-algebra `R` we use the SAME
constant complex matrix, applied entrywise to `R`-valued jets (base change), and the
SAME commutator correction polynomials, evaluated in `R`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature
open scoped BigOperators

/-- Index set of an order-`r` ordered curvature jet: derivative slots and four tensor slots. -/
abbrev CoeffJetSlot (r : ℕ) := (Fin r → Index) × Index × Index × Index × Index

/-- An order-`r` ordered curvature jet with coefficients in `R`. -/
abbrev CoeffJet (R : Type*) (r : ℕ) := (Fin r → Index) → Index → Index → Index → Index → R

/-- A family of ordered curvature jets of all orders (indexed by derivative words), over `R`. -/
abbrev CoeffRaw (R : Type*) := List Index → Index → Index → Index → Index → R

/-- The complex unit jet at the slot `w`. -/
def unitJet (r : ℕ) (w : CoeffJetSlot r) : HighestCurvature.Jet r :=
  fun v a b c d => if (v, a, b, c, d) = w then 1 else 0

/-- The constant complex matrix of Proposition A.3, applied to an `R`-valued jet. -/
def coefficientMapOver {R : Type*} [CommRing R] [Algebra ℂ R] (r : ℕ) (J : CoeffJet R r)
    (row : Row r) : R :=
  ∑ w : CoeffJetSlot r,
    algebraMap ℂ R (coefficientMap r (unitJet r w) row) * J w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

/-- Evaluation of the ordered-curvature correction polynomials at an `R`-valued family. -/
def evaluateOver {R : Type*} [CommRing R] [Algebra ℂ R] (F : CoeffRaw R) :
    OrderedCurvature.Poly →ₐ[ℂ] R :=
  MvPolynomial.aeval
    (fun x : OrderedCurvature.Variable =>
      F x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3))

/-- The order-`r` member of an `R`-valued family. -/
def atOrderJetOver {R : Type*} (r : ℕ) (F : CoeffRaw R) : CoeffJet R r :=
  fun v => F (List.ofFn v)

/-- The right-hand side of Proposition A.3's order-`r` system over `R`
(same cases as `FiniteCurvature.rightHandSide`; the scalar part is linear in `Λ`). -/
def rightHandSideOver {R : Type*} [CommRing R] [Algebra ℂ R] (r : ℕ) (Λ : R)
    (F : CoeffRaw R) (U : FreeLists R) : Row r → R
  | .inl _ => 0
  | .inr (.inl (_, b, c)) => if r = 0 then Λ * algebraMap ℂ R (metric b c) else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl ⟨_, pre, suf, a, b, q⟩))) =>
      evaluateOver F (OrderedCurvature.correction (List.ofFn pre) (List.ofFn suf) a b q)
  | .inr (.inr (.inr (.inr p))) =>
      FormalOriginalCompletedCurvature.originalAssignment U Λ (.inr ⟨r, p⟩) +
        Λ * algebraMap ℂ R
          (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr p)))))

/-- `F` solves Proposition A.3's native completion system over `R`, at every order,
with free lists `U` and constant `Λ`. -/
def NativeSystemOver {R : Type*} [CommRing R] [Algebra ℂ R] (Λ : R) (U : FreeLists R)
    (F : CoeffRaw R) : Prop :=
  ∀ r : ℕ, coefficientMapOver r (atOrderJetOver r F) = rightHandSideOver r Λ F U

/-- Origin values of the ordered covariant curvature jets of a formal metric over `R`. -/
def originRawOver {R : Type*} [CommRing R] [Algebra ℂ R]
    (g : FormalNormalMetric.Metric R) : CoeffRaw R :=
  fun w a b c d => MvPowerSeries.constantCoeff
    (FormalOrderedCovariantJets.curvatureJet g w.length (Sum.elim w.get ![a, b, c, d]))

/-- The completed ordered curvature `C(U, Λ)` of Proposition A.3, evaluated in `R`. -/
def completedRawOver {R : Type*} [CommRing R] [Algebra ℂ R] (U : FreeLists R) (Λ : R) :
    CoeffRaw R :=
  fun w a b c d =>
    FormalOriginalCompletedCurvature.completedC U Λ w.length (Sum.elim w.get ![a, b, c, d])

/-- The `(t, k)` coordinate of the order-`r` free record of `g` over `R`
(the projection row of the jet minus its scalar part `Λ`). -/
def recordOver {R : Type*} [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R)
    (Λ : R) (r : ℕ) (p : ProjectionRow r) : R :=
  coefficientMapOver r (atOrderJetOver r (originRawOver g)) (.inr (.inr (.inr (.inr p)))) -
    Λ * algebraMap ℂ R (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr p)))))

/-- The free records of `g` over `R` are the lists `U` (in every coordinate). -/
def FreeRecordsOver {R : Type*} [CommRing R] [Algebra ℂ R] (g : FormalNormalMetric.Metric R)
    (Λ : R) (U : FreeLists R) : Prop :=
  ∀ (r : ℕ) (p : ProjectionRow r),
    recordOver g Λ r p = FormalOriginalCompletedCurvature.originalAssignment U Λ (.inr ⟨r, p⟩)

end ProjectiveTwistorEinsteinGerms.Cards
