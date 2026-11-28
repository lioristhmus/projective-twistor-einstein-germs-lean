module

public import ProjectiveTwistorEinsteinGerms.Curvature.FirstPrefix
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The actual constant finite coefficient map of the source completion system

Only the innermost Bianchi row is imposed on an individual jet. Every adjacent
ordered commutator position is retained. The last rows are the literal two
factorial-averaged, slot-count spinor records. No row consistency, geometric
witness or general nonlinear completion is assumed or concluded here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCurvature

open FixedTangent Spinor OrderZeroCurvature HighestCurvature OrderedCurvature
open scoped BigOperators

abbrev AlgebraicRow (r : ℕ) := Fin 4 × (Fin r → Index) × (Fin 4 → Index)
abbrev RicciRow (r : ℕ) := (Fin r → Index) × Index × Index
abbrev BianchiRow (r : ℕ) :=
  {i : Fin r // i.val + 1 = r} × (Fin r → Index) × (Fin 5 → Index)
abbrev CommutatorRow (r : ℕ) :=
  Σ ps : {ps : Fin (r + 1) × Fin (r + 1) // ps.1.val + ps.2.val + 2 = r},
    (Fin ps.val.1.val → Index) × (Fin ps.val.2.val → Index) ×
      Index × Index × (Fin 4 → Index)
abbrev ProjectionRow (r : ℕ) := Fin 2 × (Fin ((r + 4) + 1) × Fin (r + 1))
abbrev Row (r : ℕ) :=
  AlgebraicRow r ⊕ RicciRow r ⊕ BianchiRow r ⊕ CommutatorRow r ⊕ ProjectionRow r

theorem finite_rows (r : ℕ) : Finite (Row r) := by
  classical
  infer_instance

def coordinate {r : ℕ} (v : Fin r → Index) (a b c d : Index) :
    Jet r →ₗ[ℂ] ℂ where
  toFun J := J v a b c d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wordCoordinate {r : ℕ} (v : List Index) (q : Fin 4 → Index) :
    Jet r →ₗ[ℂ] ℂ :=
  if h : v.length = r then coordinate (tupleOfWord v h) (q 0) (q 1) (q 2) (q 3)
  else 0

theorem wordCoordinate_apply {r : ℕ} (v : List Index) (q : Fin 4 → Index)
    (J : Jet r) : wordCoordinate v q J = liftTop J v (q 0) (q 1) (q 2) (q 3) := by
  by_cases h : v.length = r <;> simp [wordCoordinate, liftTop, h, coordinate]

def chiralCoordinate {r : ℕ} (negative : Bool)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    Jet r →ₗ[ℂ] ℂ :=
  if negative then
    -(1 / 4 : ℂ) • ∑ a', ∑ b', ∑ c', ∑ d',
      (epsilonUpper a' b' * epsilonUpper c' d') •
        coordinate (fun i => (p i, u (Sum.inl i)))
          (a', u (Sum.inr 0)) (b', u (Sum.inr 1))
          (c', u (Sum.inr 2)) (d', u (Sum.inr 3))
  else
    -(1 / 4 : ℂ) • ∑ a', ∑ b', ∑ c', ∑ d',
      (epsilonUpper a' b' * epsilonUpper c' d') •
        coordinate (fun i => (u (Sum.inl i), p i))
          (u (Sum.inr 0), a') (u (Sum.inr 1), b')
          (u (Sum.inr 2), c') (u (Sum.inr 3), d')

private theorem chiralCoordinate_apply {r : ℕ} (negative : Bool)
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) (J : Jet r) :
    chiralCoordinate negative u p J =
      if negative then minusArray J u p else plusArray J u p := by
  cases negative <;>
    simp [chiralCoordinate, coordinate, plusArray, minusArray, readPlus, readMinus,
      smul_eq_mul, mul_assoc] <;> ring

def projectionCoordinate {r : ℕ} (negative : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) : Jet r →ₗ[ℂ] ℂ :=
  (((r + 4).factorial : ℂ) * (r.factorial : ℂ))⁻¹ •
    ∑ σ : Equiv.Perm (HighestSpinor.Slots r), ∑ τ : Equiv.Perm (Fin r),
      chiralCoordinate negative (HighestSpinor.canonical k.1 ∘ σ)
        (canonicalSlots k.2 ∘ τ)

private theorem projectionCoordinate_apply {r : ℕ} (negative : Bool)
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) (J : Jet r) :
    projectionCoordinate negative k J = HighestSpinor.record
      (HighestSpinor.average (if negative then minusArray J else plusArray J)) k := by
  cases negative <;>
    simp [projectionCoordinate, chiralCoordinate_apply, HighestSpinor.record,
      HighestSpinor.average, smul_eq_mul]

/-- The source's constant finite matrix, represented without enumerating its entries. -/
def coefficientMap (r : ℕ) : Jet r →ₗ[ℂ] (Row r → ℂ) :=
  LinearMap.pi fun row => match row with
  | .inl (t, v, q) =>
      ![coordinate v (q 1) (q 0) (q 2) (q 3) + coordinate v (q 0) (q 1) (q 2) (q 3),
        coordinate v (q 0) (q 1) (q 3) (q 2) + coordinate v (q 0) (q 1) (q 2) (q 3),
        coordinate v (q 2) (q 3) (q 0) (q 1) - coordinate v (q 0) (q 1) (q 2) (q 3),
        coordinate v (q 0) (q 1) (q 2) (q 3) + coordinate v (q 1) (q 2) (q 0) (q 3) +
          coordinate v (q 2) (q 0) (q 1) (q 3)] t
  | .inr (.inl (v, b, c)) => ∑ a, ∑ d, metricInverse a d • coordinate v a b c d
  | .inr (.inr (.inl (i, v, q))) =>
      coordinate (Function.update v i.val (q 0)) (q 1) (q 2) (q 3) (q 4) +
      coordinate (Function.update v i.val (q 1)) (q 2) (q 0) (q 3) (q 4) +
      coordinate (Function.update v i.val (q 2)) (q 0) (q 1) (q 3) (q 4)
  | .inr (.inr (.inr (.inl ⟨_, pre, suf, a, b, q⟩))) =>
      wordCoordinate (List.ofFn pre ++ a :: b :: List.ofFn suf) q -
        wordCoordinate (List.ofFn pre ++ b :: a :: List.ofFn suf) q
  | .inr (.inr (.inr (.inr (t, k)))) => projectionCoordinate (t != 0) k

theorem coefficientMap_projection {r : ℕ} (J : Jet r) (t : Fin 2) k :
    coefficientMap r J (.inr (.inr (.inr (.inr (t, k))))) =
      HighestSpinor.record (HighestSpinor.average
        (if t != 0 then minusArray J else plusArray J)) k :=
  projectionCoordinate_apply _ _ _

theorem coefficientMap_ricci {r : ℕ} (J : Jet r) (v : Fin r → Index) (b c : Index) :
    coefficientMap r J (.inr (.inl (v, b, c))) = ricci (J v) b c := by
  simp [coefficientMap, coordinate, ricci, smul_eq_mul]

theorem coefficientMap_projection_plus {r : ℕ} (J : Jet r) k :
    coefficientMap r J (.inr (.inr (.inr (.inr (0, k))))) =
      mixedComponent ℂ (r + 4) r k.1 k.2 (plusInput J) := by
  rw [coefficientMap_projection]
  change HighestSpinor.record (HighestSpinor.average (plusArray J)) k =
    mixedComponent ℂ (r + 4) r k.1 k.2
      ((mixedRecordLinearEquiv ℂ (r + 4) r).symm
        (HighestSpinor.record (HighestSpinor.average (plusArray J))))
  rw [mixedComponent_inverse]

theorem coefficientMap_projection_minus {r : ℕ} (J : Jet r) k :
    coefficientMap r J (.inr (.inr (.inr (.inr (1, k))))) =
      mixedComponent ℂ r (r + 4) k.2 k.1 (minusInput J) := by
  rw [coefficientMap_projection,
    ← mixedComponent_comm ℂ r (r + 4) (minusInput J) k.2 k.1]
  change HighestSpinor.record (HighestSpinor.average (minusArray J)) k =
    mixedComponent ℂ (r + 4) r k.1 k.2
      ((TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4)))
        ((TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))).symm
          ((mixedRecordLinearEquiv ℂ (r + 4) r).symm
            (HighestSpinor.record (HighestSpinor.average (minusArray J))))))
  rw [LinearEquiv.apply_symm_apply, mixedComponent_inverse]

private theorem adjacent_of_zero {r : ℕ} {J : Jet r} (h : coefficientMap r J = 0)
    (pre suf : List Index) (a b : Index) (hr : pre.length + suf.length + 2 = r) :
    liftTop J (pre ++ a :: b :: suf) = liftTop J (pre ++ b :: a :: suf) := by
  let ps : {ps : Fin (r + 1) × Fin (r + 1) // ps.1.val + ps.2.val + 2 = r} :=
    ⟨(⟨pre.length, by omega⟩, ⟨suf.length, by omega⟩), hr⟩
  funext c d e f
  have he := congrFun h (Sum.inr (Sum.inr (Sum.inr (Sum.inl
    (⟨ps, pre.get, suf.get, a, b, ![c, d, e, f]⟩ : CommutatorRow r)))))
  change wordCoordinate _ _ J - wordCoordinate _ _ J = 0 at he
  simp only [wordCoordinate_apply, List.ofFn_get] at he
  exact sub_eq_zero.mp he

private theorem liftTop_perm_of_zero {r : ℕ} {J : Jet r} (h : coefficientMap r J = 0)
    {v w : List Index} (hp : v.Perm w) :
    ∀ pre : List Index, pre.length + v.length = r →
      liftTop J (pre ++ v) = liftTop J (pre ++ w) := by
  induction hp with
  | nil => intro pre _; rfl
  | cons a hp ih =>
    intro pre hr
    have ht := ih (pre ++ [a]) (by
      simp only [List.length_append, List.length_singleton]
      simp only [List.length_cons] at hr
      omega)
    simpa only [List.append_assoc, List.singleton_append] using ht
  | swap a b suf =>
    intro pre hr
    exact adjacent_of_zero h pre suf b a (by simp only [List.length_cons] at hr; omega)
  | trans hp hq ih₁ ih₂ =>
    intro pre hr
    exact (ih₁ pre hr).trans (ih₂ pre (by rw [← hp.length_eq]; exact hr))

theorem compatible_of_coefficientMap_zero {r : ℕ} {J : Jet r}
    (h : coefficientMap r J = 0) : Compatible J := by
  have hp (σ : Equiv.Perm (Fin r)) (v : Fin r → Index) : J (v ∘ σ) = J v := by
    have he := liftTop_perm_of_zero h (σ.ofFn_comp_perm v) [] (by simp)
    simpa only [List.nil_append, liftTop_ofFn] using he
  have ha (v : Fin r → Index) : IsAlgebraic (J v) := by
    constructor
    · intro a b c d
      have he := congrFun h (.inl (0, v, ![a, b, c, d]))
      change J v b a c d + J v a b c d = 0 at he
      exact eq_neg_of_add_eq_zero_left he
    · intro a b c d
      have he := congrFun h (.inl (1, v, ![a, b, c, d]))
      change J v a b d c + J v a b c d = 0 at he
      exact eq_neg_of_add_eq_zero_left he
    · intro a b c d
      have he := congrFun h (.inl (2, v, ![a, b, c, d]))
      change J v c d a b - J v a b c d = 0 at he
      exact sub_eq_zero.mp he
    · intro a b c d
      exact congrFun h (.inl (3, v, ![a, b, c, d]))
  refine ⟨ha, ?_, hp, ?_⟩
  · intro v b c
    have he := congrFun h (.inr (.inl (v, b, c)))
    simpa [coefficientMap, coordinate, ricci, smul_eq_mul] using he
  · cases r with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply bianchi_at_slot_of_last J hp
      intro v a b c d e
      exact congrFun h (.inr (.inr (.inl
        (⟨Fin.last n, rfl⟩, v, ![a, b, c, d, e]))))

theorem coefficientMap_injective (r : ℕ) : Function.Injective (coefficientMap r) := by
  intro J K hJK
  have hz : coefficientMap r (J - K) = 0 := by rw [map_sub, hJK, sub_self]
  have hc := compatible_of_coefficientMap_zero hz
  have hr (t : Fin 2) : HighestSpinor.record (HighestSpinor.average
      (if t != 0 then minusArray (J - K) else plusArray (J - K))) = 0 := by
    funext k
    exact (coefficientMap_projection (J - K) t k).symm.trans
      (congrFun hz (.inr (.inr (.inr (.inr (t, k))))))
  have hp : plusInput (J - K) = 0 := by
    have he : HighestSpinor.record (HighestSpinor.average (plusArray (J - K))) = 0 := by
      simpa using hr 0
    simp only [plusInput, HighestSpinor.plusProjection, HighestSpinor.inputOf,
      he, map_zero]
  have hm : minusInput (J - K) = 0 := by
    have he : HighestSpinor.record (HighestSpinor.average (minusArray (J - K))) = 0 := by
      simpa using hr 1
    simp only [minusInput, HighestSpinor.minusProjection, HighestSpinor.plusProjection,
      HighestSpinor.inputOf, he, map_zero]
  have he := ofInputs_readouts hc
  rw [hp, hm, ofInputs_zero] at he
  exact sub_eq_zero.mp he.symm

/-- Chosen from the proved injectivity of the actual coefficient map. -/
def constantLeftInverse (r : ℕ) : (Row r → ℂ) →ₗ[ℂ] Jet r :=
  (coefficientMap r).leftInverse

theorem constantLeftInverse_apply (r : ℕ) (J : Jet r) :
    constantLeftInverse r (coefficientMap r J) = J :=
  LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (coefficientMap_injective r)) J

/-- A consistent right-hand side has this unique solution; consistency itself
is not supplied by a left inverse and remains a separate source obligation. -/
theorem solution_eq_candidate {r : ℕ} (rhs : Row r → ℂ) (J : Jet r)
    (h : coefficientMap r J = rhs) : J = constantLeftInverse r rhs := by
  rw [← h, constantLeftInverse_apply]

end ProjectiveTwistorEinsteinGerms.FiniteCurvature
