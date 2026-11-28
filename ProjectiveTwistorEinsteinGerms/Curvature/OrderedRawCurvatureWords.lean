module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedWordExpansion
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCommutator

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedRawCurvatureWords

open FixedTangent OrderedWordExpansion
open scoped BigOperators

abbrev RawVariable := OrderedCurvature.Variable
abbrev Words := Expansion RawVariable

def grade (k l : ℕ) (z : RawVariable) : ℕ := k * z.derivatives.length + l

def symbolWord (v : List Index) (q : Fin 4 → Index) : Words := atom ⟨v, q⟩

def shifted (h : Index) (z : RawVariable) : RawVariable := ⟨h :: z.derivatives, z.slots⟩
def generator (h : Index) (z : RawVariable) : Words := atom (shifted h z)
def derivativeWord (h : Index) (P : Words) : Words := derive (generator h) P

def orderedDerivativeWord : List Index → Words → Words
  | [], P => P
  | h :: pre, P => derivativeWord h (orderedDerivativeWord pre P)

def raisedWord (a b c e : Index) : Words :=
  finiteSum (fun d : Index => scale (metricInverse e d) (symbolWord [] ![a, b, c, d]))

/-- Exactly the source order raised-curvature THEN the acted-on raw jet.
Both the derivative slots and all four curvature slots are retained. -/
def slotActionWord (v : List Index) (a b : Index) (q : Fin 4 → Index) : Words :=
  subtract
    (negate (finiteSum (fun i : Fin v.length => finiteSum (fun e : Index =>
      multiply (raisedWord a b (v.get i) e) (symbolWord (v.set i e) q)))))
    (finiteSum (fun k : Fin 4 => finiteSum (fun e : Index =>
      multiply (raisedWord a b (q k) e) (symbolWord v (Function.update q k e)))))

def correctionWord (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) : Words :=
  orderedDerivativeWord pre (slotActionWord suf a b q)

abbrev aggregate (P : Words) : OrderedCurvature.Poly := evaluate MvPolynomial.X P

theorem aggregate_symbol (v : List Index) (q : Fin 4 → Index) :
    aggregate (symbolWord v q) = OrderedCurvature.symbol v q := by
  exact evaluate_atom MvPolynomial.X (⟨v, q⟩ : RawVariable)

theorem aggregate_derivative (h : Index) (P : Words) :
    aggregate (derivativeWord h P) = OrderedCurvature.derivative h (aggregate P) := by
  apply evaluate_derive MvPolynomial.X (generator h) (OrderedCurvature.derivative h)
  intro z
  simp [generator, evaluate_atom, shifted, OrderedCurvature.derivative, OrderedCurvature.symbol]

theorem aggregate_orderedDerivative (pre : List Index) (P : Words) :
    aggregate (orderedDerivativeWord pre P) =
      OrderedCurvature.orderedDerivative pre (aggregate P) := by
  induction pre with
  | nil => rfl
  | cons h pre ih =>
      change aggregate (derivativeWord h (orderedDerivativeWord pre P)) =
        OrderedCurvature.derivative h (OrderedCurvature.orderedDerivative pre (aggregate P))
      rw [aggregate_derivative, ih]

theorem aggregate_raised (a b c e : Index) :
    aggregate (raisedWord a b c e) = OrderedCurvature.raised a b c e := by
  unfold raisedWord OrderedCurvature.raised aggregate
  rw [evaluate_finiteSum]
  apply Finset.sum_congr rfl
  intro d _
  rw [evaluate_scale]
  change metricInverse e d • aggregate (symbolWord [] ![a, b, c, d]) = _
  rw [aggregate_symbol, MvPolynomial.C_mul']

theorem aggregate_slotAction (v : List Index) (a b : Index) (q : Fin 4 → Index) :
    aggregate (slotActionWord v a b q) = OrderedCurvature.slotAction v a b q := by
  simp only [slotActionWord, aggregate, evaluate_subtract, negate, evaluate_scale,
    neg_one_smul, evaluate_finiteSum, evaluate_multiply,
    aggregate_raised, aggregate_symbol, OrderedCurvature.slotAction]

/-- Equality with the ORIGINAL correction at every ordered derivative prefix
and every independent original raw curvature variable. -/
theorem aggregate_correction (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    aggregate (correctionWord pre suf a b q) = OrderedCurvature.correction pre suf a b q := by
  unfold correctionWord OrderedCurvature.correction
  rw [aggregate_orderedDerivative, aggregate_slotAction]

theorem symbol_homogeneous (k l : ℕ) (v : List Index) (q : Fin 4 → Index) :
    Homogeneous (grade k l) (k * v.length + l) (symbolWord v q) :=
  homogeneous_atom (grade k l) ⟨v, q⟩

theorem grade_shifted (k l : ℕ) (h : Index) (z : RawVariable) :
    grade k l (shifted h z) = grade k l z + k := by
  simp only [grade, shifted, List.length_cons]
  ring

theorem generator_homogeneous (k l : ℕ) (h : Index) (z : RawVariable) :
    Homogeneous (grade k l) (grade k l z + k) (generator h z) := by
  change Homogeneous (grade k l) (grade k l z + k) (atom (shifted h z))
  rw [← grade_shifted k l h z]
  exact homogeneous_atom _ _

theorem derivative_homogeneous (k l : ℕ) (h : Index) {n : ℕ} {P : Words}
    (hP : Homogeneous (grade k l) n P) :
    Homogeneous (grade k l) (n + k) (derivativeWord h P) :=
  homogeneous_derive (generator h) (generator_homogeneous k l h) hP

theorem orderedDerivative_homogeneous (k l : ℕ) (pre : List Index) {n : ℕ} {P : Words}
    (hP : Homogeneous (grade k l) n P) :
    Homogeneous (grade k l) (n + k * pre.length) (orderedDerivativeWord pre P) := by
  induction pre with
  | nil => simpa only [orderedDerivativeWord, List.length_nil, Nat.mul_zero, Nat.add_zero] using hP
  | cons h pre ih =>
      have hd := derivative_homogeneous k l h ih
      have he : n + k * pre.length + k = n + k * (h :: pre).length := by
        simp only [List.length_cons]
        ring
      rw [he] at hd
      exact hd

theorem raised_homogeneous (k l : ℕ) (a b c e : Index) :
    Homogeneous (grade k l) l (raisedWord a b c e) := by
  apply homogeneous_finiteSum
  intro d
  apply homogeneous_scale
  simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add] using
    symbol_homogeneous k l [] ![a, b, c, d]

theorem slotAction_homogeneous (k l : ℕ) (v : List Index) (a b : Index) (q : Fin 4 → Index) :
    Homogeneous (grade k l) (k * v.length + 2 * l) (slotActionWord v a b q) := by
  have hD : Homogeneous (grade k l) (k * v.length + 2 * l)
      (finiteSum (fun i : Fin v.length => finiteSum (fun e : Index =>
        multiply (raisedWord a b (v.get i) e) (symbolWord (v.set i e) q)))) := by
    apply homogeneous_finiteSum
    intro i
    apply homogeneous_finiteSum
    intro e
    have ht := homogeneous_multiply (raised_homogeneous k l a b (v.get i) e)
      (symbol_homogeneous k l (v.set i e) q)
    have he : l + (k * (v.set i e).length + l) = k * v.length + 2 * l := by
      rw [List.length_set]
      ring
    rwa [he] at ht
  have hC : Homogeneous (grade k l) (k * v.length + 2 * l)
      (finiteSum (fun j : Fin 4 => finiteSum (fun e : Index =>
        multiply (raisedWord a b (q j) e) (symbolWord v (Function.update q j e))))) := by
    apply homogeneous_finiteSum
    intro j
    apply homogeneous_finiteSum
    intro e
    have ht := homogeneous_multiply (raised_homogeneous k l a b (q j) e)
      (symbol_homogeneous k l v (Function.update q j e))
    have he : l + (k * v.length + l) = k * v.length + 2 * l := by ring
    rwa [he] at ht
  exact homogeneous_subtract (homogeneous_scale (-1) hD) hC

/-- Bigrading of EACH uncollected term: k counts derivative order and l
counts the number of raw-curvature factors. No noncancellation hypothesis. -/
theorem correction_homogeneous (k l : ℕ) (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    Homogeneous (grade k l) (k * (pre.length + suf.length) + 2 * l)
      (correctionWord pre suf a b q) := by
  have hc := orderedDerivative_homogeneous k l pre (slotAction_homogeneous k l suf a b q)
  have he : k * suf.length + 2 * l + k * pre.length = k * (pre.length + suf.length) + 2 * l := by ring
  rwa [he] at hc

theorem correction_jet_weight (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    Homogeneous (grade 1 2) (pre.length + suf.length + 4) (correctionWord pre suf a b q) := by
  simpa using correction_homogeneous 1 2 pre suf a b q

theorem wordWeight_count (v : List RawVariable) : wordWeight (grade 0 1) v = v.length := by
  induction v with
  | nil => rfl
  | cons z v ih =>
      simp only [wordWeight, grade, Nat.zero_mul, Nat.zero_add, ih, List.length_cons]
      omega

theorem correction_two_factors (pre suf : List Index) (a b : Index) (q : Fin 4 → Index)
    (t : ℂ × List RawVariable) (ht : t ∈ correctionWord pre suf a b q) (hc : t.1 ≠ 0) :
    t.2.length = 2 := by
  have hw := correction_homogeneous 0 1 pre suf a b q t ht hc
  rw [wordWeight_count] at hw
  simpa only [Nat.zero_mul, Nat.zero_add, Nat.mul_one] using hw

end ProjectiveTwistorEinsteinGerms.OrderedRawCurvatureWords
end
