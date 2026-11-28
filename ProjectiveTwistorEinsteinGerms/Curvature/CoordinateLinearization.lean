module

public import ProjectiveTwistorEinsteinGerms.Curvature.Algebraic

/-!
# Last-slot coordinate curvature and its flat first variation

`first` and `second` are the coordinate first and second metric derivatives.
The lowered connection formula includes the derivative of the output-lowering
metric. Its linear part is derived here, rather than defined as a wave answer.
Realization of these jets by a metric and its actual inverse is a separate gate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CoordinateCurvature

open FixedTangent
open scoped BigOperators

abbrev First := Index → Index → Index → ℂ
abbrev Second := Index → Index → Index → Index → ℂ

def lowerConnection (first : First) (a b d : Index) : ℂ :=
  (first a b d + first b a d - first d a b) / 2

def derivativeLowerConnection (second : Second) (a b c d : Index) : ℂ :=
  (second a b c d + second a c b d - second a d b c) / 2

/-- The product-rule expression for the last-slot lowered connection curvature.
The negative first-derivative terms differentiate the metric used for lowering. -/
def fromLoweredConnection (inverse : Matrix Index Index ℂ)
    (first : First) (second : Second) (a b c d : Index) : ℂ :=
  derivativeLowerConnection second a b c d - derivativeLowerConnection second b a c d +
    ∑ m, ∑ n, inverse m n *
      ((lowerConnection first a m d - first a d m) * lowerConnection first b c n -
       (lowerConnection first b m d - first b d m) * lowerConnection first a c n)

def linear (second : Second) (a b c d : Index) : ℂ :=
  (second a c b d + second b d a c - second a d b c - second b c a d) / 2

def quadratic (inverse : Matrix Index Index ℂ) (first : First)
    (a b c d : Index) : ℂ :=
  ∑ m, ∑ n, inverse m n *
    (lowerConnection first b d m * lowerConnection first a c n -
     lowerConnection first a d m * lowerConnection first b c n)

theorem lowerConnection_metric_compatibility (first : First)
    (hsym : ∀ a b c, first a b c = first a c b) (a b c : Index) :
    lowerConnection first a b c + lowerConnection first a c b = first a b c := by
  unfold lowerConnection
  rw [hsym a c b]
  ring

theorem fromLoweredConnection_eq (inverse : Matrix Index Index ℂ)
    (first : First) (second : Second)
    (hsym : ∀ a b c, first a b c = first a c b)
    (hcomm : ∀ a b c d, second a b c d = second b a c d)
    (a b c d : Index) :
    fromLoweredConnection inverse first second a b c d =
      linear second a b c d + quadratic inverse first a b c d := by
  have hm (i j k : Index) : lowerConnection first i j k - first i k j =
      -lowerConnection first i k j := by
    linear_combination lowerConnection_metric_compatibility first hsym i k j
  unfold fromLoweredConnection quadratic
  simp only [hm]
  have hsum :
      (∑ m, ∑ n, inverse m n *
        (-lowerConnection first a d m * lowerConnection first b c n -
         -lowerConnection first b d m * lowerConnection first a c n)) =
      ∑ m, ∑ n, inverse m n *
        (lowerConnection first b d m * lowerConnection first a c n -
         lowerConnection first a d m * lowerConnection first b c n) := by
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [hsum]
  unfold derivativeLowerConnection linear
  rw [hcomm a b c d]
  ring

theorem lowerConnection_scale (s : ℂ) (first : First) (a b c : Index) :
    lowerConnection (fun i j k => s * first i j k) a b c =
      s * lowerConnection first a b c := by
  unfold lowerConnection
  ring

/-- Exact dependence on the scaled coordinate jets, with the inverse left
arbitrary. The second term is quadratic in the perturbation parameter. -/
theorem flat_scaled_curvature (s : ℂ) (inverse : Matrix Index Index ℂ)
    (first : First) (second : Second)
    (hsym : ∀ a b c, first a b c = first a c b)
    (hcomm : ∀ a b c d, second a b c d = second b a c d)
    (a b c d : Index) :
    fromLoweredConnection inverse (fun i j k => s * first i j k)
        (fun i j k l => s * second i j k l) a b c d =
      s * linear second a b c d + s ^ 2 * quadratic inverse first a b c d := by
  rw [fromLoweredConnection_eq inverse _ _
    (fun i j k => congrArg (s * ·) (hsym i j k))
    (fun i j k l => congrArg (s * ·) (hcomm i j k l))]
  unfold linear quadratic
  simp only [lowerConnection_scale, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro n _
    ring

end ProjectiveTwistorEinsteinGerms.CoordinateCurvature
