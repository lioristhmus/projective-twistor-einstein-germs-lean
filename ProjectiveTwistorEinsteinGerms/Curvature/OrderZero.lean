module

public import ProjectiveTwistorEinsteinGerms.Spinor.Symmetric

/-!
# The actual order-zero Einstein curvature

The two symmetric covariant spinors are independent complex inputs. All signs,
the numerical Einstein coefficient, the last-slot lowering convention and the
two `-1/4` readouts are the conventions of the frozen public source.
Higher ordered completion and the geometric realization are not asserted here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OrderZeroCurvature

open FixedTangent Spinor
open scoped BigOperators

abbrev Tensor := Index → Index → Index → Index → ℂ

def weyl (ψplus ψminus : SymmetricFour ℂ) : Tensor := fun a b c d =>
  - component ψplus a.1 b.1 c.1 d.1 * epsilonLower a.2 b.2 * epsilonLower c.2 d.2
  - component ψminus a.2 b.2 c.2 d.2 * epsilonLower a.1 b.1 * epsilonLower c.1 d.1

def scalarPart (Λ : ℂ) : Tensor := fun a b c d =>
  (Λ / 3) * (metric a d * metric b c - metric b d * metric a c)

def einstein (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ) : Tensor := fun a b c d =>
  weyl ψplus ψminus a b c d + scalarPart Λ a b c d

/-- Trace of `a ↦ R(a,b)c`, with the output lowered in the last slot. -/
def ricci (C : Tensor) (b c : Index) : ℂ :=
  ∑ a, ∑ d, metricInverse a d * C a b c d

def readPlus (C : Tensor) (a b c d : SpinIndex) : ℂ :=
  -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
    epsilonUpper a' b' * epsilonUpper c' d' * C (a, a') (b, b') (c, c') (d, d')

def readMinus (C : Tensor) (a b c d : SpinIndex) : ℂ :=
  -(1 / 4 : ℂ) * ∑ a', ∑ b', ∑ c', ∑ d',
    epsilonUpper a' b' * epsilonUpper c' d' * C (a', a) (b', b) (c', c) (d', d)

theorem readPlus_weyl (ψplus ψminus : SymmetricFour ℂ) (a b c d : SpinIndex) :
    readPlus (weyl ψplus ψminus) a b c d = component ψplus a b c d := by
  norm_num [readPlus, weyl, Fin.sum_univ_two, epsilonUpper, epsilonLower,
    component_eq_record, countIndex]
  ring

theorem readMinus_weyl (ψplus ψminus : SymmetricFour ℂ) (a b c d : SpinIndex) :
    readMinus (weyl ψplus ψminus) a b c d = component ψminus a b c d := by
  norm_num [readMinus, weyl, Fin.sum_univ_two, epsilonUpper, epsilonLower,
    component_eq_record, countIndex]
  ring

theorem ricci_weyl (ψplus ψminus : SymmetricFour ℂ) (b c : Index) :
    ricci (weyl ψplus ψminus) b c = 0 := by
  rcases b with ⟨b, b'⟩
  rcases c with ⟨c, c'⟩
  fin_cases b <;> fin_cases b' <;> fin_cases c <;> fin_cases c' <;>
    norm_num [ricci, weyl, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, epsilonUpper, epsilonLower, component_eq_record, countIndex]

theorem ricci_scalarPart (Λ : ℂ) (b c : Index) :
    ricci (scalarPart Λ) b c = Λ * metric b c := by
  rcases b with ⟨b, b'⟩
  rcases c with ⟨c, c'⟩
  fin_cases b <;> fin_cases b' <;> fin_cases c <;> fin_cases c' <;>
    norm_num [ricci, scalarPart, Fintype.sum_prod_type, Fin.sum_univ_two,
      metricInverse, metric, epsilonUpper, epsilonLower] <;> ring

theorem ricci_einstein (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ) (b c : Index) :
    ricci (einstein ψplus ψminus Λ) b c = Λ * metric b c := by
  change (∑ a, ∑ d, metricInverse a d *
    (weyl ψplus ψminus a b c d + scalarPart Λ a b c d)) = _
  simp_rw [mul_add, Finset.sum_add_distrib]
  change ricci (weyl ψplus ψminus) b c + ricci (scalarPart Λ) b c = _
  rw [ricci_weyl, ricci_scalarPart, zero_add]

/-- Remove the scalar term before applying the source's Weyl readouts. -/
def weylPart (Λ : ℂ) (C : Tensor) : Tensor := fun a b c d =>
  C a b c d - scalarPart Λ a b c d

theorem weylPart_einstein (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ) :
    weylPart Λ (einstein ψplus ψminus Λ) = weyl ψplus ψminus := by
  funext a b c d
  exact add_sub_cancel_right _ _

theorem readPlus_einstein (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ)
    (a b c d : SpinIndex) :
    readPlus (weylPart Λ (einstein ψplus ψminus Λ)) a b c d =
      component ψplus a b c d := by
  rw [weylPart_einstein, readPlus_weyl]

theorem readMinus_einstein (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ)
    (a b c d : SpinIndex) :
    readMinus (weylPart Λ (einstein ψplus ψminus Λ)) a b c d =
      component ψminus a b c d := by
  rw [weylPart_einstein, readMinus_weyl]

theorem weyl_antisymmetric_first (ψplus ψminus : SymmetricFour ℂ) (a b c d : Index) :
    weyl ψplus ψminus b a c d = - weyl ψplus ψminus a b c d := by
  unfold weyl
  rw [component_swap01 ψplus a.1 b.1 c.1 d.1,
    component_swap01 ψminus a.2 b.2 c.2 d.2,
    epsilonLower_swap b.1 a.1, epsilonLower_swap b.2 a.2]
  ring

theorem weyl_antisymmetric_last (ψplus ψminus : SymmetricFour ℂ) (a b c d : Index) :
    weyl ψplus ψminus a b d c = - weyl ψplus ψminus a b c d := by
  unfold weyl
  rw [component_swap23 ψplus a.1 b.1 c.1 d.1,
    component_swap23 ψminus a.2 b.2 c.2 d.2,
    epsilonLower_swap d.1 c.1, epsilonLower_swap d.2 c.2]
  ring

private theorem component_cycle (ψ : SymmetricFour ℂ) (a b c d : SpinIndex) :
    component ψ b c a d = component ψ a b c d :=
  (component_swap12 ψ b a c d).trans (component_swap01 ψ a b c d)

private theorem component_cycle_twice (ψ : SymmetricFour ℂ) (a b c d : SpinIndex) :
    component ψ c a b d = component ψ a b c d :=
  (component_swap01 ψ a c b d).trans (component_swap12 ψ a b c d)

private theorem component_pair_swap (ψ : SymmetricFour ℂ) (a b c d : SpinIndex) :
    component ψ c d a b = component ψ a b c d := by
  rw [component_eq_record, component_eq_record]
  congr 1
  apply Fin.ext
  change c.val + d.val + a.val + b.val = a.val + b.val + c.val + d.val
  omega

theorem epsilon_plucker (a b c d : SpinIndex) :
    epsilonLower a b * epsilonLower c d + epsilonLower b c * epsilonLower a d +
      epsilonLower c a * epsilonLower b d = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [epsilonLower]

theorem weyl_pair_symmetric (ψplus ψminus : SymmetricFour ℂ) (a b c d : Index) :
    weyl ψplus ψminus c d a b = weyl ψplus ψminus a b c d := by
  unfold weyl
  rw [component_pair_swap ψplus a.1 b.1 c.1 d.1,
    component_pair_swap ψminus a.2 b.2 c.2 d.2]
  ring

theorem weyl_bianchi (ψplus ψminus : SymmetricFour ℂ) (a b c d : Index) :
    weyl ψplus ψminus a b c d + weyl ψplus ψminus b c a d +
      weyl ψplus ψminus c a b d = 0 := by
  unfold weyl
  rw [component_cycle ψplus a.1 b.1 c.1 d.1,
    component_cycle ψminus a.2 b.2 c.2 d.2,
    component_cycle_twice ψplus a.1 b.1 c.1 d.1,
    component_cycle_twice ψminus a.2 b.2 c.2 d.2]
  calc
    _ = - component ψplus a.1 b.1 c.1 d.1 *
        (epsilonLower a.2 b.2 * epsilonLower c.2 d.2 +
          epsilonLower b.2 c.2 * epsilonLower a.2 d.2 +
          epsilonLower c.2 a.2 * epsilonLower b.2 d.2) -
        component ψminus a.2 b.2 c.2 d.2 *
        (epsilonLower a.1 b.1 * epsilonLower c.1 d.1 +
          epsilonLower b.1 c.1 * epsilonLower a.1 d.1 +
          epsilonLower c.1 a.1 * epsilonLower b.1 d.1) := by ring
    _ = 0 := by rw [epsilon_plucker, epsilon_plucker]; ring

theorem scalarPart_antisymmetric_first (Λ : ℂ) (a b c d : Index) :
    scalarPart Λ b a c d = - scalarPart Λ a b c d := by
  unfold scalarPart
  ring

theorem scalarPart_antisymmetric_last (Λ : ℂ) (a b c d : Index) :
    scalarPart Λ a b d c = - scalarPart Λ a b c d := by
  unfold scalarPart
  ring

theorem scalarPart_pair_symmetric (Λ : ℂ) (a b c d : Index) :
    scalarPart Λ c d a b = scalarPart Λ a b c d := by
  unfold scalarPart
  rw [metric_symmetric c b, metric_symmetric d a, metric_symmetric d b,
    metric_symmetric c a]
  ring

theorem scalarPart_bianchi (Λ : ℂ) (a b c d : Index) :
    scalarPart Λ a b c d + scalarPart Λ b c a d + scalarPart Λ c a b d = 0 := by
  unfold scalarPart
  rw [metric_symmetric c a, metric_symmetric b a, metric_symmetric c b]
  ring

theorem einstein_antisymmetric_first (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ)
    (a b c d : Index) :
    einstein ψplus ψminus Λ b a c d = - einstein ψplus ψminus Λ a b c d := by
  unfold einstein
  rw [weyl_antisymmetric_first, scalarPart_antisymmetric_first]
  ring

theorem einstein_antisymmetric_last (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ)
    (a b c d : Index) :
    einstein ψplus ψminus Λ a b d c = - einstein ψplus ψminus Λ a b c d := by
  unfold einstein
  rw [weyl_antisymmetric_last, scalarPart_antisymmetric_last]
  ring

theorem einstein_pair_symmetric (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ)
    (a b c d : Index) :
    einstein ψplus ψminus Λ c d a b = einstein ψplus ψminus Λ a b c d := by
  unfold einstein
  rw [weyl_pair_symmetric, scalarPart_pair_symmetric]

theorem einstein_bianchi (ψplus ψminus : SymmetricFour ℂ) (Λ : ℂ)
    (a b c d : Index) :
    einstein ψplus ψminus Λ a b c d + einstein ψplus ψminus Λ b c a d +
      einstein ψplus ψminus Λ c a b d = 0 := by
  unfold einstein
  calc
    _ = (weyl ψplus ψminus a b c d + weyl ψplus ψminus b c a d +
          weyl ψplus ψminus c a b d) +
        (scalarPart Λ a b c d + scalarPart Λ b c a d + scalarPart Λ c a b d) := by ring
    _ = 0 := by rw [weyl_bianchi, scalarPart_bianchi, zero_add]

theorem weyl_inputs_injective {ψplus ψminus φplus φminus : SymmetricFour ℂ}
    (h : weyl ψplus ψminus = weyl φplus φminus) :
    ψplus = φplus ∧ ψminus = φminus := by
  constructor
  · apply component_ext
    intro a b c d
    have hr := congrArg (fun C => readPlus C a b c d) h
    simpa only [readPlus_weyl] using hr
  · apply component_ext
    intro a b c d
    have hr := congrArg (fun C => readMinus C a b c d) h
    simpa only [readMinus_weyl] using hr

theorem einstein_inputs_injective {ψplus ψminus φplus φminus : SymmetricFour ℂ}
    {Λ Μ : ℂ} (h : einstein ψplus ψminus Λ = einstein φplus φminus Μ) :
    ψplus = φplus ∧ ψminus = φminus ∧ Λ = Μ := by
  have hΛ : Λ = Μ := by
    have hr := congrArg (fun C => ricci C (0, 0) (1, 1)) h
    simpa [ricci_einstein, metric, epsilonLower] using hr
  subst Μ
  have hw := congrArg (weylPart Λ) h
  simp only [weylPart_einstein] at hw
  exact ⟨(weyl_inputs_injective hw).1, (weyl_inputs_injective hw).2, rfl⟩

end ProjectiveTwistorEinsteinGerms.OrderZeroCurvature
