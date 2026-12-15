module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_chart_lines
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

private theorem chart_line_spin_hat (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Hat a) = 1 := by
  simp [p1Spinor]

private theorem chart_line_spin_other (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Other a) = ζ := by
  cases a <;> simp [p1Spinor, p1Hat, p1Other]

private theorem chart_line_hat_not (a : Bool) : p1Hat (!a) = p1Other a := by
  cases a <;> rfl

private theorem chart_line_other_not (a : Bool) : p1Other (!a) = p1Hat a := by
  cases a <;> rfl

/-- Proportional spinors represent the same point of `ℙ¹`. -/
private theorem chart_line_spin_same (a a' : Bool) (ζ ζ' ν : ℂ)
    (h : ∀ s, p1Spinor a ζ s = ν * p1Spinor a' ζ' s) : P1Same a ζ a' ζ' := by
  have ha : a' = a ∨ a' = !a := by cases a <;> cases a' <;> simp
  rcases ha with rfl | rfl
  · have h1 := h (p1Hat a')
    have h2 := h (p1Other a')
    rw [chart_line_spin_hat, chart_line_spin_hat] at h1
    rw [chart_line_spin_other, chart_line_spin_other] at h2
    exact Or.inl ⟨rfl, by linear_combination h2 - ζ' * h1⟩
  · have h1 := h (p1Hat a)
    have h2 := h (p1Other a)
    rw [chart_line_spin_hat, ← chart_line_other_not,
      chart_line_spin_other] at h1
    rw [chart_line_spin_other, ← chart_line_hat_not,
      chart_line_spin_hat] at h2
    have hzz : ζ * ζ' = 1 := by linear_combination ζ' * h2 - h1
    refine Or.inr ⟨by cases a <;> simp, left_ne_zero_of_mul_eq_one hzz,
      (inv_eq_of_mul_eq_one_right hzz).symm⟩

/-- Proportional null directions represent the same point of `ℙ¹ × ℙ¹`. -/
private theorem chart_line_null_same (c c' : Bool × Bool) (z z' : ℂ × ℂ) (μ : ℂ)
    (h : nullDir c z = μ • nullDir c' z') : P1P1Same c.1 c.2 z c'.1 c'.2 z' := by
  refine ⟨chart_line_spin_same _ _ _ _ (μ * p1Spinor c'.2 z'.2 (p1Hat c.2))
    fun s => ?_, chart_line_spin_same _ _ _ _
    (μ * p1Spinor c'.1 z'.1 (p1Hat c.1)) fun s => ?_⟩
  · have := congrFun h (s, p1Hat c.2)
    simp only [nullDir, Pi.smul_apply, smul_eq_mul, chart_line_spin_hat,
      mul_one] at this
    rw [this]
    ring
  · have := congrFun h (p1Hat c.1, s)
    simp only [nullDir, Pi.smul_apply, smul_eq_mul, chart_line_spin_hat,
      one_mul] at this
    rw [this]
    ring

private theorem chart_line_pair (v : Point) :
    metricPair metric v v = 2 * (v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0)) := by
  simp [metricPair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    metric, epsilonLower]
  ring

private theorem chart_line_spin_scale (a a' : Bool) (z z' : ℂ) (h : P1Same a z a' z') :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ i, p1Spinor a z i = t * p1Spinor a' z' i := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,hn,rfl⟩
  · exact ⟨1,one_ne_zero,fun _ => (one_mul _).symm⟩
  · refine ⟨z,hn,?_⟩
    intro i
    cases a <;> cases a'
    · exact (hne rfl).elim
    · fin_cases i <;> simp [p1Spinor,p1Hat,hn]
    · fin_cases i <;> simp [p1Spinor,p1Hat,hn]
    · exact (hne rfl).elim

theorem S_4_3_segre_chart_lines_v1 (hread : T_4_2_null_readout) : T_4_3_segre_chart_lines := by
  constructor
  · intro c d z w
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := chart_line_spin_scale _ _ _ _ h.1
      obtain ⟨b,hb,hf⟩ := chart_line_spin_scale _ _ _ _ h.2
      refine ⟨a*b,mul_ne_zero ha hb,?_⟩
      funext p
      simp only [nullDir,Pi.smul_apply,smul_eq_mul]
      rw [he,hf]
      ring
    · rintro ⟨t,_,hh⟩
      exact chart_line_null_same _ _ _ _ t hh
  · intro v hv hq
    have hex : ∃ i : Index, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨⟨i,j⟩,hij⟩ := hex
    have mark (k : SpinIndex) : ∃ a : Bool, p1Hat a = k := by
      fin_cases k
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    obtain ⟨a,rfl⟩ := mark i
    obtain ⟨b,rfl⟩ := mark j
    have hnn : metricPair metric v v = 0 := by rw [chart_line_pair,hq,mul_zero]
    exact ⟨(a,b),_,_,hij,hread.2 (a,b) v hnn hij⟩

end ProjectiveTwistorEinsteinGerms.Cards
