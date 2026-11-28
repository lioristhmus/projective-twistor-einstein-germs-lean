module

public import ProjectiveTwistorEinsteinGerms.Formal.FiniteJacobiGram

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalFiniteMetricPrefix

open FixedTangent FormalNormalMetric FormalFiniteJacobiGram
open scoped BigOperators Matrix

section Coefficients

variable {R : Type*} [CommRing R]

/-- Equality of the actual series coefficients through the stated total degree. -/
def CoeffAgree (N : ℕ) (f g : Series R) : Prop :=
  ∀ d : Index →₀ ℕ, d.degree ≤ N → MvPowerSeries.coeff d f = MvPowerSeries.coeff d g

def MetricAgree (N : ℕ) (g h : Metric R) : Prop :=
  ∀ i j, CoeffAgree N (g i j) (h i j)

theorem agree_refl (N : ℕ) (f : Series R) : CoeffAgree N f f := fun _ _ => rfl

theorem agree_mono {N M : ℕ} {f g : Series R} (h : CoeffAgree N f g) (hMN : M ≤ N) :
    CoeffAgree M f g := fun d hd => h d (hd.trans hMN)

theorem agree_add {N : ℕ} {f f' g g' : Series R}
    (hf : CoeffAgree N f f') (hg : CoeffAgree N g g') :
    CoeffAgree N (f + g) (f' + g') := by
  intro d hd
  rw [map_add,map_add,hf d hd,hg d hd]

theorem agree_sub {N : ℕ} {f f' g g' : Series R}
    (hf : CoeffAgree N f f') (hg : CoeffAgree N g g') :
    CoeffAgree N (f - g) (f' - g') := by
  intro d hd
  rw [map_sub,map_sub,hf d hd,hg d hd]

theorem agree_mul {N : ℕ} {f f' g g' : Series R}
    (hf : CoeffAgree N f f') (hg : CoeffAgree N g g') :
    CoeffAgree N (f * g) (f' * g') :=
  coeff_mul_congr_degree f f' g g' N hf hg

theorem agree_sum {ι : Type*} [Fintype ι] {N : ℕ} (f g : ι → Series R)
    (h : ∀ i, CoeffAgree N (f i) (g i)) : CoeffAgree N (∑ i, f i) (∑ i, g i) := by
  intro d hd
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact h i d hd

/-- One derivative needs one additional INPUT degree, including at degree zero. -/
theorem agree_pderiv {N : ℕ} {f g : Series R} (h : CoeffAgree (N + 1) f g) (i : Index) :
    CoeffAgree N (MvPowerSeries.pderiv i f) (MvPowerSeries.pderiv i g) := by
  intro d hd
  rw [MvPowerSeries.coeff_pderiv,MvPowerSeries.coeff_pderiv]
  rw [h (d + Finsupp.single i 1) (by
    simpa only [map_add,Finsupp.degree_single] using Nat.add_le_add_right hd 1)]

theorem metric_agree_mono {N M : ℕ} {g h : Metric R}
    (hgh : MetricAgree N g h) (hMN : M ≤ N) : MetricAgree M g h :=
  fun i j => agree_mono (hgh i j) hMN

theorem matrix_mul_agree (A A' B B' : Metric R) (N : ℕ)
    (hA : MetricAgree N A A') (hB : MetricAgree N B B') :
    MetricAgree N (A * B) (A' * B') := by
  intro i j d hd
  exact coeff_matrix_mul_congr_degree A A' B B' N
    (fun e he a b => hA a b e he) (fun e he a b => hB a b e he) d hd i j

end Coefficients

section ActualInverse

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Identity of the SAME actual matrix inverse; tangent data supply both inverse laws. -/
theorem inverse_difference (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R) :
    inverse g - inverse h = inverse g * (h - g) * inverse h := by
  calc
    inverse g - inverse h =
        inverse g * (h * inverse h) - (inverse g * g) * inverse h := by
      rw [metric_mul_inverse h hh,inverse_mul_metric g hg,mul_one,one_mul]
    _ = inverse g * (h - g) * inverse h := by
      simp only [mul_sub,sub_mul,Matrix.mul_assoc]

/-- Actual inverse coefficients through N need only the metric coefficients through N. -/
theorem inverse_agree (g h : Metric R)
    (hg : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hh : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix h = metricOver R)
    (N : ℕ) (hgh : MetricAgree N g h) : MetricAgree N (inverse g) (inverse h) := by
  have hz : MetricAgree N (h - g) (0 : Metric R) := by
    intro i j d hd
    change MvPowerSeries.coeff d (h i j - g i j) = MvPowerSeries.coeff d (0 : Series R)
    rw [map_sub,hgh i j d hd,sub_self,map_zero]
  have hl : MetricAgree N (inverse g * (h - g)) (0 : Metric R) := by
    simpa only [mul_zero] using matrix_mul_agree (inverse g) (inverse g) (h - g) 0 N
      (fun i j => agree_refl N (inverse g i j)) hz
  have hr : MetricAgree N (inverse g * (h - g) * inverse h) (0 : Metric R) := by
    simpa only [zero_mul] using matrix_mul_agree (inverse g * (h - g)) 0
      (inverse h) (inverse h) N hl (fun i j => agree_refl N (inverse h i j))
  intro i j d hd
  have he := hr i j d hd
  rw [← inverse_difference g h hg hh] at he
  change MvPowerSeries.coeff d (inverse g i j - inverse h i j) =
    MvPowerSeries.coeff d (0 : Series R) at he
  rw [map_sub,map_zero] at he
  exact sub_eq_zero.mp he

end ActualInverse

end ProjectiveTwistorEinsteinGerms.FormalFiniteMetricPrefix
