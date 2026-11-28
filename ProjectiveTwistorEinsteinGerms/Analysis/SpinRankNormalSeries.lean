module

public import ProjectiveTwistorEinsteinGerms.Analysis.SpinRankFiniteSeries

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpinRankNormalSeries

open ActualGroupedAnalyticRecordSpace SpinRankFiniteSeries FiniteSeriesNormCalculus
open FiniteHeterogeneousSubstitution NormalFamilyPowerSeriesSum
open scoped BigOperators NNReal ENNReal

abbrev NormedSeries (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] := FormalMultilinearSeries ℂ U V

def rankBudget (R t K M delta mu : ℝ) (r : ℕ) : ℝ :=
  (t/R)^r*((K+delta)^(2*r+4)*(M+mu))

def rankRatio (R t K delta : ℝ) : ℝ := t*(K+delta)^2/R

theorem rankBudget_geometric (R t K M delta mu : ℝ) (r : ℕ) :
    rankBudget R t K M delta mu r = (K+delta)^4*(M+mu)*(rankRatio R t K delta)^r := by
  simp only [rankBudget,rankRatio,pow_add,pow_mul,div_pow,mul_pow]
  ring

/-- ONE strictly positive parameter buffer,before ALL original bounded base points. -/
theorem positive_parameter_buffer (R t K : ℝ) (ht : 0 < t) (hK : 1 ≤ K)
    (hres : t*K^2 < R) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 ∧ t*(K+delta)^2 < R := by
  have hden : 0 < 2*t*(2*K+1) := mul_pos (mul_pos (by norm_num) ht) (by linarith)
  let delta := min 1 ((R-t*K^2)/(2*t*(2*K+1)))
  have hd : 0 < delta := lt_min zero_lt_one (div_pos (sub_pos.mpr hres) hden)
  have hd1 : delta ≤ 1 := min_le_left _ _
  have hdb : delta ≤ (R-t*K^2)/(2*t*(2*K+1)) := min_le_right _ _
  have hmul : delta*(2*t*(2*K+1)) ≤ R-t*K^2 := (le_div_iff₀ hden).mp hdb
  have hh : t*(2*K+1)*delta ≤ (R-t*K^2)/2 := by nlinarith only [hmul]
  have hsq : delta^2 ≤ delta := by
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd1)]
  refine ⟨delta,hd,hd1,?_⟩
  calc
    t*(K+delta)^2 = t*K^2+2*t*K*delta+t*delta^2 := by ring
    _ ≤ t*K^2+2*t*K*delta+t*delta := by
      simpa only [add_comm] using add_le_add_left
        (mul_le_mul_of_nonneg_left hsq ht.le) (t*K^2+2*t*K*delta)
    _ = t*K^2+t*(2*K+1)*delta := by ring
    _ ≤ t*K^2+(R-t*K^2)/2 := by
      simpa only [add_comm] using add_le_add_left hh (t*K^2)
    _ < R := by linarith

theorem rankBudget_summable (R t K M delta mu : ℝ) (hR : 0 < R) (ht : 0 ≤ t)
    (hres : t*(K+delta)^2 < R) : Summable (rankBudget R t K M delta mu) := by
  have hq0 : 0 ≤ rankRatio R t K delta := div_nonneg (mul_nonneg ht (sq_nonneg _)) hR.le
  have hq1 : rankRatio R t K delta < 1 := (div_lt_one hR).mpr hres
  have hs := (summable_geometric_of_lt_one hq0 hq1).mul_left ((K+delta)^4*(M+mu))
  exact hs.congr (fun r => (rankBudget_geometric R t K M delta mu r).symm)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Constructed finite witnesses also bound the ACTUAL function on the closed unit ball. -/
theorem finite_bound_value {f : E → F} {B : ℝ} (hf : HasBound (𝕜 := ℂ) f B)
    (y : E) (hy : ‖y‖ ≤ 1) : ‖f y‖ ≤ B := by
  obtain ⟨P,N,hP,hB⟩ := hf
  rw [← finite_witness_value f P N hP y]
  calc
    _ ≤ ∑ m : Fin N, ‖P (m : ℕ) (fun _ => y)‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin N, ‖P (m : ℕ)‖ := by
      apply Finset.sum_le_sum
      intro m _hm
      simpa only [NNReal.coe_one,one_pow,mul_one] using diagonal_norm_le (m : ℕ) (P m) y 1 hy
    _ = ∑' m, ‖P m‖ := finite_norm_sum_eq_tsum P N hP.finite
    _ ≤ B := hB

/-- A proof-independent actual infinite weighted BOTH-spin tensor sum. -/
def tensorSum (R t : ℝ) (p : Parameter R) : Record t := ∑' r, tensorRank R t r p

/-- Actual norm-summable finite-rank Taylor witnesses produce a TRUE infinite Record FMS. -/
theorem affine_tensorSum_hasFPowerSeries (R t : ℝ) (hR : 0 < R) (ht : 0 ≤ t)
    (p0 : OperatorPair) (X0 : Record R) (K M delta mu : ℝ)
    (hp : ‖p0‖ ≤ K) (hX : ‖X0‖ ≤ M) (hd : 0 ≤ delta) (hm : 0 ≤ mu)
    (hres : t*(K+delta)^2 < R) :
    ∃ J : ℕ → NormedSeries (Parameter R) (Record t),
      (∀ r, ∃ N, HasFiniteFPowerSeriesOnBall
        (fun y => tensorRank R t r (affineParameter R p0 X0 delta mu y)) (J r) 0 N ⊤) ∧
      Summable (fun u : ℕ × ℕ => ‖J u.1 u.2‖) ∧
      (∀ y : Parameter R, ‖y‖ ≤ 1 →
        Summable (fun r => tensorRank R t r (affineParameter R p0 X0 delta mu y))) ∧
      HasFPowerSeriesOnBall (fun y => tensorSum R t (affineParameter R p0 X0 delta mu y))
        (sumSeries J) 0 1 := by
  let : CompleteSpace (Record t) := record_complete t
  let f : ℕ → Parameter R → Record t := fun r y =>
    tensorRank R t r (affineParameter R p0 X0 delta mu y)
  have hf : ∀ r, HasBound (𝕜 := ℂ) (f r) (rankBudget R t K M delta mu r) :=
    fun r => tensorRank_affine_hasBound R t hR ht p0 X0 K M delta mu hp hX hd hm r
  have hb := rankBudget_summable R t K M delta mu hR ht hres
  choose J N hw hnorm using hf
  have hrows : ∀ r, Summable (fun n => ‖J r n‖) :=
    fun r => finite_norm_summable (J r) (N r) (hw r).finite
  have htotals : Summable (fun r => ∑' n, ‖J r n‖) :=
    Summable.of_nonneg_of_le (fun r => tsum_nonneg (fun n => norm_nonneg (J r n))) hnorm hb
  have hall : Summable (fun u : ℕ × ℕ => ‖J u.1 u.2‖) :=
    (summable_prod_of_nonneg (fun u : ℕ × ℕ => norm_nonneg (J u.1 u.2))).mpr ⟨hrows,htotals⟩
  refine ⟨J,fun r => ⟨N r,hw r⟩,hall,?_,?_⟩
  · intro y hy
    exact Summable.of_norm_bounded hb
      (fun r => finite_bound_value ⟨J r,N r,hw r,hnorm r⟩ y hy)
  · apply hasFPowerSeriesOnBall_tsum f J 0 (1 : ℝ≥0) (by norm_num)
    · intro r
      exact (hw r).toHasFPowerSeriesOnBall.mono (by norm_num) le_top
    · simpa only [NNReal.coe_one,one_pow,mul_one] using! hall

def parameterScaling (R delta mu : ℝ) : Parameter R →L[ℂ] Parameter R :=
  ((delta : ℂ) • ContinuousLinearMap.fst ℂ OperatorPair (Record R)).prod
    ((mu : ℂ) • ContinuousLinearMap.snd ℂ OperatorPair (Record R))

theorem parameterScaling_apply (R delta mu : ℝ) (p : Parameter R) :
    parameterScaling R delta mu p = ((delta : ℂ) • p.1,(mu : ℂ) • p.2) := rfl

theorem parameterScaling_inverse (R delta mu : ℝ) (hd : delta ≠ 0) (hm : mu ≠ 0)
    (p : Parameter R) : parameterScaling R delta mu (parameterScaling R delta⁻¹ mu⁻¹ p) = p := by
  simp only [parameterScaling_apply,Complex.ofReal_inv,smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd),mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hm),
    one_smul,Prod.mk.eta]

theorem affineParameter_eq_base_add (R : ℝ) (p0 : OperatorPair) (X0 : Record R)
    (delta mu : ℝ) (y : Parameter R) :
    affineParameter R p0 X0 delta mu y = (p0,X0)+parameterScaling R delta mu y := rfl

def inverseParameter (R : ℝ) (p0 : OperatorPair) (X0 : Record R) (delta mu : ℝ)
    (p : Parameter R) : Parameter R := parameterScaling R delta⁻¹ mu⁻¹ (p-(p0,X0))

theorem inverseParameter_base (R : ℝ) (p0 : OperatorPair) (X0 : Record R) (delta mu : ℝ) :
    inverseParameter R p0 X0 delta mu (p0,X0) = 0 := by
  change parameterScaling R delta⁻¹ mu⁻¹ ((p0,X0)-(p0,X0)) = 0
  rw [sub_self]
  exact map_zero (parameterScaling R delta⁻¹ mu⁻¹)

theorem inverseParameter_analytic (R : ℝ) (p0 : OperatorPair) (X0 : Record R)
    (delta mu : ℝ) (p : Parameter R) : AnalyticAt ℂ (inverseParameter R p0 X0 delta mu) p := by
  change AnalyticAt ℂ (fun q : Parameter R => parameterScaling R delta⁻¹ mu⁻¹ (q-(p0,X0))) p
  exact AnalyticAt.comp (f := fun q : Parameter R => q-(p0,X0))
    (g := fun y : Parameter R => parameterScaling R delta⁻¹ mu⁻¹ y)
    ((parameterScaling R delta⁻¹ mu⁻¹).analyticAt (p-(p0,X0)))
    (analyticAt_id.sub analyticAt_const)

theorem affineParameter_inverse (R : ℝ) (p0 : OperatorPair) (X0 : Record R)
    (delta mu : ℝ) (hd : delta ≠ 0) (hm : mu ≠ 0) (p : Parameter R) :
    affineParameter R p0 X0 delta mu (inverseParameter R p0 X0 delta mu p) = p := by
  rw [affineParameter_eq_base_add]
  change (p0,X0)+parameterScaling R delta mu (parameterScaling R delta⁻¹ mu⁻¹ (p-(p0,X0))) = p
  rw [parameterScaling_inverse R delta mu hd hm]
  abel

theorem tensorRank_summable (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hres : t*K^2 < R) (p : Parameter R) (hp : ‖p.1‖ ≤ K) :
    Summable (fun r => tensorRank R t r p) := by
  obtain ⟨delta,hd,_hd1,hbuffer⟩ := positive_parameter_buffer R t K ht hK hres
  obtain ⟨_J,_hw,_hall,hs,_hseries⟩ := affine_tensorSum_hasFPowerSeries R t hR ht.le p.1 p.2
    K ‖p.2‖ delta 1 hp le_rfl hd.le zero_le_one hbuffer
  have hz : affineParameter R p.1 p.2 delta 1 (0 : Parameter R) = p := by
    rw [affineParameter_eq_base_add]
    change p+parameterScaling R delta 1 (0 : Parameter R) = p
    rw [(parameterScaling R delta 1).map_zero,add_zero]
  have hzero := hs (0 : Parameter R) (by norm_num)
  rw [hz] at hzero
  exact hzero

/-- Joint Banach analyticity of the SAME actual infinite tensor sum,at every admitted base input. -/
theorem tensorSum_analyticAt (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hres : t*K^2 < R) (p : Parameter R) (hp : ‖p.1‖ ≤ K) :
    AnalyticAt ℂ (tensorSum R t) p := by
  obtain ⟨delta,hd,_hd1,hbuffer⟩ := positive_parameter_buffer R t K ht hK hres
  obtain ⟨_J,_hw,_hall,_hs,hseries⟩ := affine_tensorSum_hasFPowerSeries R t hR ht.le p.1 p.2
    K ‖p.2‖ delta 1 hp le_rfl hd.le zero_le_one hbuffer
  have ha : AnalyticAt ℂ (fun y => tensorSum R t (affineParameter R p.1 p.2 delta 1 y))
      (inverseParameter R p.1 p.2 delta 1 p) := by
    have hb : inverseParameter R p.1 p.2 delta 1 p = 0 := by
      simpa only [Prod.mk.eta] using inverseParameter_base R p.1 p.2 delta 1
    rw [hb]
    exact hseries.analyticAt
  have hc := ha.comp (inverseParameter_analytic R p.1 p.2 delta 1 p)
  convert hc using 1
  funext q
  change tensorSum R t q = tensorSum R t (affineParameter R p.1 p.2 delta 1
    (inverseParameter R p.1 p.2 delta 1 q))
  rw [affineParameter_inverse R p.1 p.2 delta 1 hd.ne' (by norm_num)]

def fullSum (R t : ℝ) (p : Parameter R) : Record t := tensorSum R t p+lambdaRecord R t p.2

/-- BOTH original sectors AND fixed Lambda,with genuine infinite Record-valued analyticity. -/
theorem fullSum_analyticAt (R t K : ℝ) (hR : 0 < R) (ht : 0 < t) (hK : 1 ≤ K)
    (hres : t*K^2 < R) (p : Parameter R) (hp : ‖p.1‖ ≤ K) : AnalyticAt ℂ (fullSum R t) p := by
  have hl : AnalyticAt ℂ (fun q : Parameter R => lambdaRecord R t q.2) p :=
    ((lambdaRecord R t).analyticAt p.2).comp analyticAt_snd
  exact (tensorSum_analyticAt R t K hR ht hK hres p hp).add hl

end ProjectiveTwistorEinsteinGerms.SpinRankNormalSeries
