module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedConnectionReality
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteRows
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Filter
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open scoped BigOperators Topology Matrix ENNReal NNReal ComplexConjugate

/-! ### Part 1: Involution properties of `sigma`, `conjMetric`, and `recordConj` -/

private theorem sigma_zero : LorentzWavePair.sigma (0 : Point) = 0 := by
  funext a
  simp [LorentzWavePair.sigma]

private theorem sigma_add (x y : Point) :
    LorentzWavePair.sigma (x + y) = LorentzWavePair.sigma x + LorentzWavePair.sigma y := by
  funext a
  simp [LorentzWavePair.sigma, map_add]

private theorem norm_sigma_le (x : Point) : ‖LorentzWavePair.sigma x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro a
  simpa only [LorentzWavePair.sigma, Complex.norm_conj] using norm_le_pi_norm x a.swap

private theorem norm_sigma (x : Point) : ‖LorentzWavePair.sigma x‖ = ‖x‖ :=
  le_antisymm (norm_sigma_le x)
    (by simpa only [LorentzWavePair.sigma_sigma] using norm_sigma_le (LorentzWavePair.sigma x))

private theorem continuous_sigma : Continuous LorentzWavePair.sigma :=
  LorentzWavePair.sigmaCLM.continuous

private theorem tendsto_sigma (x : Point) :
    Tendsto LorentzWavePair.sigma (𝓝 x) (𝓝 (LorentzWavePair.sigma x)) :=
  (continuous_sigma.continuousAt (x := x)).tendsto

private theorem conjMetric_invol (g : MetricField) : conjMetric (conjMetric g) = g := by
  funext x
  simp only [conjMetric, LorentzWavePair.sigma_sigma, LorentzWavePair.sigmaMatrix_sigmaMatrix]

private theorem isLorentzRealGerm_iff_conjMetric (g : MetricField) :
    IsLorentzRealGerm g ↔ conjMetric g =ᶠ[𝓝 (0 : Point)] g := by
  constructor
  · intro hg
    filter_upwards [hg] with x hx
    simp only [conjMetric, hx, LorentzWavePair.sigmaMatrix_sigmaMatrix]
  · intro hg
    filter_upwards [hg] with x hx
    have h1 := congrArg LorentzWavePair.sigmaMatrix hx
    simpa only [conjMetric, LorentzWavePair.sigmaMatrix_sigmaMatrix] using h1

private theorem recordConjMinus_recordConjPlus (r : ℕ) (U : Spinor.FreeMinus ℂ r) :
    recordConjMinus r (recordConjPlus r U) = U := by
  apply Spinor.mixedComponent_ext ℂ
  intro a b
  simp only [recordConjMinus, recordConjPlus, Spinor.mixedComponent_inverse,
    starRingEnd_self_apply]

private theorem recordConjPlus_recordConjMinus (r : ℕ) (U : Spinor.FreePlus ℂ r) :
    recordConjPlus r (recordConjMinus r U) = U := by
  apply Spinor.mixedComponent_ext ℂ
  intro a b
  simp only [recordConjPlus, recordConjMinus, Spinor.mixedComponent_inverse,
    starRingEnd_self_apply]

/-! ### Part 2: Analyticity of `y ↦ star (f (sigma y))` and `conjMetric g` -/

private def pointWordMap {n : ℕ} (w : Fin n → Index) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Point) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R := ℂ) (w j))

private theorem pointWordMap_apply {n : ℕ} (w : Fin n → Index) (v : Fin n → Point) :
    pointWordMap w v = ∏ j : Fin n, v j (w j) := by
  simp only [pointWordMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply]

private theorem pointWordMap_norm_le {n : ℕ} (w : Fin n → Index) : ‖pointWordMap w‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [pointWordMap_apply, one_mul, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  exact norm_le_pi_norm (v j) (w j)

private def swapBasisWord {n : ℕ} (w : Fin n → Index) : Fin n → Point :=
  fun j => Pi.single (w j).swap (1 : ℂ)

private def conjPointFMS (p : FormalMultilinearSeries ℂ Point ℂ) :
    FormalMultilinearSeries ℂ Point ℂ :=
  fun n => ∑ w : Fin n → Index, conj (p n (swapBasisWord w)) • pointWordMap w

private theorem norm_swapBasisWord_le (p : FormalMultilinearSeries ℂ Point ℂ)
    {n : ℕ} (w : Fin n → Index) : ‖p n (swapBasisWord w)‖ ≤ ‖p n‖ := by
  have h := (p n).le_opNorm (swapBasisWord w)
  simpa only [swapBasisWord, Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] using h

private theorem conjPointFMS_norm_le (p : FormalMultilinearSeries ℂ Point ℂ) (n : ℕ) :
    ‖conjPointFMS p n‖ ≤ ‖p n‖ * (4 : ℝ) ^ n := by
  have hcard : Fintype.card Index = 4 := by
    simp [Fintype.card_prod]
  calc
    ‖conjPointFMS p n‖ ≤
        ∑ w : Fin n → Index, ‖conj (p n (swapBasisWord w)) • pointWordMap w‖ := norm_sum_le _ _
    _ ≤ ∑ _w : Fin n → Index, ‖p n‖ := by
      apply Finset.sum_le_sum
      intro w _
      rw [norm_smul, Complex.norm_conj]
      calc
        ‖p n (swapBasisWord w)‖ * ‖pointWordMap w‖ ≤ ‖p n (swapBasisWord w)‖ * 1 :=
          mul_le_mul_of_nonneg_left (pointWordMap_norm_le w) (norm_nonneg _)
        _ ≤ ‖p n‖ := by simpa only [mul_one] using norm_swapBasisWord_le p w
    _ = ‖p n‖ * (4 : ℝ) ^ n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring

private theorem conjPointFMS_apply (p : FormalMultilinearSeries ℂ Point ℂ) (n : ℕ) (y : Point) :
    conjPointFMS p n (fun _ => y) = conj (p n (fun _ => LorentzWavePair.sigma y)) := by
  classical
  have hsig : (∑ a : Index, conj (y a) • Pi.single a.swap (1 : ℂ)) = LorentzWavePair.sigma y := by
    ext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LorentzWavePair.sigma]
    rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp]
    change (∑ a : Index, conj (y a.swap) *
      (Pi.single (M := fun _ : Index => ℂ) a.swap.swap (1 : ℂ)) b) = conj (y b.swap)
    simp only [Prod.swap_swap, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hexp : p n (fun _ => LorentzWavePair.sigma y) =
      ∑ w : Fin n → Index, p n (swapBasisWord w) * (∏ j : Fin n, conj (y (w j))) := by
    calc
      p n (fun _ => LorentzWavePair.sigma y) =
          p n (fun _ : Fin n => ∑ a : Index, conj (y a) • Pi.single a.swap (1 : ℂ)) :=
        congrArg (fun z : Point => p n (fun _ => z)) hsig.symm
      _ = ∑ w : Fin n → Index, p n (fun j => conj (y (w j)) • Pi.single (w j).swap (1 : ℂ)) :=
        (p n).toMultilinearMap.map_sum
          (fun (_ : Fin n) (a : Index) => conj (y a) • Pi.single a.swap (1 : ℂ))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        have h := (p n).toMultilinearMap.map_smul_univ
          (fun j : Fin n => conj (y (w j))) (swapBasisWord w)
        exact h.trans (mul_comm _ _)
  rw [hexp, map_sum]
  simp only [conjPointFMS, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    pointWordMap_apply, map_mul, map_prod, starRingEnd_self_apply]

private theorem analyticAt_conj_sigma (f : Point → ℂ) (x₀ : Point) (hf : AnalyticAt ℂ f x₀) :
    AnalyticAt ℂ (fun y => star (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma x₀) := by
  rcases hf with ⟨p, r, hp⟩
  obtain ⟨s, hs0, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs : 0 < (s : ℝ) := by simpa using ENNReal.coe_pos.mp hs0
  have hspr : (s : ℝ≥0∞) < p.radius := hsr.trans_le hp.r_le
  obtain ⟨M, hM, hbound⟩ := p.norm_le_div_pow_of_pos_of_lt_radius hs hspr
  let q := conjPointFMS p
  let t : ℝ := (s : ℝ) / 5
  have ht : 0 < t := by positivity
  let tn : ℝ≥0 := ⟨t, ht.le⟩
  have hts : t ≤ (s : ℝ) := by
    dsimp only [t]
    linarith
  have hratio0 : 0 ≤ (4 : ℝ) * t / (s : ℝ) := by positivity
  have hratio : (4 : ℝ) * t / (s : ℝ) ≤ 1 := by
    apply (div_le_one hs).mpr
    dsimp only [t]
    linarith
  have hqbound (n : ℕ) : ‖q n‖ * (tn : ℝ) ^ n ≤ M := by
    calc
      ‖q n‖ * t ^ n ≤ (‖p n‖ * (4 : ℝ) ^ n) * t ^ n :=
        mul_le_mul_of_nonneg_right (conjPointFMS_norm_le p n) (pow_nonneg ht.le n)
      _ ≤ ((M / (s : ℝ) ^ n) * (4 : ℝ) ^ n) * t ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (by norm_num) n))
          (pow_nonneg ht.le n)
      _ = M * ((4 : ℝ) * t / (s : ℝ)) ^ n := by
        simp only [mul_pow, div_pow]
        ring
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hratio0 hratio) hM.le
      _ = M := mul_one M
  have hrad : (tn : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound M hqbound
  have htpos : (0 : ℝ≥0∞) < (tn : ℝ≥0∞) := ENNReal.coe_pos.mpr ht
  refine ⟨q, (tn : ℝ≥0∞), ⟨hrad, htpos, ?_⟩⟩
  intro y hy
  rw [mem_eball_zero_iff] at hy
  have hyn : ‖y‖ < t := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hy)
  have hsy : LorentzWavePair.sigma y ∈ Metric.eball (0 : Point) r := by
    rw [mem_eball_zero_iff]
    have h1 : (‖LorentzWavePair.sigma y‖₊ : ℝ≥0∞) < (s : ℝ≥0∞) := by
      have h2 : ‖LorentzWavePair.sigma y‖ < (s : ℝ) := by
        rw [norm_sigma]
        exact lt_of_lt_of_le hyn hts
      exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp h2)
    exact h1.trans hsr
  have hsum : HasSum (fun n => p n (fun _ => LorentzWavePair.sigma y))
      (f (x₀ + LorentzWavePair.sigma y)) := hp.hasSum hsy
  have hsumc : HasSum (fun n => conj (p n (fun _ => LorentzWavePair.sigma y)))
      (conj (f (x₀ + LorentzWavePair.sigma y))) :=
    Complex.conjCLE.toContinuousLinearMap.hasSum hsum
  have harg : x₀ + LorentzWavePair.sigma y =
      LorentzWavePair.sigma (LorentzWavePair.sigma x₀ + y) := by
    rw [sigma_add, LorentzWavePair.sigma_sigma]
  rw [harg] at hsumc
  have hfun : (fun n => q n (fun _ => y)) =
      (fun n => conj (p n (fun _ => LorentzWavePair.sigma y))) := by
    funext n
    exact conjPointFMS_apply p n y
  rw [hfun]
  simpa only [Complex.star_def] using hsumc

private theorem analyticAt_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (i j : Index) :
    AnalyticAt ℂ (fun y => conjMetric g y i j) (LorentzWavePair.sigma x) := by
  have h := analyticAt_conj_sigma (fun y => g y i.swap j.swap) x (hg i.swap j.swap)
  simpa only [conjMetric, LorentzWavePair.sigmaMatrix, Complex.star_def] using h

/-! ### Part 3: Local derivatives, determinant, inverse, connection, curvature, Ricci, jets -/

private theorem coordPartial_conjugate_direction_local (f fσ : Point → ℂ) (x : Point) (a : Index)
    (hf : AnalyticAt ℂ f x) (he : ∀ᶠ y in 𝓝 x, fσ (LorentzWavePair.sigma y) = conj (f y)) :
    coordPartial a.swap fσ (LorentzWavePair.sigma x) = conj (coordPartial a f x) := by
  have hf' : AnalyticAt ℂ f (shift x a 0) := by
    simpa only [shift_zero] using hf
  have hd : HasDerivAt (fun t => f (shift x a t)) (coordPartial a f x) 0 :=
    (hf'.comp (FiniteWaveGeometry.analyticAt_shift x a)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun t => conj (f (shift x a (conj t))))
      (conj (coordPartial a f x)) 0 := by
    simpa only [Function.comp_apply, map_zero] using! hd.conj_conj
  have hcont : Continuous (fun t : ℂ => shift x a (conj t)) :=
    (continuous_shift x a).comp Complex.conjCLE.continuous
  have ht0 : Tendsto (fun t : ℂ => shift x a (conj t)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have hz : shift x a (conj (0 : ℂ)) = x := by simp [shift_zero]
    simpa only [hz] using (hcont.continuousAt (x := (0 : ℂ))).tendsto
  have hev : (fun t => fσ (shift (LorentzWavePair.sigma x) a.swap t)) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => conj (f (shift x a (conj t)))) := by
    filter_upwards [ht0.eventually he] with t ht
    have hs : LorentzWavePair.sigma (shift x a (conj t)) =
        shift (LorentzWavePair.sigma x) a.swap t := by
      simpa using PairedConnectionReality.shift_sigma x a (conj t)
    rw [← hs, ht]
  change deriv (fun t => fσ (shift (LorentzWavePair.sigma x) a.swap t)) 0 = _
  rw [hev.deriv_eq]
  exact hc.deriv

private theorem det_sigmaMatrix (M : Matrix Index Index ℂ) :
    (LorentzWavePair.sigmaMatrix M).det = conj M.det := by
  let e : Equiv.Perm Index := Equiv.prodComm SpinIndex SpinIndex
  have he : e * e = 1 := Equiv.ext fun a => Prod.swap_swap a
  let conjE : Equiv.Perm Index ≃ Equiv.Perm Index :=
    { toFun := fun τ => e * τ * e
      invFun := fun τ => e * τ * e
      left_inv := fun τ => by
        calc
          e * (e * τ * e) * e = (e * e) * τ * (e * e) := by simp only [mul_assoc]
          _ = τ := by rw [he, one_mul, mul_one]
      right_inv := fun τ => by
        calc
          e * (e * τ * e) * e = (e * e) * τ * (e * e) := by simp only [mul_assoc]
          _ = τ := by rw [he, one_mul, mul_one] }
  have hsign (τ : Equiv.Perm Index) : Equiv.Perm.sign (conjE τ) = Equiv.Perm.sign τ := by
    change Equiv.Perm.sign (e * τ * e) = Equiv.Perm.sign τ
    rw [map_mul, map_mul, mul_comm (Equiv.Perm.sign e) (Equiv.Perm.sign τ), mul_assoc,
      ← map_mul, he, map_one, mul_one]
  rw [Matrix.det_apply', Matrix.det_apply', map_sum]
  rw [← conjE.sum_comp]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hsign τ, map_mul, map_intCast, map_prod]
  congr 1
  rw [← (Equiv.prodComm SpinIndex SpinIndex).prod_comp]
  apply Finset.prod_congr rfl
  intro i _
  change conj (M ((e * τ * e) (e i)).swap (e i).swap) = conj (M (τ i) i)
  have h1 : (e i).swap = i := Prod.swap_swap i
  have h2 : ((e * τ * e) (e i)).swap = τ i := by
    change (e (τ (e (e i)))).swap = τ i
    have hee : e (e i) = i := Prod.swap_swap i
    rw [hee]
    exact Prod.swap_swap (τ i)
  rw [h1, h2]

private theorem ordinaryMetricInverse_conjMetric (g : MetricField) (x : Point)
    (hd : (g x).det ≠ 0) :
    ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) =
      LorentzWavePair.sigmaMatrix (ordinaryMetricInverse g x) := by
  have hM : conjMetric g (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (g x) := by
    simp only [conjMetric, LorentzWavePair.sigma_sigma]
  have hdσ : (conjMetric g (LorentzWavePair.sigma x)).det ≠ 0 := by
    rw [hM, det_sigmaMatrix]
    intro hz
    apply hd
    have hc := congrArg (starRingEnd ℂ) hz
    simpa only [starRingEnd_self_apply, map_zero] using hc
  have hleft : LorentzWavePair.sigmaMatrix (ordinaryMetricInverse g x) *
      conjMetric g (LorentzWavePair.sigma x) = 1 := by
    rw [hM, ← LorentzWavePair.sigmaMatrix_mul]
    change LorentzWavePair.sigmaMatrix ((g x)⁻¹ * g x) = 1
    rw [Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hd),
      LorentzWavePair.sigmaMatrix_one]
  have hright : conjMetric g (LorentzWavePair.sigma x) *
      ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdσ)
  exact (left_inv_eq_right_inv hleft hright).symm

private theorem metricFirst_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (a b c : Index) :
    metricFirst (conjMetric g) (LorentzWavePair.sigma x) a.swap b.swap c.swap =
      conj (metricFirst g x a b c) := by
  apply PairedConnectionReality.coordPartial_conjugate_direction
    (fun y => g y b c) (fun y => conjMetric g y b.swap c.swap) x a (hg b c)
  intro y
  simp only [conjMetric, LorentzWavePair.sigma_sigma, LorentzWavePair.sigmaMatrix, Prod.swap_swap]

private theorem lowerConnection_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (a b d : Index) :
    lowerConnection (metricFirst (conjMetric g) (LorentzWavePair.sigma x)) a.swap b.swap d.swap =
      conj (lowerConnection (metricFirst g x) a b d) := by
  unfold lowerConnection
  rw [metricFirst_conjMetric g x hg a b d, metricFirst_conjMetric g x hg b a d,
    metricFirst_conjMetric g x hg d a b]
  simp [map_ofNat]

private theorem connection_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0) (a b m : Index) :
    connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) a.swap b.swap m.swap =
      conj (connection g (ordinaryMetricInverse g) x a b m) := by
  have hI := ordinaryMetricInverse_conjMetric g x hd
  have hi (n : Index) : ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) m.swap n.swap =
      conj (ordinaryMetricInverse g x m n) := by
    have he := congrFun (congrFun hI m.swap) n.swap
    simpa only [LorentzWavePair.sigmaMatrix, Prod.swap_swap] using he
  unfold connection Matrix.mulVec dotProduct
  calc
    (∑ n : Index, ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) m.swap n *
        lowerConnection (metricFirst (conjMetric g) (LorentzWavePair.sigma x)) a.swap b.swap n) =
        ∑ n : Index, ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) m.swap n.swap *
          lowerConnection (metricFirst (conjMetric g) (LorentzWavePair.sigma x)) a.swap b.swap n.swap :=
      (Equiv.sum_comp (Equiv.prodComm SpinIndex SpinIndex) (fun n : Index =>
        ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) m.swap n *
          lowerConnection (metricFirst (conjMetric g) (LorentzWavePair.sigma x)) a.swap b.swap n)).symm
    _ = conj (∑ n, ordinaryMetricInverse g x m n * lowerConnection (metricFirst g x) a b n) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [hi n, lowerConnection_conjMetric g x hg a b n, map_mul]

private theorem det_eventually_ne_zero_at (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) ∧ (g y).det ≠ 0 := by
  have hall : ∀ᶠ y in 𝓝 x, ∀ i j, AnalyticAt ℂ (fun z => g z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hg i j).eventually_analyticAt
  have hdet : ∀ᶠ y in 𝓝 x, (g y).det ≠ 0 := by
    have hn : ({0}ᶜ : Set ℂ) ∈ 𝓝 ((g x).det) :=
      isOpen_compl_singleton.mem_nhds (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hd)
    have he := (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.tendsto.eventually hn
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using he
  exact hall.and hdet

private theorem raisedCurvature_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0) (a b c m : Index) :
    raisedCurvature (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) a.swap b.swap c.swap m.swap =
      conj (raisedCurvature g (ordinaryMetricInverse g) x a b c m) := by
  have hloc := det_eventually_ne_zero_at g x hg hd
  have hp1 : coordPartial a.swap
      (fun y => connection (conjMetric g) (ordinaryMetricInverse (conjMetric g)) y b.swap c.swap m.swap)
      (LorentzWavePair.sigma x) =
      conj (coordPartial a (fun y => connection g (ordinaryMetricInverse g) y b c m) x) :=
    coordPartial_conjugate_direction_local _ _ x a (analyticAt_connection g x hg hd b c m)
      (hloc.mono fun y hy => connection_conjMetric g y hy.1 hy.2 b c m)
  have hp2 : coordPartial b.swap
      (fun y => connection (conjMetric g) (ordinaryMetricInverse (conjMetric g)) y a.swap c.swap m.swap)
      (LorentzWavePair.sigma x) =
      conj (coordPartial b (fun y => connection g (ordinaryMetricInverse g) y a c m) x) :=
    coordPartial_conjugate_direction_local _ _ x b (analyticAt_connection g x hg hd a c m)
      (hloc.mono fun y hy => connection_conjMetric g y hy.1 hy.2 a c m)
  have hsum : (∑ n : Index,
      (connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
          (LorentzWavePair.sigma x) a.swap n m.swap *
        connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
          (LorentzWavePair.sigma x) b.swap c.swap n -
       connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
          (LorentzWavePair.sigma x) b.swap n m.swap *
        connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
          (LorentzWavePair.sigma x) a.swap c.swap n)) =
      conj (∑ n : Index,
        (connection g (ordinaryMetricInverse g) x a n m *
          connection g (ordinaryMetricInverse g) x b c n -
         connection g (ordinaryMetricInverse g) x b n m *
          connection g (ordinaryMetricInverse g) x a c n)) := by
    rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    change connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) a.swap n.swap m.swap *
      connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) b.swap c.swap n.swap -
      connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) b.swap n.swap m.swap *
      connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) a.swap c.swap n.swap = _
    rw [connection_conjMetric g x hg hd a n m, connection_conjMetric g x hg hd b c n,
      connection_conjMetric g x hg hd b n m, connection_conjMetric g x hg hd a c n]
    simp only [map_sub, map_mul]
  unfold raisedCurvature
  rw [hp1, hp2, hsum, map_add, map_sub]

private theorem curvature_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0) (a b c d : Index) :
    curvature (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) a.swap b.swap c.swap d.swap =
      conj (curvature g (ordinaryMetricInverse g) x a b c d) := by
  unfold curvature
  rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  change conjMetric g (LorentzWavePair.sigma x) d.swap m.swap *
    raisedCurvature (conjMetric g) (ordinaryMetricInverse (conjMetric g))
      (LorentzWavePair.sigma x) a.swap b.swap c.swap m.swap = _
  have hgm : conjMetric g (LorentzWavePair.sigma x) d.swap m.swap = conj (g x d m) := by
    simp only [conjMetric, LorentzWavePair.sigma_sigma, LorentzWavePair.sigmaMatrix, Prod.swap_swap]
  rw [hgm, raisedCurvature_conjMetric g x hg hd a b c m, map_mul]

private theorem ricci_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0) (b c : Index) :
    WaveMetricGeometry.ricci (conjMetric g) (ordinaryMetricInverse (conjMetric g))
        (LorentzWavePair.sigma x) b.swap c.swap =
      conj (WaveMetricGeometry.ricci g (ordinaryMetricInverse g) x b c) := by
  have hI := ordinaryMetricInverse_conjMetric g x hd
  have hi (a d : Index) :
      ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) a.swap d.swap =
        conj (ordinaryMetricInverse g x a d) := by
    have he := congrFun (congrFun hI a.swap) d.swap
    simpa only [LorentzWavePair.sigmaMatrix, Prod.swap_swap] using he
  unfold WaveMetricGeometry.ricci
  rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  change ordinaryMetricInverse (conjMetric g) (LorentzWavePair.sigma x) a.swap d.swap *
    curvature (conjMetric g) (ordinaryMetricInverse (conjMetric g))
      (LorentzWavePair.sigma x) a.swap b.swap c.swap d.swap = _
  rw [hi a d, curvature_conjMetric g x hg hd a b c d, map_mul]

private theorem radial_conjMetric (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0) (m : Index) :
    (∑ a : Index, ∑ b : Index,
      connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
          (LorentzWavePair.sigma x) a b m *
        LorentzWavePair.sigma x a * LorentzWavePair.sigma x b) =
      conj (∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) x a b m.swap * x a * x b) := by
  rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hm : m = m.swap.swap := (Prod.swap_swap m).symm
  change connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
      (LorentzWavePair.sigma x) a.swap b.swap m *
    LorentzWavePair.sigma x a.swap * LorentzWavePair.sigma x b.swap = _
  conv_lhs => rw [hm]
  rw [connection_conjMetric g x hg hd a b m.swap]
  simp only [LorentzWavePair.sigma, Prod.swap_swap, map_mul]

private theorem fixedTangent_det_ne_zero : FixedTangent.metric.det ≠ 0 := by
  have hmul : FixedTangent.metric * FixedTangent.metricInverse = 1 := by
    ext a b
    rcases a with ⟨a, a'⟩
    rcases b with ⟨b, b'⟩
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
      norm_num [FixedTangent.metric, FixedTangent.metricInverse, FixedTangent.epsilonLower,
        FixedTangent.epsilonUpper, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.one_apply]
  have hdet : FixedTangent.metric.det * FixedTangent.metricInverse.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet

private theorem isMarkedEinsteinGerm_conjMetric (Λ : ℂ) (g : MetricField)
    (hg : IsMarkedEinsteinGerm Λ g) :
    IsMarkedEinsteinGerm (star Λ) (conjMetric g) := by
  rcases hg with ⟨han, hsym, h0, hein⟩
  have hd0 : (g 0).det ≠ 0 := by rw [h0]; exact fixedTangent_det_ne_zero
  have hloc := det_eventually_ne_zero_at g 0 han hd0
  have hT : Tendsto LorentzWavePair.sigma (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [sigma_zero] using tendsto_sigma 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simpa only [sigma_zero] using analyticAt_conjMetric g 0 han i j
  · filter_upwards [hT.eventually hsym] with x hx
    intro i j
    simp only [conjMetric, LorentzWavePair.sigmaMatrix]
    rw [hx i.swap j.swap]
  · simp only [conjMetric, sigma_zero, h0, LorentzWavePair.sigmaMatrix_metric]
  · filter_upwards [hT.eventually hloc, hT.eventually hein] with x hx hxe b c
    have hx' : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x :=
      LorentzWavePair.sigma_sigma x
    have hric := ricci_conjMetric g (LorentzWavePair.sigma x) hx.1 hx.2 b.swap c.swap
    simp only [hx', Prod.swap_swap] at hric
    rw [hric, hxe b.swap c.swap, map_mul]
    simp only [conjMetric, LorentzWavePair.sigmaMatrix, Complex.star_def]

private theorem isMarkedNormalEinsteinOn_conjMetric (Λ : ℂ) (g : MetricField) (ρ : ℝ)
    (hg : IsMarkedNormalEinsteinOn Λ g ρ) :
    IsMarkedNormalEinsteinOn (star Λ) (conjMetric g) ρ := by
  rcases hg with ⟨hρ, h0, hball⟩
  refine ⟨hρ, ?_, ?_⟩
  · simp only [conjMetric, sigma_zero, h0, LorentzWavePair.sigmaMatrix_metric]
  · intro x hx
    have hsx : LorentzWavePair.sigma x ∈ Metric.ball (0 : Point) ρ := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_sigma] using hx
    rcases hball (LorentzWavePair.sigma x) hsx with ⟨han, hdet, hsym, hein, hrad⟩
    have hx' : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x :=
      LorentzWavePair.sigma_sigma x
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simpa only [hx'] using analyticAt_conjMetric g (LorentzWavePair.sigma x) han i j
    · rw [conjMetric, det_sigmaMatrix]
      intro hz
      apply hdet
      have hc := congrArg (starRingEnd ℂ) hz
      simpa only [starRingEnd_self_apply, map_zero] using hc
    · intro i j
      simp only [conjMetric, LorentzWavePair.sigmaMatrix]
      rw [hsym i.swap j.swap]
    · intro b c
      have hric := ricci_conjMetric g (LorentzWavePair.sigma x) han hdet b.swap c.swap
      simp only [hx', Prod.swap_swap] at hric
      rw [hric, hein b.swap c.swap, map_mul]
      simp only [conjMetric, LorentzWavePair.sigmaMatrix, Complex.star_def]
    · intro m
      have hr := radial_conjMetric g (LorentzWavePair.sigma x) han hdet m
      rw [hx'] at hr
      rw [hr, hrad m.swap, map_zero]

/-! ### Part 4: Germ congruence of `riemannJet` and `germRecordPair` -/

private theorem coordPartial_congr (f₁ f₂ : Point → ℂ) (x : Point) (a : Index)
    (h : f₁ =ᶠ[𝓝 x] f₂) : coordPartial a f₁ x = coordPartial a f₂ x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  have hev : (fun t => f₁ (shift x a t)) =ᶠ[𝓝 (0 : ℂ)] (fun t => f₂ (shift x a t)) :=
    ht.eventually h
  exact hev.deriv_eq

private theorem metricFirst_eventuallyEq (g₁ g₂ : MetricField) (x : Point)
    (h : g₁ =ᶠ[𝓝 x] g₂) : metricFirst g₁ =ᶠ[𝓝 x] metricFirst g₂ := by
  filter_upwards [h.eventually_nhds] with y hy
  funext i b c
  exact coordPartial_congr (fun z => g₁ z b c) (fun z => g₂ z b c) y i
    (hy.mono fun z hz => congrFun (congrFun hz b) c)

private theorem connection_eventuallyEq (g₁ g₂ : MetricField) (x : Point)
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    connection g₁ (ordinaryMetricInverse g₁) =ᶠ[𝓝 x]
      connection g₂ (ordinaryMetricInverse g₂) := by
  filter_upwards [h, metricFirst_eventuallyEq g₁ g₂ x h] with y hy hmf
  funext b c m
  simp only [connection, ordinaryMetricInverse, hy, hmf]

private theorem raisedCurvature_eventuallyEq (g₁ g₂ : MetricField) (x : Point)
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    raisedCurvature g₁ (ordinaryMetricInverse g₁) =ᶠ[𝓝 x]
      raisedCurvature g₂ (ordinaryMetricInverse g₂) := by
  have hc := connection_eventuallyEq g₁ g₂ x h
  filter_upwards [hc, hc.eventually_nhds] with y hy hyN
  funext a b c m
  have hp1 : coordPartial a (fun z => connection g₁ (ordinaryMetricInverse g₁) z b c m) y =
      coordPartial a (fun z => connection g₂ (ordinaryMetricInverse g₂) z b c m) y :=
    coordPartial_congr _ _ y a (hyN.mono fun z hz => congrFun (congrFun (congrFun hz b) c) m)
  have hp2 : coordPartial b (fun z => connection g₁ (ordinaryMetricInverse g₁) z a c m) y =
      coordPartial b (fun z => connection g₂ (ordinaryMetricInverse g₂) z a c m) y :=
    coordPartial_congr _ _ y b (hyN.mono fun z hz => congrFun (congrFun (congrFun hz a) c) m)
  simp only [raisedCurvature, hp1, hp2, hy]

private theorem curvature_eventuallyEq (g₁ g₂ : MetricField) (x : Point)
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    curvature g₁ (ordinaryMetricInverse g₁) =ᶠ[𝓝 x]
      curvature g₂ (ordinaryMetricInverse g₂) := by
  filter_upwards [h, raisedCurvature_eventuallyEq g₁ g₂ x h] with y hy hrc
  funext a b c d
  simp only [curvature, hy, hrc]

private theorem ricci_eventuallyEq (g₁ g₂ : MetricField) (x : Point)
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    WaveMetricGeometry.ricci g₁ (ordinaryMetricInverse g₁) =ᶠ[𝓝 x]
      WaveMetricGeometry.ricci g₂ (ordinaryMetricInverse g₂) := by
  filter_upwards [h, curvature_eventuallyEq g₁ g₂ x h] with y hy hcurv
  funext b c
  simp only [WaveMetricGeometry.ricci, ordinaryMetricInverse, hy, hcurv]

private theorem riemannJet_eventuallyEq (g₁ g₂ : MetricField) (x : Point)
    (h : g₁ =ᶠ[𝓝 x] g₂) (r : ℕ) :
    riemannJet g₁ r =ᶠ[𝓝 x] riemannJet g₂ r := by
  induction r with
  | zero =>
    filter_upwards [curvature_eventuallyEq g₁ g₂ x h] with y hy
    funext v
    exact congrFun (congrFun (congrFun (congrFun hy (v (.inr 0))) (v (.inr 1))) (v (.inr 2))) (v (.inr 3))
  | succ r ih =>
    have hc := connection_eventuallyEq g₁ g₂ x h
    filter_upwards [hc, ih, ih.eventually_nhds] with y hy hjet hjetN
    funext v
    change coordPartial (v (.inl 0)) (fun z => riemannJet g₁ r z (CoordinateCovariantJets.tail v)) y -
        ∑ s, ∑ m, connection g₁ (ordinaryMetricInverse g₁) y (v (.inl 0))
          (CoordinateCovariantJets.tail v s) m *
          riemannJet g₁ r y (Function.update (CoordinateCovariantJets.tail v) s m) =
      coordPartial (v (.inl 0)) (fun z => riemannJet g₂ r z (CoordinateCovariantJets.tail v)) y -
        ∑ s, ∑ m, connection g₂ (ordinaryMetricInverse g₂) y (v (.inl 0))
          (CoordinateCovariantJets.tail v s) m *
          riemannJet g₂ r y (Function.update (CoordinateCovariantJets.tail v) s m)
    have hp : coordPartial (v (.inl 0)) (fun z => riemannJet g₁ r z (CoordinateCovariantJets.tail v)) y =
        coordPartial (v (.inl 0)) (fun z => riemannJet g₂ r z (CoordinateCovariantJets.tail v)) y :=
      coordPartial_congr _ _ y (v (.inl 0))
        (hjetN.mono fun z hz => congrFun hz (CoordinateCovariantJets.tail v))
    rw [hp, hy, hjet]

private theorem germRecords_congr (Λ : ℂ) (g₁ g₂ : MetricField)
    (h : g₁ =ᶠ[𝓝 (0 : Point)] g₂) (r : ℕ) :
    germPlusRecord Λ g₁ r = germPlusRecord Λ g₂ r ∧
      germMinusRecord Λ g₁ r = germMinusRecord Λ g₂ r := by
  have hj (n : ℕ) : riemannJet g₁ n 0 = riemannJet g₂ n 0 :=
    (riemannJet_eventuallyEq g₁ g₂ 0 h n).self_of_nhds
  have hf : ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
      (riemannJet g₁) 0 =
      ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (riemannJet g₂) 0 := by
    unfold ActualPointMarkedScalarProjection.framedFamily
    simp only [hj]
  have hp : germRecordPair Λ g₁ r = germRecordPair Λ g₂ r := by
    unfold germRecordPair
    rw [hf]
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-! ### Part 5: `riemannJet` and `germRecordPair` under `conjMetric` -/

private theorem riemannJet_conjMetric_eventually (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) x) (hd : (g x).det ≠ 0) (r : ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots r → Index,
      riemannJet (conjMetric g) r (LorentzWavePair.sigma y) (fun s => (v s).swap) =
        conj (riemannJet g r y v) := by
  induction r with
  | zero =>
    filter_upwards [det_eventually_ne_zero_at g x hg hd] with y hy v
    exact curvature_conjMetric g y hy.1 hy.2 (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | succ r ih =>
    filter_upwards [det_eventually_ne_zero_at g x hg hd, ih, ih.eventually_nhds] with y hy hjet hjetN v
    let u := CoordinateCovariantJets.tail v
    have htail : CoordinateCovariantJets.tail (fun s => (v s).swap) = fun s => (u s).swap := by
      funext s
      rcases s with i | j <;> rfl
    have hpart : coordPartial (v (.inl 0)).swap
        (fun z => riemannJet (conjMetric g) r z (fun s => (u s).swap))
        (LorentzWavePair.sigma y) =
        conj (coordPartial (v (.inl 0)) (fun z => riemannJet g r z u) y) :=
      coordPartial_conjugate_direction_local _ _ y (v (.inl 0))
        (analyticAt_riemannJet g y hy.1 hy.2 r u)
        (hjetN.mono fun z hz => hz u)
    have hsum : (∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
            (LorentzWavePair.sigma y) (v (.inl 0)).swap (u s).swap m *
          riemannJet (conjMetric g) r (LorentzWavePair.sigma y)
            (Function.update (fun t => (u t).swap) s m)) =
        conj (∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
          connection g (ordinaryMetricInverse g) y (v (.inl 0)) (u s) m *
            riemannJet g r y (Function.update u s m)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [← (Equiv.prodComm SpinIndex SpinIndex).sum_comp, map_sum]
      apply Finset.sum_congr rfl
      intro m _
      change connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
          (LorentzWavePair.sigma y) (v (.inl 0)).swap (u s).swap m.swap *
        riemannJet (conjMetric g) r (LorentzWavePair.sigma y)
          (Function.update (fun t => (u t).swap) s m.swap) = _
      have hupd : Function.update (fun t => (u t).swap) s m.swap =
          fun t => (Function.update u s m t).swap := by
        funext t
        by_cases ht : t = s
        · subst t
          simp
        · simp [ht]
      rw [connection_conjMetric g y hy.1 hy.2 (v (.inl 0)) (u s) m, hupd,
        hjet (Function.update u s m), map_mul]
    change coordPartial (v (.inl 0)).swap
        (fun z => riemannJet (conjMetric g) r z (CoordinateCovariantJets.tail (fun s => (v s).swap)))
        (LorentzWavePair.sigma y) -
      ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
        connection (conjMetric g) (ordinaryMetricInverse (conjMetric g))
          (LorentzWavePair.sigma y) (v (.inl 0)).swap
          (CoordinateCovariantJets.tail (fun s => (v s).swap) s) m *
        riemannJet (conjMetric g) r (LorentzWavePair.sigma y)
          (Function.update (CoordinateCovariantJets.tail (fun s => (v s).swap)) s m) =
      conj (coordPartial (v (.inl 0)) (fun z => riemannJet g r z u) y -
        ∑ s : CoordinateCovariantJets.Slots r, ∑ m : Index,
          connection g (ordinaryMetricInverse g) y (v (.inl 0)) (u s) m *
            riemannJet g r y (Function.update u s m))
    rw [htail, hpart, hsum, map_sub]

private theorem epsilonUpper_conj (a b : SpinIndex) :
    conj (epsilonUpper a b) = epsilonUpper a b := by
  fin_cases a <;> fin_cases b <;> norm_num [epsilonUpper, epsilonLower]

private theorem scalarJet_conj (r : ℕ) (Λ : ℂ) (D : Fin r → Index) (a b c d : Index) :
    FiniteCurvature.scalarJet r (star Λ) D a b c d =
      conj (FiniteCurvature.scalarJet r Λ (fun i => (D i).swap) a.swap b.swap c.swap d.swap) := by
  cases r with
  | zero =>
    have hm (u v : Index) : conj (FixedTangent.metric u.swap v.swap) = FixedTangent.metric u v :=
      congrFun (congrFun LorentzWavePair.sigmaMatrix_metric u) v
    simp only [FiniteCurvature.scalarJet, OrderZeroCurvature.scalarPart, map_mul, map_div₀,
      map_sub, map_ofNat, hm, Complex.star_def]
  | succ r =>
    simp [FiniteCurvature.scalarJet]

private theorem chiralCoordinate_conj {r : ℕ} (Jσ J : HighestCurvature.Jet r)
    (hJ : ∀ D a b c d, Jσ D a b c d = conj (J (fun i => (D i).swap) a.swap b.swap c.swap d.swap))
    (u : HighestSpinor.Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    FiniteCurvature.chiralCoordinate false u p Jσ =
        conj (FiniteCurvature.chiralCoordinate true u p J) ∧
      FiniteCurvature.chiralCoordinate true u p Jσ =
        conj (FiniteCurvature.chiralCoordinate false u p J) := by
  constructor
  · simp only [FiniteCurvature.chiralCoordinate, Bool.false_eq_true, ↓reduceIte,
      LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, FiniteCurvature.coordinate,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul, map_neg, map_div₀, map_one,
      map_ofNat, map_sum, epsilonUpper_conj]
    congr 1
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    congr 1
    exact hJ _ _ _ _ _
  · simp only [FiniteCurvature.chiralCoordinate, ↓reduceIte, Bool.false_eq_true,
      LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, FiniteCurvature.coordinate,
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_mul, map_neg, map_div₀, map_one,
      map_ofNat, map_sum, epsilonUpper_conj]
    congr 1
    apply Finset.sum_congr rfl; intro a' _
    apply Finset.sum_congr rfl; intro b' _
    apply Finset.sum_congr rfl; intro c' _
    apply Finset.sum_congr rfl; intro d' _
    congr 1
    exact hJ _ _ _ _ _

private theorem projectionCoordinate_conj {r : ℕ} (Jσ J : HighestCurvature.Jet r)
    (hJ : ∀ D a b c d, Jσ D a b c d = conj (J (fun i => (D i).swap) a.swap b.swap c.swap d.swap))
    (k : Fin ((r + 4) + 1) × Fin (r + 1)) :
    FiniteCurvature.projectionCoordinate false k Jσ =
        conj (FiniteCurvature.projectionCoordinate true k J) ∧
      FiniteCurvature.projectionCoordinate true k Jσ =
        conj (FiniteCurvature.projectionCoordinate false k J) := by
  constructor
  · simp only [FiniteCurvature.projectionCoordinate, LinearMap.smul_apply, LinearMap.coe_sum,
      Finset.sum_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    exact (chiralCoordinate_conj Jσ J hJ _ _).1
  · simp only [FiniteCurvature.projectionCoordinate, LinearMap.smul_apply, LinearMap.coe_sum,
      Finset.sum_apply, smul_eq_mul, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    exact (chiralCoordinate_conj Jσ J hJ _ _).2

private theorem germRecords_conjMetric (Λ : ℂ) (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) 0) (hd : (g 0).det ≠ 0) (r : ℕ) :
    germPlusRecord (star Λ) (conjMetric g) r = recordConjPlus r (germMinusRecord Λ g r) ∧
      germMinusRecord (star Λ) (conjMetric g) r = recordConjMinus r (germPlusRecord Λ g r) := by
  have hjet0 : ∀ v : CoordinateCovariantJets.Slots r → Index,
      riemannJet (conjMetric g) r 0 (fun s => (v s).swap) = conj (riemannJet g r 0 v) := by
    have h0 := (riemannJet_conjMetric_eventually g 0 hg hd r).self_of_nhds
    simpa only [sigma_zero] using h0
  let Fσ := ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
    (riemannJet (conjMetric g)) 0
  let F := ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
    (riemannJet g) 0
  let Kσ : HighestCurvature.Jet r := FiniteCurvature.atOrderJet r Fσ - FiniteCurvature.scalarJet r (star Λ)
  let K : HighestCurvature.Jet r := FiniteCurvature.atOrderJet r F - FiniteCurvature.scalarJet r Λ
  have hK : ∀ D a b c d, Kσ D a b c d =
      conj (K (fun i => (D i).swap) a.swap b.swap c.swap d.swap) := by
    intro D a b c d
    have hF (h : MetricField) (E : Fin r → Index) (p q s t : Index) :
        FiniteCurvature.atOrderJet r
          (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
            (riemannJet h) 0) E p q s t =
          riemannJet h r 0 (Sum.elim E ![p, q, s, t]) := by
      simp only [FiniteCurvature.atOrderJet, ActualPointMarkedScalarProjection.framedFamily,
        TensorCurvature.rawOfFamily_ofFn, TensorCurvature.components_tensor,
        LinearEquiv.refl_apply, FrameContraction.transform_identity]
    have hsw : Sum.elim D ![a, b, c, d] =
        fun s => (Sum.elim (fun i => (D i).swap) ![a.swap, b.swap, c.swap, d.swap] s).swap := by
      funext s
      rcases s with i | j
      · simp
      · fin_cases j <;> simp
    change FiniteCurvature.atOrderJet r Fσ D a b c d - FiniteCurvature.scalarJet r (star Λ) D a b c d =
      conj (FiniteCurvature.atOrderJet r F (fun i => (D i).swap) a.swap b.swap c.swap d.swap -
        FiniteCurvature.scalarJet r Λ (fun i => (D i).swap) a.swap b.swap c.swap d.swap)
    rw [hF (conjMetric g), hF g, hsw, hjet0, scalarJet_conj, map_sub]
  constructor
  · apply Spinor.mixedComponent_ext ℂ
    intro a j
    change Spinor.mixedComponent ℂ (r + 4) r a j (HighestCurvature.plusInput Kσ) =
      Spinor.mixedComponent ℂ (r + 4) r a j (recordConjPlus r (HighestCurvature.minusInput K))
    rw [recordConjPlus, Spinor.mixedComponent_inverse,
      ← FiniteCurvature.coefficientMap_projection_plus Kσ (a, j),
      ← FiniteCurvature.coefficientMap_projection_minus K (a, j)]
    exact (projectionCoordinate_conj Kσ K hK (a, j)).1
  · apply Spinor.mixedComponent_ext ℂ
    intro j a
    change Spinor.mixedComponent ℂ r (r + 4) j a (HighestCurvature.minusInput Kσ) =
      Spinor.mixedComponent ℂ r (r + 4) j a (recordConjMinus r (HighestCurvature.plusInput K))
    rw [recordConjMinus, Spinor.mixedComponent_inverse,
      ← FiniteCurvature.coefficientMap_projection_minus Kσ (a, j),
      ← FiniteCurvature.coefficientMap_projection_plus K (a, j)]
    exact (projectionCoordinate_conj Kσ K hK (a, j)).2

/-! ### Part 6: Forward Lorentzian reality implication -/

private theorem isLorentzRealRecordPair_of_realGerm (Λ : ℂ) (g : MetricField)
    (hE : IsMarkedEinsteinGerm Λ g) (hR : IsLorentzRealGerm g) :
    IsLorentzRealRecordPair Λ (germPlusRecord Λ g) (germMinusRecord Λ g) := by
  have hcg : conjMetric g =ᶠ[𝓝 (0 : Point)] g := (isLorentzRealGerm_iff_conjMetric g).mp hR
  have hEσ : IsMarkedEinsteinGerm (star Λ) (conjMetric g) :=
    isMarkedEinsteinGerm_conjMetric Λ g hE
  have hric0 : WaveMetricGeometry.ricci (conjMetric g)
      (ordinaryMetricInverse (conjMetric g)) 0 (0, 0) (1, 1) =
      WaveMetricGeometry.ricci g (ordinaryMetricInverse g) 0 (0, 0) (1, 1) := by
    have he := (ricci_eventuallyEq (conjMetric g) g 0 hcg).self_of_nhds
    exact congrFun (congrFun he (0, 0)) (1, 1)
  have h1 : WaveMetricGeometry.ricci g (ordinaryMetricInverse g) 0 (0, 0) (1, 1) =
      Λ * FixedTangent.metric (0, 0) (1, 1) := by
    rw [← hE.2.2.1]
    exact hE.2.2.2.self_of_nhds (0, 0) (1, 1)
  have h2 : WaveMetricGeometry.ricci (conjMetric g) (ordinaryMetricInverse (conjMetric g))
      0 (0, 0) (1, 1) = star Λ * FixedTangent.metric (0, 0) (1, 1) := by
    rw [← hEσ.2.2.1]
    exact hEσ.2.2.2.self_of_nhds (0, 0) (1, 1)
  have hmet : FixedTangent.metric (0, 0) (1, 1) = 1 := by
    norm_num [FixedTangent.metric, FixedTangent.epsilonLower]
  have hΛ : star Λ = Λ := by
    have hEq := h2.symm.trans (hric0.trans h1)
    simpa only [hmet, mul_one] using hEq
  refine ⟨hΛ, ?_⟩
  intro r
  have hd0 : (g 0).det ≠ 0 := by rw [hE.2.2.1]; exact fixedTangent_det_ne_zero
  have hrec := (germRecords_conjMetric Λ g hE.1 hd0 r).2
  have hcong := (germRecords_congr Λ (conjMetric g) g hcg r).2
  rw [hΛ] at hrec
  exact hcong.symm.trans hrec

theorem S_8_4_conj_holomorphic_v1 : T_8_4_conj_holomorphic :=
  ⟨conjMetric_invol,
   isLorentzRealGerm_iff_conjMetric,
   recordConjMinus_recordConjPlus,
   recordConjPlus_recordConjMinus,
   analyticAt_conj_sigma,
   analyticAt_conjMetric,
   isMarkedEinsteinGerm_conjMetric,
   isMarkedNormalEinsteinOn_conjMetric,
   germRecords_congr,
   germRecords_conjMetric,
   isLorentzRealRecordPair_of_realGerm⟩

end ProjectiveTwistorEinsteinGerms.Cards
