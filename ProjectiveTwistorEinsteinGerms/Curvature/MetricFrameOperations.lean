module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot
public import ProjectiveTwistorEinsteinGerms.Curvature.PhysicalFrame

/-!
# Actual bilinear projection and analytic normalization for metric frames

The metric is the original component matrix, evaluated on original Point/Pi
vectors. No positive inner product or replacement matrix norm is introduced.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MetricFrameOperations

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate
open scoped BigOperators

def pair (M : Matrix Index Index ℂ) (v w : Point) : ℂ :=
  ∑ a, ∑ b, M a b * v a * w b

theorem pair_metric_frame (j k : Fin 4) :
    pair FixedTangent.metric (PhysicalFrame.frame j) (PhysicalFrame.frame k) =
      if j = k then (if j = 0 then 1 else -1) else 0 :=
  PhysicalFrame.frame_gram j k

theorem pair_smul (M : Matrix Index Index ℂ) (c d : ℂ) (v w : Point) :
    pair M (c • v) (d • w) = c * d * pair M v w := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pair_smul_left (M : Matrix Index Index ℂ) (c : ℂ) (v w : Point) :
    pair M (c • v) w = c * pair M v w := by
  simpa only [one_smul, mul_one] using pair_smul M c 1 v w

theorem pair_smul_right (M : Matrix Index Index ℂ) (c : ℂ) (v w : Point) :
    pair M v (c • w) = c * pair M v w := by
  simpa only [one_smul, one_mul] using pair_smul M 1 c v w

theorem pair_sub_left (M : Matrix Index Index ℂ) (u v w : Point) :
    pair M (u - v) w = pair M u w - pair M v w := by
  simp only [pair, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem pair_sub_right (M : Matrix Index Index ℂ) (u v w : Point) :
    pair M u (v - w) = pair M u v - pair M u w := by
  simp only [pair, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pair_symm (M : Matrix Index Index ℂ) (hM : ∀ a b, M a b = M b a) (v w : Point) :
    pair M v w = pair M w v := by
  unfold pair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hM b a]
  ring

theorem pair_conj (M : Matrix Index Index ℂ) (v w : Point) :
    conj (pair M v w) = pair (sigmaMatrix M) (sigma v) (sigma w) := by
  simp only [pair, sigmaMatrix, sigma, Fintype.sum_prod_type, Fin.sum_univ_two,
    map_add, map_mul, Prod.swap]
  ring

theorem pair_fixed (M : Matrix Index Index ℂ) (hM : sigmaMatrix M = M)
    (v w : Point) (hv : sigma v = v) (hw : sigma w = w) :
    conj (pair M v w) = pair M v w := by
  rw [pair_conj, hM, hv, hw]

theorem analyticAt_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {v w : E → Point} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u)
    (hv : ∀ a, AnalyticAt ℂ (fun z => v z a) u)
    (hw : ∀ a, AnalyticAt ℂ (fun z => w z a) u) :
    AnalyticAt ℂ (fun z => pair (M z) (v z) (w z)) u := by
  unfold pair
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact ((hM a b).fun_mul (hv a)).fun_mul (hw b)

def remove (M : Matrix Index Index ℂ) (s : ℂ) (v w : Point) : Point :=
  v - (s * pair M v w) • w

theorem remove_orthogonal (M : Matrix Index Index ℂ) (s : ℂ) (v w : Point)
    (hs : s * s = 1) (hw : pair M w w = s) : pair M (remove M s v w) w = 0 := by
  rw [remove, pair_sub_left, pair_smul_left, hw]
  calc
    pair M v w - s * pair M v w * s = pair M v w - (s * s) * pair M v w := by ring
    _ = 0 := by rw [hs, one_mul, sub_self]

theorem remove_preserves (M : Matrix Index Index ℂ) (s : ℂ) (v w u : Point)
    (hwu : pair M w u = 0) : pair M (remove M s v w) u = pair M v u := by
  rw [remove, pair_sub_left, pair_smul_left, hwu, mul_zero, sub_zero]

def normalize (M : Matrix Index Index ℂ) (s : ℂ) (v : Point) : Point :=
  (AnalyticSquareRoot.branch (s * pair M v v))⁻¹ • v

theorem normalize_gram (M : Matrix Index Index ℂ) (s : ℂ) (v : Point)
    (hs : s * s = 1) (hq : s * pair M v v ∈ AnalyticSquareRoot.domain) :
    pair M (normalize M s v) (normalize M s v) = s := by
  rw [normalize, pair_smul]
  have h := AnalyticSquareRoot.inv_branch_normalization hq
  calc
    _ = (s * s) * ((AnalyticSquareRoot.branch (s * pair M v v))⁻¹ *
      (AnalyticSquareRoot.branch (s * pair M v v))⁻¹ * pair M v v) := by rw [hs, one_mul]
    _ = s * ((AnalyticSquareRoot.branch (s * pair M v v))⁻¹ *
      (AnalyticSquareRoot.branch (s * pair M v v))⁻¹ * (s * pair M v v)) := by ring
    _ = s := by rw [h, mul_one]

theorem normalize_orthogonal (M : Matrix Index Index ℂ) (s : ℂ) (v w : Point)
    (hv : pair M v w = 0) : pair M (normalize M s v) w = 0 := by
  rw [normalize, pair_smul_left, hv, mul_zero]

theorem normalize_of_norm_one (M : Matrix Index Index ℂ) (s : ℂ) (v : Point)
    (h : s * pair M v v = 1) : normalize M s v = v := by
  simp only [normalize, h, AnalyticSquareRoot.branch_one, inv_one, one_smul]

theorem remove_fixed (M : Matrix Index Index ℂ) (hM : sigmaMatrix M = M) (s : ℂ)
    (hs : conj s = s) (v w : Point) (hv : sigma v = v) (hw : sigma w = w) :
    sigma (remove M s v w) = remove M s v w := by
  have hb := pair_fixed M hM v w hv hw
  funext a
  have hva := congrFun hv a
  have hwa := congrFun hw a
  change conj (v a.swap) = v a at hva
  change conj (w a.swap) = w a at hwa
  change conj (v a.swap - (s * pair M v w) * w a.swap) = v a - (s * pair M v w) * w a
  simp only [map_sub, map_mul, hs, hb, hva, hwa]

theorem normalize_fixed (M : Matrix Index Index ℂ) (hM : sigmaMatrix M = M) (s : ℂ)
    (hs : conj s = s) (v : Point) (hv : sigma v = v)
    (hq : s * pair M v v ∈ AnalyticSquareRoot.domain) :
    sigma (normalize M s v) = normalize M s v := by
  have hb := pair_fixed M hM v v hv hv
  have hqf : conj (s * pair M v v) = s * pair M v v := by rw [map_mul, hs, hb]
  have hr := AnalyticSquareRoot.branch_fixed hq hqf
  funext a
  have hva := congrFun hv a
  change conj (v a.swap) = v a at hva
  change conj ((AnalyticSquareRoot.branch (s * pair M v v))⁻¹ * v a.swap) =
    (AnalyticSquareRoot.branch (s * pair M v v))⁻¹ * v a
  simp only [map_mul, map_inv₀, hr, hva]

theorem analyticAt_remove_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {s : E → ℂ} {v w : E → Point} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hs : AnalyticAt ℂ s u)
    (hv : ∀ a, AnalyticAt ℂ (fun z => v z a) u)
    (hw : ∀ a, AnalyticAt ℂ (fun z => w z a) u) (a : Index) :
    AnalyticAt ℂ (fun z => remove (M z) (s z) (v z) (w z) a) u :=
  (hv a).fun_sub ((hs.fun_mul (analyticAt_pair hM hv hw)).fun_mul (hw a))

theorem analyticAt_normalize_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {s : E → ℂ} {v : E → Point} {u : E}
    (hM : ∀ a b, AnalyticAt ℂ (fun z => M z a b) u) (hs : AnalyticAt ℂ s u)
    (hv : ∀ a, AnalyticAt ℂ (fun z => v z a) u)
    (hq : s u * pair (M u) (v u) (v u) ∈ AnalyticSquareRoot.domain) (a : Index) :
    AnalyticAt ℂ (fun z => normalize (M z) (s z) (v z) a) u :=
  ((AnalyticSquareRoot.analyticAt_inv_branch hq).comp
    (f := fun z : E => s z * pair (M z) (v z) (v z))
    (hs.fun_mul (analyticAt_pair hM hv hv))).fun_mul (hv a)

end ProjectiveTwistorEinsteinGerms.MetricFrameOperations
