module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameOperations

/-!
# Constructed four-dimensional indefinite orthonormal frame

Four explicit bilinear Gram--Schmidt steps start from the original Hermitian
physical frame. Every signed norm must lie in the constructed near-one root
domain. This is a condition checked for an open neighborhood in the next
analytic specialization, not a supplied orthonormal-frame witness.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.IndefiniteMetricFrame

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate MetricFrameOperations

def e0 (M : Matrix Index Index ℂ) : Point := normalize M 1 (PhysicalFrame.frame 0)
def pre1 (M : Matrix Index Index ℂ) : Point := remove M 1 (PhysicalFrame.frame 1) (e0 M)
def e1 (M : Matrix Index Index ℂ) : Point := normalize M (-1) (pre1 M)
def pre2 (M : Matrix Index Index ℂ) : Point :=
  remove M (-1) (remove M 1 (PhysicalFrame.frame 2) (e0 M)) (e1 M)
def e2 (M : Matrix Index Index ℂ) : Point := normalize M (-1) (pre2 M)
def pre3 (M : Matrix Index Index ℂ) : Point :=
  remove M (-1) (remove M (-1) (remove M 1 (PhysicalFrame.frame 3) (e0 M)) (e1 M)) (e2 M)
def e3 (M : Matrix Index Index ℂ) : Point := normalize M (-1) (pre3 M)

def scalar (M : Matrix Index Index ℂ) : Fin 4 → ℂ :=
  ![1 * pair M (PhysicalFrame.frame 0) (PhysicalFrame.frame 0),
    -1 * pair M (pre1 M) (pre1 M), -1 * pair M (pre2 M) (pre2 M),
    -1 * pair M (pre3 M) (pre3 M)]

def frameVector (M : Matrix Index Index ℂ) : Fin 4 → Point := ![e0 M, e1 M, e2 M, e3 M]

def Admissible (M : Matrix Index Index ℂ) : Prop := ∀ j, scalar M j ∈ AnalyticSquareRoot.domain

variable (M : Matrix Index Index ℂ) (hD : Admissible M)

section OnDomain

include hD

theorem e0_gram : pair M (e0 M) (e0 M) = 1 :=
  normalize_gram M 1 _ (by norm_num) (hD 0)

theorem e1_gram : pair M (e1 M) (e1 M) = -1 :=
  normalize_gram M (-1) _ (by norm_num) (hD 1)

theorem e1_orthogonal0 : pair M (e1 M) (e0 M) = 0 := by
  apply normalize_orthogonal M (-1) (pre1 M) (e0 M)
  exact remove_orthogonal M 1 _ _ (by norm_num) (e0_gram M hD)

theorem e2_gram : pair M (e2 M) (e2 M) = -1 :=
  normalize_gram M (-1) _ (by norm_num) (hD 2)

theorem e2_orthogonal0 : pair M (e2 M) (e0 M) = 0 := by
  apply normalize_orthogonal M (-1) (pre2 M) (e0 M)
  rw [pre2, remove_preserves M (-1) _ (e1 M) (e0 M) (e1_orthogonal0 M hD)]
  exact remove_orthogonal M 1 _ _ (by norm_num) (e0_gram M hD)

theorem e2_orthogonal1 : pair M (e2 M) (e1 M) = 0 := by
  apply normalize_orthogonal M (-1) (pre2 M) (e1 M)
  exact remove_orthogonal M (-1) _ _ (by norm_num) (e1_gram M hD)

theorem e3_gram : pair M (e3 M) (e3 M) = -1 :=
  normalize_gram M (-1) _ (by norm_num) (hD 3)

theorem e3_orthogonal0 : pair M (e3 M) (e0 M) = 0 := by
  apply normalize_orthogonal M (-1) (pre3 M) (e0 M)
  rw [pre3, remove_preserves M (-1) _ (e2 M) (e0 M) (e2_orthogonal0 M hD),
    remove_preserves M (-1) _ (e1 M) (e0 M) (e1_orthogonal0 M hD)]
  exact remove_orthogonal M 1 _ _ (by norm_num) (e0_gram M hD)

theorem e3_orthogonal1 : pair M (e3 M) (e1 M) = 0 := by
  apply normalize_orthogonal M (-1) (pre3 M) (e1 M)
  rw [pre3, remove_preserves M (-1) _ (e2 M) (e1 M) (e2_orthogonal1 M hD)]
  exact remove_orthogonal M (-1) _ _ (by norm_num) (e1_gram M hD)

theorem e3_orthogonal2 : pair M (e3 M) (e2 M) = 0 := by
  apply normalize_orthogonal M (-1) (pre3 M) (e2 M)
  exact remove_orthogonal M (-1) _ _ (by norm_num) (e2_gram M hD)

theorem frame_gram (hM : ∀ a b, M a b = M b a) (j k : Fin 4) :
    pair M (frameVector M j) (frameVector M k) =
      if j = k then (if j = 0 then 1 else -1) else 0 := by
  have h00 := e0_gram M hD
  have h11 := e1_gram M hD
  have h22 := e2_gram M hD
  have h33 := e3_gram M hD
  have h10 := e1_orthogonal0 M hD
  have h20 := e2_orthogonal0 M hD
  have h21 := e2_orthogonal1 M hD
  have h30 := e3_orthogonal0 M hD
  have h31 := e3_orthogonal1 M hD
  have h32 := e3_orthogonal2 M hD
  have h01 : pair M (e0 M) (e1 M) = 0 := (pair_symm M hM _ _).trans h10
  have h02 : pair M (e0 M) (e2 M) = 0 := (pair_symm M hM _ _).trans h20
  have h12 : pair M (e1 M) (e2 M) = 0 := (pair_symm M hM _ _).trans h21
  have h03 : pair M (e0 M) (e3 M) = 0 := (pair_symm M hM _ _).trans h30
  have h13 : pair M (e1 M) (e3 M) = 0 := (pair_symm M hM _ _).trans h31
  have h23 : pair M (e2 M) (e3 M) = 0 := (pair_symm M hM _ _).trans h32
  fin_cases j <;> fin_cases k <;>
    norm_num [frameVector, h00, h11, h22, h33, h10, h20, h21, h30, h31, h32,
      h01, h02, h12, h03, h13, h23]

theorem frame_fixed (hM : sigmaMatrix M = M) (j : Fin 4) :
    sigma (frameVector M j) = frameVector M j := by
  have h0 : sigma (e0 M) = e0 M := normalize_fixed M hM 1 (by simp) _
    (PhysicalFrame.frame_sigma 0) (hD 0)
  have hp1 : sigma (pre1 M) = pre1 M := remove_fixed M hM 1 (by simp) _ _
    (PhysicalFrame.frame_sigma 1) h0
  have h1 : sigma (e1 M) = e1 M := normalize_fixed M hM (-1) (by simp) _ hp1 (hD 1)
  have hp2 : sigma (pre2 M) = pre2 M := remove_fixed M hM (-1) (by simp) _ _
    (remove_fixed M hM 1 (by simp) _ _ (PhysicalFrame.frame_sigma 2) h0) h1
  have h2 : sigma (e2 M) = e2 M := normalize_fixed M hM (-1) (by simp) _ hp2 (hD 2)
  have hp3 : sigma (pre3 M) = pre3 M := remove_fixed M hM (-1) (by simp) _ _
    (remove_fixed M hM (-1) (by simp) _ _
      (remove_fixed M hM 1 (by simp) _ _ (PhysicalFrame.frame_sigma 3) h0) h1) h2
  have h3 : sigma (e3 M) = e3 M := normalize_fixed M hM (-1) (by simp) _ hp3 (hD 3)
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

end OnDomain

theorem e0_metric : e0 FixedTangent.metric = PhysicalFrame.frame 0 := by
  apply normalize_of_norm_one
  norm_num [pair_metric_frame]

theorem e1_metric : e1 FixedTangent.metric = PhysicalFrame.frame 1 := by
  have hp : pre1 FixedTangent.metric = PhysicalFrame.frame 1 := by
    norm_num [pre1, e0_metric, remove, pair_metric_frame]
  rw [e1, hp]
  apply normalize_of_norm_one
  norm_num [pair_metric_frame]

theorem e2_metric : e2 FixedTangent.metric = PhysicalFrame.frame 2 := by
  have hp : pre2 FixedTangent.metric = PhysicalFrame.frame 2 := by
    norm_num [pre2, e0_metric, e1_metric, remove, pair_metric_frame]
  rw [e2, hp]
  apply normalize_of_norm_one
  norm_num [pair_metric_frame]

theorem e3_metric : e3 FixedTangent.metric = PhysicalFrame.frame 3 := by
  have hp : pre3 FixedTangent.metric = PhysicalFrame.frame 3 := by
    norm_num [pre3, e0_metric, e1_metric, e2_metric, remove, pair_metric_frame]
  rw [e3, hp]
  apply normalize_of_norm_one
  norm_num [pair_metric_frame]

theorem scalar_metric (j : Fin 4) : scalar FixedTangent.metric j = 1 := by
  fin_cases j <;>
    norm_num [scalar, pre1, pre2, pre3, e0_metric, e1_metric, e2_metric, remove, pair_metric_frame]

theorem admissible_metric : Admissible FixedTangent.metric := by
  intro j
  rw [scalar_metric]
  exact AnalyticSquareRoot.one_mem_domain

theorem frameVector_metric (j : Fin 4) : frameVector FixedTangent.metric j = PhysicalFrame.frame j := by
  fin_cases j <;> simp only [frameVector, e0_metric, e1_metric, e2_metric, e3_metric] <;> rfl

end ProjectiveTwistorEinsteinGerms.IndefiniteMetricFrame
