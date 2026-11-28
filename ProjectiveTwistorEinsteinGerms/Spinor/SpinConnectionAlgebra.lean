module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup

/-!
# The two infinitesimal spin factors of the original eta-skew action

The indices, alternating forms and eta are the original fixed ones. The two
factors are extracted by half partial traces. This is finite matrix algebra;
applying it to the derivative of the actual metric solder is a separate bridge.
The lower-index action is the negative transpose, as required by evaluation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SpinConnectionAlgebra

open FixedTangent PlaneWaves
open scoped BigOperators

abbrev SpinMatrix := Matrix SpinIndex SpinIndex ℂ

def EtaSkew (N : Matrix Index Index ℂ) : Prop :=
  ∀ i j, (∑ k, metric k j * N k i) + (∑ k, metric i k * N k j) = 0

def TraceFree (A : SpinMatrix) : Prop := (∑ a, A a a) = 0

def EpsilonSkew (A : SpinMatrix) : Prop :=
  ∀ a b, (∑ c, epsilonLower c b * A c a) + (∑ c, epsilonLower a c * A c b) = 0

def alpha (N : Matrix Index Index ℂ) : SpinMatrix :=
  fun a b => (1 / 2 : ℂ) * ∑ c : SpinIndex, N (a, c) (b, c)

def beta (N : Matrix Index Index ℂ) : SpinMatrix :=
  fun a b => (1 / 2 : ℂ) * ∑ c : SpinIndex, N (c, a) (c, b)

def tensorSum (A B : SpinMatrix) : Matrix Index Index ℂ := fun i j =>
  A i.1 j.1 * (if i.2 = j.2 then 1 else 0) +
    (if i.1 = j.1 then 1 else 0) * B i.2 j.2

theorem eta_skew_components (N : Matrix Index Index ℂ) (hN : EtaSkew N) :
    N (1, 1) (0, 0) = 0 ∧ N (1, 0) (0, 1) = 0 ∧
    N (0, 1) (1, 0) = 0 ∧ N (0, 0) (1, 1) = 0 ∧
    N (1, 0) (0, 0) - N (1, 1) (0, 1) = 0 ∧
    N (0, 1) (0, 0) - N (1, 1) (1, 0) = 0 ∧
    N (0, 0) (0, 0) + N (1, 1) (1, 1) = 0 ∧
    N (0, 1) (0, 1) + N (1, 0) (1, 0) = 0 ∧
    N (0, 0) (0, 1) - N (1, 0) (1, 1) = 0 ∧
    N (0, 0) (1, 0) - N (0, 1) (1, 1) = 0 := by
  have h00 := hN (0, 0) (0, 0)
  have h11 := hN (0, 1) (0, 1)
  have h22 := hN (1, 0) (1, 0)
  have h33 := hN (1, 1) (1, 1)
  have h01 := hN (0, 0) (0, 1)
  have h02 := hN (0, 0) (1, 0)
  have h03 := hN (0, 0) (1, 1)
  have h12 := hN (0, 1) (1, 0)
  have h13 := hN (0, 1) (1, 1)
  have h23 := hN (1, 0) (1, 1)
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metric, epsilonLower] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h00
  · exact h11
  · exact h22
  · exact h33
  · linear_combination -h01
  · linear_combination -h02
  · exact h03
  · linear_combination -h12
  · linear_combination h13
  · linear_combination h23

theorem trace_alpha (N : Matrix Index Index ℂ) (hN : EtaSkew N) : TraceFree (alpha N) := by
  rcases eta_skew_components N hN with ⟨_, _, _, _, _, _, h03, h12, _, _⟩
  unfold TraceFree alpha
  simp only [Fin.sum_univ_two]
  linear_combination (1 / 2 : ℂ) * h03 + (1 / 2 : ℂ) * h12

theorem trace_beta (N : Matrix Index Index ℂ) (hN : EtaSkew N) : TraceFree (beta N) := by
  rcases eta_skew_components N hN with ⟨_, _, _, _, _, _, h03, h12, _, _⟩
  unfold TraceFree beta
  simp only [Fin.sum_univ_two]
  linear_combination (1 / 2 : ℂ) * h03 + (1 / 2 : ℂ) * h12

theorem decomposition (N : Matrix Index Index ℂ) (hN : EtaSkew N) :
    N = tensorSum (alpha N) (beta N) := by
  rcases eta_skew_components N hN with
    ⟨h30, h21, h12, h03, h20, h10, hd03, hd12, h01, h02⟩
  ext i j
  rcases i with ⟨a, a'⟩
  rcases j with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [tensorSum, alpha, beta, Fin.sum_univ_two]
  · linear_combination (-1 / 2 : ℂ) * hd12
  · linear_combination (1 / 2 : ℂ) * h01
  · linear_combination (1 / 2 : ℂ) * h02
  · exact h03
  · linear_combination (1 / 2 : ℂ) * h10
  · linear_combination (-1 / 2 : ℂ) * hd03
  · exact h12
  · linear_combination (-1 / 2 : ℂ) * h02
  · linear_combination (1 / 2 : ℂ) * h20
  · exact h21
  · linear_combination (-1 / 2 : ℂ) * hd03
  · linear_combination (-1 / 2 : ℂ) * h01
  · exact h30
  · linear_combination (-1 / 2 : ℂ) * h20
  · linear_combination (-1 / 2 : ℂ) * h10
  · linear_combination (-1 / 2 : ℂ) * hd12

theorem decomposition_apply (N : Matrix Index Index ℂ) (hN : EtaSkew N) (i j : Index) :
    N i j = alpha N i.1 j.1 * (if i.2 = j.2 then 1 else 0) +
      (if i.1 = j.1 then 1 else 0) * beta N i.2 j.2 :=
  congrArg (fun M : Matrix Index Index ℂ => M i j) (decomposition N hN)

theorem epsilon_skew_of_traceFree (A : SpinMatrix) (hA : TraceFree A) : EpsilonSkew A := by
  have ht : A 0 0 + A 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hA
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, epsilonLower]
  · exact ht
  · linear_combination -ht

theorem alpha_epsilon_skew (N : Matrix Index Index ℂ) (hN : EtaSkew N) :
    EpsilonSkew (alpha N) := epsilon_skew_of_traceFree _ (trace_alpha N hN)

theorem beta_epsilon_skew (N : Matrix Index Index ℂ) (hN : EtaSkew N) :
    EpsilonSkew (beta N) := epsilon_skew_of_traceFree _ (trace_beta N hN)

theorem tensorSum_eta_skew_expression (A B : SpinMatrix) (i j : Index) :
    (∑ k, metric k j * tensorSum A B k i) + (∑ k, metric i k * tensorSum A B k j) =
      epsilonLower i.2 j.2 * ((∑ c, epsilonLower c j.1 * A c i.1) +
        (∑ c, epsilonLower i.1 c * A c j.1)) +
      epsilonLower i.1 j.1 * ((∑ c, epsilonLower c j.2 * B c i.2) +
        (∑ c, epsilonLower i.2 c * B c j.2)) := by
  rcases i with ⟨a, a'⟩
  rcases j with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [tensorSum, metric, epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem tensorSum_eta_skew (A B : SpinMatrix) (hA : TraceFree A) (hB : TraceFree B) :
    EtaSkew (tensorSum A B) := by
  intro i j
  rw [tensorSum_eta_skew_expression, epsilon_skew_of_traceFree A hA i.1 j.1,
    epsilon_skew_of_traceFree B hB i.2 j.2]
  ring

theorem alpha_tensorSum (A B : SpinMatrix) (hB : TraceFree B) :
    alpha (tensorSum A B) = A := by
  have ht : B 0 0 + B 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hB
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [alpha, tensorSum, Fin.sum_univ_two] <;>
    (first | (solve | ring) | linear_combination (1 / 2 : ℂ) * ht)

theorem beta_tensorSum (A B : SpinMatrix) (hA : TraceFree A) :
    beta (tensorSum A B) = B := by
  have ht : A 0 0 + A 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hA
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [beta, tensorSum, Fin.sum_univ_two] <;>
    (first | (solve | ring) | linear_combination (1 / 2 : ℂ) * ht)

theorem decomposition_unique (N : Matrix Index Index ℂ) (A B : SpinMatrix)
    (hA : TraceFree A) (hB : TraceFree B) (hN : N = tensorSum A B) :
    A = alpha N ∧ B = beta N := by
  constructor
  · rw [hN, alpha_tensorSum A B hB]
  · rw [hN, beta_tensorSum A B hA]

theorem existsUnique_traceFree_decomposition (N : Matrix Index Index ℂ) (hN : EtaSkew N) :
    ∃! p : SpinMatrix × SpinMatrix,
      TraceFree p.1 ∧ TraceFree p.2 ∧ N = tensorSum p.1 p.2 := by
  refine ⟨(alpha N, beta N), ⟨trace_alpha N hN, trace_beta N hN, decomposition N hN⟩, ?_⟩
  rintro ⟨A, B⟩ ⟨hA, hB, hD⟩
  exact Prod.ext (decomposition_unique N A B hA hB hD).1
    (decomposition_unique N A B hA hB hD).2

def lowerMatrix (A : SpinMatrix) : SpinMatrix := -A.transpose

def upperAction (A : SpinMatrix) (v : SpinIndex → ℂ) : SpinIndex → ℂ :=
  fun a => ∑ b, A a b * v b

def lowerAction (A : SpinMatrix) (ξ : SpinIndex → ℂ) : SpinIndex → ℂ :=
  upperAction (lowerMatrix A) ξ

theorem lowerAction_apply (A : SpinMatrix) (ξ : SpinIndex → ℂ) (a : SpinIndex) :
    lowerAction A ξ a = -∑ b, A b a * ξ b := by
  simp only [lowerAction, upperAction, lowerMatrix, Matrix.neg_apply, Matrix.transpose_apply,
    neg_mul, Finset.sum_neg_distrib]

theorem lowerAction_dual_pairing (A : SpinMatrix) (ξ v : SpinIndex → ℂ) :
    (∑ a, lowerAction A ξ a * v a) + (∑ a, ξ a * upperAction A v a) = 0 := by
  simp only [lowerAction_apply, upperAction, Fin.sum_univ_two]
  ring

theorem traceFree_lowerMatrix (A : SpinMatrix) (hA : TraceFree A) : TraceFree (lowerMatrix A) := by
  simpa only [TraceFree, lowerMatrix, Matrix.neg_apply, Matrix.transpose_apply,
    Finset.sum_neg_distrib, neg_eq_zero] using hA

theorem lowerMatrix_epsilon_skew (A : SpinMatrix) (hA : TraceFree A) :
    EpsilonSkew (lowerMatrix A) := epsilon_skew_of_traceFree _ (traceFree_lowerMatrix A hA)

theorem tensorSum_lowerMatrix (A B : SpinMatrix) :
    -(tensorSum A B).transpose = tensorSum (lowerMatrix A) (lowerMatrix B) := by
  ext i j
  rcases i with ⟨a, a'⟩
  rcases j with ⟨b, b'⟩
  by_cases h : a = b <;> by_cases h' : a' = b' <;>
    simp [tensorSum, lowerMatrix, h, h', eq_comm, add_comm]

theorem lower_decomposition (N : Matrix Index Index ℂ) (hN : EtaSkew N) :
    -N.transpose = tensorSum (lowerMatrix (alpha N)) (lowerMatrix (beta N)) := by
  conv_lhs => rw [decomposition N hN]
  exact tensorSum_lowerMatrix (alpha N) (beta N)

end ProjectiveTwistorEinsteinGerms.SpinConnectionAlgebra
