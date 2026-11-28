module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveJacobian
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.Derivation.Basic


@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OriginalTracefreeSpinCoefficientBasisR1

open FixedTangent SpinConnectionAlgebra
open scoped BigOperators

def basisMatrix : Fin 3 → SpinMatrix :=
  ![(!![1, 0; 0, -1] : SpinMatrix),
    !![0, 1; 0, 0],
    !![0, 0; 1, 0]]

def coordinates (A : SpinMatrix) : Fin 3 → ℂ :=
  ![A 0 0, A 0 1, A 1 0]

def matrixOfCoordinates (u : Fin 3 → ℂ) : SpinMatrix :=
  !![u 0, u 1; u 2, -u 0]

theorem traceFree_matrixOfCoordinates (u : Fin 3 → ℂ) :
    TraceFree (matrixOfCoordinates u) := by
  simp [TraceFree, matrixOfCoordinates, Fin.sum_univ_two]

theorem coordinates_matrixOfCoordinates (u : Fin 3 → ℂ) :
    coordinates (matrixOfCoordinates u) = u := by
  funext i
  fin_cases i <;> rfl

theorem matrixOfCoordinates_coordinates (A : SpinMatrix) (hA : TraceFree A) :
    matrixOfCoordinates (coordinates A) = A := by
  have ht : A 0 0 + A 1 1 = 0 := by
    simpa only [TraceFree, Fin.sum_univ_two] using hA
  ext a b
  fin_cases a <;> fin_cases b
  · rfl
  · rfl
  · rfl
  · change -A 0 0 = A 1 1
    linear_combination -ht

theorem matrixOfCoordinates_eq_sum (u : Fin 3 → ℂ) :
    matrixOfCoordinates u = ∑ i : Fin 3, u i • basisMatrix i := by
  rw [Fin.sum_univ_three]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [matrixOfCoordinates, basisMatrix]

def etaMatrixOfCoefficients (u : Fin 3 ⊕ Fin 3 → ℂ) : Matrix Index Index ℂ :=
  tensorSum (matrixOfCoordinates (fun i => u (Sum.inl i)))
    (matrixOfCoordinates (fun i => u (Sum.inr i)))

def etaCoordinates (N : Matrix Index Index ℂ) : Fin 3 ⊕ Fin 3 → ℂ :=
  Sum.elim (coordinates (alpha N)) (coordinates (beta N))

theorem etaSkew_etaMatrixOfCoefficients (u : Fin 3 ⊕ Fin 3 → ℂ) :
    EtaSkew (etaMatrixOfCoefficients u) := by
  exact tensorSum_eta_skew _ _
    (traceFree_matrixOfCoordinates _) (traceFree_matrixOfCoordinates _)

theorem etaCoordinates_etaMatrixOfCoefficients (u : Fin 3 ⊕ Fin 3 → ℂ) :
    etaCoordinates (etaMatrixOfCoefficients u) = u := by
  funext i
  cases i with
  | inl j =>
      change coordinates (alpha (tensorSum
        (matrixOfCoordinates (fun k => u (Sum.inl k)))
        (matrixOfCoordinates (fun k => u (Sum.inr k))))) j = u (Sum.inl j)
      rw [alpha_tensorSum _ _ (traceFree_matrixOfCoordinates _)]
      exact congrFun (coordinates_matrixOfCoordinates (fun k => u (Sum.inl k))) j
  | inr j =>
      change coordinates (beta (tensorSum
        (matrixOfCoordinates (fun k => u (Sum.inl k)))
        (matrixOfCoordinates (fun k => u (Sum.inr k))))) j = u (Sum.inr j)
      rw [beta_tensorSum _ _ (traceFree_matrixOfCoordinates _)]
      exact congrFun (coordinates_matrixOfCoordinates (fun k => u (Sum.inr k))) j

theorem etaMatrixOfCoefficients_etaCoordinates
    (N : Matrix Index Index ℂ) (hN : EtaSkew N) :
    etaMatrixOfCoefficients (etaCoordinates N) = N := by
  change tensorSum (matrixOfCoordinates (coordinates (alpha N)))
    (matrixOfCoordinates (coordinates (beta N))) = N
  rw [matrixOfCoordinates_coordinates _ (trace_alpha N hN),
    matrixOfCoordinates_coordinates _ (trace_beta N hN)]
  exact (decomposition N hN).symm

end ProjectiveTwistorEinsteinGerms.OriginalTracefreeSpinCoefficientBasisR1

namespace ProjectiveTwistorEinsteinGerms.OriginalIndexSpinTenCoefficientBasisR1

open FixedTangent PlaneWaves SpinConnectionAlgebra
open OriginalTracefreeSpinCoefficientBasisR1

def tangentIndexEquiv : Index ≃ Fin 4 := finProdFinEquiv

def tangentCoordinates : Point ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  LinearEquiv.piCongrLeft' ℂ (fun _ : Index => ℂ) tangentIndexEquiv

def tangentBasis (k : Fin 4) : Point :=
  tangentCoordinates.symm (Pi.single k 1)

theorem tangentCoordinates_tangentBasis (k : Fin 4) :
    tangentCoordinates (tangentBasis k) = Pi.single k 1 :=
  tangentCoordinates.apply_symm_apply _

def tenSlotEquiv : Index ⊕ (Fin 3 ⊕ Fin 3) ≃ Fin 10 :=
  (Equiv.sumCongr tangentIndexEquiv
    (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)).trans
    (finSumFinEquiv : Fin 4 ⊕ Fin 6 ≃ Fin 10)

def tenCoordinates (v : Point) (N : Matrix Index Index ℂ) : Fin 10 → ℂ :=
  fun k => Sum.elim v (etaCoordinates N) (tenSlotEquiv.symm k)

def tenObject (u : Fin 10 → ℂ) : Point × Matrix Index Index ℂ :=
  (fun a => u (tenSlotEquiv (Sum.inl a)),
    etaMatrixOfCoefficients (fun s => u (tenSlotEquiv (Sum.inr s))))

theorem etaSkew_tenObject (u : Fin 10 → ℂ) : EtaSkew (tenObject u).2 := by
  change EtaSkew (etaMatrixOfCoefficients
    (fun s : Fin 3 ⊕ Fin 3 => u (tenSlotEquiv (Sum.inr s))))
  exact etaSkew_etaMatrixOfCoefficients
    (fun s : Fin 3 ⊕ Fin 3 => u (tenSlotEquiv (Sum.inr s)))

theorem tenCoordinates_tenObject (u : Fin 10 → ℂ) :
    tenCoordinates (tenObject u).1 (tenObject u).2 = u := by
  have hsix := etaCoordinates_etaMatrixOfCoefficients
    (fun s : Fin 3 ⊕ Fin 3 => u (tenSlotEquiv (Sum.inr s)))
  have hall : Sum.elim (tenObject u).1 (etaCoordinates (tenObject u).2) =
      fun x : Index ⊕ (Fin 3 ⊕ Fin 3) => u (tenSlotEquiv x) := by
    funext x
    cases x with
    | inl a => rfl
    | inr s => exact congrFun hsix s
  funext k
  change Sum.elim (tenObject u).1 (etaCoordinates (tenObject u).2)
    (tenSlotEquiv.symm k) = u k
  exact (congrFun hall (tenSlotEquiv.symm k)).trans
    (congrArg u (tenSlotEquiv.apply_symm_apply k))

theorem tenObject_tenCoordinates (v : Point) (N : Matrix Index Index ℂ)
    (hN : EtaSkew N) : tenObject (tenCoordinates v N) = (v, N) := by
  apply Prod.ext
  · funext a
    change Sum.elim v (etaCoordinates N)
      (tenSlotEquiv.symm (tenSlotEquiv (Sum.inl a))) = v a
    exact congrArg (Sum.elim v (etaCoordinates N))
      (tenSlotEquiv.symm_apply_apply (Sum.inl a))
  · have hright :
        (fun s : Fin 3 ⊕ Fin 3 => tenCoordinates v N (tenSlotEquiv (Sum.inr s))) =
          etaCoordinates N := by
      funext s
      change Sum.elim v (etaCoordinates N)
        (tenSlotEquiv.symm (tenSlotEquiv (Sum.inr s))) = etaCoordinates N s
      exact congrArg (Sum.elim v (etaCoordinates N))
        (tenSlotEquiv.symm_apply_apply (Sum.inr s))
    change etaMatrixOfCoefficients
      (fun s => tenCoordinates v N (tenSlotEquiv (Sum.inr s))) = N
    exact (congrArg etaMatrixOfCoefficients hright).trans
      (etaMatrixOfCoefficients_etaCoordinates N hN)

def tenBasis (k : Fin 10) : Point × Matrix Index Index ℂ :=
  tenObject (Pi.single k 1)

theorem tenCoordinates_tenBasis (k : Fin 10) :
    tenCoordinates (tenBasis k).1 (tenBasis k).2 = Pi.single k 1 :=
  tenCoordinates_tenObject _

end ProjectiveTwistorEinsteinGerms.OriginalIndexSpinTenCoefficientBasisR1


noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordTenCoordinateDerivationR1

open FixedTangent OriginalIndexSpinTenCoefficientBasisR1
open scoped BigOperators

universe u
variable {R : Type u} [CommRing R] [Algebra ℂ R]

def alphaR (N : Matrix Index Index R) : Matrix SpinIndex SpinIndex R :=
  fun a b => algebraMap ℂ R (1 / 2 : ℂ) * ∑ c : SpinIndex, N (a, c) (b, c)

def betaR (N : Matrix Index Index R) : Matrix SpinIndex SpinIndex R :=
  fun a b => algebraMap ℂ R (1 / 2 : ℂ) * ∑ c : SpinIndex, N (c, a) (c, b)

def spinCoordinatesR (A : Matrix SpinIndex SpinIndex R) : Fin 3 → R :=
  ![A 0 0, A 0 1, A 1 0]

def ambientCoordinatesR (v : Index → R) (N : Matrix Index Index R) : Fin 10 → R :=
  fun k => Sum.elim v
    (Sum.elim (spinCoordinatesR (alphaR N)) (spinCoordinatesR (betaR N)))
    (tenSlotEquiv.symm k)

def ambientCoordinatesLinearR :
    ((Index → R) × Matrix Index Index R) →ₗ[R] (Fin 10 → R) where
  toFun p := ambientCoordinatesR p.1 p.2
  map_add' := by
    intro x y
    funext k
    change ambientCoordinatesR (x.1 + y.1) (x.2 + y.2) k =
      ambientCoordinatesR x.1 x.2 k + ambientCoordinatesR y.1 y.2 k
    cases h : tenSlotEquiv.symm k with
    | inl a => simp [ambientCoordinatesR, h]
    | inr s =>
        cases s with
        | inl j =>
            fin_cases j <;>
              simp [ambientCoordinatesR, h, spinCoordinatesR, alphaR,
                Fin.sum_univ_two] <;> ring
        | inr j =>
            fin_cases j <;>
              simp [ambientCoordinatesR, h, spinCoordinatesR, betaR,
                Fin.sum_univ_two] <;> ring
  map_smul' := by
    intro c x
    funext k
    change ambientCoordinatesR (c • x.1) (c • x.2) k =
      c * ambientCoordinatesR x.1 x.2 k
    cases h : tenSlotEquiv.symm k with
    | inl a => simp [ambientCoordinatesR, h, smul_eq_mul]
    | inr s =>
        cases s with
        | inl j =>
            fin_cases j <;>
              simp [ambientCoordinatesR, h, spinCoordinatesR, alphaR,
                Fin.sum_univ_two, smul_eq_mul] <;> ring
        | inr j =>
            fin_cases j <;>
              simp [ambientCoordinatesR, h, spinCoordinatesR, betaR,
                Fin.sum_univ_two, smul_eq_mul] <;> ring

def entrywiseDerivation (D : Derivation ℂ R R)
    (p : (Index → R) × Matrix Index Index R) :
    (Index → R) × Matrix Index Index R :=
  (fun a => D (p.1 a), fun a b => D (p.2 a b))

theorem derivation_constant (D : Derivation ℂ R R) (z : ℂ) :
    D (algebraMap ℂ R z) = 0 :=
  D.map_algebraMap z

private theorem derivation_constant_mul (D : Derivation ℂ R R) (z : ℂ) (f : R) :
    D (algebraMap ℂ R z * f) = algebraMap ℂ R z * D f := by
  rw [D.leibniz, D.map_algebraMap]
  simp only [smul_eq_mul, mul_zero, add_zero]

private theorem derivation_alphaR (D : Derivation ℂ R R)
    (N : Matrix Index Index R) (a b : SpinIndex) :
    D (alphaR N a b) = alphaR (fun i j => D (N i j)) a b := by
  simp only [alphaR, derivation_constant_mul, map_sum]

private theorem derivation_betaR (D : Derivation ℂ R R)
    (N : Matrix Index Index R) (a b : SpinIndex) :
    D (betaR N a b) = betaR (fun i j => D (N i j)) a b := by
  simp only [betaR, derivation_constant_mul, map_sum]

theorem derivation_ambientCoordinatesR (D : Derivation ℂ R R)
    (v : Index → R) (N : Matrix Index Index R) :
    (fun k => D (ambientCoordinatesR v N k)) =
      ambientCoordinatesR (fun a => D (v a)) (fun a b => D (N a b)) := by
  funext k
  cases h : tenSlotEquiv.symm k with
  | inl a => simp [ambientCoordinatesR, h]
  | inr s =>
      cases s with
      | inl j =>
          fin_cases j <;>
            simp [ambientCoordinatesR, h, spinCoordinatesR, derivation_alphaR]
      | inr j =>
          fin_cases j <;>
            simp [ambientCoordinatesR, h, spinCoordinatesR, derivation_betaR]

theorem derivation_ambientCoordinatesLinearR (D : Derivation ℂ R R)
    (p : (Index → R) × Matrix Index Index R) (k : Fin 10) :
    D (ambientCoordinatesLinearR p k) =
      ambientCoordinatesLinearR (entrywiseDerivation D p) k := by
  change D (ambientCoordinatesR p.1 p.2 k) =
    ambientCoordinatesR (fun a => D (p.1 a)) (fun a b => D (p.2 a b)) k
  exact congrFun (derivation_ambientCoordinatesR D p.1 p.2) k

theorem ambientCoordinatesR_complex (v : Index → ℂ) (N : Matrix Index Index ℂ) :
    ambientCoordinatesR v N =
      OriginalIndexSpinTenCoefficientBasisR1.tenCoordinates v N := by
  funext k
  simp only [ambientCoordinatesR,
    OriginalIndexSpinTenCoefficientBasisR1.tenCoordinates,
    OriginalTracefreeSpinCoefficientBasisR1.etaCoordinates,
    OriginalTracefreeSpinCoefficientBasisR1.coordinates, spinCoordinatesR,
    alphaR, betaR, SpinConnectionAlgebra.alpha, SpinConnectionAlgebra.beta,
    Algebra.algebraMap_self_apply]

theorem record_derivation_ambientCoordinatesR
    (D : Derivation ℂ FiniteCurvature.RecordPolynomial FiniteCurvature.RecordPolynomial)
    (v : Index → FiniteCurvature.RecordPolynomial)
    (N : Matrix Index Index FiniteCurvature.RecordPolynomial) :
    (fun k => D (ambientCoordinatesR v N k)) =
      ambientCoordinatesR (fun a => D (v a)) (fun a b => D (N a b)) :=
  derivation_ambientCoordinatesR D v N

end ProjectiveTwistorEinsteinGerms.OriginalRecordTenCoordinateDerivationR1

end


noncomputable section

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordTenCoordinateRoundtripR1

open FixedTangent OriginalIndexSpinTenCoefficientBasisR1
open OriginalRecordTenCoordinateDerivationR1
open scoped BigOperators

universe u
variable {R : Type u} [CommRing R] [Algebra ℂ R]

def TraceFreeR (A : Matrix SpinIndex SpinIndex R) : Prop :=
  (∑ a, A a a) = 0

def EtaSkewR (N : Matrix Index Index R) : Prop :=
  ∀ i j, (∑ k, algebraMap ℂ R (metric k j) * N k i) +
    (∑ k, algebraMap ℂ R (metric i k) * N k j) = 0

def tensorSumR (A B : Matrix SpinIndex SpinIndex R) : Matrix Index Index R :=
  fun i j => A i.1 j.1 * (if i.2 = j.2 then 1 else 0) +
    (if i.1 = j.1 then 1 else 0) * B i.2 j.2

private theorem two_half :
    (2 : R) * algebraMap ℂ R (1 / 2 : ℂ) = 1 := by
  have h : (2 : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap ℂ R) h

private theorem eta_components (N : Matrix Index Index R) (hN : EtaSkewR N) :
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
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, metric, epsilonLower]
    at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
  have hh := two_half (R := R)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h00 - N (1, 1) (0, 0) * hh
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * h11 - N (1, 0) (0, 1) * hh
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * h22 - N (0, 1) (1, 0) * hh
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h33 - N (0, 0) (1, 1) * hh
  · linear_combination -h01
  · linear_combination -h02
  · exact h03
  · linear_combination -h12
  · linear_combination h13
  · linear_combination h23

theorem trace_alphaR (N : Matrix Index Index R) (hN : EtaSkewR N) :
    TraceFreeR (alphaR N) := by
  rcases eta_components N hN with ⟨_, _, _, _, _, _, h03, h12, _, _⟩
  unfold TraceFreeR alphaR
  simp only [Fin.sum_univ_two]
  linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h03 +
    algebraMap ℂ R (1 / 2 : ℂ) * h12

theorem trace_betaR (N : Matrix Index Index R) (hN : EtaSkewR N) :
    TraceFreeR (betaR N) := by
  rcases eta_components N hN with ⟨_, _, _, _, _, _, h03, h12, _, _⟩
  unfold TraceFreeR betaR
  simp only [Fin.sum_univ_two]
  linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h03 +
    algebraMap ℂ R (1 / 2 : ℂ) * h12

theorem decompositionR (N : Matrix Index Index R) (hN : EtaSkewR N) :
    N = tensorSumR (alphaR N) (betaR N) := by
  rcases eta_components N hN with
    ⟨h30, h21, h12, h03, h20, h10, hd03, hd12, h01, h02⟩
  have hh := two_half (R := R)
  ext i j
  rcases i with ⟨a, a'⟩
  rcases j with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [tensorSumR, alphaR, betaR, Fin.sum_univ_two]
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * hd12 - N (0, 0) (0, 0) * hh
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h01 - N (0, 0) (0, 1) * hh
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h02 - N (0, 0) (1, 0) * hh
  · exact h03
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h10 - N (0, 1) (0, 0) * hh
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * hd03 - N (0, 1) (0, 1) * hh
  · exact h12
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * h02 - N (0, 1) (1, 1) * hh
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * h20 - N (1, 0) (0, 0) * hh
  · exact h21
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * hd03 - N (1, 0) (1, 0) * hh
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * h01 - N (1, 0) (1, 1) * hh
  · exact h30
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * h20 - N (1, 1) (0, 1) * hh
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * h10 - N (1, 1) (1, 0) * hh
  · linear_combination -algebraMap ℂ R (1 / 2 : ℂ) * hd12 - N (1, 1) (1, 1) * hh

private theorem epsilon_skewR (A : Matrix SpinIndex SpinIndex R) (hA : TraceFreeR A)
    (a b : SpinIndex) :
    (∑ c, algebraMap ℂ R (epsilonLower c b) * A c a) +
      (∑ c, algebraMap ℂ R (epsilonLower a c) * A c b) = 0 := by
  have ht : A 0 0 + A 1 1 = 0 := by simpa only [TraceFreeR, Fin.sum_univ_two] using hA
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, epsilonLower]
  · exact ht
  · linear_combination -ht

private theorem tensorSum_skew_expressionR (A B : Matrix SpinIndex SpinIndex R) (i j : Index) :
    (∑ k, algebraMap ℂ R (metric k j) * tensorSumR A B k i) +
      (∑ k, algebraMap ℂ R (metric i k) * tensorSumR A B k j) =
    algebraMap ℂ R (epsilonLower i.2 j.2) *
      ((∑ c, algebraMap ℂ R (epsilonLower c j.1) * A c i.1) +
       (∑ c, algebraMap ℂ R (epsilonLower i.1 c) * A c j.1)) +
    algebraMap ℂ R (epsilonLower i.1 j.1) *
      ((∑ c, algebraMap ℂ R (epsilonLower c j.2) * B c i.2) +
       (∑ c, algebraMap ℂ R (epsilonLower i.2 c) * B c j.2)) := by
  rcases i with ⟨a, a'⟩
  rcases j with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [tensorSumR, metric, epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

theorem tensorSum_etaSkewR (A B : Matrix SpinIndex SpinIndex R)
    (hA : TraceFreeR A) (hB : TraceFreeR B) : EtaSkewR (tensorSumR A B) := by
  intro i j
  rw [tensorSum_skew_expressionR, epsilon_skewR A hA i.1 j.1, epsilon_skewR B hB i.2 j.2]
  ring

theorem alphaR_tensorSumR (A B : Matrix SpinIndex SpinIndex R) (hB : TraceFreeR B) :
    alphaR (tensorSumR A B) = A := by
  have ht : B 0 0 + B 1 1 = 0 := by simpa only [TraceFreeR, Fin.sum_univ_two] using hB
  have hh := two_half (R := R)
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [alphaR, tensorSumR, Fin.sum_univ_two]
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * ht + A 0 0 * hh
  · linear_combination A 0 1 * hh
  · linear_combination A 1 0 * hh
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * ht + A 1 1 * hh

theorem betaR_tensorSumR (A B : Matrix SpinIndex SpinIndex R) (hA : TraceFreeR A) :
    betaR (tensorSumR A B) = B := by
  have ht : A 0 0 + A 1 1 = 0 := by simpa only [TraceFreeR, Fin.sum_univ_two] using hA
  have hh := two_half (R := R)
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [betaR, tensorSumR, Fin.sum_univ_two]
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * ht + B 0 0 * hh
  · linear_combination B 0 1 * hh
  · linear_combination B 1 0 * hh
  · linear_combination algebraMap ℂ R (1 / 2 : ℂ) * ht + B 1 1 * hh

def basisMatrixR : Fin 3 → Matrix SpinIndex SpinIndex R :=
  ![(!![1, 0; 0, -1] : Matrix SpinIndex SpinIndex R), !![0, 1; 0, 0], !![0, 0; 1, 0]]

def matrixOfCoordinatesR (u : Fin 3 → R) : Matrix SpinIndex SpinIndex R :=
  !![u 0, u 1; u 2, -u 0]

omit [Algebra ℂ R] in
theorem traceFree_matrixOfCoordinatesR (u : Fin 3 → R) : TraceFreeR (matrixOfCoordinatesR u) := by
  simp [TraceFreeR, matrixOfCoordinatesR, Fin.sum_univ_two]

omit [Algebra ℂ R] in
theorem spinCoordinatesR_matrixOfCoordinatesR (u : Fin 3 → R) :
    spinCoordinatesR (matrixOfCoordinatesR u) = u := by
  funext i
  fin_cases i <;> rfl

omit [Algebra ℂ R] in
theorem matrixOfCoordinatesR_spinCoordinatesR (A : Matrix SpinIndex SpinIndex R)
    (hA : TraceFreeR A) : matrixOfCoordinatesR (spinCoordinatesR A) = A := by
  have ht : A 0 0 + A 1 1 = 0 := by simpa only [TraceFreeR, Fin.sum_univ_two] using hA
  ext a b
  fin_cases a <;> fin_cases b
  · rfl
  · rfl
  · rfl
  · change -A 0 0 = A 1 1
    linear_combination -ht

omit [Algebra ℂ R] in
theorem matrixOfCoordinatesR_eq_sum (u : Fin 3 → R) :
    matrixOfCoordinatesR u = ∑ i : Fin 3, u i • basisMatrixR i := by
  rw [Fin.sum_univ_three]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matrixOfCoordinatesR, basisMatrixR]

def etaMatrixOfCoefficientsR (u : Fin 3 ⊕ Fin 3 → R) : Matrix Index Index R :=
  tensorSumR (matrixOfCoordinatesR (fun i => u (Sum.inl i)))
    (matrixOfCoordinatesR (fun i => u (Sum.inr i)))

def etaCoordinatesR (N : Matrix Index Index R) : Fin 3 ⊕ Fin 3 → R :=
  Sum.elim (spinCoordinatesR (alphaR N)) (spinCoordinatesR (betaR N))

theorem etaSkew_etaMatrixOfCoefficientsR (u : Fin 3 ⊕ Fin 3 → R) :
    EtaSkewR (etaMatrixOfCoefficientsR u) :=
  tensorSum_etaSkewR _ _ (traceFree_matrixOfCoordinatesR _) (traceFree_matrixOfCoordinatesR _)

theorem etaCoordinatesR_etaMatrixOfCoefficientsR (u : Fin 3 ⊕ Fin 3 → R) :
    etaCoordinatesR (etaMatrixOfCoefficientsR u) = u := by
  funext s
  cases s with
  | inl j =>
      change spinCoordinatesR (alphaR (tensorSumR
        (matrixOfCoordinatesR (fun k => u (Sum.inl k)))
        (matrixOfCoordinatesR (fun k => u (Sum.inr k))))) j = u (Sum.inl j)
      rw [alphaR_tensorSumR _ _ (traceFree_matrixOfCoordinatesR _)]
      exact congrFun (spinCoordinatesR_matrixOfCoordinatesR (fun k => u (Sum.inl k))) j
  | inr j =>
      change spinCoordinatesR (betaR (tensorSumR
        (matrixOfCoordinatesR (fun k => u (Sum.inl k)))
        (matrixOfCoordinatesR (fun k => u (Sum.inr k))))) j = u (Sum.inr j)
      rw [betaR_tensorSumR _ _ (traceFree_matrixOfCoordinatesR _)]
      exact congrFun (spinCoordinatesR_matrixOfCoordinatesR (fun k => u (Sum.inr k))) j

theorem etaMatrixOfCoefficientsR_etaCoordinatesR (N : Matrix Index Index R) (hN : EtaSkewR N) :
    etaMatrixOfCoefficientsR (etaCoordinatesR N) = N := by
  change tensorSumR (matrixOfCoordinatesR (spinCoordinatesR (alphaR N)))
    (matrixOfCoordinatesR (spinCoordinatesR (betaR N))) = N
  rw [matrixOfCoordinatesR_spinCoordinatesR _ (trace_alphaR N hN),
    matrixOfCoordinatesR_spinCoordinatesR _ (trace_betaR N hN)]
  exact (decompositionR N hN).symm

def etaMatrixOfCoefficientsLinearR :
    (Fin 3 ⊕ Fin 3 → R) →ₗ[R] Matrix Index Index R where
  toFun := etaMatrixOfCoefficientsR
  map_add' := by
    intro u v
    ext i j
    rcases i with ⟨a, a'⟩
    rcases j with ⟨b, b'⟩
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
      simp [etaMatrixOfCoefficientsR, tensorSumR, matrixOfCoordinatesR] <;> ring
  map_smul' := by
    intro c u
    ext i j
    rcases i with ⟨a, a'⟩
    rcases j with ⟨b, b'⟩
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
      simp [etaMatrixOfCoefficientsR, tensorSumR, matrixOfCoordinatesR, smul_eq_mul] <;> ring

omit [Algebra ℂ R] in
private theorem linear_eq_sum {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid V] [Module R V] (L : (ι → R) →ₗ[R] V) (u : ι → R) :
    L u = ∑ k, u k • L (Pi.single k 1) := by
  calc
    L u = L (∑ k, Pi.single k (u k)) := by rw [Finset.univ_sum_single]
    _ = ∑ k, L (Pi.single k (u k)) := map_sum _ _ _
    _ = ∑ k, u k • L (Pi.single k 1) := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : Pi.single k (u k) = u k • Pi.single k (1 : R) := by
        funext j
        by_cases h : j = k
        · subst j
          simp [smul_eq_mul]
        · simp [h, smul_eq_mul]
      rw [hk, map_smul]

def etaBasisR (s : Fin 3 ⊕ Fin 3) : Matrix Index Index R :=
  etaMatrixOfCoefficientsR (Pi.single s 1)

omit [Algebra ℂ R] in
theorem etaMatrixOfCoefficientsR_eq_sum (u : Fin 3 ⊕ Fin 3 → R) :
    etaMatrixOfCoefficientsR u = ∑ s, u s • etaBasisR s :=
  linear_eq_sum etaMatrixOfCoefficientsLinearR u

def tenObjectR (u : Fin 10 → R) : (Index → R) × Matrix Index Index R :=
  (fun a => u (tenSlotEquiv (Sum.inl a)),
    etaMatrixOfCoefficientsR (fun s => u (tenSlotEquiv (Sum.inr s))))

theorem etaSkew_tenObjectR (u : Fin 10 → R) : EtaSkewR (tenObjectR u).2 := by
  change EtaSkewR (etaMatrixOfCoefficientsR
    (fun s : Fin 3 ⊕ Fin 3 => u (tenSlotEquiv (Sum.inr s))))
  exact etaSkew_etaMatrixOfCoefficientsR
    (fun s : Fin 3 ⊕ Fin 3 => u (tenSlotEquiv (Sum.inr s)))

theorem ambientCoordinatesR_tenObjectR (u : Fin 10 → R) :
    ambientCoordinatesR (tenObjectR u).1 (tenObjectR u).2 = u := by
  have hsix := etaCoordinatesR_etaMatrixOfCoefficientsR
    (fun s : Fin 3 ⊕ Fin 3 => u (tenSlotEquiv (Sum.inr s)))
  have hall : Sum.elim (tenObjectR u).1 (etaCoordinatesR (tenObjectR u).2) =
      fun x : Index ⊕ (Fin 3 ⊕ Fin 3) => u (tenSlotEquiv x) := by
    funext x
    cases x with
    | inl a => rfl
    | inr s => exact congrFun hsix s
  funext k
  change Sum.elim (tenObjectR u).1 (etaCoordinatesR (tenObjectR u).2)
    (tenSlotEquiv.symm k) = u k
  exact (congrFun hall (tenSlotEquiv.symm k)).trans
    (congrArg u (tenSlotEquiv.apply_symm_apply k))

theorem tenObjectR_ambientCoordinatesR (v : Index → R) (N : Matrix Index Index R)
    (hN : EtaSkewR N) : tenObjectR (ambientCoordinatesR v N) = (v, N) := by
  apply Prod.ext
  · funext a
    change Sum.elim v (etaCoordinatesR N) (tenSlotEquiv.symm (tenSlotEquiv (Sum.inl a))) = v a
    exact congrArg (Sum.elim v (etaCoordinatesR N)) (tenSlotEquiv.symm_apply_apply (Sum.inl a))
  · have hr : (fun s : Fin 3 ⊕ Fin 3 => ambientCoordinatesR v N (tenSlotEquiv (Sum.inr s))) =
        etaCoordinatesR N := by
      funext s
      change Sum.elim v (etaCoordinatesR N) (tenSlotEquiv.symm (tenSlotEquiv (Sum.inr s))) = etaCoordinatesR N s
      exact congrArg (Sum.elim v (etaCoordinatesR N)) (tenSlotEquiv.symm_apply_apply (Sum.inr s))
    exact (congrArg etaMatrixOfCoefficientsR hr).trans (etaMatrixOfCoefficientsR_etaCoordinatesR N hN)

def tenObjectLinearR : (Fin 10 → R) →ₗ[R] ((Index → R) × Matrix Index Index R) where
  toFun := tenObjectR
  map_add' := by
    intro u v
    apply Prod.ext
    · funext a
      rfl
    · exact etaMatrixOfCoefficientsLinearR.map_add
        (fun s => u (tenSlotEquiv (Sum.inr s))) (fun s => v (tenSlotEquiv (Sum.inr s)))
  map_smul' := by
    intro c u
    apply Prod.ext
    · funext a
      rfl
    · exact etaMatrixOfCoefficientsLinearR.map_smul c (fun s => u (tenSlotEquiv (Sum.inr s)))

def tenBasisR (k : Fin 10) : (Index → R) × Matrix Index Index R :=
  tenObjectR (Pi.single k 1)

theorem ambientCoordinatesR_tenBasisR (k : Fin 10) :
    ambientCoordinatesR (tenBasisR k).1 (tenBasisR k).2 = Pi.single k (1 : R) :=
  ambientCoordinatesR_tenObjectR _

omit [Algebra ℂ R] in
theorem tenObjectR_eq_sum (u : Fin 10 → R) :
    tenObjectR u = ∑ k : Fin 10, u k • tenBasisR k :=
  linear_eq_sum tenObjectLinearR u

theorem ten_span (v : Index → R) (N : Matrix Index Index R) (hN : EtaSkewR N) :
    (v, N) = ∑ k : Fin 10, ambientCoordinatesR v N k • tenBasisR k := by
  calc
    (v, N) = tenObjectR (ambientCoordinatesR v N) := (tenObjectR_ambientCoordinatesR v N hN).symm
    _ = _ := tenObjectR_eq_sum _

theorem coordinates_faithful (v w : Index → R) (N M : Matrix Index Index R)
    (hN : EtaSkewR N) (hM : EtaSkewR M)
    (h : ambientCoordinatesR v N = ambientCoordinatesR w M) : (v, N) = (w, M) := by
  calc
    (v, N) = tenObjectR (ambientCoordinatesR v N) := (tenObjectR_ambientCoordinatesR v N hN).symm
    _ = tenObjectR (ambientCoordinatesR w M) := congrArg tenObjectR h
    _ = (w, M) := tenObjectR_ambientCoordinatesR w M hM

theorem derivation_half (D : Derivation ℂ R R) :
    D (algebraMap ℂ R (1 / 2 : ℂ)) = 0 := D.map_algebraMap _

theorem etaSkew_entrywise_derivation (D : Derivation ℂ R R)
    (N : Matrix Index Index R) (hN : EtaSkewR N) :
    EtaSkewR (fun i j => D (N i j)) := by
  intro i j
  have h := congrArg D (hN i j)
  simpa only [map_add, map_sum, D.leibniz, D.map_algebraMap,
    smul_eq_mul, mul_zero, add_zero, map_zero] using h

theorem coordinate_derivation_commutes (D : Derivation ℂ R R)
    (p : (Index → R) × Matrix Index Index R) (k : Fin 10) :
    D (ambientCoordinatesLinearR p k) =
      ambientCoordinatesLinearR (entrywiseDerivation D p) k :=
  derivation_ambientCoordinatesLinearR D p k

theorem tenObjectR_complex (u : Fin 10 → ℂ) :
    tenObjectR u = OriginalIndexSpinTenCoefficientBasisR1.tenObject u := rfl

theorem etaSkewR_complex (N : Matrix Index Index ℂ) :
    EtaSkewR N ↔ SpinConnectionAlgebra.EtaSkew N := by
  simp only [EtaSkewR, SpinConnectionAlgebra.EtaSkew, Algebra.algebraMap_self_apply]

end ProjectiveTwistorEinsteinGerms.OriginalRecordTenCoordinateRoundtripR1

end

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordLowOrderCurvatureBianchi

open FixedTangent PlaneWaves FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal
open OriginalRecordHorizontalIntertwining OriginalRecordVertical OriginalRecordHorizontalBracket
open OriginalRecordVerticalRowActions OriginalRecordVerticalIntertwining
open scoped BigOperators

private def emptyWord : Fin 0 → Index := fun i => Fin.elim0 i
private abbrev C0 := polynomialCandidate 0 emptyWord
private abbrev C1 (a : Index) := polynomialCandidate 1 (Fin.cons a emptyWord)

private theorem lower_first (a b c d : Index) :
    C0 a b c d + C0 b c a d + C0 c a b d = 0 := by
  have h := congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows 0)
    (.inl ((3 : Fin 4), emptyWord, ![a, b, c, d]))
  rw [coefficientMapPolynomial_algebraic] at h
  change C0 a b c d + C0 b c a d + C0 c a b d = 0 at h
  exact h

private theorem update_one (v : Fin 1 → Index) (a : Index) :
    Function.update v 0 a = Fin.cons a emptyWord := by
  classical
  funext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst i
  simp only [Function.update_self, Fin.cons_zero]

private theorem lower_second (a b c d e : Index) :
    C1 a b c d e + C1 b c a d e + C1 c a b d e = 0 := by
  let i : {i : Fin 1 // i.val + 1 = 1} := ⟨0, rfl⟩
  have h := congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows 1)
    (.inr (.inr (.inl (i, Fin.cons a emptyWord, ![a, b, c, d, e]))))
  rw [coefficientMapPolynomial_bianchi] at h
  change polynomialCandidate 1 (Function.update (Fin.cons a emptyWord) 0 a) b c d e +
    polynomialCandidate 1 (Function.update (Fin.cons a emptyWord) 0 b) c a d e +
    polynomialCandidate 1 (Function.update (Fin.cons a emptyWord) 0 c) a b d e = 0 at h
  simpa only [update_one] using h

private theorem const_mul_derivation (D : Derivation ℂ RecordPolynomial RecordPolynomial)
    (z : ℂ) (P : RecordPolynomial) : D (MvPolynomial.C z * P) = MvPolynomial.C z * D P := by
  have hz : D (MvPolynomial.C z) = 0 := by
    change D (algebraMap ℂ RecordPolynomial z) = 0
    exact D.map_algebraMap z
  rw [D.leibniz, hz]
  simp only [smul_eq_mul, mul_zero, add_zero]

private theorem H_C0 (a b c d e : Index) : HRecord a (C0 b c d e) = C1 a b c d e :=
  HRecord_polynomialCandidate 0 a emptyWord b c d e

private theorem raised_as_C0 (a b c e : Index) :
    raisedPolynomialCurvature a b c e =
      ∑ d : Index, MvPolynomial.C (metricInverse e d) * C0 a b c d := rfl

theorem raised_zero_first_bianchi (a b c e : Index) :
    raisedPolynomialCurvature b c a e + raisedPolynomialCurvature c a b e +
      raisedPolynomialCurvature a b c e = 0 := by
  calc
    _ = ∑ d : Index, MvPolynomial.C (metricInverse e d) *
        (C0 b c a d + C0 c a b d + C0 a b c d) := by
      simp only [raised_as_C0, mul_add, Finset.sum_add_distrib]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d _hd
      rw [lower_first b c a d, mul_zero]

theorem HRecord_raised_curvature_bianchi (a b c d e : Index) :
    HRecord a (raisedPolynomialCurvature b c d e) +
      HRecord b (raisedPolynomialCurvature c a d e) +
      HRecord c (raisedPolynomialCurvature a b d e) = 0 := by
  calc
    _ = ∑ f : Index, MvPolynomial.C (metricInverse e f) *
        (C1 a b c d f + C1 b c a d f + C1 c a b d f) := by
      simp only [raised_as_C0, map_sum, const_mul_derivation,
        H_C0, mul_add, Finset.sum_add_distrib]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro f _hf
      rw [lower_second a b c d f, mul_zero]

private theorem V_C0 (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ z : Index, B (Pi.single i (1 : ℂ)) z * metric z j) +
        (∑ z : Index, B (Pi.single j (1 : ℂ)) z * metric i z) = 0)
    (a b c d : Index) :
    VRecord B (C0 a b c d) =
      (∑ i : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) i) * C0 i b c d) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) i) * C0 a i c d) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) * C0 a b i d) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single d (1 : ℂ)) i) * C0 a b c i) := by
  classical
  have h := congrArg (fun J : PolynomialJet 0 => J emptyWord a b c d)
    (VRecord_polynomialCandidate B hSkew 0)
  simp only [positiveJetAction, Fin.sum_univ_zero, zero_add, Fin.sum_univ_four] at h
  change VRecord B (C0 a b c d) =
    (∑ i : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) i) * C0 i b c d) +
    (∑ i : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) i) * C0 a i c d) +
    (∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) * C0 a b i d) +
    (∑ i : Index, MvPolynomial.C (B (Pi.single d (1 : ℂ)) i) * C0 a b c i) at h
  exact h

private theorem exchange (u v : Index → ℂ) (P : Index → Index → RecordPolynomial) :
    (∑ d : Index, MvPolynomial.C (u d) * ∑ i : Index, MvPolynomial.C (v i) * P i d) =
      ∑ i : Index, MvPolynomial.C (v i) * ∑ d : Index, MvPolynomial.C (u d) * P i d := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro d _hd
  ring

private theorem collect (f : Index → Index → ℂ) (P : Index → RecordPolynomial) :
    (∑ i : Index, ∑ j : Index, MvPolynomial.C (f i j) * P j) =
      ∑ j : Index, MvPolynomial.C (∑ i : Index, f i j) * P j := by
  rw [Finset.sum_comm]
  simp only [map_sum, Finset.sum_mul]

private theorem inverse_last (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ z : Index, B (Pi.single i (1 : ℂ)) z * metric z j) +
        (∑ z : Index, B (Pi.single j (1 : ℂ)) z * metric i z) = 0)
    (e : Index) (P : Index → RecordPolynomial) :
    (∑ d : Index, MvPolynomial.C (metricInverse e d) *
      ∑ i : Index, MvPolynomial.C (B (Pi.single d (1 : ℂ)) i) * P i) =
    -(∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) *
      ∑ d : Index, MvPolynomial.C (metricInverse i d) * P d) := by
  have hS : (∑ d : Index, MvPolynomial.C (metricInverse e d) *
      ∑ i : Index, MvPolynomial.C (B (Pi.single d (1 : ℂ)) i) * P i) =
      ∑ i : Index, MvPolynomial.C (∑ d : Index,
        metricInverse e d * B (Pi.single d (1 : ℂ)) i) * P i := by
    calc
      _ = ∑ d : Index, ∑ i : Index,
          MvPolynomial.C (metricInverse e d * B (Pi.single d (1 : ℂ)) i) * P i := by
        simp only [Finset.mul_sum, map_mul, mul_assoc]
      _ = _ := collect _ P
  have hT : (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) *
      ∑ d : Index, MvPolynomial.C (metricInverse i d) * P d) =
      ∑ d : Index, MvPolynomial.C (∑ i : Index,
        B (Pi.single i (1 : ℂ)) e * metricInverse i d) * P d := by
    calc
      _ = ∑ i : Index, ∑ d : Index,
          MvPolynomial.C (B (Pi.single i (1 : ℂ)) e * metricInverse i d) * P d := by
        simp only [Finset.mul_sum, map_mul, mul_assoc]
      _ = _ := collect _ P
  apply eq_neg_of_add_eq_zero_left
  rw [hS, hT, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _hi
  have hz : (∑ d : Index, metricInverse e d * B (Pi.single d (1 : ℂ)) i) +
      (∑ d : Index, B (Pi.single d (1 : ℂ)) e * metricInverse d i) = 0 := by
    simpa only [add_comm] using inverseMetric_skew B hSkew e i
  rw [← add_mul, ← map_add, hz, map_zero, zero_mul]

theorem VRecord_raised_curvature_covariance (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ z : Index, B (Pi.single i (1 : ℂ)) z * metric z j) +
        (∑ z : Index, B (Pi.single j (1 : ℂ)) z * metric i z) = 0)
    (a b c e : Index) :
    VRecord B (raisedPolynomialCurvature a b c e) =
      (∑ i : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) i) * raisedPolynomialCurvature i b c e) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) i) * raisedPolynomialCurvature a i c e) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) * raisedPolynomialCurvature a b i e) -
      (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * raisedPolynomialCurvature a b c i) := by
  have hA := exchange (fun f => metricInverse e f) (fun i => B (Pi.single a (1 : ℂ)) i)
    (fun i f => C0 i b c f)
  have hB := exchange (fun f => metricInverse e f) (fun i => B (Pi.single b (1 : ℂ)) i)
    (fun i f => C0 a i c f)
  have hC := exchange (fun f => metricInverse e f) (fun i => B (Pi.single c (1 : ℂ)) i)
    (fun i f => C0 a b i f)
  have hD := inverse_last B hSkew e (fun f => C0 a b c f)
  calc
    _ = (∑ f : Index, MvPolynomial.C (metricInverse e f) *
          ∑ i : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) i) * C0 i b c f) +
        (∑ f : Index, MvPolynomial.C (metricInverse e f) *
          ∑ i : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) i) * C0 a i c f) +
        (∑ f : Index, MvPolynomial.C (metricInverse e f) *
          ∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) * C0 a b i f) +
        (∑ f : Index, MvPolynomial.C (metricInverse e f) *
          ∑ i : Index, MvPolynomial.C (B (Pi.single f (1 : ℂ)) i) * C0 a b c i) := by
      simp only [raised_as_C0, map_sum, const_mul_derivation, V_C0 B hSkew,
        mul_add, Finset.sum_add_distrib]
    _ = _ := by
      simpa only [raised_as_C0, sub_eq_add_neg] using
        congrArg₂ (fun x y : RecordPolynomial => x + y)
          (congrArg₂ (fun x y : RecordPolynomial => x + y)
            (congrArg₂ (fun x y : RecordPolynomial => x + y) hA hB) hC) hD

end ProjectiveTwistorEinsteinGerms.OriginalRecordLowOrderCurvatureBianchi


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordCurvatureTenCoordinateBridgeR1

open FixedTangent PlaneWaves FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal
open OriginalRecordPointHorizontal OriginalRecordVertical
open OriginalRecordHorizontalBracket OriginalRecordRankZeroCurvature
open OriginalRecordPointBrackets OriginalRecordTenCoordinateDerivationR1
open OriginalRecordLowOrderCurvatureBianchi
open scoped BigOperators

def fullCurvatureMatrix (a b : Point) : Matrix Index Index RecordPolynomial :=
  fun e c => pointRaisedPolynomialCurvature a b c e

theorem fullCurvatureMatrix_basis (a b c e : Index) :
    fullCurvatureMatrix (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) e c =
      raisedPolynomialCurvature a b c e := by
  classical
  change pointRaisedPolynomialCurvature
    (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) c e = _
  rw [pointRaisedPolynomialCurvature_apply]
  have hself (k : Index) : (Pi.single k (1 : ℂ) : Point) k = 1 := by
    rw [Pi.single_apply, ite_eq_left rfl]
  have hzero (k i : Index) (hi : i ≠ k) : (Pi.single k (1 : ℂ) : Point) i = 0 := by
    rw [Pi.single_apply, ite_eq_right hi]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [hself a, hself b, map_one, one_mul]
      rfl
    · intro j _ hj
      rw [hzero b j hj, map_zero, mul_zero, zero_mul]
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    rw [hzero a i hi, map_zero, zero_mul, zero_mul]
  · simp

private theorem completed_zero_first_swap (a b c d : Index) :
    polynomialCandidate 0 (Fin.elim0 : Fin 0 → Index) b a c d +
      polynomialCandidate 0 (Fin.elim0 : Fin 0 → Index) a b c d = 0 := by
  have h := congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows 0)
    (.inl ((0 : Fin 4), (Fin.elim0 : Fin 0 → Index), ![a, b, c, d]))
  rw [OriginalRecordVerticalRowActions.coefficientMapPolynomial_algebraic] at h
  change polynomialCandidate 0 (Fin.elim0 : Fin 0 → Index) b a c d +
    polynomialCandidate 0 (Fin.elim0 : Fin 0 → Index) a b c d = 0 at h
  exact h

theorem raised_curvature_first_swap (a b c e : Index) :
    raisedPolynomialCurvature b a c e + raisedPolynomialCurvature a b c e = 0 := by
  calc
    _ = ∑ d : Index, MvPolynomial.C (metricInverse e d) *
        (polynomialCandidate 0 (Fin.elim0 : Fin 0 → Index) b a c d +
          polynomialCandidate 0 (Fin.elim0 : Fin 0 → Index) a b c d) := by
      simp only [raisedPolynomialCurvature, mul_add, Finset.sum_add_distrib]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d _hd
      rw [completed_zero_first_swap, mul_zero]

theorem VHH_vertical_basis (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ z : Index, B (Pi.single i (1 : ℂ)) z * metric z j) +
        (∑ z : Index, B (Pi.single j (1 : ℂ)) z * metric i z) = 0)
    (a b c e : Index) :
    -(VRecord B (raisedPolynomialCurvature a b c e)) -
      ((∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) *
          raisedPolynomialCurvature a b c i) -
        (∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) *
          raisedPolynomialCurvature a b i e)) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) i) *
        raisedPolynomialCurvature i b c e) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) i) *
        raisedPolynomialCurvature a i c e) = 0 := by
  rw [VRecord_raised_curvature_covariance B hSkew a b c e]
  ring

end ProjectiveTwistorEinsteinGerms.OriginalRecordCurvatureTenCoordinateBridgeR1

end

end

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordCurvatureTenCoordinateBridgeR1

open FixedTangent PlaneWaves FiniteCurvature
open OriginalRecordHorizontalBracket OriginalRecordTenCoordinateDerivationR1
open OriginalRecordTenCoordinateRoundtripR1
open scoped BigOperators

theorem fullCurvatureMatrix_basis_etaSkewR (a b : Index) :
    EtaSkewR (fullCurvatureMatrix (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))) := by
  intro i j
  change (∑ e : Index, MvPolynomial.C (metric e j) *
      fullCurvatureMatrix (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) e i) +
    (∑ e : Index, MvPolynomial.C (metric i e) *
      fullCurvatureMatrix (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) e j) = 0
  simpa only [fullCurvatureMatrix_basis, mul_comm] using
    raisedPolynomialCurvature_metric_skew a b i j

end ProjectiveTwistorEinsteinGerms.OriginalRecordCurvatureTenCoordinateBridgeR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTenBasisScalarExtensionR1

open FixedTangent OriginalRecordTenCoordinateRoundtripR1
open OriginalIndexSpinTenCoefficientBasisR1

universe u
variable {R : Type u} [CommRing R] [Algebra ℂ R]

theorem etaMatrixOfCoefficientsR_algebraMap (c : Fin 3 ⊕ Fin 3 → ℂ) :
    etaMatrixOfCoefficientsR (fun s => algebraMap ℂ R (c s)) =
      fun i j => algebraMap ℂ R
        (OriginalTracefreeSpinCoefficientBasisR1.etaMatrixOfCoefficients c i j) := by
  ext i j
  rcases i with ⟨a, a'⟩
  rcases j with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    simp [etaMatrixOfCoefficientsR, tensorSumR, matrixOfCoordinatesR,
      OriginalTracefreeSpinCoefficientBasisR1.etaMatrixOfCoefficients,
      SpinConnectionAlgebra.tensorSum,
      OriginalTracefreeSpinCoefficientBasisR1.matrixOfCoordinates]

theorem tenObjectR_algebraMap (c : Fin 10 → ℂ) :
    tenObjectR (fun k => algebraMap ℂ R (c k)) =
      ((fun a => algebraMap ℂ R ((tenObject c).1 a)),
        fun i j => algebraMap ℂ R ((tenObject c).2 i j)) := by
  apply Prod.ext
  · funext a
    rfl
  · exact etaMatrixOfCoefficientsR_algebraMap
      (fun s => c (tenSlotEquiv (Sum.inr s)))

theorem tenBasisR_algebraMap (k : Fin 10) :
    tenBasisR (R := R) k =
      ((fun a => algebraMap ℂ R ((tenBasis k).1 a)),
        fun i j => algebraMap ℂ R ((tenBasis k).2 i j)) := by
  have hk : (fun j : Fin 10 => algebraMap ℂ R ((Pi.single k (1 : ℂ) : Fin 10 → ℂ) j)) =
      Pi.single k (1 : R) := by
    funext j
    by_cases h : j = k
    · subst j
      simp
    · simp [h]
  change tenObjectR (Pi.single k (1 : R)) = _
  rw [← hk]
  exact tenObjectR_algebraMap (Pi.single k (1 : ℂ))

end ProjectiveTwistorEinsteinGerms.OriginalTenBasisScalarExtensionR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalConstantBasisDataJacobiR1

open FixedTangent OriginalRecordTenCoordinateDerivationR1
open scoped BigOperators

universe u

abbrev CoefficientData (R : Type u) := (Index → R) × Matrix Index Index R

variable {R : Type u} [CommRing R]

def matrixAction (B : Matrix Index Index R) (a : Index → R) : Index → R :=
  fun e => ∑ c : Index, B e c * a c

def matrixCommutator (B C : Matrix Index Index R) : Matrix Index Index R :=
  B * C - C * B

def tableCurvature (T : Index → Index → Matrix Index Index R)
    (a b : Index → R) : Matrix Index Index R :=
  ∑ i : Index, ∑ j : Index, (a i * b j) • T i j

def dataBracket (T : Index → Index → Matrix Index Index R)
    (x y : CoefficientData R) : CoefficientData R :=
  (matrixAction x.2 y.1 - matrixAction y.2 x.1,
    matrixCommutator x.2 y.2 - tableCurvature T x.1 y.1)

def horizontal (a : Index → R) : CoefficientData R := (a, 0)
def vertical (B : Matrix Index Index R) : CoefficientData R := (0, B)

private theorem action_zero (B : Matrix Index Index R) : matrixAction B 0 = 0 := by
  funext i
  simp [matrixAction]

private theorem zero_action (a : Index → R) : matrixAction 0 a = 0 := by
  funext i
  simp [matrixAction]

private theorem curvature_zero_left (T : Index → Index → Matrix Index Index R)
    (b : Index → R) : tableCurvature T 0 b = 0 := by
  simp [tableCurvature]

private theorem curvature_zero_right (T : Index → Index → Matrix Index Index R)
    (a : Index → R) : tableCurvature T a 0 = 0 := by
  simp [tableCurvature]

private theorem bracket_VV (T : Index → Index → Matrix Index Index R)
    (B C : Matrix Index Index R) :
    dataBracket T (vertical B) (vertical C) = vertical (matrixCommutator B C) := by
  change (matrixAction B 0 - matrixAction C 0,
    matrixCommutator B C - tableCurvature T 0 0) = (0, matrixCommutator B C)
  rw [action_zero, action_zero, curvature_zero_left]
  simp only [sub_self, sub_zero]

private theorem bracket_VH (T : Index → Index → Matrix Index Index R)
    (B : Matrix Index Index R) (a : Index → R) :
    dataBracket T (vertical B) (horizontal a) = horizontal (matrixAction B a) := by
  change (matrixAction B a - matrixAction 0 0,
    matrixCommutator B 0 - tableCurvature T 0 a) = (matrixAction B a, 0)
  rw [zero_action, curvature_zero_left]
  simp [matrixCommutator]

private theorem bracket_HV (T : Index → Index → Matrix Index Index R)
    (a : Index → R) (B : Matrix Index Index R) :
    dataBracket T (horizontal a) (vertical B) = horizontal (-matrixAction B a) := by
  change (matrixAction 0 0 - matrixAction B a,
    matrixCommutator 0 B - tableCurvature T a 0) = (-matrixAction B a, 0)
  rw [zero_action, curvature_zero_right]
  simp [matrixCommutator]

private theorem commutator_jacobi (B C D : Matrix Index Index R) :
    matrixCommutator B (matrixCommutator C D) +
      matrixCommutator C (matrixCommutator D B) +
      matrixCommutator D (matrixCommutator B C) = 0 := by
  unfold matrixCommutator
  noncomm_ring

private theorem action_neg (B : Matrix Index Index R) (a : Index → R) :
    matrixAction B (-a) = -matrixAction B a := by
  change Matrix.mulVec B (-a) = -(Matrix.mulVec B a)
  exact Matrix.mulVec_neg a B

private theorem action_commutator (B C : Matrix Index Index R) (a : Index → R) :
    matrixAction (matrixCommutator B C) a =
      matrixAction B (matrixAction C a) - matrixAction C (matrixAction B a) := by
  change Matrix.mulVec (B * C - C * B) a =
    Matrix.mulVec B (Matrix.mulVec C a) - Matrix.mulVec C (Matrix.mulVec B a)
  rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

abbrev ComplexLabel := CoefficientData ℂ

section ComplexConstants

variable [Algebra ℂ R]

def complexEmbedding (x : ComplexLabel) : CoefficientData R :=
  (fun i => algebraMap ℂ R (x.1 i), fun i j => algebraMap ℂ R (x.2 i j))

private theorem embedding_add (x y : ComplexLabel) :
    complexEmbedding (R := R) (x + y) = complexEmbedding x + complexEmbedding y := by
  apply Prod.ext
  · funext i
    simp [complexEmbedding]
  · funext i j
    change algebraMap ℂ R (x.2 i j + y.2 i j) =
      algebraMap ℂ R (x.2 i j) + algebraMap ℂ R (y.2 i j)
    exact map_add (algebraMap ℂ R) _ _

private theorem embedding_zero : complexEmbedding (R := R) 0 = 0 := by
  apply Prod.ext
  · funext i
    simp [complexEmbedding]
  · funext i j
    simp [complexEmbedding]

private theorem derivative_embedding_zero (D : Derivation ℂ R R) (x : ComplexLabel) :
    entrywiseDerivation D (complexEmbedding x) = 0 := by
  apply Prod.ext
  · funext i
    change D (algebraMap ℂ R (x.1 i)) = 0
    exact D.map_algebraMap _
  · funext i j
    change D (algebraMap ℂ R (x.2 i j)) = 0
    exact D.map_algebraMap _

private theorem embedded_bracket_VV (T : Index → Index → Matrix Index Index R)
    (B C : Matrix Index Index ℂ) :
    dataBracket T (complexEmbedding (vertical B)) (complexEmbedding (vertical C)) =
      complexEmbedding (vertical (matrixCommutator B C)) := by
  let BR : Matrix Index Index R := Matrix.of (fun i j => algebraMap ℂ R (B i j))
  let CR : Matrix Index Index R := Matrix.of (fun i j => algebraMap ℂ R (C i j))
  have heB : complexEmbedding (R := R) (vertical B) = vertical BR := by
    apply Prod.ext
    · funext i
      simp [complexEmbedding, vertical]
    · rfl
  have heC : complexEmbedding (R := R) (vertical C) = vertical CR := by
    apply Prod.ext
    · funext i
      simp [complexEmbedding, vertical]
    · rfl
  rw [heB, heC, bracket_VV]
  apply Prod.ext
  · funext i
    change (0 : R) = algebraMap ℂ R 0
    exact (map_zero (algebraMap ℂ R)).symm
  · funext i j
    change
      (∑ k : Index, algebraMap ℂ R (B i k) * algebraMap ℂ R (C k j)) -
          (∑ k : Index, algebraMap ℂ R (C i k) * algebraMap ℂ R (B k j)) =
        algebraMap ℂ R
          ((∑ k : Index, B i k * C k j) - (∑ k : Index, C i k * B k j))
    simp only [map_sub, map_sum, map_mul]

private theorem embedded_bracket_VH (T : Index → Index → Matrix Index Index R)
    (B : Matrix Index Index ℂ) (a : Index → ℂ) :
    dataBracket T (complexEmbedding (vertical B)) (complexEmbedding (horizontal a)) =
      complexEmbedding (horizontal (matrixAction B a)) := by
  let BR : Matrix Index Index R := Matrix.of (fun i j => algebraMap ℂ R (B i j))
  have heB : complexEmbedding (R := R) (vertical B) = vertical BR := by
    apply Prod.ext
    · funext i
      simp [complexEmbedding, vertical]
    · rfl
  have hea : complexEmbedding (R := R) (horizontal a) =
      horizontal (fun i => algebraMap ℂ R (a i)) := by
    apply Prod.ext
    · rfl
    · funext i j
      simp [complexEmbedding, horizontal]
  rw [heB, hea, bracket_VH]
  apply Prod.ext
  · funext i
    change (∑ c : Index, algebraMap ℂ R (B i c) * algebraMap ℂ R (a c)) =
      algebraMap ℂ R (∑ c : Index, B i c * a c)
    simp only [map_sum, map_mul]
  · funext i j
    change (0 : R) = algebraMap ℂ R 0
    exact (map_zero (algebraMap ℂ R)).symm

private theorem embedded_bracket_HV (T : Index → Index → Matrix Index Index R)
    (a : Index → ℂ) (B : Matrix Index Index ℂ) :
    dataBracket T (complexEmbedding (horizontal a)) (complexEmbedding (vertical B)) =
      complexEmbedding (horizontal (-matrixAction B a)) := by
  let BR : Matrix Index Index R := Matrix.of (fun i j => algebraMap ℂ R (B i j))
  have heB : complexEmbedding (R := R) (vertical B) = vertical BR := by
    apply Prod.ext
    · funext i
      simp [complexEmbedding, vertical]
    · rfl
  have hea : complexEmbedding (R := R) (horizontal a) =
      horizontal (fun i => algebraMap ℂ R (a i)) := by
    apply Prod.ext
    · rfl
    · funext i j
      simp [complexEmbedding, horizontal]
  rw [hea, heB, bracket_HV]
  apply Prod.ext
  · funext i
    change -(∑ c : Index, algebraMap ℂ R (B i c) * algebraMap ℂ R (a c)) =
      algebraMap ℂ R (-(∑ c : Index, B i c * a c))
    simp only [map_neg, map_sum, map_mul]
  · funext i j
    change (0 : R) = algebraMap ℂ R 0
    exact (map_zero (algebraMap ℂ R)).symm

def dataJacobiTerm (T : Index → Index → Matrix Index Index R)
    (rho : ComplexLabel → Derivation ℂ R R) (x y z : ComplexLabel) : CoefficientData R :=
  dataBracket T (complexEmbedding x)
      (dataBracket T (complexEmbedding y) (complexEmbedding z)) +
    entrywiseDerivation (rho x) (dataBracket T (complexEmbedding y) (complexEmbedding z))

def dataJacobi (T : Index → Index → Matrix Index Index R)
    (rho : ComplexLabel → Derivation ℂ R R) (x y z : ComplexLabel) : CoefficientData R :=
  dataJacobiTerm T rho x y z + dataJacobiTerm T rho y z x + dataJacobiTerm T rho z x y

theorem dataJacobi_VVV (T : Index → Index → Matrix Index Index R)
    (rho : ComplexLabel → Derivation ℂ R R) (B C D : Matrix Index Index ℂ) :
    dataJacobi T rho (vertical B) (vertical C) (vertical D) = 0 := by
  simp only [dataJacobi, dataJacobiTerm, embedded_bracket_VV,
    derivative_embedding_zero, add_zero]
  rw [← embedding_add, ← embedding_add]
  have h : vertical (matrixCommutator B (matrixCommutator C D)) +
      vertical (matrixCommutator C (matrixCommutator D B)) +
      vertical (matrixCommutator D (matrixCommutator B C)) = (0 : ComplexLabel) := by
    apply Prod.ext
    · change (0 : Index → ℂ) + 0 + 0 = 0
      simp
    · change matrixCommutator B (matrixCommutator C D) +
        matrixCommutator C (matrixCommutator D B) +
        matrixCommutator D (matrixCommutator B C) = 0
      exact commutator_jacobi B C D
  rw [h, embedding_zero]

theorem dataJacobi_VVH (T : Index → Index → Matrix Index Index R)
    (rho : ComplexLabel → Derivation ℂ R R) (B C : Matrix Index Index ℂ)
    (a : Index → ℂ) : dataJacobi T rho (vertical B) (vertical C) (horizontal a) = 0 := by
  simp only [dataJacobi, dataJacobiTerm, embedded_bracket_VV,
    embedded_bracket_VH, embedded_bracket_HV, derivative_embedding_zero, add_zero]
  rw [← embedding_add, ← embedding_add]
  have h : horizontal (matrixAction B (matrixAction C a)) +
      horizontal (matrixAction C (-matrixAction B a)) +
      horizontal (-matrixAction (matrixCommutator B C) a) = (0 : ComplexLabel) := by
    apply Prod.ext
    · change matrixAction B (matrixAction C a) + matrixAction C (-matrixAction B a) +
        -matrixAction (matrixCommutator B C) a = 0
      rw [action_neg, action_commutator]
      funext i
      change matrixAction B (matrixAction C a) i +
        -(matrixAction C (matrixAction B a) i) +
        -(matrixAction B (matrixAction C a) i - matrixAction C (matrixAction B a) i) = 0
      ring
    · change (0 : Matrix Index Index ℂ) + 0 + 0 = 0
      simp
  rw [h, embedding_zero]

end ComplexConstants

end ProjectiveTwistorEinsteinGerms.OriginalConstantBasisDataJacobiR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalDataBracketBilinearityR1

open FixedTangent OriginalConstantBasisDataJacobiR1
open scoped BigOperators

universe u
variable {R : Type u} [CommRing R]

private theorem action_add_left (B C : Matrix Index Index R) (a : Index → R) :
    matrixAction (B + C) a = matrixAction B a + matrixAction C a := by
  change Matrix.mulVec (B + C) a = Matrix.mulVec B a + Matrix.mulVec C a
  exact Matrix.add_mulVec B C a

private theorem action_add_right (B : Matrix Index Index R) (a b : Index → R) :
    matrixAction B (a + b) = matrixAction B a + matrixAction B b := by
  change Matrix.mulVec B (a + b) = Matrix.mulVec B a + Matrix.mulVec B b
  exact Matrix.mulVec_add B a b

private theorem action_smul_left (r : R) (B : Matrix Index Index R) (a : Index → R) :
    matrixAction (r • B) a = r • matrixAction B a := by
  change Matrix.mulVec (r • B) a = r • Matrix.mulVec B a
  exact Matrix.smul_mulVec r B a

private theorem action_smul_right (r : R) (B : Matrix Index Index R) (a : Index → R) :
    matrixAction B (r • a) = r • matrixAction B a := by
  change Matrix.mulVec B (r • a) = r • Matrix.mulVec B a
  exact Matrix.mulVec_smul B r a

private theorem comm_add_right (B C D : Matrix Index Index R) :
    matrixCommutator B (C + D) = matrixCommutator B C + matrixCommutator B D := by
  unfold matrixCommutator
  noncomm_ring

private theorem comm_smul_right (r : R) (B C : Matrix Index Index R) :
    matrixCommutator B (r • C) = r • matrixCommutator B C := by
  simp only [matrixCommutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem curvature_add_right (T : Index → Index → Matrix Index Index R)
    (a b c : Index → R) :
    tableCurvature T a (b + c) = tableCurvature T a b + tableCurvature T a c := by
  change (∑ i, ∑ j, (a i * (b j + c j)) • T i j) =
    (∑ i, ∑ j, (a i * b j) • T i j) + (∑ i, ∑ j, (a i * c j) • T i j)
  simp only [mul_add, add_smul, Finset.sum_add_distrib]

private theorem curvature_smul_right (T : Index → Index → Matrix Index Index R)
    (r : R) (a b : Index → R) : tableCurvature T a (r • b) = r • tableCurvature T a b := by
  change (∑ i, ∑ j, (a i * (r * b j)) • T i j) =
    r • (∑ i, ∑ j, (a i * b j) • T i j)
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  rw [mul_left_comm (a i) r (b j)]

theorem dataBracket_add_right (T : Index → Index → Matrix Index Index R)
    (x y z : CoefficientData R) :
    dataBracket T x (y + z) = dataBracket T x y + dataBracket T x z := by
  apply Prod.ext
  · change matrixAction x.2 (y.1 + z.1) - matrixAction (y.2 + z.2) x.1 =
      (matrixAction x.2 y.1 - matrixAction y.2 x.1) +
      (matrixAction x.2 z.1 - matrixAction z.2 x.1)
    rw [action_add_right, action_add_left]
    abel
  · change matrixCommutator x.2 (y.2 + z.2) - tableCurvature T x.1 (y.1 + z.1) =
      (matrixCommutator x.2 y.2 - tableCurvature T x.1 y.1) +
      (matrixCommutator x.2 z.2 - tableCurvature T x.1 z.1)
    rw [comm_add_right, curvature_add_right]
    abel

theorem dataBracket_smul_right (T : Index → Index → Matrix Index Index R)
    (r : R) (x y : CoefficientData R) :
    dataBracket T x (r • y) = r • dataBracket T x y := by
  apply Prod.ext
  · change matrixAction x.2 (r • y.1) - matrixAction (r • y.2) x.1 =
      r • (matrixAction x.2 y.1 - matrixAction y.2 x.1)
    rw [action_smul_right, action_smul_left, smul_sub]
  · change matrixCommutator x.2 (r • y.2) - tableCurvature T x.1 (r • y.1) =
      r • (matrixCommutator x.2 y.2 - tableCurvature T x.1 y.1)
    rw [comm_smul_right, curvature_smul_right, smul_sub]

private def bracketRightLinear (T : Index → Index → Matrix Index Index R)
    (x : CoefficientData R) : CoefficientData R →ₗ[R] CoefficientData R where
  toFun y := dataBracket T x y
  map_add' y z := dataBracket_add_right T x y z
  map_smul' r y := dataBracket_smul_right T r x y

theorem dataBracket_sum_right {ι : Type*} (T : Index → Index → Matrix Index Index R)
    (s : Finset ι) (x : CoefficientData R) (y : ι → CoefficientData R) :
    dataBracket T x (∑ i ∈ s, y i) = ∑ i ∈ s, dataBracket T x (y i) :=
  map_sum (bracketRightLinear T x) y s

section CyclicOnly

variable [Algebra ℂ R]

theorem dataJacobi_cyclic (T : Index → Index → Matrix Index Index R)
    (rho : ComplexLabel → Derivation ℂ R R) (x y z : ComplexLabel) :
    dataJacobi T rho x y z = dataJacobi T rho y z x := by
  unfold dataJacobi
  exact (add_assoc (dataJacobiTerm T rho x y z) (dataJacobiTerm T rho y z x)
    (dataJacobiTerm T rho z x y)).trans (add_comm _ _)

end CyclicOnly

end ProjectiveTwistorEinsteinGerms.OriginalDataBracketBilinearityR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalActualDataJacobiR1

open FixedTangent PlaneWaves FiniteCurvature
open OriginalRecordHorizontal OriginalRecordPointHorizontal OriginalRecordVertical
open OriginalRecordHorizontalBracket OriginalRecordPointBrackets
open OriginalRecordCurvatureTenCoordinateBridgeR1
open OriginalRecordLowOrderCurvatureBianchi
open OriginalRecordTenCoordinateDerivationR1 OriginalConstantBasisDataJacobiR1
open scoped BigOperators

def actualT (a b : Index) : Matrix Index Index RecordPolynomial :=
  fullCurvatureMatrix (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ))

def actualrho (x : ComplexLabel) : Derivation ℂ RecordPolynomial RecordPolynomial :=
  HPoint x.1 + VRecord (Matrix.toLin' x.2)

theorem actualT_apply (a b c e : Index) :
    actualT a b e c = raisedPolynomialCurvature a b c e :=
  fullCurvatureMatrix_basis a b c e

private theorem actual_vertical_zero :
    VRecord (0 : Point →ₗ[ℂ] Point) = 0 := by
  have hv : VRecordCoefficient (0 : Index → Index → RecordPolynomial) = 0 := by
    change coefficientVerticalLinear 0 = 0
    exact map_zero coefficientVerticalLinear
  calc
    _ = VRecordCoefficient (0 : Index → Index → RecordPolynomial) := by
      symm
      have h := VRecordCoefficient_constant (0 : Point →ₗ[ℂ] Point)
      simp only [LinearMap.zero_apply, Pi.zero_apply, map_zero] at h
      change VRecordCoefficient (0 : Index → Index → RecordPolynomial) =
        VRecord (0 : Point →ₗ[ℂ] Point) at h
      exact h
    _ = 0 := hv

theorem actualrho_horizontal_basis (a : Index) :
    actualrho (horizontal (Pi.single a (1 : ℂ))) = HRecord a := by
  classical
  have hz : Matrix.toLin' (0 : Matrix Index Index ℂ) = (0 : Point →ₗ[ℂ] Point) :=
    map_zero Matrix.toLin'
  change HPoint (Pi.single a (1 : ℂ)) +
    VRecord (Matrix.toLin' (0 : Matrix Index Index ℂ)) = HRecord a
  rw [hz, actual_vertical_zero, add_zero]
  simp [HPoint, Pi.single_apply]

private theorem embedded_horizontal_basis (a : Index) :
    complexEmbedding (R := RecordPolynomial) (horizontal (Pi.single a (1 : ℂ))) =
      horizontal (Pi.single a (1 : RecordPolynomial)) := by
  classical
  apply Prod.ext
  · funext i
    by_cases h : i = a
    · subst i
      simp [complexEmbedding, horizontal]
    · simp [complexEmbedding, horizontal, Pi.single_apply, h]
  · funext i j
    simp [complexEmbedding, horizontal]

private theorem table_basis (b c : Index) :
    tableCurvature actualT (Pi.single b (1 : RecordPolynomial))
      (Pi.single c (1 : RecordPolynomial)) = actualT b c := by
  classical
  simp [tableCurvature, Pi.single_apply]

private theorem bracket_horizontal_generic {R : Type*} [CommRing R]
    (T : Index → Index → Matrix Index Index R) (u v : Index → R) :
    dataBracket T (horizontal u) (horizontal v) =
      ((0 : Index → R), -tableCurvature T u v) := by
  have hz (w : Index → R) : matrixAction (0 : Matrix Index Index R) w = 0 := by
    funext e
    change (∑ i : Index, (0 : R) * w i) = 0
    simp
  change (matrixAction (0 : Matrix Index Index R) v -
      matrixAction (0 : Matrix Index Index R) u,
    matrixCommutator (0 : Matrix Index Index R) 0 - tableCurvature T u v) =
      ((0 : Index → R), -tableCurvature T u v)
  rw [hz v, hz u]
  simp only [matrixCommutator, zero_mul, sub_self, zero_sub]

private theorem bracket_horizontal_basis (b c : Index) :
    dataBracket actualT
      (complexEmbedding (horizontal (Pi.single b (1 : ℂ))))
      (complexEmbedding (horizontal (Pi.single c (1 : ℂ)))) =
        ((0 : Index → RecordPolynomial), -actualT b c) := by
  exact (congrArg₂ (dataBracket actualT)
    (embedded_horizontal_basis b) (embedded_horizontal_basis c)).trans
    ((bracket_horizontal_generic (R := RecordPolynomial) actualT
      (Pi.single b (1 : RecordPolynomial)) (Pi.single c (1 : RecordPolynomial))).trans
      (congrArg (fun N : Matrix Index Index RecordPolynomial =>
        ((0 : Index → RecordPolynomial), -N)) (table_basis b c)))

private theorem horizontal_term (a b c : Index) :
    dataJacobiTerm actualT actualrho
      (horizontal (Pi.single a (1 : ℂ)))
      (horizontal (Pi.single b (1 : ℂ)))
      (horizontal (Pi.single c (1 : ℂ))) =
        ((fun e => actualT b c e a),
          fun e d => -(HRecord a (actualT b c e d))) := by
  classical
  unfold dataJacobiTerm
  simp only [bracket_horizontal_basis]
  rw [actualrho_horizontal_basis, embedded_horizontal_basis]
  apply Prod.ext
  · funext e
    change (matrixAction (0 : Matrix Index Index RecordPolynomial)
        (0 : Index → RecordPolynomial) -
      matrixAction (-actualT b c) (Pi.single a (1 : RecordPolynomial))) e +
        HRecord a (0 : RecordPolynomial) = actualT b c e a
    simp [matrixAction, Pi.single_apply]
  · funext e d
    change (matrixCommutator (0 : Matrix Index Index RecordPolynomial) (-actualT b c) -
        tableCurvature actualT (Pi.single a (1 : RecordPolynomial))
          (0 : Index → RecordPolynomial)) e d +
      HRecord a ((-actualT b c) e d) = -(HRecord a (actualT b c e d))
    simp [matrixCommutator, tableCurvature]

theorem dataJacobi_HHH_basis (a b c : Index) :
    dataJacobi actualT actualrho
      (horizontal (Pi.single a (1 : ℂ)))
      (horizontal (Pi.single b (1 : ℂ)))
      (horizontal (Pi.single c (1 : ℂ))) = 0 := by
  simp only [dataJacobi, horizontal_term]
  apply Prod.ext
  · funext e
    change actualT b c e a + actualT c a e b + actualT a b e c = 0
    simp only [actualT_apply]
    exact raised_zero_first_bianchi a b c e
  · funext e d
    change -(HRecord a (actualT b c e d)) +
      -(HRecord b (actualT c a e d)) + -(HRecord c (actualT a b e d)) = 0
    simp only [actualT_apply]
    have h := HRecord_raised_curvature_bianchi a b c d e
    linear_combination -h

end ProjectiveTwistorEinsteinGerms.OriginalActualDataJacobiR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalActualDataJacobiR1

open FixedTangent PlaneWaves FiniteCurvature
open OriginalRecordHorizontal OriginalRecordPointHorizontal OriginalRecordVertical
open OriginalRecordHorizontalBracket OriginalRecordPointBrackets
open OriginalRecordCurvatureTenCoordinateBridgeR1
open OriginalRecordTenCoordinateDerivationR1 OriginalConstantBasisDataJacobiR1
open scoped BigOperators

theorem actualrho_vertical (B : Point →ₗ[ℂ] Point) :
    actualrho (vertical (LinearMap.toMatrix' B)) = VRecord B := by
  change HPoint (0 : Point) + VRecord (Matrix.toLin' (LinearMap.toMatrix' B)) = VRecord B
  rw [Matrix.toLin'_toMatrix']
  simp [HPoint]

private theorem vhh_embedded_vertical (B : Point →ₗ[ℂ] Point) :
    complexEmbedding (R := RecordPolynomial) (vertical (LinearMap.toMatrix' B)) =
      vertical (Matrix.of (fun e c => (MvPolynomial.C
        (B (Pi.single c (1 : ℂ)) e) : RecordPolynomial))) := by
  apply Prod.ext
  · funext i
    simp [complexEmbedding, vertical]
  · funext e c
    change algebraMap ℂ RecordPolynomial (B (Pi.single c (1 : ℂ)) e) =
      MvPolynomial.C (B (Pi.single c (1 : ℂ)) e)
    rfl

private theorem vhh_embedded_horizontal (v : Point) :
    complexEmbedding (R := RecordPolynomial) (horizontal v) =
      horizontal (fun i => MvPolynomial.C (v i)) := by
  apply Prod.ext
  · funext i
    rfl
  · funext e c
    simp [complexEmbedding, horizontal]

private theorem vhh_embedded_horizontal_basis (a : Index) :
    complexEmbedding (R := RecordPolynomial) (horizontal (Pi.single a (1 : ℂ))) =
      horizontal (Pi.single a (1 : RecordPolynomial)) := by
  classical
  apply Prod.ext
  · funext i
    by_cases h : i = a
    · subst i
      simp [complexEmbedding, horizontal]
    · simp [complexEmbedding, horizontal, Pi.single_apply, h]
  · funext e c
    simp [complexEmbedding, horizontal]

private theorem vhh_comm_apply (M N : Matrix Index Index RecordPolynomial) (e c : Index) :
    matrixCommutator M N e c =
      (∑ i : Index, M e i * N i c) - (∑ i : Index, N e i * M i c) := by
  change (M * N - N * M) e c = _
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]

private theorem vhh_table_apply (u v : Index → RecordPolynomial) (e c : Index) :
    tableCurvature actualT u v e c =
      ∑ i : Index, ∑ j : Index, u i * v j * actualT i j e c := by
  simp only [tableCurvature, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private theorem vhh_inner_HH (a b : Index) :
    dataBracket actualT
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ))))
      (complexEmbedding (horizontal (Pi.single b (1 : ℂ)))) =
        ((0 : Index → RecordPolynomial), -actualT a b) := by
  classical
  simp only [vhh_embedded_horizontal_basis]
  apply Prod.ext
  · funext e
    change (∑ i : Index, (0 : RecordPolynomial) * (Pi.single b (1 : RecordPolynomial) : Index → RecordPolynomial) i) -
      (∑ i : Index, (0 : RecordPolynomial) * (Pi.single a (1 : RecordPolynomial) : Index → RecordPolynomial) i) = 0
    simp only [zero_mul, Finset.sum_const_zero, sub_self]
  · funext e c
    change matrixCommutator (0 : Matrix Index Index RecordPolynomial) 0 e c -
      tableCurvature actualT (Pi.single a (1 : RecordPolynomial))
        (Pi.single b (1 : RecordPolynomial)) e c = -actualT a b e c
    change (((0 : Matrix Index Index RecordPolynomial) *
        (0 : Matrix Index Index RecordPolynomial) -
      (0 : Matrix Index Index RecordPolynomial) *
        (0 : Matrix Index Index RecordPolynomial)) :
      Matrix Index Index RecordPolynomial) e c - _ = _
    rw [zero_mul, sub_self, Matrix.zero_apply]
    rw [vhh_table_apply]
    simp [Pi.single_apply]

private theorem vhh_inner_VH (B : Point →ₗ[ℂ] Point) (a : Index) :
    dataBracket actualT
      (complexEmbedding (vertical (LinearMap.toMatrix' B)))
      (complexEmbedding (horizontal (Pi.single a (1 : ℂ)))) =
        complexEmbedding (horizontal (B (Pi.single a (1 : ℂ)))) := by
  classical
  simp only [vhh_embedded_vertical, vhh_embedded_horizontal]
  apply Prod.ext
  · funext e
    change (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) *
        MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i)) -
      (∑ i : Index, (0 : RecordPolynomial) * 0) =
        (MvPolynomial.C (B (Pi.single a (1 : ℂ)) e) : RecordPolynomial)
    simp [Pi.single_apply]
  · funext e c
    change matrixCommutator
        (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial)))
        (0 : Matrix Index Index RecordPolynomial) e c -
      tableCurvature actualT (0 : Index → RecordPolynomial)
        (fun i => MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) i)) e c = 0
    rw [vhh_comm_apply, vhh_table_apply]
    change (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * 0) -
      (∑ i : Index, (0 : RecordPolynomial) * MvPolynomial.C (B (Pi.single c (1 : ℂ)) i)) -
      (∑ i : Index, ∑ j : Index, (0 : RecordPolynomial) *
        MvPolynomial.C ((Pi.single a (1 : ℂ) : Point) j) * actualT i j e c) = 0
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, sub_self]

private theorem vhh_inner_HV (B : Point →ₗ[ℂ] Point) (b : Index) :
    dataBracket actualT
      (complexEmbedding (horizontal (Pi.single b (1 : ℂ))))
      (complexEmbedding (vertical (LinearMap.toMatrix' B))) =
        complexEmbedding (horizontal (-B (Pi.single b (1 : ℂ)))) := by
  classical
  simp only [vhh_embedded_vertical, vhh_embedded_horizontal]
  apply Prod.ext
  · funext e
    change (∑ i : Index, (0 : RecordPolynomial) * 0) -
      (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) *
        MvPolynomial.C ((Pi.single b (1 : ℂ) : Point) i)) =
        (MvPolynomial.C ((-B (Pi.single b (1 : ℂ))) e) : RecordPolynomial)
    simp [Pi.single_apply]
  · funext e c
    change matrixCommutator (0 : Matrix Index Index RecordPolynomial)
        (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial))) e c -
      tableCurvature actualT
        (fun i => MvPolynomial.C ((Pi.single b (1 : ℂ) : Point) i))
        (0 : Index → RecordPolynomial) e c = 0
    rw [vhh_comm_apply, vhh_table_apply]
    change (∑ i : Index, (0 : RecordPolynomial) * MvPolynomial.C (B (Pi.single c (1 : ℂ)) i)) -
      (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * 0) -
      (∑ i : Index, ∑ j : Index, MvPolynomial.C ((Pi.single b (1 : ℂ) : Point) i) *
        (0 : RecordPolynomial) * actualT i j e c) = 0
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, sub_self]

private theorem vhh_derivative_constant
    (D : Derivation ℂ RecordPolynomial RecordPolynomial) (x : ComplexLabel) :
    entrywiseDerivation D (complexEmbedding x) = 0 := by
  apply Prod.ext
  · funext i
    change D (algebraMap ℂ RecordPolynomial (x.1 i)) = 0
    exact D.map_algebraMap _
  · funext e c
    change D (algebraMap ℂ RecordPolynomial (x.2 e c)) = 0
    exact D.map_algebraMap _

private theorem vhh_table_basis_left (a : Index) (v : Point) (e c : Index) :
    tableCurvature actualT (Pi.single a (1 : RecordPolynomial))
        (fun i => MvPolynomial.C (v i)) e c =
      ∑ i : Index, MvPolynomial.C (v i) * actualT a i e c := by
  classical
  rw [vhh_table_apply]
  simp [Pi.single_apply]

private theorem vhh_negative_swapped_sum (b : Index) (v : Point) (e c : Index) :
    -(∑ i : Index, MvPolynomial.C (v i) * actualT b i e c) =
      ∑ i : Index, MvPolynomial.C (v i) * actualT i b e c := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  have hs : actualT b i e c + actualT i b e c = 0 := by
    simpa only [actualT_apply] using (raised_curvature_first_swap i b c e)
  linear_combination -(MvPolynomial.C (v i)) * hs

private theorem vhh_comm_neg_right (M N : Matrix Index Index RecordPolynomial) :
    matrixCommutator M (-N) = -matrixCommutator M N := by
  unfold matrixCommutator
  noncomm_ring

private theorem vhh_comm_component (B : Point →ₗ[ℂ] Point) (a b e c : Index) :
    matrixCommutator
        (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial)))
        (actualT a b) e c =
      (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * actualT a b i c) -
      (∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) * actualT a b e i) := by
  rw [vhh_comm_apply]
  change (∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * actualT a b i c) -
    (∑ i : Index, actualT a b e i * MvPolynomial.C (B (Pi.single c (1 : ℂ)) i)) = _
  apply congrArg₂ (fun x y : RecordPolynomial => x - y)
  · rfl
  · apply Finset.sum_congr rfl
    intro i _hi
    exact mul_comm _ _

private theorem vhh_vertical_outer_term (B : Point →ₗ[ℂ] Point) (a b : Index) :
    dataJacobiTerm actualT actualrho (vertical (LinearMap.toMatrix' B))
      (horizontal (Pi.single a (1 : ℂ))) (horizontal (Pi.single b (1 : ℂ))) =
      ((0 : Index → RecordPolynomial), fun e c =>
        -(VRecord B (actualT a b e c)) -
        ((∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * actualT a b i c) -
          (∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) * actualT a b e i))) := by
  unfold dataJacobiTerm
  simp only [vhh_inner_HH, actualrho_vertical, vhh_embedded_vertical]
  apply Prod.ext
  · funext e
    change (matrixAction
        (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial)))
        (0 : Index → RecordPolynomial) - matrixAction (-actualT a b) 0) e +
      VRecord B (0 : RecordPolynomial) = 0
    simp [matrixAction]
  · funext e c
    have ht : tableCurvature actualT (0 : Index → RecordPolynomial) 0 =
        (0 : Matrix Index Index RecordPolynomial) := by
      apply Matrix.ext
      intro i j
      rw [vhh_table_apply]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Matrix.zero_apply]
    change (matrixCommutator
        (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial)))
        (-actualT a b) - tableCurvature actualT (0 : Index → RecordPolynomial) 0) e c +
      VRecord B ((-actualT a b) e c) = _
    rw [ht, sub_zero, vhh_comm_neg_right]
    change -(matrixCommutator
        (Matrix.of (fun i j => (MvPolynomial.C (B (Pi.single j (1 : ℂ)) i) : RecordPolynomial)))
        (actualT a b) e c) + VRecord B (-actualT a b e c) = _
    rw [map_neg, vhh_comm_component]
    abel

private theorem vhh_first_horizontal_term (B : Point →ₗ[ℂ] Point) (a b : Index) :
    dataJacobiTerm actualT actualrho (horizontal (Pi.single a (1 : ℂ)))
      (horizontal (Pi.single b (1 : ℂ))) (vertical (LinearMap.toMatrix' B)) =
      ((0 : Index → RecordPolynomial), fun e c =>
        ∑ i : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) i) * actualT a i e c) := by
  unfold dataJacobiTerm
  simp only [vhh_inner_HV, vhh_derivative_constant, add_zero]
  rw [vhh_embedded_horizontal_basis, vhh_embedded_horizontal]
  apply Prod.ext
  · funext e
    simp [dataBracket, horizontal, matrixAction]
  · funext e c
    change (matrixCommutator (0 : Matrix Index Index RecordPolynomial) 0 -
      tableCurvature actualT (Pi.single a 1)
        (fun i => MvPolynomial.C ((-B (Pi.single b (1 : ℂ))) i))) e c = _
    have h0 : matrixCommutator (0 : Matrix Index Index RecordPolynomial) 0 = 0 := by
      unfold matrixCommutator
      rw [zero_mul, sub_self]
    rw [h0, zero_sub]
    change -(tableCurvature actualT (Pi.single a (1 : RecordPolynomial))
      (fun i => MvPolynomial.C ((-B (Pi.single b (1 : ℂ))) i)) e c) = _
    rw [vhh_table_basis_left]
    simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, neg_neg]

private theorem vhh_second_horizontal_term (B : Point →ₗ[ℂ] Point) (a b : Index) :
    dataJacobiTerm actualT actualrho (horizontal (Pi.single b (1 : ℂ)))
      (vertical (LinearMap.toMatrix' B)) (horizontal (Pi.single a (1 : ℂ))) =
      ((0 : Index → RecordPolynomial), fun e c =>
        ∑ i : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) i) * actualT i b e c) := by
  unfold dataJacobiTerm
  simp only [vhh_inner_VH, vhh_derivative_constant, add_zero]
  rw [vhh_embedded_horizontal_basis, vhh_embedded_horizontal]
  apply Prod.ext
  · funext e
    simp [dataBracket, horizontal, matrixAction]
  · funext e c
    change (matrixCommutator (0 : Matrix Index Index RecordPolynomial) 0 -
      tableCurvature actualT (Pi.single b 1)
        (fun i => MvPolynomial.C (B (Pi.single a (1 : ℂ)) i))) e c = _
    have h0 : matrixCommutator (0 : Matrix Index Index RecordPolynomial) 0 = 0 := by
      unfold matrixCommutator
      rw [zero_mul, sub_self]
    rw [h0, zero_sub]
    change -(tableCurvature actualT (Pi.single b (1 : RecordPolynomial))
      (fun i => MvPolynomial.C (B (Pi.single a (1 : ℂ)) i)) e c) = _
    rw [vhh_table_basis_left, vhh_negative_swapped_sum]

theorem dataJacobi_VHH_basis (B : Point →ₗ[ℂ] Point)
    (hSkew : ∀ i j : Index,
      (∑ z : Index, B (Pi.single i (1 : ℂ)) z * metric z j) +
        (∑ z : Index, B (Pi.single j (1 : ℂ)) z * metric i z) = 0)
    (a b : Index) :
    dataJacobi actualT actualrho (vertical (LinearMap.toMatrix' B))
      (horizontal (Pi.single a (1 : ℂ))) (horizontal (Pi.single b (1 : ℂ))) = 0 := by
  simp only [dataJacobi, vhh_vertical_outer_term, vhh_first_horizontal_term,
    vhh_second_horizontal_term]
  apply Prod.ext
  · funext e
    change (0 : RecordPolynomial) + 0 + 0 = 0
    simp only [add_zero]
  · funext e c
    change (-(VRecord B (actualT a b e c)) -
      ((∑ i : Index, MvPolynomial.C (B (Pi.single i (1 : ℂ)) e) * actualT a b i c) -
        (∑ i : Index, MvPolynomial.C (B (Pi.single c (1 : ℂ)) i) * actualT a b e i))) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single b (1 : ℂ)) i) * actualT a i e c) +
      (∑ i : Index, MvPolynomial.C (B (Pi.single a (1 : ℂ)) i) * actualT i b e c) = 0
    simp only [actualT_apply]
    have h := VHH_vertical_basis B hSkew a b c e
    linear_combination h

end ProjectiveTwistorEinsteinGerms.OriginalActualDataJacobiR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalConstantTenBasisClassificationR1

open FixedTangent PlaneWaves
open OriginalIndexSpinTenCoefficientBasisR1
open OriginalRecordTenCoordinateRoundtripR1 OriginalConstantBasisDataJacobiR1
open scoped BigOperators

private theorem single_tenSlot (x y : Index ⊕ (Fin 3 ⊕ Fin 3)) :
    ((Pi.single (tenSlotEquiv x) (1 : ℂ) : Fin 10 → ℂ)) (tenSlotEquiv y) =
      ((Pi.single x (1 : ℂ) : (Index ⊕ (Fin 3 ⊕ Fin 3)) → ℂ)) y := by
  classical
  by_cases h : y = x
  · subst y
    simp
  · have hE : tenSlotEquiv y ≠ tenSlotEquiv x := by
      intro he
      exact h (tenSlotEquiv.injective he)
    simp [h, hE]

theorem tenBasis_horizontal (a : Index) :
    tenBasis (tenSlotEquiv (Sum.inl a)) = horizontal (Pi.single a (1 : ℂ)) := by
  classical
  change tenObject (Pi.single (tenSlotEquiv (Sum.inl a)) (1 : ℂ) : Fin 10 → ℂ) = _
  rw [← tenObjectR_complex]
  apply Prod.ext
  · funext b
    change (Pi.single (tenSlotEquiv (Sum.inl a)) (1 : ℂ) : Fin 10 → ℂ)
      (tenSlotEquiv (Sum.inl b)) = (Pi.single a (1 : ℂ) : Point) b
    simp [Pi.single_apply]
  · have hz : (fun s : Fin 3 ⊕ Fin 3 =>
        (Pi.single (tenSlotEquiv (Sum.inl a)) (1 : ℂ) : Fin 10 → ℂ)
          (tenSlotEquiv (Sum.inr s))) = (0 : (Fin 3 ⊕ Fin 3) → ℂ) := by
      funext s
      simp
    change etaMatrixOfCoefficientsR (R := ℂ) (fun s =>
      (Pi.single (tenSlotEquiv (Sum.inl a)) (1 : ℂ) : Fin 10 → ℂ)
        (tenSlotEquiv (Sum.inr s))) = (0 : Matrix Index Index ℂ)
    rw [hz]
    exact map_zero (etaMatrixOfCoefficientsLinearR (R := ℂ))

theorem tenBasis_vertical (s : Fin 3 ⊕ Fin 3) :
    tenBasis (tenSlotEquiv (Sum.inr s)) = vertical (etaBasisR (R := ℂ) s) := by
  classical
  change tenObject (Pi.single (tenSlotEquiv (Sum.inr s)) (1 : ℂ) : Fin 10 → ℂ) = _
  rw [← tenObjectR_complex]
  apply Prod.ext
  · funext a
    change (Pi.single (tenSlotEquiv (Sum.inr s)) (1 : ℂ) : Fin 10 → ℂ)
      (tenSlotEquiv (Sum.inl a)) = (0 : ℂ)
    simp
  · change etaMatrixOfCoefficientsR (R := ℂ) (fun t =>
      (Pi.single (tenSlotEquiv (Sum.inr s)) (1 : ℂ) : Fin 10 → ℂ)
        (tenSlotEquiv (Sum.inr t))) =
      etaMatrixOfCoefficientsR (R := ℂ)
        (Pi.single s (1 : ℂ) : (Fin 3 ⊕ Fin 3) → ℂ)
    apply congrArg (etaMatrixOfCoefficientsR (R := ℂ))
    funext t
    simp [Pi.single_apply]

theorem tenBasis_vertical_hSkew (s : Fin 3 ⊕ Fin 3) :
    ∀ i j : Index,
      (∑ z : Index, Matrix.toLin' (etaBasisR (R := ℂ) s)
          (Pi.single i (1 : ℂ)) z * metric z j) +
        (∑ z : Index, Matrix.toLin' (etaBasisR (R := ℂ) s)
          (Pi.single j (1 : ℂ)) z * metric i z) = 0 := by
  classical
  intro i j
  have hR : EtaSkewR (etaBasisR (R := ℂ) s) :=
    etaSkew_etaMatrixOfCoefficientsR (R := ℂ)
      (Pi.single s (1 : ℂ) : (Fin 3 ⊕ Fin 3) → ℂ)
  have h := ((etaSkewR_complex (etaBasisR (R := ℂ) s)).mp hR) i j
  simpa only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    mul_comm] using h

end ProjectiveTwistorEinsteinGerms.OriginalConstantTenBasisClassificationR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalActualDataJacobiR1

open FixedTangent PlaneWaves FiniteCurvature
open OriginalIndexSpinTenCoefficientBasisR1 OriginalRecordTenCoordinateRoundtripR1
open OriginalRecordCurvatureTenCoordinateBridgeR1 OriginalRecordVerticalBrackets
open OriginalConstantBasisDataJacobiR1 OriginalDataBracketBilinearityR1
open OriginalConstantTenBasisClassificationR1
open scoped BigOperators

private abbrev fourHorizontal (a : Index) : ComplexLabel :=
  horizontal (Pi.single a (1 : ℂ))

private abbrev sixVertical (s : Fin 3 ⊕ Fin 3) : ComplexLabel :=
  vertical (etaBasisR (R := ℂ) s)

private theorem ten_J_VHH (s : Fin 3 ⊕ Fin 3) (a b : Index) :
    dataJacobi actualT actualrho (sixVertical s) (fourHorizontal a) (fourHorizontal b) = 0 := by
  change dataJacobi actualT actualrho (vertical (etaBasisR (R := ℂ) s))
    (horizontal (Pi.single a (1 : ℂ))) (horizontal (Pi.single b (1 : ℂ))) = 0
  simpa only [LinearMap.toMatrix'_toLin'] using
    (dataJacobi_VHH_basis (Matrix.toLin' (etaBasisR (R := ℂ) s))
      (tenBasis_vertical_hSkew s) a b)

theorem dataJacobi_tenBasis (i j l : Fin 10) :
    dataJacobi actualT actualrho (tenBasis i) (tenBasis j) (tenBasis l) = 0 := by
  obtain ⟨x, rfl⟩ := tenSlotEquiv.surjective i
  obtain ⟨y, rfl⟩ := tenSlotEquiv.surjective j
  obtain ⟨z, rfl⟩ := tenSlotEquiv.surjective l
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c =>
        simpa only [tenBasis_horizontal] using (dataJacobi_HHH_basis a b c)
      | inr s =>
        simp only [tenBasis_horizontal, tenBasis_vertical]
        exact (dataJacobi_cyclic actualT actualrho
          (fourHorizontal a) (fourHorizontal b) (sixVertical s)).trans
          ((dataJacobi_cyclic actualT actualrho
            (fourHorizontal b) (sixVertical s) (fourHorizontal a)).trans (ten_J_VHH s a b))
    | inr s =>
      cases z with
      | inl b =>
        simp only [tenBasis_horizontal, tenBasis_vertical]
        exact (dataJacobi_cyclic actualT actualrho
          (fourHorizontal a) (sixVertical s) (fourHorizontal b)).trans (ten_J_VHH s b a)
      | inr t =>
        simp only [tenBasis_horizontal, tenBasis_vertical]
        exact (dataJacobi_cyclic actualT actualrho
          (fourHorizontal a) (sixVertical s) (sixVertical t)).trans
          (dataJacobi_VVH actualT actualrho (etaBasisR (R := ℂ) s)
            (etaBasisR (R := ℂ) t) (Pi.single a (1 : ℂ)))
  | inr s =>
    cases y with
    | inl a =>
      cases z with
      | inl b =>
        simpa only [tenBasis_horizontal, tenBasis_vertical] using (ten_J_VHH s a b)
      | inr t =>
        simp only [tenBasis_horizontal, tenBasis_vertical]
        exact (dataJacobi_cyclic actualT actualrho
          (sixVertical s) (fourHorizontal a) (sixVertical t)).trans
          ((dataJacobi_cyclic actualT actualrho
            (fourHorizontal a) (sixVertical t) (sixVertical s)).trans
            (dataJacobi_VVH actualT actualrho (etaBasisR (R := ℂ) t)
              (etaBasisR (R := ℂ) s) (Pi.single a (1 : ℂ))))
    | inr t =>
      cases z with
      | inl a =>
        simpa only [tenBasis_horizontal, tenBasis_vertical] using
          (dataJacobi_VVH actualT actualrho (etaBasisR (R := ℂ) s)
            (etaBasisR (R := ℂ) t) (Pi.single a (1 : ℂ)))
      | inr u =>
        simpa only [tenBasis_vertical] using
          (dataJacobi_VVV actualT actualrho (etaBasisR (R := ℂ) s)
            (etaBasisR (R := ℂ) t) (etaBasisR (R := ℂ) u))

private theorem ten_eta_zero : EtaSkewR (0 : Matrix Index Index RecordPolynomial) := by
  intro i j
  simp

private theorem ten_eta_neg (N : Matrix Index Index RecordPolynomial) (hN : EtaSkewR N) :
    EtaSkewR (-N) := by
  intro i j
  have h := hN i j
  change (∑ k : Index, algebraMap ℂ RecordPolynomial (metric k j) * (-N k i)) +
    (∑ k : Index, algebraMap ℂ RecordPolynomial (metric i k) * (-N k j)) = 0
  simp only [mul_neg, Finset.sum_neg_distrib]
  linear_combination -h

private theorem ten_embedded_End_etaSkew (B : Point →ₗ[ℂ] Point)
    (hB : ∀ i j : Index,
      (∑ e : Index, B (Pi.single i (1 : ℂ)) e * metric e j) +
        (∑ e : Index, B (Pi.single j (1 : ℂ)) e * metric i e) = 0) :
    EtaSkewR (R := RecordPolynomial)
      (Matrix.of (fun e c => (MvPolynomial.C (B (Pi.single c (1 : ℂ)) e) : RecordPolynomial))) := by
  intro i j
  change (∑ e : Index, MvPolynomial.C (metric e j) *
      MvPolynomial.C (B (Pi.single i (1 : ℂ)) e)) +
    (∑ e : Index, MvPolynomial.C (metric i e) *
      MvPolynomial.C (B (Pi.single j (1 : ℂ)) e)) = 0
  simpa only [map_add, map_sum, map_mul, map_zero, mul_comm] using
    congrArg (MvPolynomial.C : ℂ → RecordPolynomial) (hB i j)

private theorem ten_commutator_matrix (N M : Matrix Index Index ℂ) :
    LinearMap.toMatrix' ((Matrix.toLin' N).comp (Matrix.toLin' M) -
      (Matrix.toLin' M).comp (Matrix.toLin' N)) = matrixCommutator N M := by
  apply (Matrix.toLin' : Matrix Index Index ℂ ≃ₗ[ℂ] (Point →ₗ[ℂ] Point)).injective
  simp only [Matrix.toLin'_toMatrix', matrixCommutator, map_sub, Matrix.toLin'_mul]

private theorem ten_lifted_commutator (N M : Matrix Index Index ℂ) :
    matrixCommutator
      (Matrix.of (fun e c => (MvPolynomial.C (N e c) : RecordPolynomial)))
      (Matrix.of (fun e c => (MvPolynomial.C (M e c) : RecordPolynomial))) =
      Matrix.of (fun e c => (MvPolynomial.C (((Matrix.toLin' N).comp (Matrix.toLin' M) -
        (Matrix.toLin' M).comp (Matrix.toLin' N)) (Pi.single c (1 : ℂ)) e) : RecordPolynomial)) := by
  apply Matrix.ext
  intro e c
  have hc : ((Matrix.toLin' N).comp (Matrix.toLin' M) -
      (Matrix.toLin' M).comp (Matrix.toLin' N)) (Pi.single c (1 : ℂ)) e =
        matrixCommutator N M e c := by
    simpa only [LinearMap.toMatrix'_apply] using
      congrArg (fun A : Matrix Index Index ℂ => A e c) (ten_commutator_matrix N M)
  change (∑ k : Index, (MvPolynomial.C (N e k) : RecordPolynomial) * MvPolynomial.C (M k c)) -
    (∑ k : Index, (MvPolynomial.C (M e k) : RecordPolynomial) * MvPolynomial.C (N k c)) =
      MvPolynomial.C (((Matrix.toLin' N).comp (Matrix.toLin' M) -
        (Matrix.toLin' M).comp (Matrix.toLin' N)) (Pi.single c (1 : ℂ)) e)
  rw [hc]
  change (∑ k : Index, (MvPolynomial.C (N e k) : RecordPolynomial) * MvPolynomial.C (M k c)) -
    (∑ k : Index, (MvPolynomial.C (M e k) : RecordPolynomial) * MvPolynomial.C (N k c)) =
      MvPolynomial.C ((∑ k : Index, N e k * M k c) - (∑ k : Index, M e k * N k c))
  simp only [map_sub, map_sum, map_mul]

private theorem ten_inner_HH (a b : Index) :
    EtaSkewR (dataBracket actualT
      (complexEmbedding (fourHorizontal a)) (complexEmbedding (fourHorizontal b))).2 := by
  have hm : (dataBracket actualT (complexEmbedding (fourHorizontal a))
      (complexEmbedding (fourHorizontal b))).2 = -actualT a b := by
    classical
    simp [fourHorizontal, dataBracket, complexEmbedding, horizontal,
      matrixCommutator, tableCurvature, Pi.single_apply]
  rw [hm]
  exact ten_eta_neg _ (fullCurvatureMatrix_basis_etaSkewR a b)

private theorem ten_embedding_horizontal (v : Point) :
    complexEmbedding (R := RecordPolynomial) (horizontal v) =
      horizontal (fun i : Index => (MvPolynomial.C (v i) : RecordPolynomial)) := by
  apply Prod.ext
  · funext i
    change algebraMap ℂ RecordPolynomial (v i) = (MvPolynomial.C (v i) : RecordPolynomial)
    rfl
  · apply Matrix.ext
    intro e c
    change algebraMap ℂ RecordPolynomial (0 : ℂ) = (0 : RecordPolynomial)
    exact map_zero _

private theorem ten_embedding_vertical (N : Matrix Index Index ℂ) :
    complexEmbedding (R := RecordPolynomial) (vertical N) =
      vertical (Matrix.of (fun i j => (MvPolynomial.C (N i j) : RecordPolynomial))) := by
  apply Prod.ext
  · funext i
    change algebraMap ℂ RecordPolynomial (0 : ℂ) = (0 : RecordPolynomial)
    exact map_zero _
  · apply Matrix.ext
    intro e c
    change algebraMap ℂ RecordPolynomial (N e c) = (MvPolynomial.C (N e c) : RecordPolynomial)
    rfl

private theorem ten_inner_mixed (N : Matrix Index Index ℂ) (v : Point) :
    EtaSkewR (dataBracket actualT (complexEmbedding (horizontal v))
      (complexEmbedding (vertical N))).2 ∧
    EtaSkewR (dataBracket actualT (complexEmbedding (vertical N))
      (complexEmbedding (horizontal v))).2 := by
  simp only [ten_embedding_horizontal, ten_embedding_vertical]
  constructor
  · change EtaSkewR (matrixCommutator (0 : Matrix Index Index RecordPolynomial)
        (Matrix.of (fun i j => (MvPolynomial.C (N i j) : RecordPolynomial))) -
      tableCurvature actualT (fun i : Index => (MvPolynomial.C (v i) : RecordPolynomial)) 0)
    simpa [matrixCommutator, tableCurvature] using ten_eta_zero
  · change EtaSkewR (matrixCommutator
        (Matrix.of (fun i j => (MvPolynomial.C (N i j) : RecordPolynomial)))
        (0 : Matrix Index Index RecordPolynomial) -
      tableCurvature actualT 0 (fun i : Index => (MvPolynomial.C (v i) : RecordPolynomial)))
    simpa [matrixCommutator, tableCurvature] using ten_eta_zero

private theorem ten_inner_VV (s t : Fin 3 ⊕ Fin 3) :
    EtaSkewR (dataBracket actualT
      (complexEmbedding (sixVertical s)) (complexEmbedding (sixVertical t))).2 := by
  change EtaSkewR (dataBracket actualT
    (complexEmbedding (vertical (etaBasisR (R := ℂ) s)))
    (complexEmbedding (vertical (etaBasisR (R := ℂ) t)))).2
  simp only [ten_embedding_vertical]
  change EtaSkewR (matrixCommutator
      (Matrix.of (fun e c => (MvPolynomial.C (etaBasisR (R := ℂ) s e c) : RecordPolynomial)))
      (Matrix.of (fun e c => (MvPolynomial.C (etaBasisR (R := ℂ) t e c) : RecordPolynomial))) -
    tableCurvature actualT (0 : Index → RecordPolynomial) 0)
  have hz : tableCurvature actualT (0 : Index → RecordPolynomial) 0 = 0 := by
    simp [tableCurvature]
  rw [hz, sub_zero, ten_lifted_commutator]
  exact ten_embedded_End_etaSkew _
    (etaSkew_commutator (Matrix.toLin' (etaBasisR (R := ℂ) s))
      (Matrix.toLin' (etaBasisR (R := ℂ) t))
      (tenBasis_vertical_hSkew s) (tenBasis_vertical_hSkew t))

theorem inner_tenBasis_etaSkewR (i j : Fin 10) :
    EtaSkewR (dataBracket actualT (complexEmbedding (tenBasis i))
      (complexEmbedding (tenBasis j))).2 := by
  obtain ⟨x, rfl⟩ := tenSlotEquiv.surjective i
  obtain ⟨y, rfl⟩ := tenSlotEquiv.surjective j
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      simpa only [tenBasis_horizontal] using (ten_inner_HH a b)
    | inr s =>
      simpa only [tenBasis_horizontal, tenBasis_vertical] using
        (ten_inner_mixed (etaBasisR (R := ℂ) s) (Pi.single a (1 : ℂ))).1
  | inr s =>
    cases y with
    | inl a =>
      simpa only [tenBasis_horizontal, tenBasis_vertical] using
        (ten_inner_mixed (etaBasisR (R := ℂ) s) (Pi.single a (1 : ℂ))).2
    | inr t =>
      simpa only [tenBasis_vertical] using (ten_inner_VV s t)

end ProjectiveTwistorEinsteinGerms.OriginalActualDataJacobiR1

end


noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalActualCoefficientJacobiR1

open FixedTangent FiniteCurvature
open OriginalIndexSpinTenCoefficientBasisR1
open OriginalRecordTenCoordinateDerivationR1 OriginalRecordTenCoordinateRoundtripR1
open OriginalTenBasisScalarExtensionR1 OriginalConstantBasisDataJacobiR1
open OriginalDataBracketBilinearityR1 OriginalActualDataJacobiR1
open scoped BigOperators

def actualCoefficient (i j k : Fin 10) : RecordPolynomial :=
  ambientCoordinatesLinearR
    (dataBracket actualT (complexEmbedding (tenBasis i))
      (complexEmbedding (tenBasis j))) k

private theorem inner_expansion (i j : Fin 10) :
    dataBracket actualT (complexEmbedding (tenBasis i))
        (complexEmbedding (tenBasis j)) =
      ∑ q : Fin 10, actualCoefficient i j q • complexEmbedding (tenBasis q) := by
  let p : CoefficientData RecordPolynomial :=
    dataBracket actualT (complexEmbedding (tenBasis i))
      (complexEmbedding (tenBasis j))
  have hs : p = ∑ q : Fin 10,
      actualCoefficient i j q • tenBasisR (R := RecordPolynomial) q :=
    ten_span p.1 p.2 (inner_tenBasis_etaSkewR i j)
  calc
    _ = ∑ q : Fin 10,
        actualCoefficient i j q • tenBasisR (R := RecordPolynomial) q := hs
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _hq
      rw [tenBasisR_algebraMap]
      rfl

private theorem outer_coordinates (n l m k : Fin 10) :
    ambientCoordinatesLinearR
        (dataBracket actualT (complexEmbedding (tenBasis n))
          (dataBracket actualT (complexEmbedding (tenBasis l))
            (complexEmbedding (tenBasis m)))) k =
      ∑ q : Fin 10, actualCoefficient l m q * actualCoefficient n q k := by
  rw [inner_expansion l m, dataBracket_sum_right]
  simp only [dataBracket_smul_right, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, actualCoefficient]

private theorem derivative_coordinates (n l m k : Fin 10) :
    ambientCoordinatesLinearR
        (entrywiseDerivation (actualrho (tenBasis n))
          (dataBracket actualT (complexEmbedding (tenBasis l))
            (complexEmbedding (tenBasis m)))) k =
      (actualrho (tenBasis n)) (actualCoefficient l m k) :=
  (coordinate_derivation_commutes (actualrho (tenBasis n))
    (dataBracket actualT (complexEmbedding (tenBasis l))
      (complexEmbedding (tenBasis m))) k).symm

theorem paper_coefficient_Jacobi (n l m k : Fin 10) :
    (actualrho (tenBasis n)) (actualCoefficient l m k) +
      (actualrho (tenBasis l)) (actualCoefficient m n k) +
      (actualrho (tenBasis m)) (actualCoefficient n l k) +
      ∑ q : Fin 10,
        (actualCoefficient l m q * actualCoefficient n q k +
          actualCoefficient m n q * actualCoefficient l q k +
          actualCoefficient n l q * actualCoefficient m q k) = 0 := by
  have h := congrArg
    (fun p : CoefficientData RecordPolynomial => ambientCoordinatesLinearR p k)
    (dataJacobi_tenBasis n l m)
  simp only [dataJacobi, dataJacobiTerm, map_add, map_zero,
    Pi.add_apply, Pi.zero_apply] at h
  rw [outer_coordinates n l m k, derivative_coordinates n l m k,
    outer_coordinates l m n k, derivative_coordinates l m n k,
    outer_coordinates m n l k, derivative_coordinates m n l k] at h
  simp only [Finset.sum_add_distrib]
  calc
    _ = ((∑ q : Fin 10, actualCoefficient l m q * actualCoefficient n q k) +
          (actualrho (tenBasis n)) (actualCoefficient l m k)) +
        ((∑ q : Fin 10, actualCoefficient m n q * actualCoefficient l q k) +
          (actualrho (tenBasis l)) (actualCoefficient m n k)) +
        ((∑ q : Fin 10, actualCoefficient n l q * actualCoefficient m q k) +
          (actualrho (tenBasis m)) (actualCoefficient n l k)) := by abel
    _ = 0 := h

end ProjectiveTwistorEinsteinGerms.OriginalActualCoefficientJacobiR1

end

end
