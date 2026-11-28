module

public import ProjectiveTwistorEinsteinGerms.Formal.ActualJacobiRecovery
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiNaturality

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalFiniteJacobiGram

open FixedTangent FormalNormalMetric FormalParallelTransport
open FormalActualVariationGram FormalActualJacobiRecovery
open scoped BigOperators Matrix

section TimePrefix

variable {ι S : Type*} [Fintype ι] [CommRing S] [Algebra ℂ S]

/-- A finite K prefix suffices for TWO extra initialized Jacobi coefficients. -/
theorem coefficients_congr_time_prefix (K L : ι → ι → PowerSeries S) (v : ι → S)
    (N : ℕ) (hKL : ∀ k ≤ N, ∀ i j, PowerSeries.coeff k (K i j) = PowerSeries.coeff k (L i j))
    (n : ℕ) (hn : n ≤ N + 2) :
    FormalJacobi.coefficients K v n = FormalJacobi.coefficients L v n := by
  cases n with
  | zero => simp only [FormalJacobi.coefficients]
  | succ n =>
      cases n with
      | zero =>
          change FormalJacobi.coefficients K v 1 = FormalJacobi.coefficients L v 1
          simp only [FormalJacobi.coefficients]
      | succ m =>
          funext i
          rw [FormalJacobi.coefficients_step,FormalJacobi.coefficients_step]
          apply congrArg (fun z : S => -(FormalJacobi.inverseDenominator S m * z))
          unfold FormalJacobi.convolution
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k hk
          have hk' := Finset.mem_range.mp hk
          have hc := FormalJacobi.coefficients_congr_prefix K L v (m - k)
            (fun q hq a b => hKL q (by omega) a b)
          rw [hKL k (by omega) i j,congrFun hc j]

theorem series_coeff_time_prefix (K L : ι → ι → PowerSeries S) (v : ι → S)
    (N : ℕ) (hKL : ∀ k ≤ N, ∀ i j, PowerSeries.coeff k (K i j) = PowerSeries.coeff k (L i j))
    (n : ℕ) (hn : n ≤ N + 2) (i : ι) :
    PowerSeries.coeff n (FormalJacobi.series K v i) =
      PowerSeries.coeff n (FormalJacobi.series L v i) := by
  rw [FormalJacobi.series_coeff,FormalJacobi.series_coeff]
  exact congrFun (coefficients_congr_time_prefix K L v N hKL n hn) i

end TimePrefix

section SpatialPrefix

variable {R : Type*} [CommRing R]

theorem coeff_mul_congr_degree (f f' g g' : Series R) (N : ℕ)
    (hf : ∀ d : Index →₀ ℕ, d.degree ≤ N → MvPowerSeries.coeff d f = MvPowerSeries.coeff d f')
    (hg : ∀ d : Index →₀ ℕ, d.degree ≤ N → MvPowerSeries.coeff d g = MvPowerSeries.coeff d g')
    (d : Index →₀ ℕ) (hd : d.degree ≤ N) :
    MvPowerSeries.coeff d (f * g) = MvPowerSeries.coeff d (f' * g') := by
  rw [MvPowerSeries.coeff_mul,MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he : p.1.degree + p.2.degree = d.degree := by
    simpa only [map_add] using congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
  rw [hf p.1 (by omega),hg p.2 (by omega)]

theorem coeff_matrix_mul_congr_degree (A A' B B' : Metric R) (N : ℕ)
    (hA : ∀ d : Index →₀ ℕ, d.degree ≤ N → ∀ i j,
      MvPowerSeries.coeff d (A i j) = MvPowerSeries.coeff d (A' i j))
    (hB : ∀ d : Index →₀ ℕ, d.degree ≤ N → ∀ i j,
      MvPowerSeries.coeff d (B i j) = MvPowerSeries.coeff d (B' i j))
    (d : Index →₀ ℕ) (hd : d.degree ≤ N) (i j : Index) :
    MvPowerSeries.coeff d ((A * B) i j) = MvPowerSeries.coeff d ((A' * B') i j) := by
  change MvPowerSeries.coeff d (∑ k : Index, A i k * B k j) =
    MvPowerSeries.coeff d (∑ k : Index, A' i k * B' k j)
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact coeff_mul_congr_degree (A i k) (A' i k) (B k j) (B' k j) N
    (fun e he => hA e he i k) (fun e he => hB e he k j) d hd

end SpatialPrefix

section RecoveryPrefix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem recurrenceReadout_prefix (K L : TimeMatrix R) (N : ℕ)
    (hKL : ∀ k ≤ N, ∀ i j, PowerSeries.coeff k (K i j) = PowerSeries.coeff k (L i j))
    (d : Index →₀ ℕ) (hd : d.degree ≤ N + 1) (i j : Index) :
    MvPowerSeries.coeff d (recurrenceReadout K i j) =
      MvPowerSeries.coeff d (recurrenceReadout L i j) := by
  have h := series_coeff_time_prefix (S := Series R) (fun a b => K a b) (fun a b => L a b)
    (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) N hKL (d.degree + 1) (by omega) i
  exact (recurrenceReadout_coeff K i j d).trans
    ((congrArg (MvPowerSeries.coeff d) h).trans (recurrenceReadout_coeff L i j d).symm)

/-- SAME original tangent Gram, using only the finite coefficient prefix. -/
theorem recurrenceGram_prefix (K L : TimeMatrix R) (N : ℕ)
    (hKL : ∀ k ≤ N, ∀ i j, PowerSeries.coeff k (K i j) = PowerSeries.coeff k (L i j))
    (d : Index →₀ ℕ) (hd : d.degree ≤ N) (i j : Index) :
    MvPowerSeries.coeff d (recurrenceGram K i j) =
      MvPowerSeries.coeff d (recurrenceGram L i j) := by
  let A : Metric R := recurrenceReadout K
  let A' : Metric R := recurrenceReadout L
  have hA : ∀ e : Index →₀ ℕ, e.degree ≤ N → ∀ a b,
      MvPowerSeries.coeff e (A a b) = MvPowerSeries.coeff e (A' a b) := by
    intro e he a b
    exact recurrenceReadout_prefix K L N hKL e (by omega) a b
  have hAT : ∀ e : Index →₀ ℕ, e.degree ≤ N → ∀ a b,
      MvPowerSeries.coeff e (A.transpose a b) =
        MvPowerSeries.coeff e (A'.transpose a b) := fun e he a b => hA e he b a
  have hE : ∀ e : Index →₀ ℕ, e.degree ≤ N → ∀ a b,
      MvPowerSeries.coeff e (tangentMatrix (R := R) a b) =
        MvPowerSeries.coeff e (tangentMatrix (R := R) a b) := fun _ _ _ _ => rfl
  have hleft := coeff_matrix_mul_congr_degree A.transpose A'.transpose tangentMatrix tangentMatrix
    N hAT hE
  exact coeff_matrix_mul_congr_degree (A.transpose * tangentMatrix) (A'.transpose * tangentMatrix)
    A A' N hleft hA d hd i j

end RecoveryPrefix

end ProjectiveTwistorEinsteinGerms.FormalFiniteJacobiGram
