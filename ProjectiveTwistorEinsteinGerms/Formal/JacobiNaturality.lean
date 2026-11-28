module

public import ProjectiveTwistorEinsteinGerms.Formal.Jacobi

/-!
# Coefficient-ring naturality and finite input dependence

Formal differentiation and the actual Jacobi solution commute with coefficient
homomorphisms. In particular this applies to the concrete amplitude quotient
restrictions and residue maps. Each fixed solution coefficient depends only
on a finite coefficient prefix of the input matrix.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FormalJacobi

open scoped BigOperators

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
variable {ι : Type*} [Fintype ι]

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem derivative_map (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.derivative (PowerSeries.map φ f) =
      PowerSeries.map φ (PowerSeries.derivative f) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul,
    map_add, map_natCast, map_one]

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem map_isSolution (φ : R →+* S) (K : ι → ι → PowerSeries R)
    (v : ι → R) (f : ι → PowerSeries R) (h : IsSolution K v f) :
    IsSolution (fun i j => PowerSeries.map φ (K i j)) (fun i => φ (v i))
      (fun i => PowerSeries.map φ (f i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [PowerSeries.coeff_map, h.1 i, map_zero]
  · intro i
    simp only [PowerSeries.coeff_map, h.2.1 i]
  · intro i
    have heq := congrArg (PowerSeries.map φ) (h.2.2 i)
    simpa only [derivative_map, map_add, map_sum, map_mul, map_zero] using heq

theorem map_series (φ : R →+* S) (K : ι → ι → PowerSeries R) (v : ι → R) :
    (fun i => PowerSeries.map φ (series K v i)) =
      series (fun i j => PowerSeries.map φ (K i j)) (fun i => φ (v i)) :=
  isSolution_unique _ _ _ (map_isSolution φ K v _ (series_isSolution K v))

theorem map_coefficients (φ : R →+* S) (K : ι → ι → PowerSeries R)
    (v : ι → R) (n : ℕ) (i : ι) :
    φ (coefficients K v n i) =
      coefficients (fun i j => PowerSeries.map φ (K i j)) (fun i => φ (v i)) n i := by
  have h := congrArg (fun f : ι → PowerSeries S => PowerSeries.coeff n (f i))
    (map_series φ K v)
  simpa only [PowerSeries.coeff_map, series_coeff] using h

theorem amplitude_truncate_series {n m : ℕ} (h : n ≤ m)
    (K : ι → ι → PowerSeries (Amplitude.JetAlgebra m))
    (v : ι → Amplitude.JetAlgebra m) :
    (fun i => PowerSeries.map (Amplitude.truncate h).toRingHom (series K v i)) =
      series (fun i j => PowerSeries.map (Amplitude.truncate h).toRingHom (K i j))
        (fun i => Amplitude.truncate h (v i)) :=
  map_series (Amplitude.truncate h).toRingHom K v

theorem amplitude_residue_series (N : ℕ)
    (K : ι → ι → PowerSeries (Amplitude.JetAlgebra N))
    (v : ι → Amplitude.JetAlgebra N) :
    (fun i => PowerSeries.map (Amplitude.residue N).toRingHom (series K v i)) =
      series (fun i j => PowerSeries.map (Amplitude.residue N).toRingHom (K i j))
        (fun i => Amplitude.residue N (v i)) :=
  map_series (Amplitude.residue N).toRingHom K v

/-- A conservative finite prefix suffices; no optimality of this cutoff is claimed. -/
theorem coefficients_congr_prefix (K L : ι → ι → PowerSeries R) (v : ι → R)
    (n : ℕ) (hK : ∀ k < n, ∀ i j, PowerSeries.coeff k (K i j) =
      PowerSeries.coeff k (L i j)) : coefficients K v n = coefficients L v n := by
  revert hK
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hK
    cases n with
    | zero => simp only [coefficients]
    | succ n =>
      cases n with
      | zero =>
        change coefficients K v 1 = coefficients L v 1
        simp only [coefficients]
      | succ n =>
        funext i
        rw [coefficients_step, coefficients_step]
        apply congrArg (fun z : R => - (inverseDenominator R n * z))
        unfold convolution
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        have hc := ih (n - k) (by omega) (fun q hq a b => hK q (by omega) a b)
        rw [hK k (by omega) i j, congrFun hc j]

end ProjectiveTwistorEinsteinGerms.FormalJacobi
