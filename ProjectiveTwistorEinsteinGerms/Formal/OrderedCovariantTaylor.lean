module

public import ProjectiveTwistorEinsteinGerms.Formal.OrderedCovariantJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOrderedCovariantTaylor

open FixedTangent FormalNormalMetric FormalParallelTensor FormalRadialParallel
open FormalOrderedTensorSlots FormalOrderedCovariantJets
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def initialAssignment (w : Fin 4 → Index) : Slots 0 → Index :=
  Sum.elim Fin.elim0 w

/-- Radial contraction is applied ONLY AFTER constructing all independent ordered jets. -/
def contraction (g : Metric R) (T : Tensor R 0) (r : ℕ)
    (w : Fin 4 → Index) : PowerSeries (Series R) :=
  ∑ v : Fin r → Index, PowerSeries.C (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
    parallelJet g T r (Sum.elim v w)

def jetContraction (g : Metric R) (T : Tensor R 0) (r : ℕ)
    (w : Fin 4 → Index) : Series R :=
  ∑ v : Fin r → Index, (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
    MvPowerSeries.C (MvPowerSeries.constantCoeff (jet g T r (Sum.elim v w)))

theorem contraction_zero (g : Metric R) (T : Tensor R 0) (w : Fin 4 → Index) :
    contraction g T 0 w = parallelJet g T 0 (initialAssignment w) := by
  unfold contraction
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → Index)]
  · simp only [Fin.prod_univ_zero,map_one,one_mul,initialAssignment]
  · intro v _ hv
    apply False.elim
    apply hv
    funext i
    exact Fin.elim0 i
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem contraction_derivative (g : Metric R) (hGeo : GeodesicNormal g)
    (T : Tensor R 0) (r : ℕ) (w : Fin 4 → Index) :
    PowerSeries.derivative (contraction g T r w) = contraction g T (r + 1) w := by
  have hd (v : Fin r → Index) :
      PowerSeries.derivative
        (PowerSeries.C (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
          parallelJet g T r (Sum.elim v w)) =
      PowerSeries.C (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
        ∑ a : Index, velocity a *
          parallelJet g T (r + 1) (cons a (Sum.elim v w)) := by
    rw [Derivation.leibniz,PowerSeries.derivative_C]
    simp only [smul_eq_mul,mul_zero,add_zero]
    rw [parallelJet_derivative g hGeo]
  unfold contraction
  rw [map_sum]
  simp_rw [hd]
  rw [sum_fin_functions_succ r]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,map_mul,
    Finset.mul_sum,cons_sum_elim,velocity]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Actual iterated time derivative, with no omitted derivative-slot correction. -/
theorem contraction_eq_iterate (g : Metric R) (hGeo : GeodesicNormal g)
    (T : Tensor R 0) (r : ℕ) (w : Fin 4 → Index) :
    contraction g T r w =
      PowerSeries.derivative^[r] (pullback g T (initialAssignment w)) := by
  induction r with
  | zero =>
      simpa only [Function.iterate_zero_apply,parallelJet,jet_zero] using
        (contraction_zero g T w)
  | succ r ih =>
      rw [Function.iterate_succ_apply',← ih]
      exact (contraction_derivative g hGeo T r w).symm

theorem contraction_initial (g : Metric R) (T : Tensor R 0) (r : ℕ)
    (w : Fin 4 → Index) :
    PowerSeries.constantCoeff (contraction g T r w) = jetContraction g T r w := by
  unfold contraction jetContraction
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul,PowerSeries.constantCoeff_C,parallelJet_initial]

/-- The original r! occurs exactly once. No averaging or further binomial factor. -/
theorem factorial_coeff (g : Metric R) (hGeo : GeodesicNormal g)
    (T : Tensor R 0) (r : ℕ) (w : Fin 4 → Index) :
    (r.factorial : Series R) * PowerSeries.coeff r (pullback g T (initialAssignment w)) =
      jetContraction g T r w := by
  calc
    _ = PowerSeries.constantCoeff
        (PowerSeries.derivative^[r] (pullback g T (initialAssignment w))) :=
      (PowerSeries.constantCoeff_iterate_derivative _ r).symm
    _ = PowerSeries.constantCoeff (contraction g T r w) := by
      rw [contraction_eq_iterate g hGeo]
    _ = _ := contraction_initial g T r w

/-- Factorials are complex integer units even when the parameter algebra has zero divisors. -/
def inverseFactorial (S : Type*) [CommRing S] [Algebra ℂ S] (r : ℕ) : S :=
  algebraMap ℂ S (((r.factorial : ℕ) : ℂ)⁻¹)

theorem factorial_inverse (S : Type*) [CommRing S] [Algebra ℂ S] (r : ℕ) :
    (r.factorial : S) * inverseFactorial S r = 1 := by
  have hn : ((r.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero r
  rw [inverseFactorial,← map_natCast (algebraMap ℂ S) r.factorial,
    ← map_mul,mul_inv_cancel₀ hn,map_one]

theorem inverse_factorial (S : Type*) [CommRing S] [Algebra ℂ S] (r : ℕ) :
    inverseFactorial S r * (r.factorial : S) = 1 := by
  rw [mul_comm,factorial_inverse]

theorem coeff_formula (g : Metric R) (hGeo : GeodesicNormal g)
    (T : Tensor R 0) (r : ℕ) (w : Fin 4 → Index) :
    PowerSeries.coeff r (pullback g T (initialAssignment w)) =
      inverseFactorial (Series R) r * jetContraction g T r w := by
  have h := congrArg (fun z : Series R => inverseFactorial (Series R) r * z)
    (factorial_coeff g hGeo T r w)
  simpa only [← mul_assoc,inverse_factorial,one_mul] using h

/-- Equality of the ORIGINAL complete ordered jets determines actual parallel pullbacks.
This is not an assumption of equality of a radial Jacobi operator. -/
theorem parallel_eq_of_ordered_jet_agreement (g h : Metric R)
    (hgGeo : GeodesicNormal g) (hhGeo : GeodesicNormal h) (T U : Tensor R 0)
    (hjet : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (jet g T r v) = MvPowerSeries.constantCoeff (jet h U r v))
    (w : Fin 4 → Index) :
    pullback g T (initialAssignment w) = pullback h U (initialAssignment w) := by
  apply PowerSeries.ext
  intro r
  rw [coeff_formula g hgGeo,coeff_formula h hhGeo]
  congr 1
  unfold jetContraction
  apply Finset.sum_congr rfl
  intro v _
  rw [hjet r]

/-- The full prescribed ORDERED data, with exactly the original radial r! normalization. -/
def prescribedSeries (C : (r : ℕ) → (Slots r → Index) → R)
    (w : Fin 4 → Index) : PowerSeries (Series R) :=
  PowerSeries.mk (fun r => inverseFactorial (Series R) r *
    ∑ v : Fin r → Index, (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
      MvPowerSeries.C (C r (Sum.elim v w)))

theorem prescribedSeries_coeff (C : (r : ℕ) → (Slots r → Index) → R)
    (w : Fin 4 → Index) (r : ℕ) :
    PowerSeries.coeff r (prescribedSeries C w) = inverseFactorial (Series R) r *
      ∑ v : Fin r → Index, (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
        MvPowerSeries.C (C r (Sum.elim v w)) := by
  simp only [prescribedSeries,PowerSeries.coeff_mk]

theorem pullback_eq_prescribedSeries (g : Metric R) (hGeo : GeodesicNormal g)
    (T : Tensor R 0) (C : (r : ℕ) → (Slots r → Index) → R)
    (hjet : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (jet g T r v) = C r v)
    (w : Fin 4 → Index) :
    pullback g T (initialAssignment w) = prescribedSeries C w := by
  apply PowerSeries.ext
  intro r
  rw [coeff_formula g hGeo,prescribedSeries_coeff]
  congr 1
  unfold jetContraction
  apply Finset.sum_congr rfl
  intro v _
  rw [hjet r]

/-- Actual FULL curvature, assuming only its prescribed complete original ordered jets. -/
theorem curvature_eq_prescribedSeries (g : Metric R) (hGeo : GeodesicNormal g)
    (C : (r : ℕ) → (Slots r → Index) → R)
    (hjet : ∀ (r : ℕ) (v : Slots r → Index),
      MvPowerSeries.constantCoeff (curvatureJet g r v) = C r v)
    (w : Fin 4 → Index) :
    pullback g (fullCurvature g) (initialAssignment w) = prescribedSeries C w :=
  pullback_eq_prescribedSeries g hGeo (fullCurvature g) C hjet w

end ProjectiveTwistorEinsteinGerms.FormalOrderedCovariantTaylor
