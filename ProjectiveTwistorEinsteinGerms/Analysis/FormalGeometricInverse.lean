module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalGeometricInverse

open scoped BigOperators

/-- The formal inverse of 1-g,with constant unit one in an arbitrary coefficient ring. -/
def geometricInverse {S : Type*} [CommRing S] (g : PowerSeries S) : PowerSeries S :=
  PowerSeries.invOfUnit (1-g) (1 : Sˣ)

theorem geometricInverse_mul {S : Type*} [CommRing S] (g : PowerSeries S)
    (hg : PowerSeries.constantCoeff g = 0) : geometricInverse g*(1-g) = 1 := by
  exact PowerSeries.invOfUnit_mul (1-g) (1 : Sˣ) (by simp [hg])

theorem mul_geometricInverse {S : Type*} [CommRing S] (g : PowerSeries S)
    (hg : PowerSeries.constantCoeff g = 0) : (1-g)*geometricInverse g = 1 := by
  exact PowerSeries.mul_invOfUnit (1-g) (1 : Sˣ) (by simp [hg])

/-- Finite identity before any coefficient extraction;no topology or analytic smallness. -/
theorem geometricInverse_finite_identity {S : Type*} [CommRing S] (g : PowerSeries S)
    (hg : PowerSeries.constantCoeff g = 0) (N : ℕ) :
    geometricInverse g = (∑ n ∈ Finset.range N, g^n)+g^N*geometricInverse g := by
  calc
    _ = geometricInverse g*((∑ n ∈ Finset.range N, g^n)*(1-g)+g^N) := by
      rw [geom_sum_mul_neg]
      ring
    _ = (∑ n ∈ Finset.range N, g^n)*(geometricInverse g*(1-g))+g^N*geometricInverse g := by ring
    _ = _ := by rw [geometricInverse_mul g hg,mul_one]

theorem weighted_power_tail_coeff_zero {S : Type*} [CommRing S]
    (C g H : PowerSeries S) (hg : PowerSeries.constantCoeff g = 0) (N r : ℕ) (hr : r < N) :
    PowerSeries.coeff r (C*g^N*H) = 0 := by
  obtain ⟨q,hq⟩ := PowerSeries.X_dvd_iff.mpr hg
  have hd : (PowerSeries.X : PowerSeries S)^N ∣ C*g^N*H := by
    refine ⟨C*q^N*H,?_⟩
    rw [hq,mul_pow]
    ring
  exact (PowerSeries.X_pow_dvd_iff.mp hd) r hr

/-- Every coefficient uses ONLY finitely many powers,also after an arbitrary numerator. -/
theorem coeff_weighted_geometricInverse {S : Type*} [CommRing S]
    (C g : PowerSeries S) (hg : PowerSeries.constantCoeff g = 0) (r : ℕ) :
    PowerSeries.coeff r (C*geometricInverse g) =
      ∑ n ∈ Finset.range (r+1), PowerSeries.coeff r (C*g^n) := by
  have hC : C*geometricInverse g =
      (∑ n ∈ Finset.range (r+1), C*g^n)+C*g^(r+1)*geometricInverse g := by
    calc
      _ = C*((∑ n ∈ Finset.range (r+1), g^n)+g^(r+1)*geometricInverse g) :=
        congrArg (fun W => C*W) (geometricInverse_finite_identity g hg (r+1))
      _ = _ := by rw [mul_add,Finset.mul_sum]; ring
  rw [hC,map_add,map_sum,
    weighted_power_tail_coeff_zero C g (geometricInverse g) hg (r+1) r (Nat.lt_succ_self r),add_zero]

theorem coeff_geometricInverse {S : Type*} [CommRing S]
    (g : PowerSeries S) (hg : PowerSeries.constantCoeff g = 0) (r : ℕ) :
    PowerSeries.coeff r (geometricInverse g) =
      ∑ n ∈ Finset.range (r+1), PowerSeries.coeff r (g^n) := by
  simpa only [one_mul] using coeff_weighted_geometricInverse (1 : PowerSeries S) g hg r

end ProjectiveTwistorEinsteinGerms.FormalGeometricInverse
end
