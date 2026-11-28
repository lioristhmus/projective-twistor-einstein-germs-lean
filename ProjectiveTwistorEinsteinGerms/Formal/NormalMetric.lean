module

public import ProjectiveTwistorEinsteinGerms.Formal.TangentMetric
public import Mathlib.RingTheory.MvPowerSeries.Derivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalNormalMetric

open FixedTangent
open scoped BigOperators

abbrev Series (R : Type*) := MvPowerSeries Index R
abbrev Metric (R : Type*) := Matrix Index Index (Series R)

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def eta (i j : Index) : Series R := MvPowerSeries.C (metricOver R i j)

def fixedLinear (i : Index) : Series R := ∑ j : Index, eta i j * MvPowerSeries.X j

def IsMarkedMetric (g : Metric R) : Prop :=
  (∀ i j, g i j = g j i) ∧
  (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R

/-- The literal Gauss identities. Their equivalence to geodesic normal form
is a separate theorem,not silently included in this definition. -/
def GaussNormal (g : Metric R) : Prop :=
  ∀ i, ∑ j : Index, g i j * MvPowerSeries.X j = fixedLinear i

theorem eta_symmetric (i j : Index) : eta (R := R) i j = eta j i := by
  unfold eta
  rw [metricOver_symmetric R i j]

def inverse (g : Metric R) : Metric R := g⁻¹

theorem determinant_isUnit (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R) :
    IsUnit g.det := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [RingHom.map_det,h0]
  exact metricOver_isUnit_det R

theorem metric_mul_inverse (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R) :
    g * inverse g = 1 := Matrix.mul_nonsing_inv g (determinant_isUnit g h0)

theorem inverse_mul_metric (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R) :
    inverse g * g = 1 := Matrix.nonsing_inv_mul g (determinant_isUnit g h0)

theorem inverse_unique (g B : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hB : B*g = 1) : B = inverse g := left_inv_eq_right_inv hB (metric_mul_inverse g h0)

theorem inverse_constantCoeff (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R) :
    (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix (inverse g) = metricInverseOver R := by
  have h := congrArg (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix (inverse_mul_metric g h0)
  rw [map_mul,map_one,h0] at h
  exact left_inv_eq_right_inv h (metricOver_mul_inverse R)

def half : Series R := MvPowerSeries.C (algebraMap ℂ R (1/2))

theorem half_add : half (R := R)+half = 1 := by
  unfold half
  rw [← map_add,← map_add]
  norm_num

/-- The actual usual lowered Levi-Civita formula over a complex coefficient
algebra. No inverse or connection witness is an input field. -/
def christoffelLower (g : Metric R) (i j k : Index) : Series R :=
  half * (MvPowerSeries.pderiv j (g i k)+MvPowerSeries.pderiv k (g i j)-
    MvPowerSeries.pderiv i (g j k))

def christoffel (g : Metric R) (i j k : Index) : Series R :=
  ∑ a : Index, inverse g i a * christoffelLower g a j k

theorem christoffelLower_symmetric (g : Metric R) (hs : ∀ i j, g i j = g j i) (i j k : Index) :
    christoffelLower g i j k = christoffelLower g i k j := by
  unfold christoffelLower
  rw [hs k j]
  ring

theorem christoffel_symmetric (g : Metric R) (hs : ∀ i j, g i j = g j i) (i j k : Index) :
    christoffel g i j k = christoffel g i k j := by
  apply Finset.sum_congr rfl
  intro a _
  rw [christoffelLower_symmetric g hs a j k]

theorem lowered_metric_compatibility (g : Metric R) (hs : ∀ i j, g i j = g j i) (i j k : Index) :
    christoffelLower g i j k+christoffelLower g k j i = MvPowerSeries.pderiv j (g i k) := by
  unfold christoffelLower
  rw [hs k i,hs k j,hs j i]
  calc
    _ = (half+half)*MvPowerSeries.pderiv j (g i k) := by ring
    _ = _ := by rw [half_add,one_mul]

theorem lower_christoffel (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (i j k : Index) :
    ∑ a : Index, g i a * christoffel g a j k = christoffelLower g i j k := by
  calc
    _ = ∑ b : Index, (∑ a : Index, g i a*inverse g a b)*christoffelLower g b j k := by
      simp only [christoffel,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ b : Index, (1 : Metric R) i b * christoffelLower g b j k := by
      apply Finset.sum_congr rfl
      intro b _
      have h := congrArg (fun M : Metric R => M i b) (metric_mul_inverse g h0)
      change (∑ a : Index, g i a*inverse g a b) = (1 : Metric R) i b at h
      exact congrArg (fun x : Series R => x*christoffelLower g b j k) h
    _ = _ := by simp [Matrix.one_apply]

theorem metric_compatibility (g : Metric R) (hg : IsMarkedMetric g) (i j k : Index) :
    MvPowerSeries.pderiv j (g i k) =
      ∑ a : Index, (g i a*christoffel g a j k+g k a*christoffel g a j i) := by
  rw [Finset.sum_add_distrib,lower_christoffel g hg.2,lower_christoffel g hg.2]
  exact (lowered_metric_compatibility g hg.1 i j k).symm

def quadraticContract (A : Index → Index → Series R) : Series R :=
  ∑ j : Index, ∑ k : Index, A j k * MvPowerSeries.X j * MvPowerSeries.X k

section FiniteContractions
omit [Algebra ℂ R]

private theorem contract_add (A B : Index → Index → Series R) :
    quadraticContract (fun j k => A j k+B j k) = quadraticContract A+quadraticContract B := by
  simp only [quadraticContract,add_mul,Finset.sum_add_distrib]

private theorem contract_sub (A B : Index → Index → Series R) :
    quadraticContract (fun j k => A j k-B j k) = quadraticContract A-quadraticContract B := by
  simp only [quadraticContract,sub_mul,Finset.sum_sub_distrib]

private theorem contract_scale (c : Series R) (A : Index → Index → Series R) :
    quadraticContract (fun j k => c*A j k) = c*quadraticContract A := by
  simp only [quadraticContract,mul_assoc,Finset.mul_sum]

private theorem contract_swap (A : Index → Index → Series R) :
    quadraticContract (fun j k => A k j) = quadraticContract A := by
  unfold quadraticContract
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem contract_sum (A : Index → Index → Index → Series R) :
    quadraticContract (fun j k => ∑ a : Index, A a j k) =
      ∑ a : Index, quadraticContract (A a) := by
  simp only [quadraticContract,Finset.sum_mul]
  calc
    _ = ∑ j : Index, ∑ a : Index, ∑ k : Index,
        A a j k*MvPowerSeries.X j*MvPowerSeries.X k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem derivative_linear_contract (A : Index → Series R) (j : Index) :
    MvPowerSeries.pderiv j (∑ k : Index, A k*MvPowerSeries.X k) =
      (∑ k : Index, MvPowerSeries.pderiv j (A k)*MvPowerSeries.X k)+A j := by
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,MvPowerSeries.pderiv_X,Finset.sum_add_distrib]
  simpa [Pi.single_apply,mul_comm] using
    add_comm (A j) (∑ k : Index, MvPowerSeries.X k * MvPowerSeries.pderiv j (A k))

end FiniteContractions

theorem derivative_gauss (g : Metric R) (hG : GaussNormal g) (i j : Index) :
    ∑ k : Index, MvPowerSeries.pderiv j (g i k)*MvPowerSeries.X k = eta i j-g i j := by
  have h := congrArg (MvPowerSeries.pderiv j) (hG i)
  change MvPowerSeries.pderiv j (∑ k : Index, g i k*MvPowerSeries.X k) =
    MvPowerSeries.pderiv j (∑ k : Index, eta i k*MvPowerSeries.X k) at h
  rw [derivative_linear_contract,derivative_linear_contract] at h
  simp only [eta,MvPowerSeries.pderiv_C,zero_mul,Finset.sum_const_zero,zero_add] at h
  exact eq_sub_iff_add_eq.mpr h

theorem gauss_radial_first (g : Metric R) (hG : GaussNormal g) (i : Index) :
    quadraticContract (fun j k => MvPowerSeries.pderiv j (g i k)) = 0 := by
  calc
    _ = ∑ j : Index, (∑ k : Index, MvPowerSeries.pderiv j (g i k)*MvPowerSeries.X k)*
        MvPowerSeries.X j := by
      simp only [quadraticContract,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j : Index, (eta i j-g i j)*MvPowerSeries.X j := by simp only [derivative_gauss g hG]
    _ = fixedLinear i-(∑ j : Index, g i j*MvPowerSeries.X j) := by
      simp only [fixedLinear,sub_mul,Finset.sum_sub_distrib]
    _ = 0 := by rw [hG i,sub_self]

theorem gauss_radial_other (g : Metric R) (hs : ∀ i j, g i j = g j i)
    (hG : GaussNormal g) (i : Index) :
    quadraticContract (fun j k => MvPowerSeries.pderiv i (g j k)) = 0 := by
  calc
    _ = ∑ j : Index, (∑ k : Index, MvPowerSeries.pderiv i (g j k)*MvPowerSeries.X k)*
        MvPowerSeries.X j := by
      simp only [quadraticContract,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ j : Index, (eta j i-g j i)*MvPowerSeries.X j := by simp only [derivative_gauss g hG]
    _ = ∑ j : Index, (eta i j-g i j)*MvPowerSeries.X j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [eta_symmetric j i,hs j i]
    _ = 0 := by
      simp only [sub_mul,Finset.sum_sub_distrib]
      change fixedLinear i-(∑ j : Index, g i j*MvPowerSeries.X j) = 0
      rw [hG i,sub_self]

theorem gauss_lowered_radial (g : Metric R) (hs : ∀ i j, g i j = g j i)
    (hG : GaussNormal g) (i : Index) : quadraticContract (christoffelLower g i) = 0 := by
  change quadraticContract (fun j k => half*(MvPowerSeries.pderiv j (g i k)+
    MvPowerSeries.pderiv k (g i j)-MvPowerSeries.pderiv i (g j k))) = 0
  rw [contract_scale,contract_sub,contract_add,
    gauss_radial_first g hG i,contract_swap,gauss_radial_first g hG i,
    gauss_radial_other g hs hG i]
  simp only [zero_add,sub_zero,mul_zero]

def GeodesicNormal (g : Metric R) : Prop := ∀ i, quadraticContract (christoffel g i) = 0

/-- Arbitrary actual formal metrics,not only supplied-curvature Gram metrics.
The reverse GeodesicNormal→GaussNormal remains a separate necessary gate. -/
theorem gauss_geodesic (g : Metric R) (hs : ∀ i j, g i j = g j i) (hG : GaussNormal g) :
    GeodesicNormal g := by
  intro i
  change quadraticContract (fun j k => ∑ a : Index, inverse g i a*christoffelLower g a j k) = 0
  rw [contract_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [contract_scale,gauss_lowered_radial g hs hG a,mul_zero]

/-- SAME arbitrary marked g,actual two-sided inverse,torsion-free and
metric-compatible connection,and radial geodesics under its Gauss identities. -/
theorem marked_gauss_connection (g : Metric R) (hg : IsMarkedMetric g) (hG : GaussNormal g) :
    g*inverse g = 1 ∧ inverse g*g = 1 ∧
    (∀ i j k, christoffel g i j k = christoffel g i k j) ∧
    (∀ i j k, MvPowerSeries.pderiv j (g i k) =
      ∑ a : Index, (g i a*christoffel g a j k+g k a*christoffel g a j i)) ∧
    GeodesicNormal g :=
  ⟨metric_mul_inverse g hg.2,inverse_mul_metric g hg.2,christoffel_symmetric g hg.1,
    metric_compatibility g hg,gauss_geodesic g hg.1 hG⟩

end ProjectiveTwistorEinsteinGerms.FormalNormalMetric
