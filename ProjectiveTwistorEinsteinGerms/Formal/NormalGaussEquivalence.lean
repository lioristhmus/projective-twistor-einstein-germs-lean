module

public import ProjectiveTwistorEinsteinGerms.Formal.Euler
public import Mathlib.RingTheory.MvPowerSeries.Order

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalNormalGauss

open FixedTangent FormalNormalMetric FormalEuler
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

section FiniteContractions
omit [Algebra ℂ R]

def quadraticLinear : (Index → Index → Series R) →ₗ[Series R] Series R where
  toFun := quadraticContract
  map_add' A B := by
    simp only [quadraticContract,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [quadraticContract,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply]

theorem quadraticLinear_apply (A : Index → Index → Series R) :
    quadraticLinear A = quadraticContract A := rfl

theorem quadratic_swap (A : Index → Index → Series R) :
    quadraticContract (fun j k => A k j) = quadraticContract A := by
  unfold quadraticContract
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem quadratic_rows (A : Index → Index → Series R) :
    (∑ j : Index, (∑ k : Index, A j k*MvPowerSeries.X k)*MvPowerSeries.X j) =
      quadraticContract A := by
  simp only [quadraticContract,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem euler_linear_contract (A : Index → Series R) :
    euler (∑ i : Index, A i*MvPowerSeries.X i) =
      (∑ i : Index, euler (A i)*MvPowerSeries.X i)+(∑ i : Index, A i*MvPowerSeries.X i) := by
  calc
    _ = (∑ i : Index, A i*MvPowerSeries.X i)+
        (∑ i : Index, MvPowerSeries.X i*euler (A i)) := by
      simp only [map_sum,Derivation.leibniz,smul_eq_mul,euler_X,Finset.sum_add_distrib]
    _ = _ := by
      rw [add_comm]
      apply congrArg (fun x : Series R => x+(∑ i : Index, A i*MvPowerSeries.X i))
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem quadratic_degree_two_zero (A : Index → Index → Series R)
    (h0 : ∀ i j, MvPowerSeries.constantCoeff (A i j) = 0)
    (d : Index →₀ ℕ) (hd : d.degree = 2) :
    MvPowerSeries.coeff d (quadraticContract A) = 0 := by
  simp only [quadraticContract,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have ha : (1 : ℕ∞) ≤ (A i j).order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (h0 i j)
  have hi : (1 : ℕ∞) ≤ (MvPowerSeries.X i : Series R).order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (MvPowerSeries.constantCoeff_X i)
  have hj : (1 : ℕ∞) ≤ (MvPowerSeries.X j : Series R).order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (MvPowerSeries.constantCoeff_X j)
  have h3 : (3 : ℕ∞) ≤ (A i j*MvPowerSeries.X i*MvPowerSeries.X j).order := by
    calc
      (3 : ℕ∞) = ((1 : ℕ∞)+1)+1 := by norm_num
      _ ≤ ((A i j).order+(MvPowerSeries.X i : Series R).order)+
          (MvPowerSeries.X j : Series R).order := add_le_add (add_le_add ha hi) hj
      _ ≤ (A i j*MvPowerSeries.X i).order+(MvPowerSeries.X j : Series R).order :=
        add_le_add MvPowerSeries.le_order_mul le_rfl
      _ ≤ _ := MvPowerSeries.le_order_mul
  apply MvPowerSeries.coeff_of_lt_order
  exact (by rw [hd]; norm_num : (d.degree : ℕ∞) < 3).trans_le h3

end FiniteContractions

def deviation (g : Metric R) (i j : Index) : Series R := g i j-eta i j

def gaussResidual (g : Metric R) (i : Index) : Series R :=
  ∑ j : Index, deviation g i j*MvPowerSeries.X j

def quadraticResidual (g : Metric R) : Series R := quadraticContract (deviation g)

theorem deviation_symmetric (g : Metric R) (hs : ∀ i j, g i j = g j i) (i j : Index) :
    deviation g i j = deviation g j i := by
  unfold deviation
  rw [hs i j,eta_symmetric i j]

theorem residual_difference (g : Metric R) (i : Index) :
    gaussResidual g i = (∑ j : Index, g i j*MvPowerSeries.X j)-fixedLinear i := by
  simp only [gaussResidual,deviation,sub_mul,Finset.sum_sub_distrib,fixedLinear]

theorem residual_constant (g : Metric R) (i : Index) :
    MvPowerSeries.constantCoeff (gaussResidual g i) = 0 := by
  simp only [gaussResidual,map_sum,map_mul,MvPowerSeries.constantCoeff_X,mul_zero,Finset.sum_const_zero]

theorem deviation_constant (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R) (i j : Index) :
    MvPowerSeries.constantCoeff (deviation g i j) = 0 := by
  have h := congrArg (fun M : Matrix Index Index R => M i j) h0
  change MvPowerSeries.constantCoeff (g i j) = metricOver R i j at h
  simp only [deviation,map_sub,eta,MvPowerSeries.constantCoeff_C,h,sub_self]

theorem residual_derivative (g : Metric R) (i j : Index) :
    MvPowerSeries.pderiv j (gaussResidual g i) =
      (∑ k : Index, MvPowerSeries.pderiv j (g i k)*MvPowerSeries.X k)+deviation g i j := by
  rw [gaussResidual,derivative_linear_contract]
  simp only [deviation,map_sub,eta,MvPowerSeries.pderiv_C,sub_zero]

theorem quadratic_residual_sum (g : Metric R) :
    quadraticResidual g = ∑ i : Index, gaussResidual g i*MvPowerSeries.X i := by
  change quadraticContract (deviation g) = _
  exact (quadratic_rows (deviation g)).symm

theorem euler_residual (g : Metric R) (i : Index) :
    euler (gaussResidual g i) =
      quadraticContract (fun j k => MvPowerSeries.pderiv j (g i k))+gaussResidual g i := by
  rw [euler_apply]
  simp only [residual_derivative,mul_add,Finset.sum_add_distrib]
  have h1 : (∑ j : Index, MvPowerSeries.X j*
      (∑ k : Index, MvPowerSeries.pderiv j (g i k)*MvPowerSeries.X k)) =
      quadraticContract (fun j k => MvPowerSeries.pderiv j (g i k)) := by
    calc
      _ = ∑ j : Index, (∑ k : Index, MvPowerSeries.pderiv j (g i k)*MvPowerSeries.X k)*
          MvPowerSeries.X j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := quadratic_rows _
  have h2 : (∑ j : Index, MvPowerSeries.X j*deviation g i j) = gaussResidual g i := by
    unfold gaussResidual
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1,h2]

theorem residual_derivative_sum (g : Metric R) (hs : ∀ i j, g i j = g j i) (i : Index) :
    (∑ j : Index, MvPowerSeries.pderiv i (gaussResidual g j)*MvPowerSeries.X j) =
      quadraticContract (fun j k => MvPowerSeries.pderiv i (g j k))+gaussResidual g i := by
  simp only [residual_derivative,add_mul,Finset.sum_add_distrib]
  rw [quadratic_rows]
  apply congrArg (fun x : Series R =>
    quadraticContract (fun j k => MvPowerSeries.pderiv i (g j k))+x)
  unfold gaussResidual
  apply Finset.sum_congr rfl
  intro j _
  rw [deviation_symmetric g hs j i]

theorem derivative_quadratic_residual (g : Metric R) (hs : ∀ i j, g i j = g j i) (i : Index) :
    MvPowerSeries.pderiv i (quadraticResidual g) =
      quadraticContract (fun j k => MvPowerSeries.pderiv i (g j k))+
        (gaussResidual g i+gaussResidual g i) := by
  rw [quadratic_residual_sum,derivative_linear_contract,residual_derivative_sum g hs i]
  exact add_assoc _ _ _

theorem euler_quadratic_residual (g : Metric R) :
    euler (quadraticResidual g) =
      (∑ i : Index, euler (gaussResidual g i)*MvPowerSeries.X i)+quadraticResidual g := by
  simpa only [← quadratic_residual_sum g] using
    euler_linear_contract (fun i => gaussResidual g i)

theorem lowered_euler_residual (g : Metric R) (hs : ∀ i j, g i j = g j i) (i : Index) :
    quadraticContract (christoffelLower g i) =
      euler (gaussResidual g i)-half*MvPowerSeries.pderiv i (quadraticResidual g) := by
  change quadraticLinear ((half : Series R) •
    ((fun j k => MvPowerSeries.pderiv j (g i k))+
      (fun j k => MvPowerSeries.pderiv k (g i j))-
      (fun j k => MvPowerSeries.pderiv i (g j k)))) = _
  rw [map_smul,map_sub,map_add]
  change half*(quadraticContract (fun j k => MvPowerSeries.pderiv j (g i k))+
    quadraticContract (fun j k => MvPowerSeries.pderiv k (g i j))-
    quadraticContract (fun j k => MvPowerSeries.pderiv i (g j k))) = _
  rw [quadratic_swap (fun j k => MvPowerSeries.pderiv j (g i k)),
    euler_residual,derivative_quadratic_residual g hs i]
  linear_combination
    (quadraticContract (fun j k => MvPowerSeries.pderiv j (g i k))+gaussResidual g i) *
      (half_add (R := R))

/-- Lower the ACTUAL connection with its actual metric inverse before applying
the Euler identity;no lower-connection witness is supplied. -/
theorem geodesic_lowered (g : Metric R)
    (h0 : (MvPowerSeries.constantCoeff : Series R →+* R).mapMatrix g = metricOver R)
    (hG : GeodesicNormal g) (i : Index) : quadraticContract (christoffelLower g i) = 0 := by
  calc
    _ = quadraticLinear (∑ a : Index, g i a • christoffel g a) := by
      change quadraticContract (christoffelLower g i) =
        quadraticContract (∑ a : Index, g i a • christoffel g a)
      apply congrArg quadraticContract
      funext j k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact (lower_christoffel g h0 i j k).symm
    _ = ∑ a : Index, g i a*quadraticContract (christoffel g a) := by
      simp only [map_sum,map_smul,smul_eq_mul,quadraticLinear_apply]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [hG a,mul_zero]

theorem geodesic_residual_euler (g : Metric R) (hg : IsMarkedMetric g)
    (hG : GeodesicNormal g) (i : Index) :
    euler (gaussResidual g i) = half*MvPowerSeries.pderiv i (quadraticResidual g) := by
  apply sub_eq_zero.mp
  rw [← lowered_euler_residual g hg.1 i]
  exact geodesic_lowered g hg.2 hG i

theorem geodesic_quadratic_eigen (g : Metric R) (hg : IsMarkedMetric g)
    (hG : GeodesicNormal g) : euler (quadraticResidual g) = 2 • quadraticResidual g := by
  have h : euler (quadraticResidual g) = half*euler (quadraticResidual g)+quadraticResidual g := by
    calc
      _ = (∑ i : Index, euler (gaussResidual g i)*MvPowerSeries.X i)+quadraticResidual g :=
        euler_quadratic_residual g
      _ = (∑ i : Index, (half*MvPowerSeries.pderiv i (quadraticResidual g))*
          MvPowerSeries.X i)+quadraticResidual g := by
        simp only [geodesic_residual_euler g hg hG]
      _ = half*euler (quadraticResidual g)+quadraticResidual g := by
        rw [euler_apply]
        simp only [Finset.mul_sum,mul_assoc]
        apply congrArg (fun x : Series R => x+quadraticResidual g)
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [two_nsmul]
  linear_combination (2 : Series R)*h + euler (quadraticResidual g)*(half_add (R := R))

theorem geodesic_quadratic_zero (g : Metric R) (hg : IsMarkedMetric g)
    (hG : GeodesicNormal g) : quadraticResidual g = 0 := by
  apply eigen_zero (quadraticResidual g) 2 (geodesic_quadratic_eigen g hg hG)
  intro d hd
  exact quadratic_degree_two_zero (deviation g) (deviation_constant g hg.2) d hd

theorem geodesic_residual_zero (g : Metric R) (hg : IsMarkedMetric g)
    (hG : GeodesicNormal g) (i : Index) : gaussResidual g i = 0 := by
  apply euler_zero_constant_zero
  · rw [geodesic_residual_euler g hg hG i,geodesic_quadratic_zero g hg hG,map_zero,mul_zero]
  · exact residual_constant g i

/-- Original radial geodesic normal form IMPLIES Gauss,over every commutative
complex parameter algebra. No Gauss/solution/metric-reconstruction witness. -/
theorem geodesic_gauss (g : Metric R) (hg : IsMarkedMetric g) (hG : GeodesicNormal g) :
    GaussNormal g := by
  intro i
  apply sub_eq_zero.mp
  rw [← residual_difference]
  exact geodesic_residual_zero g hg hG i

theorem geodesic_iff_gauss (g : Metric R) (hg : IsMarkedMetric g) :
    GeodesicNormal g ↔ GaussNormal g :=
  ⟨geodesic_gauss g hg,gauss_geodesic g hg.1⟩

/-- The SAME arbitrary ORIGINAL marked geodesic-normal metric has actual inverse,
torsion-free metric-compatible Levi-Civita connection and PROVED Gauss identities. -/
theorem marked_geodesic_connection (g : Metric R) (hg : IsMarkedMetric g) (hG : GeodesicNormal g) :
    GaussNormal g ∧ g*inverse g = 1 ∧ inverse g*g = 1 ∧
    (∀ i j k, christoffel g i j k = christoffel g i k j) ∧
    (∀ i j k, MvPowerSeries.pderiv j (g i k) =
      ∑ a : Index, (g i a*christoffel g a j k+g k a*christoffel g a j i)) ∧
    GeodesicNormal g := by
  have hGauss := geodesic_gauss g hg hG
  exact ⟨hGauss,marked_gauss_connection g hg hGauss⟩

end ProjectiveTwistorEinsteinGerms.FormalNormalGauss
