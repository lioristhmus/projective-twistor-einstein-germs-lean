module

public import ProjectiveTwistorEinsteinGerms.Formal.SpatialParallelFrame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalRadialParallel

open FixedTangent FormalNormalMetric FormalRadialization FormalParallelTransport
open FormalParallelMetric FormalParallelHomogeneity FormalSpatialParallelFrame
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The actual initialized frame acting on a constant initial vector. -/
def applyInitial (g : Metric R) (v : Index → Series R) : Index → PowerSeries (Series R) :=
  transport g *ᵥ (fun i => PowerSeries.C (v i))

theorem applyInitial_initial (g : Metric R) (v : Index → Series R) (i : Index) :
    PowerSeries.coeff 0 (applyInitial g v i) = v i := by
  change PowerSeries.coeff 0 (∑ j : Index, transport g i j * PowerSeries.C (v j)) = v i
  rw [map_sum]
  calc
    _ = ∑ j : Index, (1 : Metric R) i j * v j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,PowerSeries.constantCoeff_C]
      have h := congrArg (fun M : Metric R => M i j) (transport_initial g)
      exact congrArg (fun z : Series R => z * v j) h
    _ = v i := congrFun (Matrix.one_mulVec v) i

theorem applyInitial_equation (g : Metric R) (v : Index → Series R) (i : Index) :
    PowerSeries.derivative (applyInitial g v i) +
      ∑ k : Index, connection g i k * applyInitial g v k = 0 := by
  have hd : PowerSeries.derivative (applyInitial g v i) =
      ∑ j : Index, PowerSeries.derivative (transport g i j) * PowerSeries.C (v j) := by
    change PowerSeries.derivative (∑ j : Index, transport g i j * PowerSeries.C (v j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Derivation.leibniz,PowerSeries.derivative_C]
    simp only [smul_eq_mul,mul_zero,zero_add]
    ring
  have ha : (∑ k : Index, connection g i k * applyInitial g v k) =
      ∑ j : Index, (∑ k : Index, connection g i k * transport g k j) * PowerSeries.C (v j) := by
    change (∑ k : Index, connection g i k * (∑ j : Index, transport g k j * PowerSeries.C (v j))) = _
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [hd,ha,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← add_mul]
  have hp := congrArg (fun M : TimeMatrix R => M i j) (transport_equation g)
  change PowerSeries.derivative (transport g i j) +
    (∑ k : Index, connection g i k * transport g k j) = 0 at hp
  rw [hp,zero_mul]

theorem applyInitial_isSolution (g : Metric R) (v : Index → Series R) :
    FormalLinearODE.IsSolution (connection g) v (applyInitial g v) :=
  ⟨applyInitial_initial g v,applyInitial_equation g v⟩

theorem applyInitial_eq_series (g : Metric R) (v : Index → Series R) :
    applyInitial g v = FormalLinearODE.series (connection g) v :=
  FormalLinearODE.isSolution_unique _ _ _ (applyInitial_isSolution g v)

/-- Constant radial velocity C(x), distinct from the position t*C(x). -/
def velocity : Index → PowerSeries (Series R) := fun i => PowerSeries.C (MvPowerSeries.X i)

omit [Algebra ℂ R] in
theorem time_mul_zero_cancel (f : PowerSeries (Series R)) (hf : PowerSeries.X * f = 0) :
    f = 0 := by
  apply PowerSeries.ext
  intro n
  have hn := congrArg (PowerSeries.coeff (n + 1)) hf
  simpa only [PowerSeries.coeff_succ_X_mul,map_zero] using hn

theorem connection_velocity_zero (g : Metric R) (hGeo : GeodesicNormal g) (i : Index) :
    ∑ k : Index, connection g i k * velocity k = 0 := by
  have hr := congrArg (radial (R := R)) (hGeo i)
  change radial (quadraticContract (christoffel g i)) = radial 0 at hr
  simp only [quadraticContract,map_sum,map_mul,map_zero,radial_X,coordinate] at hr
  apply time_mul_zero_cancel
  apply time_mul_zero_cancel
  calc
    _ = ∑ k : Index, ∑ j : Index,
        PowerSeries.X * (PowerSeries.X *
          ((PowerSeries.C (MvPowerSeries.X j) * radial (christoffel g i j k)) *
            PowerSeries.C (MvPowerSeries.X k))) := by
      simp only [connection_apply,velocity,Finset.mul_sum,Finset.sum_mul]
    _ = ∑ j : Index, ∑ k : Index,
        radial (christoffel g i j k) *
          (PowerSeries.C (MvPowerSeries.X j) * PowerSeries.X) *
          (PowerSeries.C (MvPowerSeries.X k) * PowerSeries.X) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := hr

theorem velocity_isSolution (g : Metric R) (hGeo : GeodesicNormal g) :
    FormalLinearODE.IsSolution (connection g) (MvPowerSeries.X : Index → Series R) velocity := by
  constructor
  · intro i
    exact PowerSeries.coeff_zero_eq_constantCoeff_apply _ |>.trans (PowerSeries.constantCoeff_C _)
  · intro i
    change PowerSeries.derivative (PowerSeries.C (MvPowerSeries.X i)) +
      ∑ k : Index, connection g i k * velocity k = 0
    rw [PowerSeries.derivative_C,zero_add,connection_velocity_zero g hGeo]

theorem transport_fixes_velocity (g : Metric R) (hGeo : GeodesicNormal g) :
    transport g *ᵥ velocity = velocity := by
  have hp := applyInitial_eq_series g (MvPowerSeries.X : Index → Series R)
  have hx := FormalLinearODE.isSolution_unique (connection g)
    (MvPowerSeries.X : Index → Series R) velocity (velocity_isSolution g hGeo)
  exact hp.trans hx.symm

theorem reverse_fixes_velocity (g : Metric R) (hGeo : GeodesicNormal g) :
    reverseTransport g *ᵥ velocity = velocity := by
  calc
    _ = reverseTransport g *ᵥ (transport g *ᵥ velocity) :=
      congrArg (fun v => reverseTransport g *ᵥ v) (transport_fixes_velocity g hGeo).symm
    _ = (reverseTransport g * transport g) *ᵥ velocity :=
      Matrix.mulVec_mulVec velocity (reverseTransport g) (transport g)
    _ = velocity := by rw [reverse_mul_transport,Matrix.one_mulVec]

omit [Algebra ℂ R] in
theorem spatial_fixes_from_radial (S : Metric R) (T : TimeMatrix R)
    (hS : (radial (R := R)).toRingHom.mapMatrix S = T) (hT : T *ᵥ velocity = velocity) :
    S *ᵥ (MvPowerSeries.X : Index → Series R) = MvPowerSeries.X := by
  funext i
  apply radial_injective
  change radial (∑ j : Index, S i j * MvPowerSeries.X j) = radial (MvPowerSeries.X i)
  have hs (j : Index) : radial (S i j) = T i j :=
    congrArg (fun M : TimeMatrix R => M i j) hS
  rw [map_sum,radial_X,coordinate]
  simp_rw [map_mul,hs,radial_X,coordinate]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  exact congrArg (fun z : PowerSeries (Series R) => z * PowerSeries.X) (congrFun hT i)

theorem spatialTransport_fixes_radial (g : Metric R) (hGeo : GeodesicNormal g) :
    spatialTransport g *ᵥ (MvPowerSeries.X : Index → Series R) = MvPowerSeries.X :=
  spatial_fixes_from_radial _ _ (radial_spatialTransport g) (transport_fixes_velocity g hGeo)

theorem spatialReverse_fixes_radial (g : Metric R) (hGeo : GeodesicNormal g) :
    spatialReverse g *ᵥ (MvPowerSeries.X : Index → Series R) = MvPowerSeries.X :=
  spatial_fixes_from_radial _ _ (radial_spatialReverse g) (reverse_fixes_velocity g hGeo)

end ProjectiveTwistorEinsteinGerms.FormalRadialParallel
