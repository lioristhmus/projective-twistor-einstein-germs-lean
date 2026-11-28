module

public import ProjectiveTwistorEinsteinGerms.Formal.LinearODE
public import ProjectiveTwistorEinsteinGerms.Formal.Radialization
public import ProjectiveTwistorEinsteinGerms.Formal.NormalGaussEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalParallelTransport

open FixedTangent FormalNormalMetric FormalRadialization
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

abbrev TimeMatrix (R : Type*) := Matrix Index Index (PowerSeries (Series R))

/-- The actual radial connection of the SAME g and its actual Levi-Civita formula.
There is no extra t factor: the curve's coordinate velocity is x. -/
def connection (g : Metric R) : TimeMatrix R :=
  fun i k => ∑ j : Index, PowerSeries.C (MvPowerSeries.X j) * radial (christoffel g i j k)

theorem connection_apply (g : Metric R) (i k : Index) :
    connection g i k =
      ∑ j : Index, PowerSeries.C (MvPowerSeries.X j) * radial (christoffel g i j k) := rfl

def derivative (T : TimeMatrix R) : TimeMatrix R :=
  fun i j => PowerSeries.derivative (T i j)

/-- Each column is the constructed solution with its original initial basis vector. -/
def transport (g : Metric R) : TimeMatrix R :=
  fun i j => FormalLinearODE.series (connection g) (fun k => (1 : Metric R) k j) i

def IsTransport (g : Metric R) (T : TimeMatrix R) : Prop :=
  (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix T = 1 ∧
  derivative T + connection g * T = 0

theorem transport_coeff (g : Metric R) (n : ℕ) (i j : Index) :
    PowerSeries.coeff n (transport g i j) =
      FormalLinearODE.coefficients (connection g) (fun k => (1 : Metric R) k j) n i := by
  exact FormalLinearODE.series_coeff _ _ _ _

theorem transport_initial (g : Metric R) :
    (PowerSeries.constantCoeff : PowerSeries (Series R) →+* Series R).mapMatrix
      (transport g) = 1 := by
  funext i j
  change PowerSeries.constantCoeff (transport g i j) = (1 : Metric R) i j
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,transport_coeff]
  exact congrFun (FormalLinearODE.coefficients_zero (connection g)
    (fun k => (1 : Metric R) k j)) i

theorem transport_equation (g : Metric R) :
    derivative (transport g) + connection g * transport g = 0 := by
  funext i j
  change PowerSeries.derivative (transport g i j) +
    ∑ k : Index, connection g i k * transport g k j = 0
  exact FormalLinearODE.series_equation _ _ _

theorem transport_isTransport (g : Metric R) : IsTransport g (transport g) :=
  ⟨transport_initial g,transport_equation g⟩

theorem isTransport_unique (g : Metric R) (T : TimeMatrix R) (hT : IsTransport g T) :
    T = transport g := by
  have hc (j : Index) :
      FormalLinearODE.IsSolution (connection g) (fun i => (1 : Metric R) i j)
        (fun i => T i j) := by
    constructor
    · intro i
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact congrArg (fun M : Metric R => M i j) hT.1
    · intro i
      exact congrArg (fun M : TimeMatrix R => M i j) hT.2
  funext i j
  exact congrFun (FormalLinearODE.isSolution_unique _ _ _ (hc j)) i

theorem existsUnique_transport (g : Metric R) :
    ∃! T : TimeMatrix R, IsTransport g T :=
  ⟨transport g,transport_isTransport g,fun T hT => isTransport_unique g T hT⟩

/-- The actual parallel initial frame attached to the original marked normal metric.
Metric preservation and the C/K/Jacobi/Gram bridge are subsequent obligations. -/
theorem marked_geodesic_transport (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) :
    GaussNormal g ∧ IsTransport g (transport g) ∧
      ∀ T : TimeMatrix R, IsTransport g T → T = transport g :=
  ⟨FormalNormalGauss.geodesic_gauss g hg hGeo,transport_isTransport g,
    fun T hT => isTransport_unique g T hT⟩

end ProjectiveTwistorEinsteinGerms.FormalParallelTransport
