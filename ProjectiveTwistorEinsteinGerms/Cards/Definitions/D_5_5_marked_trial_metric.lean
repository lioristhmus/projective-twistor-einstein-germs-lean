module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import ProjectiveTwistorEinsteinGerms.Formal.MetricCurvature
public import Mathlib.RingTheory.MvPowerSeries.Derivative

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent Amplitude MvPowerSeries
open scoped BigOperators

/-- Spatial power series in the four marked coordinates with coefficients in the
finite amplitude algebra `A_{N+1}`. -/
abbrev MarkedTrial.Field (N : ℕ) := MvPowerSeries Index (JetAlgebra (N+1))
/-- Metrics of the finite trial stage: 4×4 matrices of such series. -/
abbrev MarkedTrial.Metric (N : ℕ) := Matrix Index Index (Field N)

/-- The highest amplitude coefficient `[ε^{N+1}]` of an element of `A_{N+1}`. -/
def MarkedTrial.highest (N : ℕ) : JetAlgebra (N+1) →ₗ[ℂ] ℂ :=
  (Polynomial.lcoeff ℂ (N+1)).comp (coefficientPolynomial (N+1))

/-- The spatial series of highest amplitude coefficients. -/
def MarkedTrial.spatialTop {N : ℕ} (F : Field N) : MvPowerSeries Index ℂ :=
  fun α => highest N (coeff α F)

/-- The homogeneous marked-coordinate polynomial of the highest amplitude. -/
def MarkedTrial.weight {N : ℕ} (d : ℕ) (F : Field N) : D5Poly :=
  MvPowerSeries.truncTotal (d+1) (MvPowerSeries.homogeneousComponent d (spatialTop F))

/-- The constant series with value the scalar `c`. -/
def MarkedTrial.sc (N : ℕ) (c : ℂ) : Field N := C (algebraMap ℂ _ c)

end

section
open FixedTangent Amplitude MvPowerSeries
open scoped BigOperators

/-- Coefficientwise restriction `A_{N+1} → A_N` (the lower amplitude stage). -/
def MarkedTrial.red (N : ℕ) : Field N →+* MvPowerSeries Index (JetAlgebra N) :=
  MvPowerSeries.map (restriction N).toRingHom

/-- Coefficientwise residue `A_{N+1} → ℂ` (amplitude zero). -/
def MarkedTrial.res (N : ℕ) : Field N →+* MvPowerSeries Index ℂ :=
  MvPowerSeries.map (residue (N+1)).toRingHom

/-- At amplitude zero the metric is the constant flat marked metric. -/
def MarkedTrial.HasFlatResidue {N : ℕ} (g : Metric N) : Prop :=
  (res N).mapMatrix g = (C : ℂ →+* MvPowerSeries Index ℂ).mapMatrix metric

/-- Ricci in the original last-slot convention, contracting the raised
output with the first curvature slot. -/
def MarkedTrial.trialRicci {N : ℕ} (g : Metric N) (a b : Index) : Field N :=
  ∑ i, FormalMetricCurvature.curvature g i a b i

/-- Trace with the inverse metric. -/
def MarkedTrial.traceIn {N : ℕ} (g : Metric N) (T : Index → Index → Field N) : Field N :=
  ∑ i, ∑ j, g⁻¹ i j * T j i

/-- Trace-free Schouten tensor `½(Ric − ¼ tr(Ric) g)`. -/
def MarkedTrial.trialP {N : ℕ} (g : Metric N) (a b : Index) : Field N :=
  sc N (1/2) * (trialRicci g a b - sc N (1/4) * traceIn g (trialRicci g) * g a b)

/-- The scalar `J = tr(Ric)/6`. -/
def MarkedTrial.trialJ {N : ℕ} (g : Metric N) : Field N := sc N (1/6) * traceIn g (trialRicci g)

/-- Covariant divergence `g^{ij} ∇_i T_{jb}` with the Levi-Civita connection of `g`. -/
def MarkedTrial.covDiv {N : ℕ} (g : Metric N) (T : Index → Index → Field N) (b : Index) : Field N :=
  ∑ i, ∑ j, g⁻¹ i j * (pderiv i (T j b) -
    ∑ k, (FormalNormalMetric.christoffel g k i j * T k b + FormalNormalMetric.christoffel g k i b * T j k))

/-- Only the metric and its full, off-shell geometric identity occur here.
There is no independent choice of the inverse, connection, Schouten rows
or scalar field. -/
def MarkedTrial.SchoutenBianchi {N : ℕ} (g : Metric N) : Prop :=
  ∀ b, covDiv g (trialP g) b = sc N (3/4) * pderiv b (trialJ g)

/-- The degree-`d` highest-amplitude polynomials of the trace-free Schouten rows. -/
abbrev MarkedTrial.trialWeight {N : ℕ} (d : ℕ) (g : Metric N) : D5Tensor :=
  fun i j => weight d (trialP g i j)

end

end ProjectiveTwistorEinsteinGerms.Cards
