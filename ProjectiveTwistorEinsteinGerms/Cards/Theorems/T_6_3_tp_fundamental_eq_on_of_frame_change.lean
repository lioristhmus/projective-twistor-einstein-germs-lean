module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_frame_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- A constant frame change between two graphs on a preconnected common domain gives the
same optical fundamental matrix there. -/
def T_6_3_tp_fundamental_eq_on_of_frame_change : Prop :=
  ∀ {U : Set ℂ}, ∀ {V : Set ℂ}, ∀ {Gw : ℂ → Fin 2 → Fin 2 → ℂ}, ∀ {Gc : ℂ → Fin 2 → Fin 2 → ℂ}, ∀ {Fw : ℂ → Matrix (Fin 2) (Fin 2) ℂ}, ∀ {Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ}, ∀ (A : Matrix (Fin 2) (Fin 2) ℂ), ∀ (B : Matrix (Fin 2) (Fin 2) ℂ), ∀ (C : Matrix (Fin 2) (Fin 2) ℂ), ∀ (D : Matrix (Fin 2) (Fin 2) ℂ), (IsOpticalFundamentalOn U (opticalPotential Gw) Fw) → (IsOpticalFundamentalOn V (opticalPotential Gc) Fc) → (IsPreconnected (U ∩ V)) → (DifferentiableOn ℂ Gw U) → (DifferentiableOn ℂ Gc V) → (∀ u ∈ U ∩ V, IsUnit (matDeriv 1 Gw u).det) → (∀ u ∈ U ∩ V, IsUnit (matDeriv 1 Gc u).det) → (∀ u ∈ U ∩ V, IsUnit (A + B * Matrix.of (Gw u)).det) → (∀ u ∈ U ∩ V,
      Matrix.of (Gc u) * (A + B * Matrix.of (Gw u)) = C + D * Matrix.of (Gw u)) → EqOn Fw Fc (U ∩ V)

end ProjectiveTwistorEinsteinGerms.Cards
