module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_is_open_model_tube
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

open scoped Topology BigOperators

private theorem isOpen_modelTube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

/-- The card `T_6_3_is_open_model_tube`. -/
theorem S_6_3_is_open_model_tube_v1 :
    T_6_3_is_open_model_tube := by
  unfold T_6_3_is_open_model_tube
  intro δ R
  exact @isOpen_modelTube δ R

end ProjectiveTwistorEinsteinGerms.Cards
