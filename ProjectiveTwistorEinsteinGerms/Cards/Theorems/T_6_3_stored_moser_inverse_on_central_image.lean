module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- The already stored inverse has its two-sided meaning on an open neighborhood
of the whole central image when its forward chart contains the compact center. -/
def T_6_3_stored_moser_inverse_on_central_image : Prop :=
  ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (α : K5Chart → P9Pt → P9Pt →L[ℂ] ℂ), ∀ (i : K5Chart), ∀ (K : Set P9Pt), (IsStoredRayGeometry D Y S) → (IsActualCentralStorage D Y S) → (IsPrescribedMoser P α D Y) → (IsOpen (D.chart i)) → (IsCompact K) → (∀ z ∈ K, z ∈ D.chart i ∧ ModelSkyIn D z) → (∀ z ∈ K, AnalyticAt ℂ (storedMoser Y i false) z) → (let M := storedMoser Y i false
    let H := storedMoser Y i true
    ∃ V : Set P9Pt, IsOpen V ∧ M '' K ⊆ V ∧ MapsTo H V (D.chart i) ∧
      RightInvOn H M V ∧ AnalyticOnNhd ℂ H V)

end ProjectiveTwistorEinsteinGerms.Cards
