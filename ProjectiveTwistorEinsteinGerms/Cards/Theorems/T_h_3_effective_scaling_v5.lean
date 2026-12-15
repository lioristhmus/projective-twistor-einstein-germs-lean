module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_physical_fibre_windows_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_hom_original_moving_presentations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- On a common angular window, an analytic unit rescales the actual local
standardization and its inverse reciprocally. They are still inverse on all
filtered sections. If the two given presentations transport joint families,
so do the rescaled maps. The mixed jets agree with the products, and the
two round trips preserve all jets of the input. The unit is supplied. -/
def T_h_3_effective_scaling_v5 : Prop :=
  ∀ {E D ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (p : E → D × MPt)
    (i : ι) (a : H3JointVertexV5 (D × MPt)) (F : E → H3FibreWindowV5)
    (Ω : Set E) (V : Set H3ModQ) (b : E → ℂ),
    let W := h1SymbolCone V
    let R := fun s v => opModSmul (b s) ((F s).read v)
    let B := fun s v => opModSmul (b s)⁻¹ ((F s).back v)
    IsOpen Ω → IsOpen V → AnalyticOnNhd ℂ b Ω → (∀ s ∈ Ω, b s ≠ 0) →
    (∀ s ∈ Ω, OpIsLocallyStandardModuleAtV2 (O (p s).1) (p s).2) →
    (∀ s ∈ Ω, H3FibreWindowFitsV5 O (p s) i a (F s) ∧ V ⊆ (F s).V) →
    (∀ s ∈ Ω, ∀ d v, opModIsAnalytic d W v →
      opModIsAnalytic d W (R s v) ∧ opModIsAnalytic d W (B s v) ∧
      opModEqOn W (B s (R s v)) v ∧ opModEqOn W (R s (B s v)) v) ∧
    ((∀ d v, h4JointModuleFamilyV1 Ω V d v →
      h4JointModuleFamilyV1 Ω V d (fun s => (F s).read (v s)) ∧
      h4JointModuleFamilyV1 Ω V d (fun s => (F s).back (v s))) →
    ∀ d v, h4JointModuleFamilyV1 Ω V d v →
      let coeff := fun (u : E → OpModSec) r (x : E × H3ModPt) =>
        opModToH3Form d (u x.1) r x.2.1 x.2.2
      let forward := fun s => R s (v s)
      let backward := fun s => B s (v s)
      let left := fun s => B s (forward s)
      let right := fun s => R s (backward s)
      h4JointModuleFamilyV1 Ω V d forward ∧ h4JointModuleFamilyV1 Ω V d backward ∧
      h4JointModuleFamilyV1 Ω V d left ∧ h4JointModuleFamilyV1 Ω V d right ∧
      ∀ r n, ∀ y ∈ Ω ×ˢ h3ConeDom V,
        h5JetEq n y (coeff forward r)
          (fun x => b x.1 * coeff (fun s => (F s).read (v s)) r x) ∧
        h5JetEq n y (coeff backward r)
          (fun x => (b x.1)⁻¹ * coeff (fun s => (F s).back (v s)) r x) ∧
        h5JetEq n y (coeff left r) (coeff v r) ∧
        h5JetEq n y (coeff right r) (coeff v r))

end ProjectiveTwistorEinsteinGerms.Cards
end
