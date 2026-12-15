module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_spin_step_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The original atlas, contact and affine laws at a moving source
point. The full signed label is supplied in the given frames. Its
vector projection alone does not specify the label. No original
normal chart or radial segment enters the test. -/
def Thm912LocalStepV1 {ι κ : Type} (O : IndependentOperatorTuple ι)
    (Q : IndependentOperatorTuple κ) (x y : MPt) (e f : MPt ≃L[ℂ] MPt)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) : Prop :=
  let C1 := opToCalibratedAffine O
  let C2 := opToCalibratedAffine Q
  let J := LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap
  let L := LinearMap.toMatrix' (f : MPt →L[ℂ] MPt).toLinearMap
  h.base x = y ∧ AnalyticAt ℂ h.base x ∧
  ActualNonlinearMetricPullback.jacobian h.base x * J = L * FullSpinGroup.vectorMatrix A ∧
  (∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ C1.U i) ∧
  (∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ C2.U j) ∧
  IsAtlasMapOn C1.O C1.phi C2.O C2.phi h.Vsrc h.f ∧
  IsAtlasMapOn C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv ∧
  (∀ p q, AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q →
    AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p) ∧
  (∀ p q, AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv q p →
    AtlasMapsTo C1.O C1.phi C2.O C2.phi h.Vsrc h.f p q) ∧
  (∀ (i : ι) (j : κ),
    DifferentiableOn ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j} ∧
    DifferentiableOn ℂ (h.shift i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart C2.O (h.f (i, y)) j}) ∧
  (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ h.Vsrc i → AtlasInChart C2.O (h.f (i, y)) j →
    h.unit i j y ≠ 0 ∧
    ∀ w : Fin 5 → ℂ,
      C2.alpha j (atlasCoord C2.phi (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord C2.phi (h.f (i, y')) j) y w) =
      h.unit i j y * C1.alpha i y w) ∧
  (∀ (i i2 : ι) (j j2 : κ) (y y2 : Fin 5 → ℂ),
    y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
    AtlasSame C1.O C1.phi (i, y) (i2, y2) →
    AtlasInChart C2.O (h.f (i, y)) j → AtlasInChart C2.O (h.f (i2, y2)) j2 →
    let y' := atlasCoord C2.phi (h.f (i, y)) j
    h.unit i2 j2 y2 * C1.c i i2 y = C2.c j j2 y' * h.unit i j y ∧
    (h.unit i2 j2 y2)⁻¹ * C1.a i i2 y + h.shift i2 j2 y2 =
      (C2.c j j2 y')⁻¹ * h.shift i j y + C2.a j j2 y') ∧
  (∀ᶠ u in 𝓝 x, h4c2c_affineSkyMapAt C1 C2 h u) ∧
  ∀ a b z, ∃ a' b' z', AtlasMapsTo C2.O C2.phi C1.O C1.phi h.Vtgt h.fInv
    (C2.Q (h.base x) a b z) (C1.Q x a' b' z')

/-- Prefix products in both spin factors, before projection to vectors. -/
def thm912SpinPrefixV1 {n : ℕ} (A : Fin n → FullSpinGroup.Spin) :
    Fin (n+1) → FullSpinGroup.Spin :=
  Fin.induction (motive := fun _ => FullSpinGroup.Spin) 1 (fun i s => A i * s)

end ProjectiveTwistorEinsteinGerms.Cards
end
