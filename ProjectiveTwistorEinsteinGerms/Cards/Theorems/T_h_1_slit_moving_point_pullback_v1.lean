module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- Reindex the original relative root and slit system along an analytic
moving point, with the original chart, germ coordinate and evaluation maps. -/
def T_h_1_slit_moving_point_pullback_v1 : Prop :=
  ∀ {B E ι α : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype α]
    {O : B → IndependentOperatorTuple ι} {x : B → MPt}
    {retained : B → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x retained)
    (S : Set E) (f : E → B),
    IsOpen S → AnalyticOnNhd ℂ f S →
    ∃ A' : H1SlitProjectiveCalibrationAtlasV1 (α := α) (O ∘ f) (x ∘ f)
        (fun s i q => s ∈ S ∧ retained (f s) i q),
      ∃ (_hindex : ∀ a, A'.index a = A.index a)
        (hX : ∀ a, A'.X a = S ∩ f ⁻¹' A.X a)
        (hV : ∀ a, A'.V a = A.V a),
        A'.standard = (fun a s => A.standard a (f s)) ∧
        A'.flat = A.flat ∘ f ∧
        (∀ a s q, (A'.line a).frame.line (s,q) = (A.line a).frame.line (f s,q)) ∧
        (∀ a s q, (A'.line a).frame.relativeSquare (s,q) = (A.line a).frame.relativeSquare (f s,q)) ∧
        (∀ a s, (A'.line a).frame.baseFrame s = (A.line a).frame.baseFrame (f s)) ∧
        ∀ a s (hs : s ∈ A'.X a) p (hp : p ∈ h1SymbolCone (A'.V a)),
          let hs' : f s ∈ A.X a := (show s ∈ S ∩ f ⁻¹' A.X a from hX a ▸ hs).2
          let hp' : p ∈ h1SymbolCone (A.V a) := hV a ▸ hp
          HEq ((A'.line a).model s hs p hp) ((A.line a).model (f s) hs' p hp')

end ProjectiveTwistorEinsteinGerms.Cards

end
