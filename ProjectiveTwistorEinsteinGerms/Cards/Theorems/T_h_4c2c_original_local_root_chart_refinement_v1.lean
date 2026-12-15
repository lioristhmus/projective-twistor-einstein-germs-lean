module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- A finite family of the original root charts need only cover the physical
marked sky, with one eligible label per point. Choose the actual contact
refinement so that every module point of each selected label has its original
root available. The resulting slice uses those same original root germs,
square factors and normalized cone framing. -/
def T_h_4c2c_original_local_root_chart_refinement_v1 : Prop :=
  ∀ {ι α : Type} [Fintype α] (Lam : ℂ) (O : IndependentOperatorTuple ι)
    (x : MPt → MPt) (retain : MPt → ι → H3ModQ → Prop)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) x retain),
    IsIndependentOperatorObjectV2 Lam O → x 0 = 0 →
    (∀ a b (q : ℂ × ℂ), ∃ g : α, 0 ∈ C.X g ∧
      let τ := O.modPatch (C.index g)
      (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (a,b) τ q
      (![w.1,w.2] : H3ModQ) ∈ C.V g) →
    ∃ (n : ℕ) (ref : Fin n → ι) (U : Fin n → Set P9Pt)
      (R : H4C2cChosenRefinement Lam O ref U),
      let keep : MPt → Fin n → H3ModQ → Prop := fun _ a q => ((q 0,q 1),(1 : ℂ)) ∈ R.object.modDom 0 a
      ∃ (γ : Type) (finite : Fintype γ), letI := finite
      ∃ (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R.object)
          (fun _ => (0 : MPt)) keep) (old : γ → α),
        (∀ a, C.index (old a) = ref (N.index a) ∧ 0 ∈ C.X (old a) ∧ N.V a ⊆ C.V (old a)) ∧
        (∀ a, N.X a = univ) ∧
        (∀ a s q, (N.line a).frame.line (s,q) = (C.line (old a)).frame.line (0,q) ∧
          (N.line a).frame.relativeSquare (s,q) = (C.line (old a)).frame.relativeSquare (0,q)) ∧
        (∀ a s, N.standard a s = C.standard (old a) 0 ∧
          (N.line a).frame.baseFrame s = (C.line (old a)).frame.baseFrame 0) ∧
        N.flat = (fun _ => C.flat 0) ∧
        (∀ a q, R.object.skyFrame 0 a q = O.skyFrame 0 (ref a) q) ∧
        R.object.coneFrame 0 = O.coneFrame 0 ∧
        ∀ g s (hs : s ∈ N.X g) p (hp : p ∈ h1SymbolCone (N.V g)),
          ∃ (hs₀ : 0 ∈ C.X (old g)) (hp₀ : p ∈ h1SymbolCone (C.V (old g)))
            (e : H1RootGermV1 R.object 0 (N.index g) p ≃ H1RootGermV1 O (x 0) (C.index (old g)) p),
            ∀ v, h1GermAngularReadV1 (N.line g) s hs p hp v =
              h1GermAngularReadV1 (C.line (old g)) 0 hs₀ p hp₀ (e v)

end ProjectiveTwistorEinsteinGerms.Cards

end
