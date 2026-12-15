module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_calibration_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Restrict the original angular-root atlas to the actual finite refinement
at the specified physical point. A constant parameter slice has the same
relative square, base factor and slit gauge as the original data there. -/
def T_h_1_refined_slit_root_slice_v1 : Prop :=
  ∀ {B E ι κ α : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [Fintype α]
    (O : B → IndependentOperatorTuple ι) (x : B → MPt)
    {keep : B → ι → H3ModQ → Prop}
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) O x keep)
    (s₀ : B) (R : IndependentOperatorTuple κ) (ref : κ → ι)
    (retainFine : κ → H3ModQ → Prop),
    let coarse := O s₀
    let x₀ := x s₀
    let conePoint := fun q : H3ModQ => ((q 0,q 1),(1 : ℂ))
    IsHoloAtlas 5 coarse.UY coarse.OY coarse.phiY →
    IsOpFiniteRefinementV2 coarse R ref →
    h4IsOpRefinementNear coarse R ref x₀ →
    OpIsLocallyStandardModuleAtV2 coarse x₀ → OpIsLocallyStandardModuleAtV2 R x₀ →
    (∀ a, IsOpen (R.UOp a) ∧ f1IsConic (R.UOp a)) →
    (∀ a q, retainFine a q → conePoint q ∈ R.modDom x₀ a ∧ keep s₀ (ref a) q) →
    ∃ (γ : Type) (finite : Fintype γ),
      letI := finite
      ∃ (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : E => R)
        (fun _ => x₀) (fun _ a q => retainFine a q))
        (old : γ → α)
        (hi : ∀ g, C.index (old g) = ref (N.index g))
        (hx : ∀ g, s₀ ∈ C.X (old g))
        (hV : ∀ g, N.V g = C.V (old g) ∩ conePoint ⁻¹' R.modDom x₀ (N.index g)),
        (∀ g, N.X g = Set.univ) ∧
        (∀ g s, N.standard g s = C.standard (old g) s₀) ∧
        (∀ s, N.flat s = C.flat s₀) ∧
        (∀ g s q, (N.line g).frame.line (s,q) = (C.line (old g)).frame.line (s₀,q)) ∧
        (∀ g s q, (N.line g).frame.relativeSquare (s,q) = (C.line (old g)).frame.relativeSquare (s₀,q)) ∧
        (∀ g s, (N.line g).frame.baseFrame s = (C.line (old g)).frame.baseFrame s₀) ∧
        (∀ a q, R.skyFrame x₀ a q = coarse.skyFrame x₀ (ref a) q) ∧
        R.coneFrame x₀ = coarse.coneFrame x₀ ∧
        ∀ g s (hs : s ∈ N.X g) p (hp : p ∈ h1SymbolCone (N.V g)),
          let hp₀ : p ∈ h1SymbolCone (C.V (old g)) :=
            ⟨by
              have hq := hp.1
              change h1ProjectiveAngleV1 p ∈ N.V g at hq
              rw [hV g] at hq
              exact hq.1, hp.2⟩
          ∃ e : H1RootGermV1 R x₀ (N.index g) p ≃ H1RootGermV1 coarse x₀ (C.index (old g)) p,
            (∀ v, h1GermAngularReadV1 (N.line g) s hs p hp v =
              h1GermAngularReadV1 (C.line (old g)) s₀ (hx g) p hp₀ (e v)) ∧
            (∀ v : H1RootGermRepV1 R x₀ (N.index g) p,
              ∃ L : OpModDomLiftsInto coarse x₀ (C.index (old g)) v.U v.W,
                e (Quot.mk _ v) = Quot.mk _ ⟨v.U,v.W,L,v.at_point,v.rep⟩) ∧
            ∀ v : H1RootGermRepV1 coarse x₀ (C.index (old g)) p,
              let U := v.U ∩ R.UOp (N.index g)
              let W := v.W ∩ R.modDom x₀ (N.index g)
              ∃ (L : OpModDomLiftsInto R x₀ (N.index g) U W) (hW : p ∈ W)
                (hv : opModIsAnalytic 0 W v.rep.val),
                e.symm (Quot.mk _ v) = Quot.mk _ ⟨U,W,L,hW,⟨v.rep.val,hv⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
