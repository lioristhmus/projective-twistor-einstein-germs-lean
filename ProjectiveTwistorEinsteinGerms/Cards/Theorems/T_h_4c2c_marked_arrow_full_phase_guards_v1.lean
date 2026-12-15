module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology Matrix

/-- Open conic guards for one actual physical arrow. Every ordered chart
double and triple over the same marked sky point and its actual image
meets the guard at every nonzero radial scale. On the triple guard all
overlap descent and associator evaluations are supported. -/
def T_h_4c2c_marked_arrow_full_phase_guards_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ : Type} {O : IndependentOperatorTuple ι} {I : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ} {spin : FullSpinGroup.Spin}
    {k : ι → κ → F1ZSym → F1ZSym},
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h spin k →
    h.base 0 = 0 →
    let Φ := opCompPhaseMap O h
    let Δ := fun i i' j j' => opCompDov O I h i i' j j'
    let G := fun i i' i'' j j' j'' =>
      (((I.O3Op j j' j'' ∩ Δ i i' j j') ∩ Δ i i'' j j'') ∩ (Φ i j ⁻¹' O.O3Op i i' i''))
    (∀ i i' i'' j j' j'', IsOpen (G i i' i'' j j' j'') ∧ f1IsConic (G i i' i'' j j' j'') ∧
      G i i' i'' j j' j'' ⊆ opCompD3 O I h i i' i'' j j' j'') ∧
    ∀ (s t : Bool) (z : ℂ × ℂ) (s' t' : Bool) (z' : ℂ × ℂ),
      let p := O.Q 0 s t z
      let r := I.Q 0 s' t' z'
      AtlasMapsTo O.OY O.phiY I.OY I.phiY h.Vsrc h.f p r →
      ∀ i j, AtlasInChart O.OY p i → AtlasInChart I.OY r j →
      ∀ u : ℂ, u ≠ 0 →
        let q := f1ContactToPhase (atlasCoord I.phiY r j) u
        q ∈ opCompDtgt O I h i j ∧
        (∃ v : ℂ, v ≠ 0 ∧ Φ i j q = f1ContactToPhase (atlasCoord O.phiY p i) v) ∧
        (∀ i' j', AtlasInChart O.OY p i' → AtlasInChart I.OY r j' → q ∈ Δ i i' j j') ∧
        ∀ i' i'' j' j'', AtlasInChart O.OY p i' → AtlasInChart O.OY p i'' →
          AtlasInChart I.OY r j' → AtlasInChart I.OY r j'' → q ∈ G i i' i'' j j' j''

end ProjectiveTwistorEinsteinGerms.Cards

end
