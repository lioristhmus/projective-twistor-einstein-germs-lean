module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_local_slit_projective_calibration_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Extract a finite cover of the entire marked sky by members of the
original root calibration. Only one valid original root label is needed
at each sky point, including all its alternate angular representations. -/
def T_h_1_original_local_root_finite_cover_v1 : Prop :=
  ∀ {ι α : Type} (O : IndependentOperatorTuple ι) (x : MPt → MPt)
    (C : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => O) x),
    (∀ a b (q : ℂ × ℂ), ∃ c, 0 ∈ C.X c ∧
      let τ := O.modPatch (C.index c)
      (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
      let w := p1p1Coord (a,b) τ q
      (![w.1,w.2] : H3ModQ) ∈ C.V c) →
    ∃ F : Finset α,
      let A := h1LocalSlitFiniteRestrictionV1 C F
      ∀ a b (q : ℂ × ℂ), ∃ c, 0 ∈ A.X c ∧
        let τ := O.modPatch (A.index c)
        (a ≠ τ.1 → q.1 ≠ 0) ∧ (b ≠ τ.2 → q.2 ≠ 0) ∧
        let w := p1p1Coord (a,b) τ q
        (![w.1,w.2] : H3ModQ) ∈ A.V c

end ProjectiveTwistorEinsteinGerms.Cards

end
