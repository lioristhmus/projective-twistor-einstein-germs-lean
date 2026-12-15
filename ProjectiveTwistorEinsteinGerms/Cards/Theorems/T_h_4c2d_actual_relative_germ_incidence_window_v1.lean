module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- A parameter-preserving local window for the old sky incidence in the same restricted
contact germ. The quotient and its open caps are supplied, not constructed here. At any
visible original chart whose centre lies in its cap, read the old sky jointly analytically
in the original parameter, physical point and ordered angular coordinates, without losing
the original fibre submersion. The actual restricted evaluation in the given quotient
subspace is continuous and lies over the same parameter. This is contact-incidence data,
not operator, root or finite-diagram transport. -/
def T_h_4c2d_actual_relative_germ_incidence_window_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (Ω : Set (H1PassiveParameterV1 k)) {B : Set (H1PassiveParameterV1 k)}
    {P : Set (H1PassivePointV1 k)},
    H1RelativeContactSkyCoordinatesV1 B P
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
    let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
    ∀ r : Setoid (Sigma A),
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i, x.val.2) (j, y.val.2)) →
      ∀ W : Set (Quotient r), (∀ i, IsOpen (h4c2dActualGermCapV1 O Ω r W i)) →
        let C : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
        ∃ π : ↥W → H1PassiveParameterV1 k,
          Continuous π ∧
          (∀ i (y : C i), π (h4c2dGermRestrictedChartV1 r W i y) = y.val.val.1) ∧
          ∀ (a b : Bool) (i : ι) (u₀ : H1PassivePointV1 k × (ℂ × ℂ)),
            let skyAt (u : H1PassivePointV1 k × (ℂ × ℂ)) :=
              (O u.1.1.1 u.1.1.2).Q u.1.2 a b u.2
            let readAt (u : H1PassivePointV1 k × (ℂ × ℂ)) :=
              atlasCoord (O u.1.1.1 u.1.1.2).phiY (skyAt u) i
            let liftAt (u : H1PassivePointV1 k × (ℂ × ℂ)) := (u.1.1, readAt u)
            u₀.1 ∈ P →
            AtlasInChart (O u₀.1.1.1 u₀.1.1.2).OY (skyAt u₀) i →
            liftAt u₀ ∈ h4c2dActualGermCapV1 O Ω r W i →
            Function.Surjective
              (fderiv ℂ (fun u : MPt × (ℂ × ℂ) => readAt (⟨u₀.1.1, u.1⟩, u.2))
                (u₀.1.2, u₀.2)) ∧
            ∃ N : Set (H1PassivePointV1 k × (ℂ × ℂ)),
              IsOpen N ∧ u₀ ∈ N ∧ AnalyticOnNhd ℂ liftAt N ∧
              ∃ e : ↥N → ↥W, Continuous e ∧
                ∀ u : ↥N, u.val.1 ∈ P ∧
                  AtlasInChart (O u.val.1.1.1 u.val.1.1.2).OY (skyAt u.val) i ∧
                  ∃ y : C i, y.val.val = liftAt u.val ∧
                    e u = h4c2dGermRestrictedChartV1 r W i y ∧ π (e u) = u.val.1.1

end ProjectiveTwistorEinsteinGerms.Cards
end
