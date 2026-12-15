module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_retained_incidence_in_open_germ_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- On the exact moving quotient, evaluate the specified retained rays using the literal old
sky representatives. On a supplied open Hausdorff neighbourhood containing those images,
every original chart representative of a retained ray lands in the corresponding cap and
represents the same point there. Equality at a fixed physical point recovers both ordered
projective-ruling relations. No existence of the neighbourhood or real-locus transport. -/
def T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    ∀ {P_sky : Set (H1PassivePointV1 k)},
    H1RelativeContactSkyCoordinatesV1 F.param P_sky
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
    ∀ (Ω : Set (H1PassiveParameterV1 k)), IsOpen Ω → Ω ⊆ F.param →
    let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
    ∃ (r : Setoid (Sigma A)), IsOpenMap (Quotient.mk r) ∧
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i, x.val.2) (j, y.val.2)) ∧
      ∀ (Kc Kr : Set (H1PassivePointV1 k)) (realRay : H4RetainedSkyInputV1 k → Prop),
        Kc ∪ Kr ⊆ F.skyParent → Prod.fst '' (Kc ∪ Kr) ⊆ Ω →
        let S := h4c2dRetainedSkyInputsV1 Kc Kr realRay
        ∃ q : ↥S → Quotient r,
          (∀ u : ↥S,
            let y := h4c2dRetainedSkyReadV1 O u.val
            ∃ h : (u.val.1.1, y.2) ∈ h4c2dActualGermChartV1 O Ω y.1,
              q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1, y.2), h⟩) ∧
          (∀ u v : ↥S, q u = q v ↔
            u.val.1.1 = v.val.1.1 ∧ AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
              (O u.val.1.1.1 u.val.1.1.2).phiY
              (h4c2dRetainedSkyReadV1 O u.val) (h4c2dRetainedSkyReadV1 O v.val)) ∧
          (∀ (s : H1PassivePointV1 k) (a b a' b' : Bool) (z z' : ℂ × ℂ)
            (hu : (s, a, b, z) ∈ S) (hv : (s, a', b', z') ∈ S),
            q ⟨(s, a, b, z), hu⟩ = q ⟨(s, a', b', z'), hv⟩ ↔ P1P1Same a b z a' b' z') ∧
          ∀ W : Set (Quotient r), IsOpen W → T2Space ↥W →
            ∀ hKeep : ∀ u : ↥S, q u ∈ W,
            let B : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
            (∀ (u : ↥S) (i : ι) (y : P9Pt),
              AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY (O u.val.1.1.1 u.val.1.1.2).phiY
                (h4c2dRetainedSkyReadV1 O u.val) (i, y) →
              (u.val.1.1, y) ∈ h4c2dActualGermCapV1 O Ω r W i ∧
              ∃ x : B i, x.val.val = (u.val.1.1, y) ∧
                h4c2dGermRestrictedChartV1 r W i x = ⟨q u, hKeep u⟩) ∧
            (∀ u v : ↥S, (⟨q u, hKeep u⟩ : ↥W) = ⟨q v, hKeep v⟩ ↔
              u.val.1.1 = v.val.1.1 ∧ AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
                (O u.val.1.1.1 u.val.1.1.2).phiY
                (h4c2dRetainedSkyReadV1 O u.val) (h4c2dRetainedSkyReadV1 O v.val))

end ProjectiveTwistorEinsteinGerms.Cards
end
