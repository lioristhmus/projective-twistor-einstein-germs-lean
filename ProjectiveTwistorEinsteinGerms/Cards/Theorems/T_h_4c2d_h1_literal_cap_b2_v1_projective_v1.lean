module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- Sequential B2 for the literal original transitions at endpoints in the
specified Hausdorff contact germ. The approximating sequence needs no cap
hypothesis. The result does not change any family, label, or coordinate map. -/
def T_h_4c2d_h1_literal_cap_b2_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites),
    ∀ {P : Set (H1PassivePointV1 k)},
    H1RelativeContactSkyCoordinatesV1 F.param P
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
    ∀ (Ω : Set (H1PassiveParameterV1 k)), IsOpen Ω → Ω ⊆ F.param →
    let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
    ∃ (r : Setoid (Sigma A)), IsOpenMap (Quotient.mk r) ∧
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧
          x.val.2 ∈ (O x.val.1.1 x.val.1.2).OY i j ∧
          (O x.val.1.1 x.val.1.2).phiY i j x.val.2 = y.val.2) ∧
      ∀ (W : Set (Quotient r)), IsOpen W → T2Space ↥W →
        ∀ i j (p : H1PassiveParameterV1 k) (y z : P9Pt),
          (p, y) ∈ h4c2dActualGermCapV1 O Ω r W i →
          (p, z) ∈ h4c2dActualGermCapV1 O Ω r W j →
          (∃ (ps : ℕ → H1PassiveParameterV1 k) (ys : ℕ → P9Pt),
            (∀ n, ps n ∈ Ω ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
            Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
            Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
          y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z

end ProjectiveTwistorEinsteinGerms.Cards
end
