module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- Specialization to the exact moving original atlas. Choose the exact open quotient
first, then supply a Hausdorff open subspace of it. Its induced charts and overlap
graphs use the same original parameter and contact coordinate maps. Closure is
only on the product of restricted chart loci. No existence of an admitted
neighbourhood, separation on the old chart domains, or H.1 transport is asserted. -/
def T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1 : Prop :=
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
          x.val.1 = y.val.1 ∧
          x.val.2 ∈ (O x.val.1.1 x.val.1.2).OY i j ∧
          (O x.val.1.1 x.val.1.2).phiY i j x.val.2 = y.val.2) ∧
      ∀ W : Set (Quotient r), IsOpen W → T2Space ↥W →
        let B : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
        let jW : ∀ i, B i → ↥W := h4c2dGermRestrictedChartV1 r W
        (∀ i, IsOpen (h4c2dActualGermCapV1 O Ω r W i) ∧ Topology.IsOpenEmbedding (jW i)) ∧
        (∀ i, Set.range (fun x : B i => x.val.val) = h4c2dActualGermCapV1 O Ω r W i) ∧
        (∀ z : ↥W, ∃ (i : ι) (x : B i), jW i x = z) ∧
        (∀ i j, IsOpen (h4c2dActualGermOverlapV1 O Ω r W i j)) ∧
        (∀ i j (x : B i) (y : B j),
          jW i x = jW j y ↔
            x.val.val ∈ h4c2dActualGermOverlapV1 O Ω r W i j ∧
            h4c2dActualGermStepV1 O i j x.val.val = y.val.val) ∧
        (∀ i j, IsClosed {w : B i × B j |
          w.1.val.val ∈ h4c2dActualGermOverlapV1 O Ω r W i j ∧
          h4c2dActualGermStepV1 O i j w.1.val.val = w.2.val.val})

end ProjectiveTwistorEinsteinGerms.Cards
end
