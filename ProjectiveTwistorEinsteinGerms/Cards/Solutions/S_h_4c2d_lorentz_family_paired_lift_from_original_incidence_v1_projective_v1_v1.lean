module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_faithful_separated_representative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_literal_cap_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- B2 on one open neighbourhood of every retained complex or real occurrence,
    from the faithful old-chart representative, with no all-old-chart B2. -/
private def T_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1_projective_v1 : Prop :=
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
          ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z],
            H1FaithfulSeparatedRepresentativeV1 r (Set.range q) Z →
            ∃ (W : Set (Quotient r)), IsOpen W ∧ T2Space ↥W ∧
              ∃ (keep : ∀ u : ↥S, q u ∈ W),
                let B : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
                (∀ (u : ↥S) (i : ι) (y : P9Pt),
                  AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY (O u.val.1.1.1 u.val.1.1.2).phiY
                    (h4c2dRetainedSkyReadV1 O u.val) (i, y) →
                  (u.val.1.1, y) ∈ h4c2dActualGermCapV1 O Ω r W i ∧
                  ∃ x : B i, x.val.val = (u.val.1.1, y) ∧
                    h4c2dGermRestrictedChartV1 r W i x = ⟨q u, keep u⟩) ∧
                (∀ i j (p : H1PassiveParameterV1 k) (y z : P9Pt),
                  (p, y) ∈ h4c2dActualGermCapV1 O Ω r W i →
                  (p, z) ∈ h4c2dActualGermCapV1 O Ω r W j →
                  (∃ (ps : ℕ → H1PassiveParameterV1 k) (ys : ℕ → P9Pt),
                    (∀ n, ps n ∈ Ω ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
                    Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
                    Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
                  y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z)
end

-- Proof adapted from S_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

private theorem S_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1_projective_v1_v1
    (hInc : T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1)
    (hFaith : T_h_4c2d_h1_faithful_separated_representative_v1)
    (hB2 : T_h_4c2d_h1_literal_cap_b2_v1_projective_v1) :
    T_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P hRel Ω hΩ hΩF
  obtain ⟨r, hOpen, hExact, hRet⟩ := hInc F hRel Ω hΩ hΩF
  obtain ⟨r', _, hExact', useB2⟩ := hB2 F hRel Ω hΩ hΩF
  have hSame : r' = r := by
    apply Setoid.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    exact (hExact' i j x y).trans (hExact i j x y).symm
  subst r'
  refine ⟨r,hOpen,hExact,?_⟩
  intro Kc Kr realRay hSky hParms
  obtain ⟨q,hQ,hQeq,hAngle,hLocal⟩ := hRet Kc Kr realRay hSky hParms
  refine ⟨q,hQ,hQeq,hAngle,?_⟩
  intro Z _ _ hRep
  let W := ⋃ i, Set.range (fun x : ↥(hRep.cap i) => h4c2dGermQuotientChartV1 r i x.val)
  obtain ⟨hW,hKeep,hT2,-⟩ := hFaith r hOpen (Set.range q) hRep
  have keep : ∀ u, q u ∈ W := fun u => hKeep ⟨u,rfl⟩
  refine ⟨W,hW,hT2,keep,?_,useB2 W hW hT2⟩
  exact (hLocal W hW hT2 keep).1


end ProjectiveStep0
end

-- Local proposition from T_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- The same ordinary separated relative contact representative need
supply only one actual old cap containing each retained incidence.
All other old representatives of that same occurrence are returned by
the exact old quotient. In particular this does not suppose every label
in an earlier auxiliary closed-core selection lies in the cover caps. -/
private def T_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1_projective_v1 : Prop :=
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
        Kc ∪ Kr ⊆ F.base.pointCore → Prod.fst '' (Kc ∪ Kr) ⊆ Ω →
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
          ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z]
            (chart : ι → Set Z) (cap : ∀ i, Set (A i))
            (coord : ∀ i, ↥(chart i) ≃ₜ ↥(cap i)),
            (∀ i, IsOpen (chart i)) → (∀ i, IsOpen (cap i)) →
            (∀ i j (x : ↥(chart i)) (y : ↥(chart j)),
              x.val = y.val ↔
              let v := (coord i x).val.val
              let w := (coord j y).val.val
              v.1 = w.1 ∧ AtlasSame (O v.1.1 v.1.2).OY (O v.1.1 v.1.2).phiY
                (i,v.2) (j,w.2)) →
            (∀ u : ↥S, ∃ (i : ι) (x : ↥(chart i)),
              let v := (coord i x).val.val
              v.1 = u.val.1.1 ∧
              AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
                (O u.val.1.1.1 u.val.1.1.2).phiY
                (h4c2dRetainedSkyReadV1 O u.val) (i,v.2)) →
            ∃ (W : Set (Quotient r)), IsOpen W ∧ T2Space ↥W ∧
              ∃ (keep : ∀ u : ↥S, q u ∈ W),
                let B : ι → Type := fun i => ↥(h4c2dGermRestrictedLocusV1 r W i)
                (∀ (u : ↥S) (i : ι) (y : P9Pt),
                  AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY (O u.val.1.1.1 u.val.1.1.2).phiY
                    (h4c2dRetainedSkyReadV1 O u.val) (i, y) →
                  (u.val.1.1, y) ∈ h4c2dActualGermCapV1 O Ω r W i ∧
                  ∃ x : B i, x.val.val = (u.val.1.1, y) ∧
                    h4c2dGermRestrictedChartV1 r W i x = ⟨q u, keep u⟩) ∧
                (∀ i j (p : H1PassiveParameterV1 k) (y z : P9Pt),
                  (p, y) ∈ h4c2dActualGermCapV1 O Ω r W i →
                  (p, z) ∈ h4c2dActualGermCapV1 O Ω r W j →
                  (∃ (ps : ℕ → H1PassiveParameterV1 k) (ys : ℕ → P9Pt),
                    (∀ n, ps n ∈ Ω ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
                    Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
                    Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
                  y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z)
end

-- Proof adapted from S_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

private theorem S_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1_projective_v1_v1
    (hAll : T_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1_projective_v1) :
    T_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P hRel Ω hΩ hΩF
  obtain ⟨r,hOpen,hExact,hOut⟩ := hAll F hRel Ω hΩ hΩF
  refine ⟨r,hOpen,hExact,?_⟩
  intro Kc Kr realRay hCore hParams
  have hSky : Kc ∪ Kr ⊆ F.skyParent := fun _ hu => F.skyParent_core (hCore hu)
  obtain ⟨q,hQ,hQeq,hAngle,hB2⟩ := hOut Kc Kr realRay hSky hParams
  refine ⟨q,hQ,hQeq,hAngle,?_⟩
  intro Z _ _ chart cap coord hChart hOp hEq hCover
  let e (i : ι) : ↥(cap i) → Z := Subtype.val ∘ (coord i).symm
  have hEmb (i : ι) : IsOpenEmbedding (e i) :=
    (hChart i).isOpenEmbedding_subtypeVal.comp (coord i).symm.isOpenEmbedding
  have hPin (i j : ι) (x : ↥(cap i)) (y : ↥(cap j)) :
      e i x = e j y ↔
        x.val.val.1 = y.val.val.1 ∧
        AtlasSame (O x.val.val.1.1 x.val.val.1.2).OY (O x.val.val.1.1 x.val.val.1.2).phiY
          (i,x.val.val.2) (j,y.val.val.2) := by
    simpa only [e,Function.comp_apply,Homeomorph.apply_symm_apply] using
      hEq i j ((coord i).symm x) ((coord j).symm y)
  have hRep : H1FaithfulSeparatedRepresentativeV1 r (Set.range q) Z := by
    refine ⟨cap,hOp,e,hEmb,?_,?_⟩
    · intro i j x y
      constructor
      · intro h
        exact (hExact i j x.val y.val).mpr ((hPin i j x y).mp h)
      · intro h
        obtain ⟨hp,hAtlas⟩ := (hExact i j x.val y.val).mp h
        exact (hPin i j x y).mpr ⟨hp,hAtlas⟩
    · rintro z ⟨u,rfl⟩
      obtain ⟨i,x₀,hParam,hAtlas⟩ := hCover u
      let x := coord i x₀
      let y := h4c2dRetainedSkyReadV1 O u.val
      obtain ⟨hY,hQY⟩ := hQ u
      have hEq : r.r (Sigma.mk y.1 ⟨(u.val.1.1,y.2),hY⟩) (Sigma.mk i x.val) :=
        (hExact y.1 i ⟨(u.val.1.1,y.2),hY⟩ x.val).mpr ⟨hParam.symm,hAtlas⟩
      refine ⟨i,x,?_⟩
      rw [hQY]
      exact (Quotient.sound hEq).symm
  exact hB2 hRep


end ProjectiveStep1
end

-- Local proposition from T_h_4c2d_h1_old_parent_radius_from_original_incidence_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- Original H.1 separated coordinates give one cap per retained central
incidence, the same old quotient gives B2 near every retained chart
representative, and compactness gives a positive common radius into the
original assigned old operator parents. Existing chart labels are preserved. -/
private def T_h_4c2d_h1_old_parent_radius_from_original_incidence_v1_projective_v1 : Prop :=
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
      let Kc : Set (H1PassivePointV1 k) :=
        {w | w ∈ F.base.pointCore ∧ w.1 ∈ Ω ∧ w.2 = 0}
      let S := h4c2dRetainedSkyInputsV1 Kc ∅ (fun _ => False)
        ∃ q : ↥S → Quotient r,
          (∀ u : ↥S,
            let y := h4c2dRetainedSkyReadV1 O u.val
            ∃ h : (u.val.1.1, y.2) ∈ h4c2dActualGermChartV1 O Ω y.1,
              q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1, y.2), h⟩) ∧
          ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z]
            (chart : ι → Set Z) (cap : ∀ i, Set (A i))
            (coord : ∀ i, ↥(chart i) ≃ₜ ↥(cap i)),
            (∀ i, IsOpen (chart i)) → (∀ i, IsOpen (cap i)) →
            (∀ i j (x : ↥(chart i)) (y : ↥(chart j)),
              x.val = y.val ↔
              let v := (coord i x).val.val
              let w := (coord j y).val.val
              v.1 = w.1 ∧ AtlasSame (O v.1.1 v.1.2).OY (O v.1.1 v.1.2).phiY
                (i,v.2) (j,w.2)) →
            (∀ u : ↥S, ∃ (i : ι) (x : ↥(chart i)),
              let v := (coord i x).val.val
              v.1 = u.val.1.1 ∧
              AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
                (O u.val.1.1.1 u.val.1.1.2).phiY
                (h4c2dRetainedSkyReadV1 O u.val) (i,v.2)) →
            ∃ (W : Set (Quotient r)),
              (∀ i, IsOpen (h4c2dActualGermCapV1 O Ω r W i)) ∧
              (∀ p ∈ Ω, (p,(0 : MPt)) ∈ F.base.pointCore →
                ∀ (i : ι) (a b : Bool) (z : ℂ × ℂ),
                  let q₀ := (O p.1 p.2).Q 0 a b z
                  AtlasInChart (O p.1 p.2).OY q₀ i →
                  (p,atlasCoord (O p.1 p.2).phiY q₀ i) ∈ h4c2dActualGermCapV1 O Ω r W i) ∧
              (∀ i j (p : H1PassiveParameterV1 k) (y z : P9Pt),
                  (p, y) ∈ h4c2dActualGermCapV1 O Ω r W i →
                  (p, z) ∈ h4c2dActualGermCapV1 O Ω r W j →
                  (∃ (ps : ℕ → H1PassiveParameterV1 k) (ys : ℕ → P9Pt),
                    (∀ n, ps n ∈ Ω ∧ ys n ∈ (O (ps n).1 (ps n).2).OY i j) ∧
                    Tendsto ps atTop (nhds p) ∧ Tendsto ys atTop (nhds y) ∧
                    Tendsto (fun n => (O (ps n).1 (ps n).2).phiY i j (ys n)) atTop (nhds z)) →
                  y ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y = z) ∧
              (∀ (i j : ι) (p : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ), p ∈ Ω →
        ((p, (0 : MPt)), v₁) ∈ F.base.labelledCore i →
        ((p, (0 : MPt)), v₂) ∈ F.base.labelledCore j →
        let Q := O p.1 p.2
        let y₁ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch i).1 (Q.modPatch i).2 (v₁ 0,v₁ 1)) i
        let y₂ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch j).1 (Q.modPatch j).2 (v₂ 0,v₂ 1)) j
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) ∧
              (∀ (K : Set (H1PassiveParameterV1 k)),
                IsCompact K → K ⊆ Ω →
                 ∃ ε_ov : ℝ, 0 < ε_ov ∧
                   ∀ (a₁ a₂ : ι) (p p₁ p₂ : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ) (y₁ y₂ : P9Pt),
                     p ∈ Ω → p₁ ∈ K → p₂ ∈ K →
                     ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore a₁ →
                     ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore a₂ →
                     dist p p₁ < ε_ov → dist p p₂ < ε_ov →
                     y₁ ∈ (O p.1 p.2).OY a₁ a₂ → (O p.1 p.2).phiY a₁ a₂ y₁ = y₂ →
                     dist y₁ (atlasCoord (O p₁.1 p₁.2).phiY
                       ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch a₁).1 ((O p₁.1 p₁.2).modPatch a₁).2 (v₁ 0, v₁ 1)) a₁) < ε_ov →
                     dist y₂ (atlasCoord (O p₂.1 p₂.2).phiY
                       ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch a₂).1 ((O p₂.1 p₂.2).modPatch a₂).2 (v₂ 0, v₂ 1)) a₂) < ε_ov →
                     ∃ b : β, (F.base.opParent b).i = a₁ ∧ (F.base.opParent b).j = a₂ ∧
                       p ∈ (F.base.opParent b).param ∧
                       f1ContactToPhase y₁ 1 ∈ (F.base.opParent b).U_i ∧
                       f1ContactToPhase y₂ 1 ∈ (F.base.opParent b).U_j)
end

-- Proof adapted from S_h_4c2d_h1_old_parent_radius_from_original_incidence_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

private theorem S_h_4c2d_h1_old_parent_radius_from_original_incidence_v1_projective_v1_v1
    (hSup : T_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1_projective_v1)
    (hOpenGerm : T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1)
    (hRad : T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1) :
    T_h_4c2d_h1_old_parent_radius_from_original_incidence_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P hRel Ω hΩ hΩF
  obtain ⟨r,hOpen,hExact,hB2⟩ := hSup F hRel Ω hΩ hΩF
  obtain ⟨r',_,hExact',hCaps⟩ := hOpenGerm F hRel Ω hΩ hΩF
  have hSame : r' = r := by
    apply Setoid.ext
    rintro ⟨i,x⟩ ⟨j,y⟩
    exact (hExact' i j x y).trans (hExact i j x y).symm
  subst r'
  refine ⟨r,hOpen,hExact,?_⟩
  let Kc : Set (H1PassivePointV1 k) :=
    {w | w ∈ F.base.pointCore ∧ w.1 ∈ Ω ∧ w.2 = 0}
  have hCCore : Kc ∪ (∅ : Set (H1PassivePointV1 k)) ⊆ F.base.pointCore := by
    rintro w (hw|hw)
    · exact hw.1
    · exact hw.elim
  have hParams : Prod.fst '' (Kc ∪ (∅ : Set (H1PassivePointV1 k))) ⊆ Ω := by
    rintro _ ⟨w,(hw|hw),rfl⟩
    · exact hw.2.1
    · exact hw.elim
  obtain ⟨q,hQ,_,_,hG⟩ := hB2 Kc ∅ (fun _ => False) hCCore hParams
  refine ⟨q,hQ,?_⟩
  intro Z _ _ chart cap coord hChart hCap hEq hCover
  obtain ⟨W,hW,hT2,keep,hRead,hB⟩ := hG chart cap coord hChart hCap hEq hCover
  have hCentre : ∀ p ∈ Ω, (p,(0 : MPt)) ∈ F.base.pointCore →
      ∀ (i : ι) (a b : Bool) (z : ℂ × ℂ),
        let q₀ := (O p.1 p.2).Q 0 a b z
        AtlasInChart (O p.1 p.2).OY q₀ i →
        (p,atlasCoord (O p.1 p.2).phiY q₀ i) ∈ h4c2dActualGermCapV1 O Ω r W i := by
    intro p hp hpCore i a b z q₀ hi
    let u : ↥(h4c2dRetainedSkyInputsV1 Kc ∅ (fun _ => False)) :=
      ⟨((p,(0 : MPt)),a,b,z), Or.inl ⟨hpCore,hp,rfl⟩⟩
    exact (hRead u i (atlasCoord (O p.1 p.2).phiY q₀ i) ⟨hi,rfl⟩).1
  have hCenterB2 : ∀ (i j : ι) (p : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ), p ∈ Ω →
      ((p, (0 : MPt)), v₁) ∈ F.base.labelledCore i →
      ((p, (0 : MPt)), v₂) ∈ F.base.labelledCore j →
      let Q := O p.1 p.2
      let y₁ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch i).1 (Q.modPatch i).2 (v₁ 0,v₁ 1)) i
      let y₂ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch j).1 (Q.modPatch j).2 (v₂ 0,v₂ 1)) j
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (u : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω ∧ u m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
        Tendsto ps atTop (nhds p) ∧ Tendsto u atTop (nhds y₁) ∧
        Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (u m)) atTop (nhds y₂)) →
      y₁ ∈ Q.OY i j ∧ Q.phiY i j y₁ = y₂ := by
    intro i j p v₁ v₂ hp hv₁ hv₂ Q y₁ y₂ hSeq
    have hpCore := (F.base.labelledCore_actual i _ hv₁).1
    have hMod := F.base.locally_standard (p,0) (F.base.pointCore_subset hpCore)
    have hI := ((hMod.2.1 i (v₁ 0,v₁ 1) 1).mp (F.base.labelledCore_actual i _ hv₁).2).2
    have hJ := ((hMod.2.1 j (v₂ 0,v₂ 1) 1).mp (F.base.labelledCore_actual j _ hv₂).2).2
    exact hB i j p y₁ y₂
      (hCentre p hp hpCore i (Q.modPatch i).1 (Q.modPatch i).2 (v₁ 0,v₁ 1) hI)
      (hCentre p hp hpCore j (Q.modPatch j).1 (Q.modPatch j).2 (v₂ 0,v₂ 1) hJ) hSeq
  refine ⟨W,fun i => ((hCaps W hW hT2).1 i).1,hCentre,hB,hCenterB2,?_⟩
  intro K hK hKΩ
  exact hRad F K Ω hΩ hΩF hK hKΩ hCenterB2


end ProjectiveStep2
end

-- Proof adapted from S_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep3

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- `h4ConjParamV1` is an involution. -/
private theorem s3_conjParam_conjParam {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (funext fun i => star_star (p.1 i)) (star_star p.2)

private theorem S_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1_v1
    (hCaps : T_h_4c2d_h1_old_parent_radius_from_original_incidence_v1_projective_v1)
    (h31 : T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1)
    (hProd : T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1)
    (h34 : T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1)
    (h35 : T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1) :
    T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F P_sky K_sym Ω₀ hRel hP
    A Kc S Z _ _ cap e hOpen hEmb hEq hCover
  have hP' := hP
  obtain ⟨hKc, hKne, hKRet, hKsym, hΩ₀o, hKΩ₀, hΩF, -, hΩL⟩ := hP'
  obtain ⟨r, -, -, _, -, hBuildW⟩ := hCaps F hRel Ω₀ hΩ₀o hΩF
  let chart (i : ι) := Set.range (e i)
  let coord (i : ι) : ↥(chart i) ≃ₜ ↥(cap i) := (hEmb i).isEmbedding.toHomeomorph.symm
  have hEval (i : ι) (x : ↥(chart i)) : e i (coord i x) = x.val := by
    exact congrArg Subtype.val ((hEmb i).isEmbedding.toHomeomorph.apply_symm_apply x)
  have hOldEq (i j : ι) (x : ↥(chart i)) (y : ↥(chart j)) :
      x.val = y.val ↔
        let v := (coord i x).val.val
        let w := (coord j y).val.val
        v.1 = w.1 ∧ AtlasSame (O v.1.1 v.1.2).OY (O v.1.1 v.1.2).phiY (i,v.2) (j,w.2) := by
    simpa only [hEval] using hEq i j (coord i x) (coord j y)
  have hOldCover (u : ↥S) : ∃ (i : ι) (x : ↥(chart i)),
      let v := (coord i x).val.val
      v.1 = u.val.1.1 ∧
      AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
        (O u.val.1.1.1 u.val.1.1.2).phiY (h4c2dRetainedSkyReadV1 O u.val) (i,v.2) := by
    obtain ⟨i,x,hx,hy⟩ := hCover u
    refine ⟨i,(coord i).symm x,?_⟩
    simp only [Homeomorph.apply_symm_apply]
    exact ⟨hx,hy⟩
  obtain ⟨W, hCapOpen, hKeep, hCapB2, hOldB2, _⟩ :=
    hBuildW chart cap coord (fun i => (hEmb i).2) hOpen hOldEq hOldCover
  have hReadCap (p : H1PassiveParameterV1 k) (hp : p ∈ Ω₀)
      (hCore : (p, (0 : MPt)) ∈ F.base.pointCore) (i : ι) (y : P9Pt)
      (hy : ∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i,y) ((O p.1 p.2).Q 0 b c w)) :
      (p,y) ∈ h4c2dActualGermCapV1 O Ω₀ r W i := by
    obtain ⟨b, c, w, hy⟩ := hy
    let P := O p.1 p.2
    let q₀ := P.Q 0 b c w
    have hAt : IsHoloAtlas 5 P.UY P.OY P.phiY :=
      (F.base.fibre p (F.param_subset (hΩF hp))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hStep : P.phiY i q₀.1 y = q₀.2 := hy.2
    have hIn : AtlasInChart P.OY q₀ i := by
      change q₀.2 ∈ P.OY q₀.1 i
      rw [← hStep]
      exact hAt.2.2.2.2.1 i q₀.1 hy.1
    have hRead : atlasCoord P.phiY q₀ i = y := by
      change P.phiY q₀.1 i q₀.2 = y
      rw [← hStep]
      exact hAt.2.2.2.2.2.1 i q₀.1 y hy.1
    have h := hKeep p hp hCore i b c w hIn
    change (p,atlasCoord P.phiY q₀ i) ∈ _ at h
    rwa [hRead] at h
  obtain ⟨-, h31b, -⟩ := h31
  have hCentral (p₀ : H1PassiveParameterV1 k) (hp₀ : p₀ ∈ K_sym)
      (p : H1PassiveParameterV1 k) (hp : p = p₀ ∨ p = h4ConjParamV1 p₀) :
      p ∈ Ω₀ ∧ (p, (0 : MPt)) ∈ F.base.pointCore := by
    have hpK : p ∈ K_sym := by
      rcases hp with h | h
      · rw [h]; exact hp₀
      · rw [h]; exact hKsym p₀ hp₀
    exact ⟨hKΩ₀ hpK, F.base.pointCore_center p (hKRet hpK)⟩
  obtain ⟨-, h35b, h35c, h35d, -⟩ := h35
  have hLsym : ∀ p ∈ Ω₀,
      L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2) :=
    fun p hp => (hΩL p hp).1
  -- S3.1 (2): cone flat, decoded metric, symmetric normal family, local comparison families
  obtain ⟨f₁, Ω_c, r_G, ρ_in, B_N, G, gN, φ_exp, ψ_exp, hS₁o, hcore, hflat, hroot,
    hΩco, hKΩc, hΩcΩ, -, hΩcsym, hrG, hρ, hBN, hLan, hGan, -, hGp, hgNan, hgNb, hφan, hψan,
    hNp, h2c⟩ := h31b F K_sym Ω₀ hP
      (fun p₀ hp₀ p hp i j y z hy hz hSeq =>
        let hc := hCentral p₀ hp₀ p hp
        hCapB2 i j p y z
          (hReadCap p hc.1 hc.2 i y hy) (hReadCap p hc.1 hc.2 j z hz) hSeq)
  -- S3.5 (2a): J.7 duality family on a symmetric open `Ω₁`, `K_sym ⊆ Ω₁ ⊆ Ω_c`
  obtain ⟨Ω₁, ρ_N, r_N, K_N, Tm_N, F_N, γ_N, P_LT, hΩ₁o, hKΩ₁, hΩ₁Ωc, -, -, hΩ₁sym, -,
    hdual⟩ := h35b L K_sym Ω_c r_G ρ_in B_N G gN φ_exp ψ_exp hKc hKsym hΩco hKΩc hΩcsym
      hrG hρ hBN hLan (fun p hp => hLsym p (hΩcΩ hp)) hgNan hgNb hφan hψan
      (fun p hp => by
        obtain ⟨h0, hNE, hEG, -, -, -, -, hiφ, hiψ, hψφ, hφψ, hσ⟩ := hNp p hp
        exact ⟨h0, hNE, hEG, hiφ, hiψ, hψφ, hφψ, hσ⟩)
  have hΩ₁Ω : Ω₁ ⊆ Ω₀ := Set.Subset.trans hΩ₁Ωc hΩcΩ
  -- S3.3x local chart producer on `Ω₁`, then S3.4 (1) with `Ω₁` in the role of its `Ω₀`
  have hprod := hProd F K_sym Ω₀ Ω_c Ω₁ f₁ φ_exp ψ_exp hP r W hCapOpen hKeep
    (fun i j p _ y hy z hz hSeq => hCapB2 i j p y z hy hz hSeq)
    hflat hroot hΩco hΩcΩ hΩcsym h2c
    hΩ₁o hKΩ₁ hΩ₁Ωc hΩ₁sym
  obtain ⟨M, paramSwap, Ω, ρ_base, n, ref, chartSwap, R, h_to, h_from, J_aff_orig, J_aff,
    U_tgt, U_sq, U_ov, JOp, TOp, ZOp, jMod, comp, V_mod, V_mid, V_sq, q0, rZ, rTh, phi_st,
    straight, iso, isoInv, τ_J, W_gl, P_gl, -, hcovo, hKcov, hcovΩ₁, hpair, hchart, hglue,
    hW3, hcoc, hgev⟩ := h34 F K_sym Ω₁ f₁ φ_exp ψ_exp hKc hKne hKsym hΩ₁o hKΩ₁
      (Set.Subset.trans hΩ₁Ω hΩF) hΩ₁sym
      (fun i j p v₁ v₂ hp hv₁ hv₂ ⟨ps, ys, hSeq, hpt, hy, hz⟩ =>
        hOldB2 i j p v₁ v₂ (hΩ₁Ω hp) hv₁ hv₂
          ⟨ps, ys, fun m => ⟨hΩ₁Ω (hSeq m).1, (hSeq m).2⟩, hpt, hy, hz⟩)
      hprod
  have hcovΩc : (⋃ m : Fin M, Ω m) ⊆ Ω_c := Set.Subset.trans hcovΩ₁ hΩ₁Ωc
  have hcovsym : ∀ p ∈ (⋃ m : Fin M, Ω m), h4ConjParamV1 p ∈ (⋃ m : Fin M, Ω m) := by
    intro p hp
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨paramSwap m, ?_⟩
    rw [(hpair m).2.2.1]
    show h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω m
    rw [s3_conjParam_conjParam]
    exact hm
  -- S3.5 (2b): restrict the duality family to the union of the cover
  have hdual' := h35c L Ω₁ (⋃ m : Fin M, Ω m) r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N
    P_LT hcovo hcovΩ₁ hcovsym hdual
  -- S3.5 (3): finite jets and complex conditioned-diagram compatibility
  have hjets := h35d F f₁ M paramSwap Ω ρ_base n ref chartSwap R h_to h_from J_aff_orig J_aff
    U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh phi_st straight iso isoInv
    τ_J r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
    (fun m => (hchart m).1)
    (fun m p hp => hLsym p (hΩ₁Ω ((hpair m).2.1 hp))) hdual'
  exact ⟨f₁, M, paramSwap, Ω, ρ_base, n, ref, chartSwap, R, h_to, h_from, J_aff_orig, J_aff,
    U_tgt, U_sq, U_ov, JOp, TOp, ZOp, jMod, comp, V_mod, V_mid, V_sq, q0, rZ, rTh, phi_st,
    straight, iso, isoInv, τ_J, W_gl, P_gl, r_G, ρ_N, r_N, K_N, Tm_N, G, gN, F_N, φ_exp, ψ_exp,
    γ_N, P_LT,
    ⟨hS₁o, hcore, hflat, hroot, hcovo, hKcov, Set.Subset.trans hcovΩ₁ hΩ₁Ω,
    fun m => ⟨(hpair m).1, Set.Subset.trans (hpair m).2.1 hΩ₁Ω, (hpair m).2.2.1,
      (hpair m).2.2.2⟩,
    fun j l => (hGan j l).mono (Set.prod_mono hcovΩc (Set.Subset.refl _)),
    fun p hp => hGp p (hcovΩc hp),
    fun m => ⟨(hchart m).1, (hchart m).2.1⟩,
    hglue, hW3, hcoc, hgev, hdual', hjets⟩,
    fun m => (hchart m).2.2⟩


end ProjectiveStep3
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1_v1
    (arg0 : T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1)
    (arg1 : T_h_4c2d_h1_faithful_separated_representative_v1)
    (arg2 : T_h_4c2d_h1_literal_cap_b2_v1_projective_v1)
    (arg3 : T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1)
    (arg4 : T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1)
    (arg5 : T_h_4c2d_lorentz_family_normal_metric_and_aff_central_b2_v1_projective_v1)
    (arg6 : T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1)
    (arg7 : T_h_4c2d_lorentz_family_compact_cover_gluing_old_centers_v1_projective_v1)
    (arg8 : T_h_4c2d_lorentz_family_j7_jets_diagram_v1_projective_v1) :
    T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1 := by
  have aux0 : T_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_h1_faithful_to_all_retained_cap_b2_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2)
  have aux1 : T_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1_projective_v1 := @ProjectiveStep1.S_h_4c2d_h1_b2_from_one_original_cap_each_incidence_v1_projective_v1_v1 (@aux0)
  have aux2 : T_h_4c2d_h1_old_parent_radius_from_original_incidence_v1_projective_v1 := @ProjectiveStep2.S_h_4c2d_h1_old_parent_radius_from_original_incidence_v1_projective_v1_v1 (@aux1) (@arg3) (@arg4)
  exact @ProjectiveStep3.S_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1_v1 (@aux2) (@arg5) (@arg6) (@arg7) (@arg8)

end ProjectiveTwistorEinsteinGerms.Cards
end
