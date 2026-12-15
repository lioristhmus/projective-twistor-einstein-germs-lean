module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_relative_germ_incidence_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compact_retained_quadric_image_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compact_exact_quotient_pairwise_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_hausdorff_open_germ_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_literal_cap_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_topological_closed_star_without_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_restrict_same_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_compact_old_incidence_image_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

/-- The whole old sky image over a compact retained point core is compact
in the actual relative quotient, before any separated-germ choice. -/
private def T_h_4c2d_compact_old_incidence_image_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    {P : Set (H1PassivePointV1 k)},
    H1RelativeContactSkyCoordinatesV1 F.param P
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O) →
    ∀ (Ω : Set (H1PassiveParameterV1 k)), IsOpen Ω → Ω ⊆ F.param →
    ∀ (K : Set (H1PassivePointV1 k)), IsCompact K → K ⊆ F.skyParent → K ⊆ P → Prod.fst '' K ⊆ Ω →
    let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
    ∃ (r : Setoid (Sigma A)) (Q : Bool → Bool → ↥K × (ℂ × ℂ) → Quotient r)
      (π : Quotient r → H1PassiveParameterV1 k),
      Continuous π ∧ (∀ i (x : A i), π (h4c2dGermQuotientChartV1 r i x) = x.val.1) ∧
      IsOpenMap (Quotient.mk r) ∧
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) ∧
      (∀ a b (u : ↥K × (ℂ × ℂ)),
        let q := (O u.1.val.1.1 u.1.val.1.2).Q u.1.val.2 a b u.2
        ∃ h : (u.1.val.1,q.2) ∈ h4c2dActualGermChartV1 O Ω q.1,
          Q a b u = h4c2dGermQuotientChartV1 r q.1 ⟨(u.1.val.1,q.2),h⟩) ∧
      (∀ a b, Continuous (Q a b)) ∧
      IsCompact {x | ∃ (p : ↥K) (a b : Bool) (z : ℂ × ℂ), Q a b (p,z) = x}
end

-- Proof adapted from S_h_4c2d_compact_old_incidence_image_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

private theorem S_h_4c2d_compact_old_incidence_image_v1_projective_v1_v1
    (hRet : T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1)
    (hWin : T_h_4c2d_actual_relative_germ_incidence_window_v1)
    (hQuad : T_h_4c2d_compact_retained_quadric_image_v1) :
    T_h_4c2d_compact_old_incidence_image_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P hRel Ω hΩ hSub K hK hSK hPK hOK
  obtain ⟨r, hOpen, hr, hMake⟩ := hRet F hRel Ω hΩ hSub
  let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
  let S := h4c2dRetainedSkyInputsV1 K ∅ (fun _ => False)
  obtain ⟨q, hqRead, -, hqSame, -⟩ := hMake K ∅ (fun _ => False)
    (by simpa only [union_empty] using hSK) (by simpa only [union_empty] using hOK)
  let pack (a b : Bool) (u : ↥K × (ℂ × ℂ)) : ↥S :=
    ⟨(u.1.val,a,b,u.2),Or.inl u.1.property⟩
  let Q (a b : Bool) (u : ↥K × (ℂ × ℂ)) := q (pack a b u)
  let lift (u : ↥K × (ℂ × ℂ)) : H1PassivePointV1 k × (ℂ × ℂ) := (u.1.val,u.2)
  have hLift : Continuous lift :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hAtlas (p : H1PassiveParameterV1 k) (hp : p ∈ Ω) :
      IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
    (F.base.fibre p (F.param_subset (hSub hp))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCaps (i : ι) : IsOpen (h4c2dActualGermCapV1 O Ω r univ i) := by
    have hEq : h4c2dActualGermCapV1 O Ω r univ i =
        (Prod.fst ⁻¹' Ω) ∩
          h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2)) i i := by
      ext x
      constructor
      · rintro ⟨⟨hp,hx⟩,_⟩
        refine ⟨hp,hSub hp,?_⟩
        change x.2 ∈ (O x.1.1 x.1.2).OY i i
        rw [((hAtlas x.1 hp).2.2.1 i).1]
        exact hx
      · rintro ⟨hp,_,hx⟩
        exact ⟨⟨hp,((hAtlas x.1 hp).2.1 i i).2 hx⟩,Set.mem_univ _⟩
    rw [hEq]
    exact (hΩ.preimage continuous_fst).inter (hRel.overlap_open i i)
  obtain ⟨π, hπ, hπChart, hLocal⟩ := hWin O Ω hRel r hr univ hCaps
  let incl (q : Quotient r) : ↥(univ : Set (Quotient r)) := ⟨q, Set.mem_univ _⟩
  have hIncl : Continuous incl := continuous_id.subtype_mk _
  have hProj (i : ι) (x : A i) : (π ∘ incl) (h4c2dGermQuotientChartV1 r i x) = x.val.1 :=
    hπChart i ⟨x,Set.mem_univ _⟩
  have hCont (a b : Bool) : Continuous (Q a b) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    let P₀ := O u.1.val.1.1 u.1.val.1.2
    let w := P₀.Q u.1.val.2 a b u.2
    obtain ⟨hu,_⟩ := hqRead (pack a b u)
    have hdiag := (hAtlas u.1.val.1 hu.1).2.2.1 w.1
    have hwIn : AtlasInChart P₀.OY w w.1 := by
      change w.2 ∈ P₀.OY w.1 w.1
      rw [hdiag.1]
      exact hu.2
    have hwEq : atlasCoord P₀.phiY w w.1 = w.2 := hdiag.2 _ hu.2
    have hcap : (u.1.val.1,atlasCoord P₀.phiY w w.1) ∈ h4c2dActualGermCapV1 O Ω r univ w.1 := by
      rw [hwEq]
      exact ⟨hu,Set.mem_univ _⟩
    obtain ⟨_,N,hNo,huN,_,e,he,hWhere⟩ :=
      hLocal a b w.1 (lift u) (hPK u.1.property) hwIn hcap
    let U := lift ⁻¹' N
    have hUo : IsOpen U := hNo.preimage hLift
    let into (v : ↥U) : ↥N := ⟨lift v.val,v.property⟩
    have hInto : Continuous into :=
      (hLift.comp continuous_subtype_val).subtype_mk _
    have hL (v : ↥U) : Q a b v.val = (e (into v)).val := by
      let qv := (O v.val.1.val.1.1 v.val.1.val.1.2).Q v.val.1.val.2 a b v.val.2
      obtain ⟨hv,hvEq⟩ := hqRead (pack a b v.val)
      let oldX : A qv.1 := ⟨(v.val.1.val.1,qv.2),hv⟩
      obtain ⟨_,hvI,y,hy,hye,_⟩ := hWhere (into v)
      calc
        Q a b v.val = h4c2dGermQuotientChartV1 r qv.1 oldX := hvEq
        _ = h4c2dGermQuotientChartV1 r w.1 y.val := by
          apply Quotient.sound
          apply (hr qv.1 w.1 oldX y.val).mpr
          change v.val.1.val.1 = y.val.val.1 ∧
            AtlasSame _ _ qv (w.1,y.val.val.2)
          rw [hy]
          exact ⟨rfl,hvI,rfl⟩
        _ = (e (into v)).val := (congrArg Subtype.val hye).symm
    have hContU : Continuous (fun v : ↥U => Q a b v.val) := by
      have hE : Continuous (fun v : ↥U => (e (into v)).val) :=
        continuous_subtype_val.comp (he.comp hInto)
      exact hE.congr (fun v => (hL v).symm)
    exact ((continuousOn_iff_continuous_domRestrict.mpr hContU) u huN).continuousAt (hUo.mem_nhds huN)
  refine ⟨r,Q,π ∘ incl,hπ.comp hIncl,hProj,hOpen,hr,(fun a b u => hqRead (pack a b u)),hCont,?_⟩
  exact hQuad K Q hK (fun a b => (hCont a b).continuousOn)
    (fun p a b c d z w h =>
      (hqSame p.val a b c d z w (Or.inl p.property) (Or.inl p.property)).mpr h)


end ProjectiveStep0
end

-- Local proposition from T_h_4c2d_actual_common_slice_on_fixed_old_reference_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- Actual finite simultaneous contact re-read over one fixed original
reference. J indexes the already chosen reads (for instance three
source and three target members). No relocation of x or i₀. -/
private def T_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_projective_v1 : Prop :=
  ∀
    {k : ℕ} {ι V E U C α β X J : Type} [Finite J]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    [TopologicalSpace X] [T2Space X]
    {a : GenerationInput k} {Tin Rad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rad D L O sites)
    {Ω : Set (H1PassiveParameterV1 k)} {Kc Kr : Set (H1PassivePointV1 k)}
    {realRay : H4RetainedSkyInputV1 k → Prop}
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := X) F Ω Kc Kr realRay)
    (_hΩ : IsOpen Ω) (_hΩF : Ω ⊆ F.param)
    (i₀ : ι) (w₀ : ↥(H.chart i₀)) (i : J → ι)
    (Y U : J → Set (H1PassiveParameterV1 k × P9Pt))
    (old native : J → H1PassiveParameterV1 k → P9Pt → X)
    (R : ∀ b, H4S3OriginalReadOnRelativeOpenV1 (Y b) (old b) (U b) (native b))
    (_hY : ∀ b, IsOpen (Y b)) (_hU : ∀ b, IsOpen (U b))
    (_hOld : ∀ b (c : ↥(H.cap (i b))),
      old b c.val.val.1 c.val.val.2 = ((H.coord (i b)).symm c).val)
    (_hActive : ∀ b, ∃ c : ↥(H.cap (i b)),
      c.val.val ∈ Y b ∧ ((H.coord (i b)).symm c).val = w₀.val),
    ∃ (G : Set (H1PassiveParameterV1 k × P9Pt))
      (ref : H1PassiveParameterV1 k → P9Pt → X)
      (V' : J → Set (H1PassiveParameterV1 k × P9Pt))
      (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (V' b) (native b)),
      IsOpen G ∧ (H.coord i₀ w₀).val.val ∈ G ∧
      (∀ c : ↥(H.cap i₀), ref c.val.val.1 c.val.val.2 = ((H.coord i₀).symm c).val) ∧
      ∀ b, IsOpen (V' b) ∧ V' b ⊆ U b ∧
        (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ ((R b).toRef p v)) ∧
        (B b).fromRef = (fun p v => (R b).fromRef p ((O p.1 p.2).phiY i₀ (i b) v)) ∧
        (B b).toFactor = (fun p v =>
          (O p.1 p.2).cY (i b) i₀ ((R b).toRef p v) * (R b).toFactor p v)
end

-- Proof adapted from S_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- Two directions of the same original relative chart transition. -/
private theorem dot2009_actual_old_joint_contact
    (hPhase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (i j : ι) :
    let G := h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2))
    let T := fun (a b : ι) (p : H1PassiveParameterV1 k) y => (O p.1 p.2).phiY a b y
    let c := fun (p : H1PassiveParameterV1 k) y => (O p.1 p.2).cY i j y
    AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt => T i j z.1 z.2) (G i j) ∧
    AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt => T j i z.1 z.2) (G j i) ∧
    AnalyticOnNhd ℂ (fun z : H1PassiveParameterV1 k × P9Pt => c z.1 z.2) (G i j) ∧
    (∀ z ∈ G i j, (z.1,T i j z.1 z.2) ∈ G j i ∧
      T j i z.1 (T i j z.1 z.2) = z.2 ∧ c z.1 z.2 ≠ 0 ∧
      ∀ v : P9Pt, p81ContactForm (T i j z.1 z.2)
        (fderiv ℂ (T i j z.1) z.2 v) = c z.1 z.2 * p81ContactForm z.2 v) ∧
    (∀ z ∈ G j i, (z.1,T j i z.1 z.2) ∈ G i j ∧ T i j z.1 (T j i z.1 z.2) = z.2) := by
  intro G T c
  have hReal := hPhase F
  refine ⟨F.transition_an i j,F.transition_an j i,hReal.2.1 i j,?_,?_⟩
  · intro z hz
    have hFib := F.base.fibre z.1 (F.param_subset hz.1)
    have hAt := hFib.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hCt := hFib.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hRev := hAt.2.2.2.2.1 i j hz.2
    refine ⟨⟨hz.1,hRev⟩,hAt.2.2.2.2.2.1 i j z.2 hz.2,(hReal.1 i j z hz).2,?_⟩
    intro v
    have hLaw := hCt.2.2.2.2 i j z.2 hz.2 v
    change (O z.1.1 z.1.2).alphaY j ((O z.1.1 z.1.2).phiY i j z.2)
      (fderiv ℂ ((O z.1.1 z.1.2).phiY i j) z.2 v) =
        (O z.1.1 z.1.2).cY i j z.2 * (O z.1.1 z.1.2).alphaY i z.2 v at hLaw
    have hSource : z.2 ∈ (O z.1.1 z.1.2).UY i := (hAt.2.1 i j).2 hz.2
    have hTarget : (O z.1.1 z.1.2).phiY i j z.2 ∈ (O z.1.1 z.1.2).UY j :=
      (hAt.2.1 j i).2 hRev
    have hSourceForm := hFib.2.2.2.1 i z.2 hSource v
    have hTargetForm := hFib.2.2.2.1 j ((O z.1.1 z.1.2).phiY i j z.2) hTarget
      (fderiv ℂ ((O z.1.1 z.1.2).phiY i j) z.2 v)
    rw [hSourceForm,hTargetForm] at hLaw
    exact hLaw
  · intro z hz
    have hFib := F.base.fibre z.1 (F.param_subset hz.1)
    have hAt := hFib.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    exact ⟨⟨hz.1,hAt.2.2.2.2.1 j i hz.2⟩,hAt.2.2.2.2.2.1 j i z.2 hz.2⟩

/-- Rebase one of the already chosen reads, restricted to the fixed
common reference. The inverse is read.fromRef after the old inverse
transition. The factor is cY after the old read, multiplied by its
original factor; no normalization or new root choice. -/
private def dot2009_rebase_existing_read
    {P X : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Y U G V : Set (P × P9Pt)} {old ref native : P → P9Pt → X}
    (R : H4S3OriginalReadOnRelativeOpenV1 Y old U native)
    (f g : P → P9Pt → P9Pt) (c : P → P9Pt → ℂ)
    (D D' : Set (P × P9Pt))
    (hf : AnalyticOnNhd ℂ (fun z : P × P9Pt => f z.1 z.2) D)
    (hg : AnalyticOnNhd ℂ (fun z : P × P9Pt => g z.1 z.2) D')
    (hVU : V ⊆ U) (hGD : G ⊆ D')
    (hTo : ∀ z ∈ V, (z.1,R.toRef z.1 z.2) ∈ D ∧
      (z.1,f z.1 (R.toRef z.1 z.2)) ∈ G)
    (hFrom : ∀ z ∈ G, (z.1,g z.1 z.2) ∈ Y ∧
      (z.1,R.fromRef z.1 (g z.1 z.2)) ∈ V)
    (hLeft : ∀ z ∈ D, g z.1 (f z.1 z.2) = z.2)
    (hRight : ∀ z ∈ G, f z.1 (g z.1 z.2) = z.2)
    (hPoint : ∀ z ∈ D, old z.1 z.2 = ref z.1 (f z.1 z.2))
    (hContact : ∀ z ∈ D, c z.1 z.2 ≠ 0 ∧
      ∀ v : P9Pt, p81ContactForm (f z.1 z.2) (fderiv ℂ (f z.1) z.2 v) =
        c z.1 z.2 * p81ContactForm z.2 v) :
    H4S3OriginalReadOnRelativeOpenV1 G ref V native where
  toRef := fun p v => f p (R.toRef p v)
  fromRef := fun p w => R.fromRef p (g p w)
  toFactor := fun p v => c p (R.toRef p v) * R.toFactor p v
  to_mem := fun z hz => (hTo z hz).2
  from_mem := fun z hz => (hFrom z hz).2
  left_inv := fun z hz => by
    rw [hLeft _ (hTo z hz).1]
    exact R.left_inv z (hVU hz)
  right_inv := fun z hz => by
    rw [R.right_inv _ (hFrom z hz).1]
    exact hRight z hz
  same_point := fun z hz => (R.same_point z (hVU hz)).trans (hPoint _ (hTo z hz).1)
  to_an := fun z hz => by
    let A := fun w : P × P9Pt => (w.1,R.toRef w.1 w.2)
    have hA : AnalyticAt ℂ A z := analyticAt_fst.prod (R.to_an z (hVU hz))
    have hb : AnalyticAt ℂ (fun w : P × P9Pt => f w.1 w.2) (A z) := hf _ (hTo z hz).1
    exact hb.comp hA
  from_an := fun z hz => by
    let A := fun w : P × P9Pt => (w.1,g w.1 w.2)
    have hA : AnalyticAt ℂ A z := analyticAt_fst.prod (hg z (hGD hz))
    have hb : AnalyticAt ℂ (fun w : P × P9Pt => R.fromRef w.1 w.2) (A z) :=
      R.from_an _ (hFrom z hz).1
    exact hb.comp hA
  to_contact := fun z hz => by
    have hza := hVU hz
    have hzo := (hTo z hz).1
    have hc := hContact _ hzo
    have hr := R.to_contact z hza
    refine ⟨mul_ne_zero hc.1 hr.1,?_⟩
    intro v
    have hpair : AnalyticAt ℂ (fun w : P9Pt => (z.1,w)) z.2 :=
      analyticAt_const.prod analyticAt_id
    have hdR : DifferentiableAt ℂ (R.toRef z.1) z.2 :=
      ((R.to_an z hza).comp_of_eq hpair rfl).differentiableAt
    have hdF : DifferentiableAt ℂ (f z.1) (R.toRef z.1 z.2) :=
      ((hf _ hzo).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    change p81ContactForm (f z.1 (R.toRef z.1 z.2))
      (fderiv ℂ (f z.1 ∘ R.toRef z.1) z.2 v) =
        (c z.1 (R.toRef z.1 z.2) * R.toFactor z.1 z.2) * p81ContactForm z.2 v
    rw [fderiv_comp z.2 hdF hdR, ContinuousLinearMap.comp_apply]
    calc
      _ = c z.1 (R.toRef z.1 z.2) *
          p81ContactForm (R.toRef z.1 z.2) (fderiv ℂ (R.toRef z.1) z.2 v) := hc.2 _
      _ = _ := by rw [hr.2, mul_assoc]


/-- The two literal graphs and ordered memberships at fixed cap points. -/
private theorem dot2014_actual_relative_double_of_cap_equality
    {k : ℕ} {ι V E U C α β X : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    [TopologicalSpace X] [T2Space X]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {Ω : Set (H1PassiveParameterV1 k)} {Kc Kr : Set (H1PassivePointV1 k)}
    {realRay : H4RetainedSkyInputV1 k → Prop}
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := X) F Ω Kc Kr realRay)
    (i j : ι) (u : ↥(H.cap i)) (v : ↥(H.cap j))
    (hEq : ((H.coord i).symm u).val = ((H.coord j).symm v).val)
    (hp : u.val.val.1 ∈ F.param) :
    let VY := h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2))
    let Φ := fun (a b : ι) (z : H1PassiveParameterV1 k × P9Pt) =>
      (z.1,(O z.1.1 z.1.2).phiY a b z.2)
    u.val.val ∈ VY i j ∧ v.val.val ∈ VY j i ∧
      Φ i j u.val.val = v.val.val ∧ Φ j i v.val.val = u.val.val := by
  intro VY Φ
  have hab := (H.same i j ((H.coord i).symm u) ((H.coord j).symm v)).mp hEq
  have hba := (H.same j i ((H.coord j).symm v) ((H.coord i).symm u)).mp hEq.symm
  simp only [Homeomorph.apply_symm_apply] at hab hba
  exact ⟨⟨hp,hab.2.1⟩,⟨hab.1 ▸ hp,hba.2.1⟩,
    Prod.ext hab.1 hab.2.2,Prod.ext hba.1 hba.2.2⟩

private theorem dot2014_native_restriction
    {P X : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Y U G D : Set (P × P9Pt)} {old native : P → P9Pt → X}
    (R : H4S3OriginalReadOnRelativeOpenV1 Y old U native)
    (f g : P → P9Pt → P9Pt)
    (hU : IsOpen U) (hD : IsOpen D) (hG : IsOpen G)
    (hf : AnalyticOnNhd ℂ (fun z : P × P9Pt => f z.1 z.2) D)
    (hBack : ∀ z ∈ G, (z.1,g z.1 z.2) ∈ Y ∧ (z.1,g z.1 z.2) ∈ D ∧
      f z.1 (g z.1 z.2) = z.2) :
    ∃ V : Set (P × P9Pt), IsOpen V ∧ V ⊆ U ∧
      (∀ z ∈ V, (z.1,R.toRef z.1 z.2) ∈ D ∧
        (z.1,f z.1 (R.toRef z.1 z.2)) ∈ G) ∧
      (∀ z ∈ G, (z.1,g z.1 z.2) ∈ Y ∧
        (z.1,R.fromRef z.1 (g z.1 z.2)) ∈ V) := by
  let τ : P × P9Pt → P × P9Pt := fun z => (z.1,R.toRef z.1 z.2)
  let φ : P × P9Pt → P × P9Pt := fun z => (z.1,f z.1 z.2)
  let V := U ∩ τ ⁻¹' (D ∩ φ ⁻¹' G)
  have hτ : ContinuousOn τ U := (analyticOnNhd_fst.prod R.to_an).continuousOn
  have hφ : ContinuousOn φ D := (analyticOnNhd_fst.prod hf).continuousOn
  refine ⟨V,hτ.isOpen_inter_preimage hU (hφ.isOpen_inter_preimage hD hG),
    inter_subset_left,fun z hz => hz.2,?_⟩
  intro z hz
  have hb := hBack z hz
  have hout : R.toRef z.1 (R.fromRef z.1 (g z.1 z.2)) = g z.1 z.2 :=
    R.right_inv (z.1,g z.1 z.2) hb.1
  refine ⟨hb.1,R.from_mem _ hb.1,?_,?_⟩
  · change (z.1,R.toRef z.1 (R.fromRef z.1 (g z.1 z.2))) ∈ D
    rw [hout]
    exact hb.2.1
  · change (z.1,f z.1 (R.toRef z.1 (R.fromRef z.1 (g z.1 z.2)))) ∈ G
    rw [hout,hb.2.2]
    exact hz


/-- The *same* supplied H charts/caps become open in the ambient
coordinate product. No equality to a full quotient cap (and no new
quotient construction) is needed. -/
private theorem dot2015_same_fixed_cap_ambient_open
    (hLocal : T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1)
    {k : ℕ} {ι V E U C α β Z : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    [TopologicalSpace Z] [T2Space Z]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    {Ω : Set (H1PassiveParameterV1 k)} {Kc Kr : Set (H1PassivePointV1 k)}
    {realRay : H4RetainedSkyInputV1 k → Prop}
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := Z) F Ω Kc Kr realRay)
    (hΩ : IsOpen Ω) (hΩF : Ω ⊆ F.param) (i : ι) :
    let cap := (Subtype.val : ↥(h4c2dActualGermChartV1 O Ω i) →
      H1PassiveParameterV1 k × P9Pt) '' H.cap i
    IsOpen cap ∧
      (∀ x ∈ cap, x.1 ∈ F.param) ∧
      IsOpenMap (fun w : ↥(H.chart i) => (H.coord i w).val.val) := by
  intro cap
  have hRaw := (hLocal F H hΩ hΩF).1 i
  have hInner : IsOpenMap (Subtype.val : ↥(H.cap i) → ↥(h4c2dActualGermChartV1 O Ω i)) :=
    (H.cap_open i).isOpenMap_subtype_val
  exact ⟨hRaw.isOpenMap_subtype_val _ (H.cap_open i),
    fun _ ⟨q,_,hq⟩ => hq ▸ hΩF q.property.1,
    hRaw.isOpenMap_subtype_val.comp (hInner.comp (H.coord i).isOpenMap)⟩


private theorem S_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_projective_v1_v1 :
    T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1 →
      T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1 → T_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_projective_v1 := by
  classical
  intro hPhase hLocal k ι V E U C α β X J _ _ _ _ _ _ _ _ _ _ a Tin Rad D L O sites
    F Ω Kc Kr realRay H hΩ hΩF i₀ w₀ i Y U old native R hY hU hOld hActive
  let P := H1PassiveParameterV1 k
  let Cap (j : ι) : Set (P × P9Pt) :=
    (Subtype.val : ↥(h4c2dActualGermChartV1 O Ω j) → P × P9Pt) '' H.cap j
  let e (j : ι) (c : ↥(H.cap j)) := ((H.coord j).symm c).val
  let coord₀ (w : ↥(H.chart i₀)) := (H.coord i₀ w).val.val
  let Images (b : J) : Set X := e (i b) '' {c | c.val.val ∈ Y b}
  have hImages (b : J) : IsOpen (Images b) := by
    have he : IsOpenMap (e (i b)) :=
      (H.chart_open (i b)).isOpenMap_subtype_val.comp (H.coord (i b)).symm.isOpenMap
    have hc : Continuous (fun c : ↥(H.cap (i b)) => c.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact he _ ((hY b).preimage hc)
  let N : Set ↥(H.chart i₀) := ⋂ b : J, Subtype.val ⁻¹' Images b
  have hN : IsOpen N := isOpen_iInter_of_finite fun b =>
    (hImages b).preimage continuous_subtype_val
  have hzN : w₀ ∈ N := by
    apply Set.mem_iInter.mpr
    intro b
    exact hActive b
  let G := coord₀ '' N
  have hG : IsOpen G := (dot2015_same_fixed_cap_ambient_open hLocal F H hΩ hΩF i₀).2.2 _ hN
  have hHit : coord₀ w₀ ∈ G := ⟨w₀,hzN,rfl⟩
  let ref : P → P9Pt → X := fun p y =>
    if h : ∃ c : ↥(H.cap i₀), c.val.val = (p,y) then e i₀ h.choose else w₀.val
  have hRef (c : ↥(H.cap i₀)) : ref c.val.val.1 c.val.val.2 = e i₀ c := by
    have h : ∃ c' : ↥(H.cap i₀), c'.val.val = (c.val.val.1,c.val.val.2) := ⟨c,rfl⟩
    have hc : h.choose = c := Subtype.ext (Subtype.ext h.choose_spec)
    simp only [ref, h, ↓reduceDIte, hc]
  let good (b : J) (Vb : Set (P × P9Pt))
      (S : H4S3OriginalReadOnRelativeOpenV1 G ref Vb (native b)) :=
    IsOpen Vb ∧ Vb ⊆ U b ∧
      S.toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ ((R b).toRef p v)) ∧
      S.fromRef = (fun p v => (R b).fromRef p ((O p.1 p.2).phiY i₀ (i b) v)) ∧
      S.toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ ((R b).toRef p v) * (R b).toFactor p v)
  have hEach (b : J) : ∃ (Vb : Set (P × P9Pt)) (S : H4S3OriginalReadOnRelativeOpenV1 G ref Vb (native b)),
      good b Vb S := by
    let f := fun (p : P) y => (O p.1 p.2).phiY (i b) i₀ y
    let g := fun (p : P) y => (O p.1 p.2).phiY i₀ (i b) y
    let c := fun (p : P) y => (O p.1 p.2).cY (i b) i₀ y
    let VY := h1RelativeContactOverlapV1 F.param (fun p => opToCalibratedAffine (O p.1 p.2))
    let lift := fun z : P × P9Pt => (z.1,f z.1 z.2)
    let Db := (VY (i b) i₀ ∩ Cap (i b)) ∩ lift ⁻¹' G
    obtain ⟨hf,hg,_,hfg,hgf⟩ := dot2009_actual_old_joint_contact hPhase F (i b) i₀
    have hCap := (dot2015_same_fixed_cap_ambient_open hLocal F H hΩ hΩF (i b)).1
    have hLift : ContinuousOn lift (VY (i b) i₀ ∩ Cap (i b)) :=
      ((analyticOnNhd_fst.prod hf).continuousOn).mono inter_subset_left
    have hDb : IsOpen Db :=
      hLift.isOpen_inter_preimage ((H.sky.overlap_open (i b) i₀).inter hCap) hG
    have hBack (z : P × P9Pt) (hz : z ∈ G) :
        z ∈ VY i₀ (i b) ∧ (z.1,g z.1 z.2) ∈ Y b ∧
          (z.1,g z.1 z.2) ∈ Db ∧ f z.1 (g z.1 z.2) = z.2 := by
      obtain ⟨w,hw,rfl⟩ := hz
      let u₀ := H.coord i₀ w
      obtain ⟨v,hv,hvw⟩ := Set.mem_iInter.mp hw b
      have hwu : e i₀ u₀ = w.val := by simp [e,u₀]
      have heq : e i₀ u₀ = e (i b) v := hwu.trans hvw.symm
      obtain ⟨hh₀,hh_b,hPhi,hPsi⟩ :=
        dot2014_actual_relative_double_of_cap_equality H i₀ (i b) u₀ v heq
          (hΩF u₀.val.property.1)
      have hFor : (u₀.val.val.1,g u₀.val.val.1 u₀.val.val.2) = v.val.val := hPhi
      have hRev : (v.val.val.1,f v.val.val.1 v.val.val.2) = u₀.val.val := hPsi
      refine ⟨hh₀,?_,?_,?_⟩
      · change (u₀.val.val.1,g u₀.val.val.1 u₀.val.val.2) ∈ Y b
        rw [hFor]
        exact hv
      · change (u₀.val.val.1,g u₀.val.val.1 u₀.val.val.2) ∈ Db
        rw [hFor]
        refine ⟨⟨hh_b, ⟨v.val,v.property,rfl⟩⟩,?_⟩
        change (v.val.val.1,f v.val.val.1 v.val.val.2) ∈ G
        rw [hRev]
        exact ⟨w,hw,rfl⟩
      · exact (hgf _ hh₀).2
    have hPoint (z : P × P9Pt) (hz : z ∈ Db) :
        old b z.1 z.2 = ref z.1 (f z.1 z.2) := by
      obtain ⟨v,hv,hvz⟩ := hz.1.2
      let vb : ↥(H.cap (i b)) := ⟨v,hv⟩
      have hzG : lift z ∈ G := hz.2
      obtain ⟨w,_,hw⟩ := hzG
      let u₀ := H.coord i₀ w
      have hw' : u₀.val.val = (z.1,f z.1 z.2) := hw
      have hz' : vb.val.val = z := hvz
      have hSame : e (i b) vb = e i₀ u₀ := by
        apply (H.same _ _ ((H.coord (i b)).symm vb) ((H.coord i₀).symm u₀)).mpr
        simp only [Homeomorph.apply_symm_apply]
        rw [hz',hw']
        exact ⟨rfl,hz.1.1.2,rfl⟩
      have h1 : old b z.1 z.2 = e (i b) vb := by
        rw [← hz']
        exact hOld b vb
      have h2 : ref z.1 (f z.1 z.2) = e i₀ u₀ := by
        exact (congrArg (fun q : P × P9Pt => ref q.1 q.2) hw').symm.trans (hRef u₀)
      exact h1.trans (hSame.trans h2.symm)
    obtain ⟨Vb,hVb,hSub,hTo,hFrom⟩ := dot2014_native_restriction (R b) f g
      (hU b) hDb hG (hf.mono fun _ h => h.1.1)
      (fun z hz => (hBack z hz).2)
    let S := dot2009_rebase_existing_read (R b) f g c Db (VY i₀ (i b))
      (hf.mono fun _ h => h.1.1) hg hSub (fun z hz => (hBack z hz).1) hTo hFrom
      (fun z hz => (hfg z hz.1.1).2.1) (fun z hz => (hBack z hz).2.2.2) hPoint
      (fun z hz => (hfg z hz.1.1).2.2)
    exact ⟨Vb,S,hVb,hSub,rfl,rfl,rfl⟩
  let V' (b : J) := (hEach b).choose
  let B (b : J) := (hEach b).choose_spec.choose
  exact ⟨G,ref,V',B,hG,hHit,hRef,fun b => (hEach b).choose_spec.choose_spec⟩


end ProjectiveStep1
end

-- Proof adapted from S_h_4c2d_full_incidence_restriction_and_lifts_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- Build the first separated H by restricting the original quotient to
the actual separated germ. A requested original label uses the full
preimage of that same W, rather than replacing this label by a member
of a covering family. -/
private theorem originalAtlas
    (hRestriction : T_h_4c2d_hausdorff_open_germ_restriction_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rad D L O sites)
    (Ω : Set (H1PassiveParameterV1 k)) (hΩF : Ω ⊆ F.param)
    (Kc Kr : Set (H1PassivePointV1 k)) (realRay : H4RetainedSkyInputV1 k → Prop)
    (hCore : Kc ∪ Kr ⊆ F.base.pointCore)
    (P_open : Set (H1PassivePointV1 k)) (hPCore : F.base.pointCore ⊆ P_open)
    (hRel : H1RelativeContactSkyCoordinatesV1 F.param P_open
      (fun p => opToCalibratedAffine (O p.1 p.2)) (h1CanonicalHomogeneousSkyV1 O)) :
    let A : ι → Type := fun i => ↥(h4c2dActualGermChartV1 O Ω i)
    let S := h4c2dRetainedSkyInputsV1 Kc Kr realRay
    ∀ (r : Setoid (Sigma A)) (q : ↥S → Quotient r),
      (∀ i j (x : A i) (y : A j),
        r.r (Sigma.mk i x) (Sigma.mk j y) ↔
          x.val.1 = y.val.1 ∧ AtlasSame (O x.val.1.1 x.val.1.2).OY
            (O x.val.1.1 x.val.1.2).phiY (i,x.val.2) (j,y.val.2)) →
      IsOpenMap (Quotient.mk r) →
      (∀ i (x y : A i), r.r (Sigma.mk i x) (Sigma.mk i y) → x = y) →
      (∀ u : ↥S,
        let y := h4c2dRetainedSkyReadV1 O u.val
        ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O Ω y.1,
          q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩) →
      ∀ (W : Set (Quotient r)), IsOpen W → ∀ [T2Space ↥W], Set.range q ⊆ W →
      ∃ H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective (Z := ↥W) F Ω Kc Kr realRay,
        H.P_sky = P_open ∧ F.base.pointCore ⊆ H.P_sky ∧
        (∀ i, H.cap i = h4c2dGermRestrictedLocusV1 r W i) ∧
        (∀ i (x : ↥(H.cap i)),
          (((H.coord i).symm x).val : ↥W).val =
            h4c2dGermQuotientChartV1 r i x.val) ∧
        (∀ z : ↥W, z ∈ ⋃ i, H.chart i) := by
  intro A S r q hr hOpen hInj hRead W hWo _ hKW
  have hAtlas (p : H1PassiveParameterV1 k) (hp : p ∈ Ω) :
      IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
    (F.base.fibre p (F.param_subset (hΩF hp))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨hChart,hAllCharts,hEq,_⟩ :=
    hRestriction ι A r hOpen hInj W hWo inferInstance
  let cap := h4c2dGermRestrictedLocusV1 r W
  let e := h4c2dGermRestrictedChartV1 r W
  let chart (i : ι) := Set.range (e i)
  let coord (i : ι) : ↥(chart i) ≃ₜ ↥(cap i) :=
    ((hChart i).2.isEmbedding.toHomeomorph).symm
  have hCoord (i : ι) (x : ↥(cap i)) : ((coord i).symm x).val = e i x := rfl
  have hSame (i j : ι) (x : ↥(chart i)) (y : ↥(chart j)) :
      x.val = y.val ↔
        let u := (coord i x).val.val
        let v := (coord j y).val.val
        u.1 = v.1 ∧ AtlasSame (O u.1.1 u.1.2).OY (O u.1.1 u.1.2).phiY
          (i,u.2) (j,v.2) := by
    rw [← show e i (coord i x) = x.val from
      (hCoord i _).symm.trans (congrArg Subtype.val ((coord i).symm_apply_apply x)),
      ← show e j (coord j y) = y.val from
      (hCoord j _).symm.trans (congrArg Subtype.val ((coord j).symm_apply_apply y))]
    exact (hEq i j (coord i x) (coord j y)).trans (hr i j (coord i x).val (coord j y).val)
  have hLabels (u : ↥S) (i : ι) (v : H3ModQ) :
      let P := O u.val.1.1.1 u.val.1.1.2
      let σ := P.modPatch i
      (u.val.1,v) ∈ F.base.labelledCore i →
      P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) →
      ∃ x : ↥(cap i), x.val.val =
        (u.val.1.1,atlasCoord P.phiY (P.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i) := by
    intro P σ hv hAngle
    obtain ⟨hy,he⟩ := hRead u
    let y := h4c2dRetainedSkyReadV1 O u.val
    let y' := P.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)
    have huCore : u.val.1 ∈ F.base.pointCore := by
      apply hCore
      rcases u.property with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    have hSky := H1RelativeContactSkyCoordinatesV1.sky hRel u.val.1 (hPCore huCore)
    have hs : AtlasSame P.OY P.phiY y y' :=
      hSky.1 _ _ _ _ _ _ hAngle
    have hs' : AtlasInChart P.OY y' i :=
      (((F.base.locally_standard u.val.1 (F.base.pointCore_subset huCore)).2.1 i
        (v 0,v 1) 1).mp (F.base.labelledCore_actual i _ hv).2).2
    have hh := (hAtlas u.val.1.1 hy.1).2.2.2.2.2.2.1 y.1 y'.1 i y.2 hs.1
      (by rw [hs.2]; exact hs')
    have hh' : atlasCoord P.phiY y i = atlasCoord P.phiY y' i := by
      change P.phiY y.1 i y.2 = P.phiY y'.1 i y'.2
      rw [← hs.2,hh.2]
    have hImg : atlasCoord P.phiY y i ∈ P.UY i :=
      ((hAtlas u.val.1.1 hy.1).2.1 i y.1).2
        ((hAtlas u.val.1.1 hy.1).2.2.2.2.1 y.1 i hh.1)
    let x : A i := ⟨(u.val.1.1,atlasCoord P.phiY y' i),hy.1,by rwa [hh'] at hImg⟩
    have hrx : q u = h4c2dGermQuotientChartV1 r i x := by
      rw [he]
      apply Quotient.sound
      exact (hr y.1 i _ x).mpr ⟨rfl,hh.1,hh'⟩
    have hx : x ∈ cap i := by
      change h4c2dGermQuotientChartV1 r i x ∈ W
      rw [← hrx]
      exact hKW ⟨u,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨{
    P_sky := P_open
    sky := hRel
    chart := chart
    cap := cap
    coord := coord
    chart_open := fun i => (hChart i).2.isOpenMap.isOpen_range
    cap_open := fun i => (hChart i).1
    same := hSame
    original_labelled_reads := hLabels
  },rfl,hPCore,(fun _ => rfl),?_,?_⟩
  · intro i x
    exact congrArg Subtype.val (hCoord i x)
  · intro z
    obtain ⟨i,x,hx⟩ := hAllCharts z
    exact mem_iUnion.mpr ⟨i,x,hx⟩

private def s3IdentityOnOneOriginalCap
    {P X : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (U : Set (P × P9Pt)) (read : P → P9Pt → X) :
    H4S3OriginalReadOnRelativeOpenV1 U read U read where
  toRef := fun _ v => v
  fromRef := fun _ v => v
  toFactor := fun _ _ => 1
  to_mem := fun _ hx => hx
  from_mem := fun _ hx => hx
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  same_point := fun _ _ => rfl
  to_an := analyticOnNhd_snd
  from_an := analyticOnNhd_snd
  to_contact := by
    intro z _
    refine ⟨one_ne_zero,?_⟩
    intro v
    change p81ContactForm z.2 (fderiv ℂ id z.2 v) = 1 * p81ContactForm z.2 v
    rw [fderiv_id,ContinuousLinearMap.id_apply,one_mul]

/-- Use the genuine chart inclusions for any list of open restrictions.
The identity read belongs to a single old chart. Crossing between tags
uses the original analytic transitions in both directions. -/
private theorem commonRestriction
    (hCommon : T_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_projective_v1)
    {k : ℕ} {ι V E U C α β X : Type} [TopologicalSpace X] [T2Space X]
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
      (Z := X) F F.param F.base.pointCore ∅ (fun _ => False))
    (hOpen : ∀ i, IsOpen (h4c2dActualGermChartV1 O F.param i))
    (w : X) (i₀ : ι) (h₀ : w ∈ H.chart i₀)
    {J : Type} [Finite J] (i : J → ι) (V : J → Set X)
    (hV : ∀ b, IsOpen (V b) ∧ w ∈ V b ∧ V b ⊆ H.chart (i b)) :
    let P := H1PassiveParameterV1 k
    let c₀ := (H.coord i₀ ⟨w,h₀⟩).val.val
    let C := fun b (x : ↥(V b)) => (H.coord (i b) ⟨x.val,(hV b).2.2 x.property⟩).val.val
    ∃ (G : Set (P × P9Pt)) (ref : P → P9Pt → X)
      (U : J → Set (P × P9Pt)) (native : J → P → P9Pt → X)
      (B : ∀ b, H4S3OriginalReadOnRelativeOpenV1 G ref (U b) (native b)),
      IsOpen G ∧ c₀ ∈ G ∧ ref c₀.1 c₀.2 = w ∧
      (∀ x : ↥(H.cap i₀), ref x.val.val.1 x.val.val.2 = ((H.coord i₀).symm x).val) ∧
      ∀ b, IsOpen (Set.range (C b)) ∧ IsOpen (U b) ∧ U b ⊆ Set.range (C b) ∧
        C b ⟨w,(hV b).2.1⟩ ∈ U b ∧
        (∀ x : ↥(V b), native b (C b x).1 (C b x).2 = x.val) ∧
        (B b).toRef = (fun p v => (O p.1 p.2).phiY (i b) i₀ v) ∧
        (B b).fromRef = (fun p v => (O p.1 p.2).phiY i₀ (i b) v) ∧
        (B b).toFactor = (fun p v => (O p.1 p.2).cY (i b) i₀ v) := by
  classical
  intro P c₀ C
  let old (b : J) (p : P) (z : P9Pt) : X :=
    if h : ∃ x : ↥(H.cap (i b)), x.val.val = (p,z)
    then ((H.coord (i b)).symm h.choose).val else w
  have hOld (b : J) (x : ↥(H.cap (i b))) :
      old b x.val.val.1 x.val.val.2 = ((H.coord (i b)).symm x).val := by
    unfold old
    split
    · rename_i h
      have hx : h.choose = x := Subtype.ext (Subtype.ext h.choose_spec)
      rw [hx]
    · rename_i h
      exact (h ⟨x,rfl⟩).elim
  let Y := fun b => Set.range (C b)
  have hY (b : J) : IsOpen (Y b) := by
    let f : ↥(V b) → ↥(H.chart (i b)) := Set.inclusion (hV b).2.2
    have hf : IsOpenEmbedding f :=
      IsOpenEmbedding.of_comp f (H.chart_open (i b)).isOpenEmbedding_subtypeVal
        (hV b).1.isOpenEmbedding_subtypeVal
    have hc : IsOpenEmbedding (C b) :=
      (hOpen (i b)).isOpenEmbedding_subtypeVal.comp
        ((H.cap_open (i b)).isOpenEmbedding_subtypeVal.comp
          ((H.coord (i b)).isOpenEmbedding.comp hf))
    exact hc.isOpenMap.isOpen_range
  let w₀ : ↥(H.chart i₀) := ⟨w,h₀⟩
  let wb (b : J) : ↥(H.chart (i b)) := ⟨w,(hV b).2.2 (hV b).2.1⟩
  have hMark (b : J) : ∃ x : ↥(H.cap (i b)),
      x.val.val ∈ Y b ∧ ((H.coord (i b)).symm x).val = w₀.val :=
    ⟨H.coord (i b) (wb b),⟨⟨w,(hV b).2.1⟩,rfl⟩,
      congrArg Subtype.val ((H.coord (i b)).symm_apply_apply (wb b))⟩
  let R (b : J) := s3IdentityOnOneOriginalCap (Y b) (old b)
  obtain ⟨G,ref,U,B,hGo,hG₀,hRef,hB⟩ :=
    hCommon F H F.param_open (Set.Subset.refl _) i₀ w₀ i Y Y old old R hY hY hOld hMark
  have hRef₀ : ref c₀.1 c₀.2 = w :=
    (hRef (H.coord i₀ w₀)).trans (congrArg Subtype.val ((H.coord i₀).symm_apply_apply w₀))
  refine ⟨G,ref,U,old,B,hGo,hG₀,hRef₀,hRef,?_⟩
  intro b
  obtain ⟨ho,hs,hTo,hFrom,hFactor⟩ := hB b
  have hStep := (H.same i₀ (i b) w₀ (wb b)).mp rfl
  have hBack : (B b).fromRef c₀.1 c₀.2 = (H.coord (i b) (wb b)).val.val.2 := by
    rw [hFrom]
    exact hStep.2.2
  refine ⟨hY b,ho,hs,?_,?_,hTo,hFrom,?_⟩
  · have hz : (c₀.1,(B b).fromRef c₀.1 c₀.2) ∈ U b := (B b).from_mem c₀ hG₀
    have he : (c₀.1,(B b).fromRef c₀.1 c₀.2) = C b ⟨w,(hV b).2.1⟩ :=
      Prod.ext hStep.1 hBack
    exact he ▸ hz
  · intro x
    let y : ↥(H.chart (i b)) := ⟨x.val,(hV b).2.2 x.property⟩
    exact (hOld b (H.coord (i b) y)).trans
      (congrArg Subtype.val ((H.coord (i b)).symm_apply_apply y))
  · simpa only [R,s3IdentityOnOneOriginalCap,mul_one] using hFactor

/-- Separation is used only at distinct old retained values over the same
passive parameter. The original open projection, rather than an auxiliary
quotient of the physical points, carries these neighborhoods to the germ. -/
private theorem S_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1_v1
    (hSky : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (hCompact : T_h_4c2d_compact_old_incidence_image_v1_projective_v1)
    (hSeparate : T_h_4c2d_compact_exact_quotient_pairwise_v1)
    (hRestriction : T_h_4c2d_hausdorff_open_germ_restriction_v1)
    (hB2 : T_h_4c2d_h1_literal_cap_b2_v1_projective_v1)
    (hLocal : T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1)
    (hStar : T_h_4c2d_topological_closed_star_without_metric_v1)
    (hCommon : T_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_projective_v1)
    (hRestrict : T_h_4c2d_h1_restrict_same_germ_v1)
    (hPair : T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1)
    (hReal : T_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1) :
    T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F hSep P A S
  obtain ⟨P₀,_,hCore,_,hCoord,_⟩ := hSky a Tin Rrad D L O sites F
  have hParam : Prod.fst '' F.base.pointCore ⊆ F.param :=
    by rw [F.base.pointCore_params]; exact F.param_retained
  obtain ⟨r,Q,π,hπ,hπChart,hOpen,hr,hQ,_,hImage⟩ :=
    hCompact F hCoord F.param F.param_open (Set.Subset.refl _)
      F.base.pointCore F.base.pointCore_compact F.skyParent_core hCore hParam
  have hPhys (u : ↥S) : u.val.1 ∈ F.base.pointCore := by
    rcases u.property with h | h
    · exact h
    · exact h.2.elim
  let q (u : ↥S) := Q u.val.2.1 u.val.2.2.1 (⟨u.val.1,hPhys u⟩,u.val.2.2.2)
  have hLit (u : ↥S) :
      let y := h4c2dRetainedSkyReadV1 O u.val
      ∃ h : (u.val.1.1,y.2) ∈ h4c2dActualGermChartV1 O F.param y.1,
        q u = h4c2dGermQuotientChartV1 r y.1 ⟨(u.val.1.1,y.2),h⟩ :=
    hQ u.val.2.1 u.val.2.2.1 (⟨u.val.1,hPhys u⟩,u.val.2.2.2)
  have hRange : IsCompact (Set.range q) := by
    have hEq : Set.range q =
        {y | ∃ (p : ↥F.base.pointCore) (b c : Bool) (z : ℂ × ℂ), Q b c (p,z) = y} := by
      ext y
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨⟨u.val.1,hPhys u⟩,u.val.2.1,u.val.2.2.1,u.val.2.2.2,rfl⟩
      · rintro ⟨p,b,c,z,hy⟩
        exact ⟨⟨(p.val,b,c,z),Or.inl p.property⟩,hy⟩
    rw [hEq]
    exact hImage
  have hPar (u : ↥S) : π (q u) = u.val.1.1 := by
    obtain ⟨_,hu⟩ := hLit u
    rw [hu]
    exact hπChart _ _
  have hAtlas (p : P) (hp : p ∈ F.param) :
      IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
    (F.base.fibre p (F.param_subset hp)).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hInj (i : ι) (x y : A i) (he : r.r (Sigma.mk i x) (Sigma.mk i y)) : x = y := by
    obtain ⟨hp,_,hxy⟩ := (hr i i x y).mp he
    exact Subtype.ext (Prod.ext hp
      ((((hAtlas x.val.1 x.property.1).2.2.1 i).2 _ x.property.2).symm.trans hxy))
  have hSep' : ∀ x ∈ Set.range q, ∀ y ∈ Set.range q, x ≠ y → π x = π y →
      ∃ U V : Set (Quotient r), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ hne hp
    rw [hPar,hPar] at hp
    let a₁ := h4c2dRetainedSkyReadV1 O u.val
    let a₂ := h4c2dRetainedSkyReadV1 O v.val
    obtain ⟨hu,hqu⟩ := hLit u
    obtain ⟨hv,hqv⟩ := hLit v
    have hn : ¬ AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
        (O u.val.1.1.1 u.val.1.1.2).phiY a₁ a₂ := by
      intro he
      apply hne
      rw [hqu,hqv]
      apply Quotient.sound
      exact (hr a₁.1 a₂.1 _ _).mpr ⟨hp,he⟩
    obtain ⟨A₁,A₂,hA₁,hA₂,hu',hv',hn'⟩ := hSep u v hp hn hu hv
    have ho (i : ι) : IsOpenMap (h4c2dGermQuotientChartV1 r i) :=
      hOpen.comp isOpenMap_sigmaMk
    refine ⟨_,_,ho a₁.1 A₁ hA₁,ho a₂.1 A₂ hA₂,
      ⟨_,hu',hqu.symm⟩,⟨_,hv',hqv.symm⟩,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    obtain ⟨he₁,he₂⟩ := (hr a₁.1 a₂.1 x y).mp (Quotient.exact he.symm)
    exact hn' x hx y hy he₁ he₂
  obtain ⟨W,hWo,hKW,hT⟩ := hSeparate r (Set.range q) π hRange hπ hOpen hInj hSep'
  let : T2Space ↥W := hT
  let keep (u : ↥S) : q u ∈ W := hKW ⟨u,rfl⟩
  let w (u : ↥S) : ↥W := ⟨q u,keep u⟩
  obtain ⟨H,_,hOwn,hCap,hGraph,hAll⟩ :=
    originalAtlas hRestriction F F.param (Set.Subset.refl _) F.base.pointCore ∅
      (fun _ => False) (by rw [union_empty]) P₀ hCore hCoord r q hr hOpen hInj hLit W hWo hKW
  have hRangeW : IsCompact (Set.range w) := by
    have hEq : Set.range w = (Subtype.val : ↥W → Quotient r) ⁻¹' Set.range q := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨u,rfl⟩
      · rintro ⟨u,hu⟩
        exact ⟨u,Subtype.ext hu⟩
    rw [hEq]
    exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hRange
      (by rintro _ ⟨u,rfl⟩; exact ⟨w u,rfl⟩)
  have hEntry (u : ↥S) (i : ι) (y : P9Pt) :
      let B := O u.val.1.1.1 u.val.1.1.2
      AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val) (i,y) ↔
      ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val = (u.val.1.1,y) := by
    intro B
    let t := h4c2dRetainedSkyReadV1 O u.val
    obtain ⟨ht,hq⟩ := hLit u
    let x₀ : A t.1 := ⟨(u.val.1.1,t.2),ht⟩
    constructor
    · intro hSame
      have hA := hAtlas u.val.1.1 ht.1
      have hy : y ∈ B.UY i := by
        have hy' : B.phiY t.1 i t.2 = y := hSame.2
        rw [← hy']
        exact (hA.2.1 i t.1).2 (hA.2.2.2.2.1 t.1 i hSame.1)
      let x : A i := ⟨(u.val.1.1,y),ht.1,hy⟩
      have he : q u = h4c2dGermQuotientChartV1 r i x :=
        hq.trans (Quotient.sound ((hr t.1 i x₀ x).mpr ⟨rfl,hSame⟩))
      have hx : x ∈ H.cap i := by
        rw [hCap i]
        change h4c2dGermQuotientChartV1 r i x ∈ W
        rw [← he]
        exact keep u
      let z := (H.coord i).symm ⟨x,hx⟩
      have hz : z.val = w u := Subtype.ext ((hGraph i ⟨x,hx⟩).trans he.symm)
      have hh : w u ∈ H.chart i := hz ▸ z.property
      refine ⟨hh,?_⟩
      rw [show (⟨w u,hh⟩ : ↥(H.chart i)) = z from Subtype.ext hz.symm]
      exact congrArg (fun c : ↥(H.cap i) => c.val.val)
        ((H.coord i).apply_symm_apply ⟨x,hx⟩)
    · rintro ⟨hh,hy⟩
      let z : ↥(H.chart i) := ⟨w u,hh⟩
      have hg := hGraph i (H.coord i z)
      rw [Homeomorph.symm_apply_apply] at hg
      have he : h4c2dGermQuotientChartV1 r t.1 x₀ =
          h4c2dGermQuotientChartV1 r i (H.coord i z).val := hq.symm.trans hg
      have ht' := ((hr t.1 i x₀ (H.coord i z).val).mp (Quotient.exact he)).2
      change AtlasSame B.OY B.phiY t (i,(H.coord i ⟨w u,hh⟩).val.val.2) at ht'
      rw [hy] at ht'
      exact ht'
  obtain ⟨ho,hLoc⟩ := hLocal F H F.param_open (Set.Subset.refl _)
  refine ⟨r,q,π,hOpen,hr,hπ,hPar,hRange,hLit,W,hWo,keep,hT,H,hOwn,hCap,hGraph,hAll,hRangeW,
    hEntry,?_,?_,?_,?_,?_,?_⟩
  · intro u B
    obtain ⟨i,v,hAng,hv⟩ :=
      F.base.whole_sky u.val.1 (hPhys u) u.val.2.1 u.val.2.2.1 u.val.2.2.2
    obtain ⟨c,hIndex,hc⟩ := F.base.rootCore_covers i _ hv
    refine ⟨i,v,c,hAng,hv,hIndex,hc,?_⟩
    let σ := B.modPatch i
    let y := B.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)
    let t := h4c2dRetainedSkyReadV1 O u.val
    have hSame : AtlasSame B.OY B.phiY t y :=
      (F.sky_at u.val.1 (F.skyParent_core (hPhys u))).1 _ _ _ _ _ _ hAng
    have hy : AtlasInChart B.OY y i :=
      (((F.base.locally_standard u.val.1 (F.base.pointCore_subset (hPhys u))).2.1 i
        (v 0,v 1) 1).mp (F.base.labelledCore_actual i _ hv).2).2
    have ha := hAtlas u.val.1.1 (hParam ⟨u.val.1,hPhys u,rfl⟩)
    have ht := ha.2.2.2.2.2.2.1 t.1 y.1 i t.2 hSame.1 (by rw [hSame.2]; exact hy)
    apply (hEntry u i (atlasCoord B.phiY y i)).mp
    refine ⟨ht.1,?_⟩
    change B.phiY t.1 i t.2 = B.phiY y.1 i y.2
    rw [← ht.2,hSame.2]
  · obtain ⟨r',_,hr',hb⟩ := hB2 F H.sky F.param F.param_open (Set.Subset.refl _)
    have he : r' = r := by
      apply Setoid.ext
      rintro ⟨a,x⟩ ⟨b,y⟩
      exact (hr' a b x y).trans (hr a b x y).symm
    subst r'
    exact hb W hWo hT
  · intro I J _ _ i j U V hU hV hCovU hCovV
    let e : ↥W → ↥(⋃ i, H.chart i) := fun x => ⟨x,hAll x⟩
    have he : IsOpenEmbedding e :=
      IsOpenEmbedding.of_comp e (isOpen_iUnion H.chart_open).isOpenEmbedding_subtypeVal
        IsOpenEmbedding.id
    let : LocallyCompactSpace ↥W :=
      @Topology.IsOpenEmbedding.locallyCompactSpace _ _ _ _ hLoc _ he
    have hI (x : ↥(Set.range w)) : ∃ b, x.val ∈ U b := mem_iUnion.mp (hCovU x.property)
    have hJ (x : ↥(Set.range w)) : ∃ b, x.val ∈ V b := mem_iUnion.mp (hCovV x.property)
    choose l hl using hI
    choose m hm using hJ
    obtain ⟨n,T,center,hCov,hTo,hClosed⟩ :=
      hStar (Set.range w) (fun x => U (l x) ∩ V (m x)) hRangeW
        (fun x => ⟨(hU (l x)).1.inter (hV (m x)).1,hl x,hm x⟩)
    refine ⟨n,T,l ∘ center,m ∘ center,hCov,?_⟩
    intro b
    exact ⟨hTo b,(hClosed b).1,(hClosed b).2,(hClosed b).2.trans
      (Set.inter_subset_inter (hU _).2 (hV _).2)⟩
  · intro u i₀ h₀ J _ i V hV
    exact commonRestriction hCommon F H ho (w u) i₀ h₀ i V hV
  · intro K Ω hP
    have hΩ := hP.2.2.2.2.1
    have hΩF := hP.2.2.2.2.2.2.1
    let Kc : Set (H1PassivePointV1 k) :=
      {s | s ∈ F.base.pointCore ∧ s.1 ∈ Ω ∧ s.2 = 0}
    let S₀ := h4c2dRetainedSkyInputsV1 Kc ∅ (fun _ => False)
    have hS (u : ↥S₀) : u.val.1 ∈ Kc := by
      rcases u.property with h | h
      · exact h
      · exact h.2.elim
    let wide (u : ↥S₀) : ↥S := ⟨u.val,Or.inl (hS u).1⟩
    let y (u : ↥S₀) := h4c2dRetainedSkyReadV1 O u.val
    let tag (u : ↥S₀) := (y u).1
    have hSelf (u : ↥S₀) : AtlasSame (O u.val.1.1.1 u.val.1.1.2).OY
        (O u.val.1.1.1 u.val.1.1.2).phiY (y u) (tag u,(y u).2) := by
      obtain ⟨hy,_⟩ := hLit (wide u)
      have hd := (hAtlas u.val.1.1 hy.1).2.2.1 (tag u)
      exact ⟨hd.1.symm ▸ hy.2,hd.2 _ hy.2⟩
    have hRead (u : ↥S₀) : ∃ x : ↥(H.cap (tag u)), x.val.val = (u.val.1.1,(y u).2) := by
      obtain ⟨hx,he⟩ := (hEntry (wide u) (tag u) (y u).2).mp (hSelf u)
      exact ⟨H.coord (tag u) ⟨_,hx⟩,he⟩
    choose old hOld using hRead
    let e (i : ι) : ↥(H.cap i) → ↥W := Subtype.val ∘ (H.coord i).symm
    have hEmb (i : ι) : IsOpenEmbedding (e i) :=
      (H.chart_open i).isOpenEmbedding_subtypeVal.comp (H.coord i).symm.isOpenEmbedding
    have hExact (i j : ι) (x : ↥(H.cap i)) (z : ↥(H.cap j)) :
        e i x = e j z ↔ x.val.val.1 = z.val.val.1 ∧
          AtlasSame (O x.val.val.1.1 x.val.val.1.2).OY (O x.val.val.1.1 x.val.val.1.2).phiY
            (i,x.val.val.2) (j,z.val.val.2) := by
      simpa only [e,Function.comp_apply,Homeomorph.apply_symm_apply] using
        H.same i j ((H.coord i).symm x) ((H.coord j).symm z)
    have hRow (u : ↥S₀) : (old u).val.val.1 ∈ Ω := by
      rw [hOld u]
      exact (hS u).2.1
    obtain ⟨cap',e',hOpen',hEmb',_,hExact',hRows'⟩ :=
      hRestrict O Ω F.param hΩ hΩF H.cap e H.cap_open hEmb hExact tag old hRow
    refine hPair F K Ω H.sky hP cap' e' hOpen' hEmb' hExact' ?_
    intro u
    obtain ⟨x,hx,_⟩ := hRows' u
    refine ⟨tag u,x,?_⟩
    rw [hx,hOld u]
    exact ⟨rfl,hSelf u⟩
  · intro realBase realRetained Can βChosen hCan hβ hR KR
    have hKR : KR ⊆ F.param := by
      rintro _ ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
      refine F.param_retained ⟨hR.2.2.2.2.2.1 ⟨s,hs,rfl⟩,?_⟩
      change (t : ℂ) ∈ Metric.closedBall (0 : ℂ) Rrad
      change t ∈ Metric.closedBall (0 : ℝ) Rrad at ht
      simpa only [Metric.mem_closedBall,dist_zero_right,Complex.norm_real] using ht
    let Kc : Set (H1PassivePointV1 k) :=
      {s | s ∈ F.base.pointCore ∧ s.1 ∈ F.param ∧ s.2 = 0}
    let H₀ : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
        (Z := ↥W) F F.param Kc ∅ (fun _ => False) := {
      P_sky := H.P_sky
      sky := H.sky
      chart := H.chart
      cap := H.cap
      coord := H.coord
      chart_open := H.chart_open
      cap_open := H.cap_open
      same := H.same
      original_labelled_reads := by
        intro u i v
        have h : u.val.1 ∈ F.base.pointCore := by
          rcases u.property with h | h
          · exact h.1
          · exact h.2.elim
        exact H.original_labelled_reads ⟨u.val,Or.inl h⟩ i v }
    exact hReal F realBase realRetained Can βChosen hCan hβ H.sky hR
      F.param F.param_open hKR (Set.Subset.refl _) H₀


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1_v1
    (arg0 : T_h_4c2d_retained_incidence_in_open_germ_v1_projective_v1)
    (arg1 : T_h_4c2d_actual_relative_germ_incidence_window_v1)
    (arg2 : T_h_4c2d_compact_retained_quadric_image_v1)
    (arg3 : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    (arg4 : T_h_4c2d_same_separated_open_union_locally_compact_v2_projective_v1)
    (arg5 : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (arg6 : T_h_4c2d_compact_exact_quotient_pairwise_v1)
    (arg7 : T_h_4c2d_hausdorff_open_germ_restriction_v1)
    (arg8 : T_h_4c2d_h1_literal_cap_b2_v1_projective_v1)
    (arg9 : T_h_4c2d_topological_closed_star_without_metric_v1)
    (arg10 : T_h_4c2d_h1_restrict_same_germ_v1)
    (arg11 : T_h_4c2d_lorentz_family_paired_lift_from_original_incidence_v1_projective_v1)
    (arg12 : T_9_12_real_lift_and_original_beta_on_same_separated_family_v1_projective_v1) :
    T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1 := by
  have aux0 : T_h_4c2d_compact_old_incidence_image_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_compact_old_incidence_image_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2)
  have aux1 : T_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_projective_v1 := @ProjectiveStep1.S_h_4c2d_actual_common_slice_on_fixed_old_reference_v1_projective_v1_v1 (@arg3) (@arg4)
  exact @ProjectiveStep2.S_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1_v1 (@arg5) (@aux0) (@arg6) (@arg7) (@arg8) (@arg4) (@arg9) (@aux1) (@arg10) (@arg11) (@arg12)

end ProjectiveTwistorEinsteinGerms.Cards
end
