module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_diagram_sky_refinement_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_raw_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_local_ricci_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_local_mark_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_local_marked_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_topological_closed_star_without_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_retained_core_supply_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_raw_diagram_v1.
section
set_option autoImplicit false
/-- All prescribed images, skies and prefix squares on the original
connected point parents. Recover one metric per reached vertex,
transport the chosen roots for the fixed comparison and read the
full spin differentials at the moving sources of the edges. -/
private def T_9_12_raw_diagram_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → Thm912RawDiagramAtV1Projective Can β
end

-- Proof adapted from S_9_12_raw_diagram_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

-- The local change of marking and the sky restriction below are those
-- of the solution to T_9_12_local_diagram_v1 (v3-locjoin/v002).
-- Change only the endpoint index of the given root.
private theorem oldAt {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x : MPt} (P : MPt → MPt) (hp : P 0 = x)
    (h : ∀ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0),
      ∃ r : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
        Thm912ReindexedRootV1 P o r ∧ (P = id → HEq o r))
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) :
    ∃ root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
      (P = id → HEq old root) ∧
      ∃ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0), HEq old o ∧ Thm912ReindexedRootV1 P o root := by
  subst x
  obtain ⟨r, hr, hie⟩ := h old
  exact ⟨r, hie, old, HEq.rfl, hr⟩

-- The old fibre supplies the equation at zero. Continue it on the
-- given connected parent before applying the local change of marking.
private theorem atReachedPoint
    (ricci : T_9_12_original_local_ricci_v1) (mark : T_9_12_original_local_mark_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {G : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L G sites)
    (p : H1PassiveParameterV1 k) (x : MPt) (hs : (p,x) ∈ F.base.pointCore)
    (Λ : ℂ) (hL : L p.1 p.2 = Λ)
    (hw : ∃ W, x ∈ W ∧ Thm912OperatorParentV1 (G p.1 p.2) W)
    {Z : Set MPt} {g : MetricField} {e : MPt ≃L[ℂ] MPt}
    (M : Thm912LocalParentV1 (G p.1 p.2) x Z g e) :
    let O := G p.1 p.2
    let P := thm912MarkInV1 x e
    let Q := h4ReindexPointV1 O P
    (∃ old : H4OriginalRootAtEndpointV1 (α := α) O x,
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,x) old) ∧
    Thm912LocalReadingV1 Λ O x Z g e ∧ IsIndependentOperatorObjectV2 Λ Q ∧
    ∀ old : H4OriginalRootAtEndpointV1 (α := α) O x,
      ∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0, (P = id → HEq old root) ∧
        ∃ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0), HEq old o ∧ Thm912ReindexedRootV1 P o root := by
  subst Λ
  intro O P Q
  have hO := F.base.fibre p (F.base.pointParent_subset (F.base.pointCore_subset hs)).1
  have hRic := (ricci hO Z g M.isOpen M.zero M.connected M.lift M.analytic M.symmetric
    M.nondegenerate).2.2.2
  obtain ⟨W, hx, hW⟩ := hw
  obtain ⟨hI, hsky, hcanon, hroot, hP, hR, left, right, han, hd, hid, hQ, hmod, hein, hrec,
    clock, hq, ht, hdom, hact, htm, hcone, hframe, hsys, transport⟩ :=
      mark F p x hs W hW hx Z g M.isOpen M.point M.hol M.sky M.lift M.extension
        M.analytic M.symmetric hRic e M.orthogonal M.rulings
  exact ⟨hroot, ⟨hP, hR, left, right, han, hd, hid, hrec, hRic, hI, hsky, hcanon, hmod,
    hein, clock, hq, ht, hdom, hact, htm, hcone, hframe, hsys⟩, hQ, oldAt P hP transport⟩

-- Specialize the simultaneous comparison only after fixing the window
-- and the actual root. The equality of cosmological labels is used here.
private theorem physicalSky {Can : J6eCanonicalModelAssignment}
    {β : J6eObjectBetaAssignment Can}
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι}
    (cover : Thm912QuantizedBetaCoverV1Projective Can β F N W)
    (s : H1PassivePointV1 k) (hs : s ∈ F.base.pointCore)
    (Λ : ℂ) (hL : L s.1.1 s.1.2 = Λ) (P R' : MPt → MPt)
    (hP : P 0 = s.2) (hR : R' s.2 = 0) (ha : AnalyticAt ℂ R' s.2)
    (hr : Function.RightInverse R' P)
    (root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 (O s.1.1 s.1.2) P) 0)
    (hQ : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 (O s.1.1 s.1.2) P)) :
    Thm912PhysicalSkyV1Projective Can β F N W s Λ P R' root hQ := by
  subst Λ
  refine ⟨hs, ?_⟩
  intro a b z
  obtain ⟨i,c,q,j,hi,hl,hc,hd,hw,hpatch,hang,hpt⟩ := cover.sky s hs a b z
  exact ⟨i,c,q,j,hi,hl,hc,hd,hw,hpatch,hang,hpt,
    hpt.beta P R' hP hR ha (Eventually.of_forall hr) root hQ⟩

-- Choose the metric before specifying a point, parent or frame.
-- A vertex with no independent fibre has no reached point.
private theorem metricAtVertex (raw : T_9_12_raw_parent_v1) {ι : Type}
    (Λ : ℂ) (O : IndependentOperatorTuple ι) :
    ∃ g : MetricField, IsIndependentOperatorObjectV2 Λ O →
      ∀ (y : MPt) (Z : Set MPt) (f : MPt ≃L[ℂ] MPt),
        Thm912RawParentV1 O y Z f →
        Thm912LocalParentV1 O y Z g f ∧
        ∀ (Z' : Set MPt) (g' : MetricField),
          (∀ r ∈ Z', Thm912PairingInFrameV1 (opToCalibratedAffine O) r 1 (g' r)) →
          EqOn g g' (Z ∩ Z') := by
  by_cases h : IsIndependentOperatorObjectV2 Λ O
  · obtain ⟨g,hg⟩ := raw h
    refine ⟨g, ?_⟩
    intro _ y Z f M
    exact ⟨(hg y Z f M).1, (hg y Z f M).2.1⟩
  · exact ⟨fun _ => 0, fun hh => (h hh).elim⟩

set_option maxHeartbeats 1000000 in
/-- Retain the common cover and graph margin. Recover one metric
for all points at a vertex and recenter in the given frames. Use
the original roots across all angles and prefixes. Pull each signed
label back by its actual source map before taking mixed jets. -/
private theorem S_9_12_raw_diagram_v1_projective_v1_v1
    (raw : T_9_12_raw_parent_v1)
    (physical : T_9_12_physical_diagram_v1_projective_v1)
    (ricci : T_9_12_original_local_ricci_v1)
    (mark : T_9_12_original_local_mark_v1_projective_v1)
    (paths : T_9_12_local_marked_paths_v1) : T_9_12_raw_diagram_v1_projective_v1 := by
  intro Can β hAll k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G
    Z E U J I _ _ _ _ _ D hD ha Ω n v t K h A hK hadm hread X Y sites
  have diagram := physical Can β hAll (V := V) (ι := ι) (α := α) (γ := γ)
    (V₀ := V₀) (E₀ := E₀) (U₀ := U₀) (C₀ := C₀) (R := R) (D₀ := D₀)
    (L := L) (G := G) D hD ha n v t K h (fun _ _ _ => 1) hK hadm hread
  refine ⟨diagram.1, ?_⟩
  intro F hsep
  obtain ⟨Nwin, W, cover, hsky, hcore, b, hb, margin, _⟩ := diagram.2 F hsep
  refine ⟨Nwin, W, cover, hsky, hcore, b, hb, margin, ?_⟩
  intro parents p Λ Occ x O occ hL
  have hs : ∀ w : Occ, (p,x w) ∈ (F w.val.1).base.pointCore :=
    fun w => (F w.val.1).base.pointCore_sites w.property
  have hO : ∀ w : Occ, IsIndependentOperatorObjectV2 Λ (O w) := by
    intro w
    rw [← hL w]
    exact (F w.val.1).base.fibre p
      ((F w.val.1).base.pointParent_subset ((F w.val.1).base.pointCore_subset (hs w))).1
  let gm := fun d : V => metricAtVertex raw Λ (G d p.1 p.2)
  let g := fun d => (gm d).choose
  have hg := fun w : Occ => (gm w.val.1).choose_spec (hO w)
  refine ⟨g, hg, ?_⟩
  intro Z₀ e M steps
  have hw : ∀ w, ∃ W₀, x w ∈ W₀ ∧ Thm912OperatorParentV1 (O w) W₀ :=
    fun w => (parents w.val.1 (p,x w) (hs w)).self_of_nhds
  have stage := fun w : Occ => atReachedPoint ricci mark (F w.val.1) p (x w) (hs w)
    Λ (hL w) (hw w) (hg w (x w) (Z₀ w) (e w) (M w)).1
  let P := fun w => thm912MarkInV1 (x w) (e w)
  let R' := fun w => thm912MarkOutV1 (x w) (e w)
  let Q := fun w => h4ReindexPointV1 (O w) (P w)
  have rd := fun w => (stage w).2.1
  have hQ : ∀ w, IsIndependentOperatorObjectV2 Λ (Q w) := fun w => (stage w).2.2.1
  refine ⟨⟨fun w => (stage w).1.choose, fun w => (stage w).1.choose_spec⟩,
    fun w => ⟨hw w, rd w⟩, hQ, ?_⟩
  intro old
  have hroot := fun w => (stage w).2.2.2 (old w)
  let root := fun w => (hroot w).choose
  refine ⟨root, fun w => (hroot w).choose_spec, ?_⟩
  intro B N r C
  have hp := paths.2.1 Can β hAll (V := Occ) (ι := fun w => ι w.val.1)
    (α := fun w => α w.val.1) Λ O x e hQ root
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have hrec := (rd w).2.2.2.2.2.2.2.1
    exact ⟨hp.1 w, (hp.1 w).2.1 _ hrec⟩
  · intro w
    obtain ⟨hP,hR,_,right,han,_⟩ := rd w
    exact physicalSky (cover w.val.1) (p,x w) (hs w) Λ (hL w) (P w) (R' w)
      hP hR (han (x w)).2 right (root w) (hQ w)
  intro j z hz u l T
  obtain ⟨H, S, comp, spin, prod, det, square⟩ :=
    hp.2 (n j) u (fun i => h j i p) (fun i => A j i (Y j i.castSucc (p,z))) (steps j z hz)
  refine ⟨H, S, comp, ?_, prod, det, ?_, ?_⟩
  · intro i
    have hstep := paths.1 _ _ _ _ _ _ (h j i p) (A j i (Y j i.castSucc (p,z))) (steps j z hz i)
    exact ⟨spin i, hstep.2.2.1⟩
  · intro i
    have hi := square i
    have hx : P (u i) 0 = X j i (p,z) := (rd (u i)).1
    refine ⟨hi.1, hx.trans (hcore j (p,z) hz i).2, hi.2.2.1, ?_, hi.2.2.2⟩
    intro q hq
    exact (hi.2.2.1 q).trans (margin j (p,z) hz (p,P (u 0) q) hq i).2.2.1
  · intro σ he
    refine ⟨he.eq_of_nhds.trans prod.symm, ?_⟩
    intro hA
    refine paths.2.2 (p,z) (fun q (i : Fin (n j)) => A j i (Y j i.castSucc q)) σ he ?_
    intro i a' b'
    have hx : AnalyticAt ℂ (X j i.castSucc) (p,z) :=
      ((margin j (p,z) hz (p,z) (Metric.mem_ball_self hb) i.castSucc).2.2.2.1 0).1
    have hfst : AnalyticAt ℂ (@Prod.fst (H1PassiveParameterV1 k) MPt) (p,z) :=
      (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) MPt).analyticAt _
    have hy : AnalyticAt ℂ (Y j i.castSucc) (p,z) := hfst.prod hx
    exact ⟨(hA i a' b').1.comp hy, (hA i a' b').2.comp hy⟩


end ProjectiveStep0
end

-- Local proposition from T_9_12_path_sky_refinement_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- H.4, final shrinking along the specified composites. Use the original
graph margin and any single finite cover of the retained sky per vertex.
Choose a tile once for each vertex, point and direction. Compose the actual
angular maps at the moving sources. A single finite family of closed stars
per path respects all prefix tiles and any further prescribed neighborhoods.
On each star the original affine map reads every representative of the
source direction into every representative of the next direction. -/
private def T_9_12_path_sky_refinement_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {V : Type} {ι α γ V₀ E₀ U₀ C₀ : V → Type}
    [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
    [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E₀ v)] [∀ v, Fintype (U₀ v)] [∀ v, Fintype (C₀ v)]
    {a : GenerationInput k} {Tin R : ℝ}
    {D₀ : ∀ v, ConditionedDiagramData k (V₀ v) (E₀ v) (U₀ v) (C₀ v)}
    {L : ∀ _ : V, GenerationParam k → ℂ → ℂ}
    {G : ∀ v, GenerationParam k → ℂ → IndependentOperatorTuple (ι v)}
    {Z E U J I : Type} [Fintype Z] [Fintype E] [Fintype U] [Fintype J] [Fintype I]
    (D : ConditionedDiagramData k Z E U J),
    let Ω := a.base ×ˢ Metric.ball (0 : ℂ) Tin
    ∀ (n : I → ℕ) (v : ∀ j, Fin (n j + 1) → V)
      (t : ∀ j, Thm912DiagramTraceV1 D (n j)) (K : I → Set (H1PassivePointV1 k))
      (h : ∀ j (i : Fin (n j)), H1PassiveParameterV1 k →
        CalibratedAffineHom (ι (v j i.castSucc)) (ι (v j i.succ))),
      (∀ j, IsCompact (K j)) →
      let X := fun j i (y : H1PassivePointV1 k) => j6ePathBase (fun l => (h j l y.1).base) i y.2
      let Y := fun j i (y : H1PassivePointV1 k) => (y.1, X j i y)
      let sites := fun w => ⋃ j, ⋃ i, ⋃ (_ : v j i = w), Y j i '' K j
      ∀ (F : ∀ w, H1BoundedIndependentFamilyRelativeV2 (α := α w) (β := γ w)
          a Tin R (D₀ w) (L w) (G w) (sites w)) (b : ℝ), 0 < b →
        (∀ j, ∀ y ∈ K j, ∀ u ∈ Metric.ball y b, ∀ i,
          u.1 ∈ Ω ∧ Thm912GraphChartV1 (t j) i u ∧
          X j i u = thm912GraphReadV1 (t j) i u ∧
          (∀ N : ℕ, h5JetEq N u (X j i) (thm912GraphReadV1 (t j) i)) ∧
          ∀ z ∈ Metric.ball (X j i u) b, z ∈ (t j).read i '' D.parent ((t j).u i) ∧
            (u.1,z) ∈ (F (v j i)).skyParent) →
        let S := H1PassivePointV1 k × SkySpinPoint
        let A := fun j => K j ×ˢ (univ : Set SkySpinPoint)
        let B := fun w => (F w).base.pointCore ×ˢ (univ : Set SkySpinPoint)
        ∀ (m : V → ℕ) (W : ∀ w, Fin (m w) → Set S),
          (∀ w, B w ⊆ ⋃ d, W w d) → (∀ w d, IsOpen (W w d)) →
          ∃ pick : ∀ w, ↥(B w) → Fin (m w),
          (∀ w x, x.val ∈ W w (pick w x)) ∧
          ∀ χ : ∀ j, Fin (n j) → S → SkySpinPoint,
          let arrow := fun j (i : Fin (n j)) (p : H1PassiveParameterV1 k) x x' c d z c' d' z' =>
            let O := G (v j i.castSucc) p.1 p.2
            let O' := G (v j i.succ) p.1 p.2
            AtlasMapsTo O.OY O.phiY O'.OY O'.phiY (h j i p).Vsrc (h j i p).f
              (O.Q x c d z) (O'.Q x' c' d' z')
          (∀ j i, ∀ y ∈ K j, ∀ θ : SkySpinPoint,
            ContinuousAt (χ j i) (Y j i.castSucc y,θ) ∧
            ∀ᶠ q in 𝓝 (Y j i.castSucc y,θ), ∃ c d z c' d' z',
              skySpinChart c d z = q.2 ∧ skySpinChart c' d' z' = χ j i q ∧
              arrow j i q.1.1 q.1.2 ((h j i q.1.1).base q.1.2) c d z c' d' z') →
          let angle := fun j (q : S) =>
            Fin.induction (motive := fun _ => SkySpinPoint) q.2
              (fun (i : Fin (n j)) r => χ j i (Y j i.castSucc q.1,r))
          let H := fun j i (q : S) => (Y j i q.1,angle j q i)
          (∀ j, H j 0 = id ∧ ∀ i : Fin (n j), ∀ q : S,
            H j i.succ q =
              ((q.1.1,(h j i q.1.1).base (X j i.castSucc q.1)),χ j i (H j i.castSucc q))) ∧
          ∃ keep : ∀ j i, MapsTo (H j i) (A j) (B (v j i)),
          (∀ j i, ∀ q ∈ A j, ContinuousAt (H j i) q) ∧
          ∀ (P : ∀ j, ↥(A j) → Set S) (Q : ∀ j, ↥(A j) → Fin (n j + 1) → Set S),
            (∀ j x, P j x ∈ 𝓝 x.val) → (∀ j x i, Q j x i ∈ 𝓝 (H j i x.val)) →
            ∃ (l : I → ℕ) (T : ∀ j, Fin (l j) → Set S) (pt center : ∀ j, Fin (l j) → ↥(A j)),
              ∀ j, A j ⊆ ⋃ a, T j a ∧
              ∀ a, let x := center j a
                   let C := h4ClosedStar (T j) a
                   IsOpen (T j a) ∧ (pt j a).val ∈ T j a ∧ IsCompact C ∧ C ⊆ P j x ∧
                   (∀ q ∈ C, q.1 ∈ Metric.ball x.val.1 b) ∧
                   (∀ i, let w := v j i
                         let d := pick w ⟨H j i x.val, keep j i x.property⟩
                         MapsTo (H j i) C (W w d) ∧ MapsTo (H j i) C (h4ClosedStar (W w) d) ∧
                         MapsTo (H j i) C (Q j x i) ∧
                         ∀ q ∈ C, X j i q.1 = thm912GraphReadV1 (t j) i q.1 ∧
                           Y j i q.1 ∈ (F w).skyParent) ∧
                   ∀ (i : Fin (n j)) (q : S), q ∈ C → ∀ c d z c' d' z',
                     skySpinChart c d z = angle j q i.castSucc →
                     skySpinChart c' d' z' = angle j q i.succ →
                     arrow j i q.1.1 (X j i.castSucc q.1) (X j i.succ q.1) c d z c' d' z'
end

-- Proof adapted from S_9_12_path_sky_refinement_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter Topology

-- The inversion graph stays closed across the two missing poles.
private theorem closedSpinGraph {Z : Type} [TopologicalSpace Z] (a b : Bool)
    {f g : Z → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z | P1Same a (f z) b (g z)} := by
  by_cases h : a = b
  · simpa [P1Same,h] using isClosed_eq hf hg
  have he : {z | P1Same a (f z) b (g z)} = {z | f z * g z = 1} := by
    ext z
    constructor
    · rintro (⟨h',_⟩ | ⟨_,hn,he⟩)
      · exact (h h').elim
      · change f z * g z = 1
        rw [he,mul_inv_cancel₀ hn]
    · intro he
      change f z * g z = 1 at he
      have hn : f z ≠ 0 := fun hz => zero_ne_one (by simpa only [hz,zero_mul] using he)
      refine Or.inr ⟨h,hn,?_⟩
      calc
        g z = (f z)⁻¹ * (f z * g z) := (inv_mul_cancel_left₀ hn _).symm
        _ = (f z)⁻¹ := by rw [he,mul_one]
  rw [he]
  exact isClosed_eq (hf.mul hg) continuous_const

private theorem skyChartTopology
    (charts : T_4_2_sky_open_presentation) (conv : T_6_3_tr3_p1p1_same_conv) :
    T2Space SkySpinPoint ∧ ∀ a b, IsOpenEmbedding (skySpinChart a b) := by
  obtain ⟨ident,cont,onto,_⟩ := charts
  have op (a b : Bool) : IsOpenMap (skySpinChart a b) := by
    intro U hU c d
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨w,hw,he⟩
    obtain ⟨hconv,hcont,hev⟩ := conv ((ident _ _ _ _ _ _).mp he.symm)
    have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
    filter_upwards [hm,hev] with t ht ht'
    exact ⟨_,ht,((ident _ _ _ _ _ _).mpr ht').symm⟩
  constructor
  · constructor
    intro x y hne
    obtain ⟨a,b,z,rfl⟩ := onto x
    obtain ⟨c,d,w,rfl⟩ := onto y
    let E : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {v | P1P1Same a b v.1 c d v.2}
    have hE : IsClosed E :=
      (closedSpinGraph a c continuous_fst.fst continuous_snd.fst).inter
        (closedSpinGraph b d continuous_fst.snd continuous_snd.snd)
    have hn : (z,w) ∈ Eᶜ := fun h => hne ((ident _ _ _ _ _ _).mpr h)
    obtain ⟨U,V,hu,hz,hv,hw,hsub⟩ := mem_nhds_prod_iff'.mp (hE.isOpen_compl.mem_nhds hn)
    refine ⟨_,_,op a b U hu,op c d V hv,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩,disjoint_left.mpr ?_⟩
    rintro _ ⟨u,hu',rfl⟩ ⟨v,hv',he⟩
    exact hsub (show (u,v) ∈ U ×ˢ V from ⟨hu',hv'⟩) ((ident _ _ _ _ _ _).mp he.symm)
  · intro a b
    refine .of_continuous_injective_isOpenMap (cont a b) ?_ (op a b)
    intro z w he
    obtain ⟨hz,hw⟩ := (ident _ _ _ _ _ _).mp he
    exact Prod.ext (by simpa [P1Same] using hz) (by simpa [P1Same] using hw)

private theorem starContainsNeighbor {X J : Type} [TopologicalSpace X] (V : J → Set X)
    {b d : J} (h : (closure (V b) ∩ closure (V d)).Nonempty) :
    closure (V d) ⊆ h4ClosedStar V b := by
  intro x hx
  exact mem_iUnion.mpr ⟨d, by rw [ite_eq_left h]; exact hx⟩

private theorem starRestrict {X I J : Type} [TopologicalSpace X] (V : J → Set X)
    (f : I → J) (b : I) : h4ClosedStar (V ∘ f) b ⊆ h4ClosedStar V (f b) := by
  classical
  intro x hx
  obtain ⟨d,hd⟩ := mem_iUnion.mp (show x ∈ ⋃ d, if
    (closure ((V ∘ f) b) ∩ closure ((V ∘ f) d)).Nonempty then closure ((V ∘ f) d) else ∅ from hx)
  split at hd
  · exact starContainsNeighbor V (b := f b) (d := f d) (by assumption) hd
  · exact False.elim hd

-- Discard unused tiles, retaining a point of the core on each one.
private theorem liveStars
    (stars : T_h_4c2d_topological_closed_star_without_metric_v1)
    {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (K : Set X) (P : ↥K → Set X) (hK : IsCompact K) (hp : ∀ x, P x ∈ 𝓝 x.val) :
    ∃ (m : ℕ) (V : Fin m → Set X) (pt center : Fin m → ↥K),
      K ⊆ ⋃ b, V b ∧ ∀ b, IsOpen (V b) ∧ (pt b).val ∈ V b ∧
        IsCompact (h4ClosedStar V b) ∧ h4ClosedStar V b ⊆ P (center b) := by
  classical
  obtain ⟨n,W,a,hW,ho,hw⟩ := stars K (fun x => interior (P x)) hK
    (fun x => ⟨isOpen_interior,mem_interior_iff_mem_nhds.mpr (hp x)⟩)
  let J := {i : Fin n // (K ∩ W i).Nonempty}
  let m := Fintype.card J
  let f : Fin m ≃ J := (Fintype.equivFin J).symm
  let l := fun b => (f b).val
  let V := W ∘ l
  have hpt : ∀ b : Fin m, ∃ x : ↥K, x.val ∈ V b := by
    intro b
    obtain ⟨p,hpK,hpW⟩ := (f b).property
    exact ⟨⟨p,hpK⟩,hpW⟩
  choose pt htag using hpt
  refine ⟨m,V,pt,a ∘ l,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hW hx)
    refine mem_iUnion.mpr ⟨f.symm ⟨i,x,hx,hi⟩,?_⟩
    simpa only [V,Function.comp_apply,l,Equiv.apply_symm_apply] using hi
  · intro b
    have hsub : h4ClosedStar V b ⊆ h4ClosedStar W (l b) := starRestrict W l b
    refine ⟨ho _,htag b,?_,hsub.trans ((hw _).2.trans interior_subset)⟩
    apply (hw (l b)).1.of_isClosed_subset _ hsub
    unfold h4ClosedStar
    apply isClosed_iUnion_of_finite
    intro d
    split
    · exact isClosed_closure
    · exact isClosed_empty

private theorem insideStar {X J : Type} [TopologicalSpace X] (W : J → Set X)
    (d : J) : W d ⊆ h4ClosedStar W d := by
  intro x hx
  have hc := subset_closure hx
  exact starContainsNeighbor W ⟨x,hc,hc⟩ hc

private lemma cal_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h12 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h12.1, by rw [← h12.2, h1.2, h2.2]⟩

-- Change both representatives, without changing the affine map or
-- the intermediate chart in which it was evaluated.
private theorem readAllCharts
    (charts : T_4_2_sky_open_presentation)
    {ι κ : Type} {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {x y : MPt} (h : CalibratedAffineHom ι κ) {L M : ℂ}
    (ho : IsIndependentOperatorObjectV2 L O) (hq : IsIndependentOperatorObjectV2 M Q)
    (hs : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (ht : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q y)
    {a b c d a' b' c' d' : Bool} {v w v' w' : ℂ × ℂ}
    (e : skySpinChart a b v = skySpinChart c d w)
    (e' : skySpinChart c' d' w' = skySpinChart a' b' v')
    (map : AtlasMapsTo O.OY O.phiY Q.OY Q.phiY h.Vsrc h.f (O.Q x c d w) (Q.Q y c' d' w')) :
    AtlasMapsTo O.OY O.phiY Q.OY Q.phiY h.Vsrc h.f (O.Q x a b v) (Q.Q y a' b' v') := by
  have hO : IsHoloAtlas 5 O.UY O.OY O.phiY := ho.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hQ : IsHoloAtlas 5 Q.UY Q.OY Q.phiY := hq.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨p,hp,hV,hf⟩ := map
  have h1 := hs.1 _ _ _ _ _ _ ((charts.1 _ _ _ _ _ _).mp e)
  have h2 := ht.1 _ _ _ _ _ _ ((charts.1 _ _ _ _ _ _).mp e')
  exact ⟨p,cal_atlasSame_trans hO h1 hp,hV,cal_atlasSame_trans hQ hf h2⟩

set_option maxHeartbeats 1200000 in
/-- Intersect the finitely many inverse images before forming closed
stars. The graph jets give continuity in both passive and point variables.
Only the short angular arrows are supplied, each near its actual source. -/
private theorem S_9_12_path_sky_refinement_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation)
    (compactSky : T_4_2_spin_sky_compact_homeomorph)
    (conv : T_6_3_tr3_p1p1_same_conv)
    (stars : T_h_4c2d_topological_closed_star_without_metric_v1) :
    T_9_12_path_sky_refinement_v1_projective_v1 := by
  classical
  intro k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G Z E U J I _ _ _ _ _
    D Ω n v t K h hK X Y sites F b hb margin S A B m W cov op
  let : T2Space SkySpinPoint := (skyChartTopology charts conv).1
  let : CompactSpace SkySpinPoint := ⟨compactSky.1⟩
  have select (w : V) (x : ↥(B w)) : ∃ d, x.val ∈ W w d :=
    mem_iUnion.mp (cov w x.property)
  choose pick hpick using select
  refine ⟨pick,hpick,?_⟩
  intro χ arrow hχ angle H
  have keep : ∀ j i, MapsTo (H j i) (A j) (B (v j i)) := by
    intro j i q hq
    have hm : Y j i q.1 ∈ sites (v j i) :=
      mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨rfl,⟨q.1,hq.1,rfl⟩⟩⟩⟩
    exact ⟨(F (v j i)).base.pointCore_sites hm,mem_univ _⟩
  have hc : ∀ j i, ∀ q ∈ A j, ContinuousAt (H j i) q := by
    intro j i q hq
    induction i using Fin.induction with
    | zero => exact continuousAt_id
    | succ i ih =>
      have hx : AnalyticAt ℂ (X j i.succ) q.1 :=
        ((margin j q.1 hq.1 q.1 (Metric.mem_ball_self hb) i.succ).2.2.2.1 0).1
      have hy : ContinuousAt (Y j i.succ) q.1 :=
        continuousAt_fst.prodMk hx.continuousAt
      have hu := (hχ j i q.1 hq.1 (angle j q i.castSucc)).1
      exact (hy.comp (f := Prod.fst) continuousAt_fst).prodMk
        (hu.comp (f := H j i.castSucc) ih)
  refine ⟨fun _ => ⟨rfl,fun _ _ => rfl⟩,keep,hc,?_⟩
  intro P Q hP hQ
  let tile := fun j (x : ↥(A j)) i => pick (v j i) ⟨H j i x.val,keep j i x.property⟩
  let target := fun j (x : ↥(A j)) i => W (v j i) (tile j x i) ∩ Q j x i
  let read := fun j (i : Fin (n j)) (q : S) =>
    ∃ c d z c' d' z', skySpinChart c d z = angle j q i.castSucc ∧
      skySpinChart c' d' z' = angle j q i.succ ∧
      arrow j i q.1.1 (X j i.castSucc q.1) (X j i.succ q.1) c d z c' d' z'
  let base := fun j (x : ↥(A j)) => {q : S | q ∈ P j x ∧ q.1 ∈ Metric.ball x.val.1 b ∧
    (∀ i, H j i q ∈ target j x i) ∧ ∀ i, read j i q}
  have hbase : ∀ j x, base j x ∈ 𝓝 x.val := by
    intro j x
    have hball : ∀ᶠ q in 𝓝 x.val, q.1 ∈ Metric.ball x.val.1 b :=
      continuousAt_fst.preimage_mem_nhds (Metric.ball_mem_nhds _ hb)
    have htiles : ∀ᶠ q in 𝓝 x.val, ∀ i, H j i q ∈ target j x i := by
      apply Filter.eventually_all.mpr
      intro i
      have hi : H j i x.val ∈ W (v j i) (tile j x i) :=
        hpick (v j i) ⟨H j i x.val,keep j i x.property⟩
      exact (hc j i _ x.property).preimage_mem_nhds
        (inter_mem ((op _ _).mem_nhds hi) (hQ j x i))
    have hread : ∀ᶠ q in 𝓝 x.val, ∀ i, read j i q := by
      apply Filter.eventually_all.mpr
      intro i
      exact (hc j i.castSucc _ x.property).tendsto.eventually
        (hχ j i x.val.1 x.property.1 (angle j x.val i.castSucc)).2
    exact inter_mem (hP j x) (hball.and (htiles.and hread))
  have star := fun j => liveStars stars (A j) (base j) ((hK j).prod compactSky.1) (hbase j)
  choose l T pt center good using star
  refine ⟨l,T,pt,center,?_⟩
  intro j
  refine ⟨(good j).1,?_⟩
  intro a' x C
  obtain ⟨ho,hpt,hcomp,hsub⟩ := (good j).2 a'
  have hball : ∀ q ∈ C, q.1 ∈ Metric.ball x.val.1 b := fun _ hq => (hsub hq).2.1
  have valid (i : Fin (n j + 1)) (q : S) (hq : q ∈ C) :
      X j i q.1 = thm912GraphReadV1 (t j) i q.1 ∧ Y j i q.1 ∈ (F (v j i)).skyParent := by
    have hm := margin j x.val.1 x.property.1 q.1 (hball q hq) i
    exact ⟨hm.2.2.1,(hm.2.2.2.2 _ (Metric.mem_ball_self hb)).2⟩
  refine ⟨ho,hpt,hcomp,fun _ hq => (hsub hq).1,hball,?_,?_⟩
  · intro i w d
    refine ⟨?_,?_,?_,valid i⟩
    · intro q hq
      exact ((hsub hq).2.2.1 i).1
    · intro q hq
      exact insideStar (W w) d ((hsub hq).2.2.1 i).1
    · intro q hq
      exact ((hsub hq).2.2.1 i).2
  · intro i q hq c d z c' d' z' he he'
    obtain ⟨a₁,b₁,v₁,a₂,b₂,v₂,e₁,e₂,map⟩ := (hsub hq).2.2.2 i
    have src := (F (v j i.castSucc)).sky_at _ (valid i.castSucc q hq).2
    have tgt := (F (v j i.succ)).sky_at _ (valid i.succ q hq).2
    have hp := (margin j x.val.1 x.property.1 q.1 (hball q hq) i.castSucc).1
    exact readAllCharts charts (h j i q.1.1)
      ((F (v j i.castSucc)).base.fibre q.1.1 hp) ((F (v j i.succ)).base.fibre q.1.1 hp)
      src tgt (he.trans e₁.symm) (e₂.trans he'.symm) map


end ProjectiveStep1
end

-- Proof adapted from S_9_12_diagram_sky_refinement_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

-- Retain the local arguments of the raw diagram (v3-rawdiagram/v002).
-- Its continuation asks for parents on a neighborhood in the passive
-- variables. Here the operator parent is used only at each reached point.
-- Change only the endpoint index of the given root.
private theorem oldAt {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x : MPt} (P : MPt → MPt) (hp : P 0 = x)
    (h : ∀ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0),
      ∃ r : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
        Thm912ReindexedRootV1 P o r ∧ (P = id → HEq o r))
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) :
    ∃ root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
      (P = id → HEq old root) ∧
      ∃ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0), HEq old o ∧ Thm912ReindexedRootV1 P o root := by
  subst x
  obtain ⟨r, hr, hie⟩ := h old
  exact ⟨r, hie, old, HEq.rfl, hr⟩

-- The old fibre supplies the equation at zero. Continue it on the
-- given connected parent before applying the local change of marking.
private theorem atReachedPoint
    (ricci : T_9_12_original_local_ricci_v1) (mark : T_9_12_original_local_mark_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {G : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L G sites)
    (p : H1PassiveParameterV1 k) (x : MPt) (hs : (p,x) ∈ F.base.pointCore)
    (Λ : ℂ) (hL : L p.1 p.2 = Λ)
    (hw : ∃ W, x ∈ W ∧ Thm912OperatorParentV1 (G p.1 p.2) W)
    {Z : Set MPt} {g : MetricField} {e : MPt ≃L[ℂ] MPt}
    (M : Thm912LocalParentV1 (G p.1 p.2) x Z g e) :
    let O := G p.1 p.2
    let P := thm912MarkInV1 x e
    let Q := h4ReindexPointV1 O P
    (∃ old : H4OriginalRootAtEndpointV1 (α := α) O x,
      h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p,x) old) ∧
    Thm912LocalReadingV1 Λ O x Z g e ∧ IsIndependentOperatorObjectV2 Λ Q ∧
    ∀ old : H4OriginalRootAtEndpointV1 (α := α) O x,
      ∃ root : H4OriginalRootAtEndpointV1 (α := α) Q 0, (P = id → HEq old root) ∧
        ∃ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0), HEq old o ∧ Thm912ReindexedRootV1 P o root := by
  subst Λ
  intro O P Q
  have hO := F.base.fibre p (F.base.pointParent_subset (F.base.pointCore_subset hs)).1
  have hRic := (ricci hO Z g M.isOpen M.zero M.connected M.lift M.analytic M.symmetric
    M.nondegenerate).2.2.2
  obtain ⟨W, hx, hW⟩ := hw
  obtain ⟨hI, hsky, hcanon, hroot, hP, hR, left, right, han, hd, hid, hQ, hmod, hein, hrec,
    clock, hq, ht, hdom, hact, htm, hcone, hframe, hsys, transport⟩ :=
      mark F p x hs W hW hx Z g M.isOpen M.point M.hol M.sky M.lift M.extension
        M.analytic M.symmetric hRic e M.orthogonal M.rulings
  exact ⟨hroot, ⟨hP, hR, left, right, han, hd, hid, hrec, hRic, hI, hsky, hcanon, hmod,
    hein, clock, hq, ht, hdom, hact, htm, hcone, hframe, hsys⟩, hQ, oldAt P hP transport⟩

-- Specialize the simultaneous comparison only after fixing the window
-- and the actual root. The equality of cosmological labels is used here.
private theorem physicalSky {Can : J6eCanonicalModelAssignment}
    {β : J6eObjectBetaAssignment Can}
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {N : α → ℕ} {W : ∀ c, Fin (N c) → Thm912QuantizedWindowV1 k ι}
    (cover : Thm912QuantizedBetaCoverV1Projective Can β F N W)
    (s : H1PassivePointV1 k) (hs : s ∈ F.base.pointCore)
    (Λ : ℂ) (hL : L s.1.1 s.1.2 = Λ) (P R' : MPt → MPt)
    (hP : P 0 = s.2) (hR : R' s.2 = 0) (ha : AnalyticAt ℂ R' s.2)
    (hr : Function.RightInverse R' P)
    (root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 (O s.1.1 s.1.2) P) 0)
    (hQ : IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 (O s.1.1 s.1.2) P)) :
    Thm912PhysicalSkyV1Projective Can β F N W s Λ P R' root hQ := by
  subst Λ
  refine ⟨hs, ?_⟩
  intro a b z
  obtain ⟨i,c,q,j,hi,hl,hc,hd,hw,hpatch,hang,hpt⟩ := cover.sky s hs a b z
  exact ⟨i,c,q,j,hi,hl,hc,hd,hw,hpatch,hang,hpt,
    hpt.beta P R' hP hR ha (Eventually.of_forall hr) root hQ⟩

-- Choose the metric before specifying a point, parent or frame.
-- A vertex with no independent fibre has no reached point.
private theorem metricAtVertex (raw : T_9_12_raw_parent_v1) {ι : Type}
    (Λ : ℂ) (O : IndependentOperatorTuple ι) :
    ∃ g : MetricField, IsIndependentOperatorObjectV2 Λ O →
      ∀ (y : MPt) (Z : Set MPt) (f : MPt ≃L[ℂ] MPt),
        Thm912RawParentV1 O y Z f →
        Thm912LocalParentV1 O y Z g f ∧
        ∀ (Z' : Set MPt) (g' : MetricField),
          (∀ r ∈ Z', Thm912PairingInFrameV1 (opToCalibratedAffine O) r 1 (g' r)) →
          EqOn g g' (Z ∩ Z') := by
  by_cases h : IsIndependentOperatorObjectV2 Λ O
  · obtain ⟨g,hg⟩ := raw h
    refine ⟨g, ?_⟩
    intro _ y Z f M
    exact ⟨(hg y Z f M).1, (hg y Z f M).2.1⟩
  · exact ⟨fun _ => 0, fun hh => (h hh).elim⟩

set_option maxHeartbeats 1500000 in
/-- Keep the graph margin and windows supplied by the raw diagram.
Reconstruct the signed path comparisons using only pointwise parents.
Choose module transports at each vertex before shrinking to tiles, then
use exactly that family of open tiles for all the prescribed paths. -/
private theorem S_9_12_diagram_sky_refinement_v1_projective_v1_v1
    (graph : T_9_12_raw_diagram_v1_projective_v1)
    (core : T_9_12_retained_core_supply_v1_projective_v1)
    (refinePath : T_9_12_path_sky_refinement_v1_projective_v1)
    (raw : T_9_12_raw_parent_v1)
    (ricci : T_9_12_original_local_ricci_v1)
    (mark : T_9_12_original_local_mark_v1_projective_v1)
    (paths : T_9_12_local_marked_paths_v1) : T_9_12_diagram_sky_refinement_v1_projective_v1 := by
  classical
  intro Can β hAll k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G
    Z E U J I _ _ _ _ _ D hD ha Ω n v t K h A hK hadm hread X Y sites
  have diagram := graph Can β hAll (V := V) (ι := ι) (α := α) (γ := γ)
    (V₀ := V₀) (E₀ := E₀) (U₀ := U₀) (C₀ := C₀) (R := R) (D₀ := D₀)
    (L := L) (G := G) D hD ha n v t K h A hK hadm hread
  refine ⟨diagram.1, ?_⟩
  intro F hsep
  obtain ⟨Nwin, W, cover, hsky, hcore, b, hb, margin, _⟩ := diagram.2 F hsep
  refine ⟨Nwin, W, cover, hsky, hcore, b, hb, margin, ?_⟩
  intro parents
  constructor
  · intro p Λ Occ x O occ hL
    have hs : ∀ w : Occ, (p,x w) ∈ (F w.val.1).base.pointCore :=
      fun w => (F w.val.1).base.pointCore_sites w.property
    have hO : ∀ w : Occ, IsIndependentOperatorObjectV2 Λ (O w) := by
      intro w
      rw [← hL w]
      exact (F w.val.1).base.fibre p
        ((F w.val.1).base.pointParent_subset ((F w.val.1).base.pointCore_subset (hs w))).1
    let gm := fun d : V => metricAtVertex raw Λ (G d p.1 p.2)
    let g := fun d => (gm d).choose
    have hg := fun w : Occ => (gm w.val.1).choose_spec (hO w)
    refine ⟨g, hg, ?_⟩
    intro Z₀ e M steps
    have hw : ∀ w, ∃ W₀, x w ∈ W₀ ∧ Thm912OperatorParentV1 (O w) W₀ :=
      fun w => parents w.val.1 (p,x w) (hs w)
    have stage := fun w : Occ => atReachedPoint ricci mark (F w.val.1) p (x w) (hs w)
      Λ (hL w) (hw w) (hg w (x w) (Z₀ w) (e w) (M w)).1
    let P := fun w => thm912MarkInV1 (x w) (e w)
    let R' := fun w => thm912MarkOutV1 (x w) (e w)
    let Q := fun w => h4ReindexPointV1 (O w) (P w)
    have rd := fun w => (stage w).2.1
    have hQ : ∀ w, IsIndependentOperatorObjectV2 Λ (Q w) := fun w => (stage w).2.2.1
    refine ⟨⟨fun w => (stage w).1.choose, fun w => (stage w).1.choose_spec⟩,
      fun w => ⟨hw w, rd w⟩, hQ, ?_⟩
    intro old
    have hroot := fun w => (stage w).2.2.2 (old w)
    let root := fun w => (hroot w).choose
    refine ⟨root, fun w => (hroot w).choose_spec, ?_⟩
    intro B N r C
    have hp := paths.2.1 Can β hAll (V := Occ) (ι := fun w => ι w.val.1)
      (α := fun w => α w.val.1) Λ O x e hQ root
    refine ⟨?_, ?_, ?_⟩
    · intro w
      have hrec := (rd w).2.2.2.2.2.2.2.1
      exact ⟨hp.1 w, (hp.1 w).2.1 _ hrec⟩
    · intro w
      obtain ⟨hP,hR,_,right,han,_⟩ := rd w
      exact physicalSky (cover w.val.1) (p,x w) (hs w) Λ (hL w) (P w) (R' w)
        hP hR (han (x w)).2 right (root w) (hQ w)
    intro j z hz u l T
    obtain ⟨H, S, comp, spin, prod, det, square⟩ :=
      hp.2 (n j) u (fun i => h j i p) (fun i => A j i (Y j i.castSucc (p,z))) (steps j z hz)
    refine ⟨H, S, comp, ?_, prod, det, ?_, ?_⟩
    · intro i
      have hstep := paths.1 _ _ _ _ _ _ (h j i p) (A j i (Y j i.castSucc (p,z))) (steps j z hz i)
      exact ⟨spin i, hstep.2.2.1⟩
    · intro i
      have hi := square i
      have hx : P (u i) 0 = X j i (p,z) := (rd (u i)).1
      refine ⟨hi.1, hx.trans (hcore j (p,z) hz i).2, hi.2.2.1, ?_, hi.2.2.2⟩
      intro q hq
      exact (hi.2.2.1 q).trans (margin j (p,z) hz (p,P (u 0) q) hq i).2.2.1
    · intro σ he
      refine ⟨he.eq_of_nhds.trans prod.symm, ?_⟩
      intro hA
      refine paths.2.2 (p,z) (fun q (i : Fin (n j)) => A j i (Y j i.castSucc q)) σ he ?_
      intro i a' b'
      have hx : AnalyticAt ℂ (X j i.castSucc) (p,z) :=
        ((margin j (p,z) hz (p,z) (Metric.mem_ball_self hb) i.castSucc).2.2.2.1 0).1
      have hfst : AnalyticAt ℂ (@Prod.fst (H1PassiveParameterV1 k) MPt) (p,z) :=
        (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) MPt).analyticAt _
      have hy : AnalyticAt ℂ (Y j i.castSucc) (p,z) := hfst.prod hx
      exact ⟨(hA i a' b').1.comp hy, (hA i a' b').2.comp hy⟩

  -- Choose all charts and transports once, before any extra restrictions.
  intro Parent inc S A₀ B Y₀
  have full (u : V) := (core (F u) (parents u) (inc u)).2.2 Can β (Nwin u) (W u) (cover u)
  choose N idx z Gv Hv Bi Iv hT2 hCompact hChart hRoot hEq hUnion hAngles
    Ωv St Ss Rv hTrans shrink using full
  refine ⟨N, idx, ?_⟩
  intro Tag win e
  refine ⟨z, Gv, Hv, Bi, Iv, Ωv, St, Ss, Rv, ?_⟩
  intro C
  refine ⟨fun u => ⟨hT2 u, hCompact u, hChart u, hRoot u, hEq u, hUnion u,
    hAngles u, hTrans u⟩, ?_⟩
  intro Pv Qv R₀ hP hQ hR
  have vertex (u : V) := shrink u (Pv u) (Qv u) (R₀ u) (hP u) (hQ u) (hR u)
  choose m tiles tag pt₀ center₀ cov star using vertex
  refine ⟨m, tiles, tag, pt₀, center₀, fun u => ⟨cov u, star u⟩, ?_⟩
  -- Only the covering and openness clauses are needed for the pullbacks.
  exact refinePath (V := V) (ι := ι) (α := α) (γ := γ)
    (V₀ := V₀) (E₀ := E₀) (U₀ := U₀) (C₀ := C₀)
    (a := a) (Tin := Tin) (R := R) (D₀ := D₀) (L := L) (G := G)
    D n v t K h hK F b hb margin m tiles cov (fun u d => (star u d).1)


end ProjectiveStep2
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_diagram_sky_refinement_v1_projective_v1_v1
    (arg0 : T_9_12_raw_parent_v1)
    (arg1 : T_9_12_physical_diagram_v1_projective_v1)
    (arg2 : T_9_12_original_local_ricci_v1)
    (arg3 : T_9_12_original_local_mark_v1_projective_v1)
    (arg4 : T_9_12_local_marked_paths_v1)
    (arg5 : T_4_2_sky_open_presentation)
    (arg6 : T_4_2_spin_sky_compact_homeomorph)
    (arg7 : T_6_3_tr3_p1p1_same_conv)
    (arg8 : T_h_4c2d_topological_closed_star_without_metric_v1)
    (arg9 : T_9_12_retained_core_supply_v1_projective_v1) :
    T_9_12_diagram_sky_refinement_v1_projective_v1 := by
  have aux0 : T_9_12_raw_diagram_v1_projective_v1 := @ProjectiveStep0.S_9_12_raw_diagram_v1_projective_v1_v1 (@arg0) (@arg1) (@arg2) (@arg3) (@arg4)
  have aux1 : T_9_12_path_sky_refinement_v1_projective_v1 := @ProjectiveStep1.S_9_12_path_sky_refinement_v1_projective_v1_v1 (@arg5) (@arg6) (@arg7) (@arg8)
  exact @ProjectiveStep2.S_9_12_diagram_sky_refinement_v1_projective_v1_v1 (@aux0) (@arg9) (@aux1) (@arg0) (@arg2) (@arg3) (@arg4)

end ProjectiveTwistorEinsteinGerms.Cards
end
