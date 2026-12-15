module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_diagram_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_moving_parent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_spin_step_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_designated_path_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_designated_point_cores_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_short_chart_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_spin_step_exists_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_beta_cover_v1_projective_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_9_12_full_sky_closed_stars_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- One finite refinement on the separated original representative
simultaneously covers all complex directions over all retained points.
For every tile the whole closed star has one common contact chart.
Every neighbouring chart reads into it by the original holomorphic
transition, inverse and multiplier on actual open parameter parents. -/
private def T_9_12_full_sky_closed_stars_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites),
    IsH1SeparatedAtRetainedIncidenceV1Projective F →
    let P := H1PassiveParameterV1 k
    let S := h4c2dRetainedSkyInputsV1 F.base.pointCore ∅ (fun _ => False)
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z)
      (H : H4OriginalSeparatedRepresentativeOnSameFamilyV2Projective
        (Z := Z) F F.param F.base.pointCore ∅ (fun _ => False))
      (w : ↥S → Z),
      F.base.pointCore ⊆ H.P_sky ∧ IsCompact (Set.range w) ∧
          (∀ (u : ↥S) (i : ι) (y : P9Pt),
            let B := O u.val.1.1.1 u.val.1.1.2
            AtlasSame B.OY B.phiY (h4c2dRetainedSkyReadV1 O u.val) (i,y) ↔
            ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val = (u.val.1.1,y)) ∧
          (∀ u : ↥S,
            let B := O u.val.1.1.1 u.val.1.1.2
            ∃ (i : ι) (v : H3ModQ) (c : α),
              let σ := B.modPatch i
              P1P1Same u.val.2.1 u.val.2.2.1 u.val.2.2.2 σ.1 σ.2 (v 0,v 1) ∧
              (u.val.1,v) ∈ F.base.labelledCore i ∧ F.base.rootAtlas.index c = i ∧
              (u.val.1,v) ∈ F.base.rootCore c ∧
              ∃ h : w u ∈ H.chart i, (H.coord i ⟨w u,h⟩).val.val =
                (u.val.1.1,atlasCoord B.phiY (B.Q u.val.1.2 σ.1 σ.2 (v 0,v 1)) i)) ∧
      ∃ (n : ℕ) (T : Fin n → Set Z) (tag : Fin n → ι),
        Set.range w ⊆ ⋃ a, T a ∧
        ∀ a, IsOpen (T a) ∧ IsCompact (h4ClosedStar T a) ∧
          h4ClosedStar T a ⊆ H.chart (tag a) ∧
          ∃ (i : ι) (G : Set (P × P9Pt)) (ref : P → P9Pt → Z),
            IsOpen G ∧
            (∀ y ∈ h4ClosedStar T a, ∃ hy : y ∈ H.chart i,
              (H.coord i ⟨y,hy⟩).val.val ∈ G) ∧
            (∀ z : ↥(H.cap i), ref z.val.val.1 z.val.val.2 = ((H.coord i).symm z).val) ∧
            ∀ b, (closure (T a) ∩ closure (T b)).Nonempty →
              ∃ (U : Set (P × P9Pt)) (native : P → P9Pt → Z)
                (B : H4S3OriginalReadOnRelativeOpenV1 G ref U native),
                IsOpen U ∧
                (∀ y ∈ h4ClosedStar T a, ∃ hy : y ∈ H.chart (tag b),
                  (H.coord (tag b) ⟨y,hy⟩).val.val ∈ U) ∧
                (∀ z : ↥(H.chart (tag b)),
                  let c := (H.coord (tag b) z).val.val
                  native c.1 c.2 = z.val) ∧
                B.toRef = (fun p v => (O p.1 p.2).phiY (tag b) i v) ∧
                B.fromRef = (fun p v => (O p.1 p.2).phiY i (tag b) v) ∧
                B.toFactor = (fun p v => (O p.1 p.2).cY (tag b) i v)
end

-- Proof adapted from S_9_12_full_sky_closed_stars_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

private theorem inStar {Z : Type} [TopologicalSpace Z] {n : ℕ}
    (T : Fin n → Set Z) (a : Fin n) : closure (T a) ⊆ h4ClosedStar T a := by
  intro y hy
  have h : (closure (T a) ∩ closure (T a)).Nonempty := ⟨y, hy, hy⟩
  exact Set.mem_iUnion.mpr ⟨a, by rw [ite_eq_left h]; exact hy⟩

private theorem openCoord
    {P Z : Type} [TopologicalSpace P] [TopologicalSpace Z]
    {S : Set Z} (hS : IsOpen S)
    {D : Set P} {C : Set ↥D}
    (coord : ↥S ≃ₜ ↥C) (G : Set P) (hG : IsOpen G) :
    IsOpen {z | ∃ hz : z ∈ S, (coord ⟨z,hz⟩).val.val ∈ G} := by
  have hc : Continuous (fun w : ↥S => (coord w).val.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp coord.continuous
  have he : {z | ∃ hz : z ∈ S, (coord ⟨z,hz⟩).val.val ∈ G} =
      (Subtype.val : ↥S → Z) '' {w : ↥S | (coord w).val.val ∈ G} := by
    ext z
    constructor
    · rintro ⟨hz,ha⟩
      exact ⟨⟨z,hz⟩,ha,rfl⟩
    · rintro ⟨w,ha,rfl⟩
      exact ⟨w.property,ha⟩
  rw [he]
  exact hS.isOpenMap_subtype_val _ (hG.preimage hc)

set_option maxHeartbeats 650000 in
private theorem S_9_12_full_sky_closed_stars_v1_projective_v1_v1
    (full : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1) :
    T_9_12_full_sky_closed_stars_v1_projective_v1 := by
  classical
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F sep P S
  obtain ⟨r, q, π, _, _, _, _, _, _, W, _, keep, hT, data⟩ := full F sep
  let Z := ↥W
  let w := fun u : ↥S => (⟨q u,keep u⟩ : Z)
  obtain ⟨H, hS, _, _, hAll, hK, hread, hroot, _, two, joint, _⟩ := data
  refine ⟨Z, inferInstance, inferInstance, H, w, hS, hK, hread, hroot, ?_⟩
  have hbase : Set.range w ⊆ ⋃ i, H.chart i := fun z _ => hAll z
  have hcov : ∀ i, IsOpen (H.chart i) ∧ H.chart i ⊆ H.chart (id i) :=
    fun i => ⟨H.chart_open i, Subset.rfl⟩
  obtain ⟨m, U, tag, _, hU, hs⟩ := two id id H.chart H.chart hcov hcov hbase hbase
  let Active := fun (u : ↥S) => {b : Fin m // w u ∈ h4ClosedStar U b}
  let Outside := fun (u : ↥S) => {b : Fin m // w u ∉ h4ClosedStar U b}
  have row : ∀ u : ↥S, ∃ (N : Set Z) (i : ι) (G : Set (P × P9Pt)) (ref : P → P9Pt → Z),
      IsOpen N ∧ w u ∈ N ∧ N ⊆ H.chart i ∧ IsOpen G ∧
      (∀ y ∈ N, ∃ hy : y ∈ H.chart i, (H.coord i ⟨y,hy⟩).val.val ∈ G) ∧
      (∀ z : ↥(H.cap i), ref z.val.val.1 z.val.val.2 = ((H.coord i).symm z).val) ∧
      ∀ b, (N ∩ h4ClosedStar U b).Nonempty →
        ∃ (T : Set (P × P9Pt)) (native : P → P9Pt → Z)
          (B : H4S3OriginalReadOnRelativeOpenV1 G ref T native),
          IsOpen T ∧
          (∀ y ∈ N, ∃ hy : y ∈ H.chart (tag b), (H.coord (tag b) ⟨y,hy⟩).val.val ∈ T) ∧
          (∀ z : ↥(H.chart (tag b)),
            let c := (H.coord (tag b) z).val.val
            native c.1 c.2 = z.val) ∧
          B.toRef = (fun p v => (O p.1 p.2).phiY (tag b) i v) ∧
          B.fromRef = (fun p v => (O p.1 p.2).phiY i (tag b) v) ∧
          B.toFactor = (fun p v => (O p.1 p.2).cY (tag b) i v) := by
    intro u
    obtain ⟨i, _, _, _, _, _, _, hi, _⟩ := hroot u
    let j := fun b : Active u => tag b.val
    have hj : ∀ b, IsOpen (H.chart (j b)) ∧ w u ∈ H.chart (j b) ∧
        H.chart (j b) ⊆ H.chart (j b) :=
      fun b => ⟨H.chart_open _, ((hs b.val).2.2.2 b.property).1, Subset.rfl⟩
    obtain ⟨G, ref, T, native, B, ho, hc, _, hr, ha⟩ :=
      joint u i hi j (fun b => H.chart (j b)) hj
    let R := {y | ∃ hy : y ∈ H.chart i, (H.coord i ⟨y,hy⟩).val.val ∈ G}
    let A := fun b : Active u => {y | ∃ hy : y ∈ H.chart (j b),
      (H.coord (j b) ⟨y,hy⟩).val.val ∈ T b}
    let N := R ∩ (⋂ b, A b) ∩ (⋂ b : Outside u, (h4ClosedStar U b.val)ᶜ)
    have hN : IsOpen N := ((openCoord (H.chart_open i) (H.coord i) G ho).inter
      (isOpen_iInter_of_finite fun b => openCoord (H.chart_open (j b)) (H.coord (j b)) (T b) (ha b).2.1)).inter
      (isOpen_iInter_of_finite fun b => (hs b.val).2.1.isClosed.isOpen_compl)
    have hn : w u ∈ N :=
      ⟨⟨⟨hi, hc⟩, mem_iInter.mpr fun b => ⟨(hj b).2.1, (ha b).2.2.2.1⟩⟩,
          mem_iInter.mpr fun b => b.property⟩
    refine ⟨N, i, G, ref, hN, hn, fun _ hy => hy.1.1.choose, ho, fun _ hy => hy.1.1, hr, ?_⟩
    rintro b ⟨y,hN',hy⟩
    have hact : w u ∈ h4ClosedStar U b := by
      by_contra hb
      exact (mem_iInter.mp hN'.2 (⟨b,hb⟩ : Outside u)) hy
    let c : Active u := ⟨b,hact⟩
    exact ⟨T c, native c, B c, (ha c).2.1,
      fun _ hz => mem_iInter.mp hz.1.2 c, (ha c).2.2.2.2⟩
  choose N i G ref hr using row
  obtain ⟨f, hf⟩ := hK.elim_finite_subcover N (fun u => (hr u).1)
    (by rintro _ ⟨u,rfl⟩; exact mem_iUnion.mpr ⟨u,(hr u).2.1⟩)
  have hfi : Set.range w ⊆ ⋃ b : ↥f, N b.val := by
    intro z hz
    obtain ⟨u,hu⟩ := mem_iUnion.mp (hf hz)
    obtain ⟨hub,hN⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨u,hub⟩,hN⟩
  obtain ⟨n,T,l,c,hT',hc⟩ := two tag (fun b : ↥f => i b.val) U (fun b => N b.val)
    (fun a => ⟨(hs a).1, fun _ hy => ((hs a).2.2.2 (inStar U a (subset_closure hy))).1⟩)
    (fun b => ⟨(hr b.val).1, (hr b.val).2.2.1⟩) hU hfi
  refine ⟨n,T,fun a => tag (l a),hT',?_⟩
  intro a
  let u := (c a).val
  obtain ⟨_, _, _, hG, hmem, hRef, hA⟩ := hr u
  have hN : h4ClosedStar T a ⊆ N u := fun _ hy => ((hc a).2.2.1 hy).2
  refine ⟨(hc a).1, (hc a).2.1, fun _ hy => ((hc a).2.2.2 hy).1,
    i u, G u, ref u, hG, fun _ hy => hmem _ (hN hy), hRef, ?_⟩
  rintro b ⟨y,hya,hyb⟩
  have meet : (N u ∩ h4ClosedStar U (l b)).Nonempty :=
    ⟨y,hN (inStar T a hya),
      inStar U (l b) (subset_closure (((hc b).2.2.1 (inStar T b hyb)).1))⟩
  obtain ⟨V, native, B, hV, hv, hrest⟩ := hA _ meet
  exact ⟨V, native, B, hV, fun _ hy => hv _ (hN hy), hrest⟩


end ProjectiveStep0
end

-- Local proposition from T_9_12_original_marked_paths_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Vertices may index all the prescribed occurrences, including
passive parameter and actual point. The charts and roots are selected
before any paths. The simultaneous (Can, β) is fixed before them all.
In the original coordinates every prefix acts by the supplied map,
and the spin instruction is computed in the original frames. -/
private def T_9_12_original_marked_paths_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β →
  ∀ {k : ℕ} {V : Type} {ι α γ V₀ E₀ U₀ C₀ : V → Type}
    [∀ v, Fintype (ι v)] [∀ v, Fintype (α v)] [∀ v, Fintype (γ v)]
    [∀ v, Fintype (V₀ v)] [∀ v, Fintype (E₀ v)] [∀ v, Fintype (U₀ v)] [∀ v, Fintype (C₀ v)]
    {a : GenerationInput k} {Tin R : ℝ}
    {D₀ : ∀ v, ConditionedDiagramData k (V₀ v) (E₀ v) (U₀ v) (C₀ v)}
    {L : ∀ _ : V, GenerationParam k → ℂ → ℂ}
    {G : ∀ v, GenerationParam k → ℂ → IndependentOperatorTuple (ι v)}
    {sites : ∀ _ : V, Set (H1PassivePointV1 k)}
    (F : ∀ v, H1BoundedIndependentFamilyRelativeV2 (α := α v) (β := γ v)
      a Tin R (D₀ v) (L v) (G v) (sites v))
    (p : H1PassiveParameterV1 k) (x : V → MPt) (Λ : ℂ),
    (∀ v, L v p.1 p.2 = Λ) → (∀ v, (p,x v) ∈ (F v).base.pointCore) →
    let O := fun v => G v p.1 p.2
    (∀ v, ∃ W, Thm912OperatorParentV1 (O v) W ∧ x v ∈ W) →
    ∀ (M : ∀ v, Thm912OriginalMarkV1 Λ (O v) (x v)),
    (∃ old : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (O v) (x v),
      ∀ v, h4EndpointKeepsRootAtlasV1 (F v).base.rootAtlas (p,x v) (old v)) ∧
    ∃ e : V → MPt ≃L[ℂ] MPt,
      let P := fun v => thm912MarkInV1 (x v) (e v)
      let Q := fun v => h4ReindexPointV1 (O v) (P v)
      (∀ v, (e v : MPt →L[ℂ] MPt) =
          (Matrix.toLin' (thm912OriginalFrameV1 (M v))).toContinuousLinearMap ∧
        P v 0 = x v ∧ (x v = 0 → P v = id) ∧
        CalibratedAffineRecovers (opToCalibratedAffine (Q v))
          (ActualNonlinearMetricPullback.pullback (P v) (M v).g)) ∧
      ∃ hQ : ∀ v, IsIndependentOperatorObjectV2 Λ (Q v),
      ∀ (old : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (O v) (x v)),
        ∃ root : ∀ v, H4OriginalRootAtEndpointV1 (α := α v) (Q v) 0,
          (∀ v, (x v = 0 → HEq (old v) (root v)) ∧
            ∃ o : H4OriginalRootAtEndpointV1 (α := α v) (O v) (P v 0),
              HEq (old v) o ∧ Thm912ReindexedRootV1 (P v) o (root v)) ∧
          let B := fun v => β Λ (Q v) (root v) (hQ v)
          let N := fun v => Can Λ (B v).gE (B v).hgE
          let r := fun v => (B v).data.ρ_O
          let C := fun v => opToCalibratedAffine (Q v)
          (∀ v, IsValidJ6eObjectBetaEntry Λ (Q v) (root v) Can (B v) ∧
            ActualNonlinearMetricPullback.pullback (P v) (M v).g =ᶠ[𝓝 (0 : MPt)] (B v).gE) ∧
          ∀ (n : ℕ) (v : Fin (n+1) → V)
            (h : ∀ i : Fin n, CalibratedAffineHom (ι (v i.castSucc)) (ι (v i.succ)))
            (A : Fin n → FullSpinGroup.Spin),
            (∀ i : Fin n, Thm912OriginalStepV1 (M (v i.castSucc)) (M (v i.succ)) (h i) (A i)) →
            let l := fun i : Fin n => thm912MarkedHomV1 (x (v i.castSucc)) (x (v i.succ))
              (e (v i.castSucc)) (e (v i.succ)) (h i)
            let X := j6ePathBase (fun i => (h i).base)
            ∃ (K : Fin n → FullSpinGroup.Spin)
              (H : ∀ i : Fin (n+1), CalibratedAffineHom (ι (v 0)) (ι (v i)))
              (S : Fin (n+1) → FullSpinGroup.Spin),
              J6ePathComposite (fun i => C (v i)) (fun i => N (v i)) (fun i => r (v i))
                l (fun i => K i * A i) H S ∧
              (∀ i : Fin n,
                let T := M (v i.succ)
                let b := (M (v i.castSucc)).psi (x (v i.castSucc))
                let a := T.psi ((h i).base 0)
                let c := T.psi (x (v i.succ))
                IsDoubleShift T.hN T.r T.E a (FullSpinGroup.vectorAction (A i) b) c (K i) ∧
                S i.succ = K i * A i * S i.castSucc ∧
                IsArrowComposite T.hN T.r T.E a (A i) b (S i.castSucc) c (S i.succ)) ∧
              ∀ i, (H i).base 0 = 0 ∧ X i (x (v 0)) = x (v i) ∧
                (∀ z, P (v i) ((H i).base z) = X i (P (v 0) z)) ∧
                J6ePathSquare (B (v 0)) (B (v i)) (H i) (S i)
end

-- Proof adapted from S_9_12_original_marked_paths_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem retainedBeta {Λ : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {Can : J6eCanonicalModelAssignment} {B : J6eObjectBetaEntry Λ O root Can}
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can B) :
    let M := Can Λ B.gE B.hgE
    (∀ x ∈ B.data.W_beta, h4HasLocalSkyModuleDataV1 O x) ∧
    j6eCalPullbackAdm Λ (opToCalibratedAffine O) B.gE M.hN_can B.data.ρ_O
      M.E_can M.φ_can M.ψ_can := by
  have hT := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨fun x hx => (hT.2.2.2.2.1 x hx).1, hT.2.2.2.2.2.2.2.1⟩
private theorem markedParent
    (spin : T_8_3_spin_transport_and_lift_v1)
    {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {M N : J6eCanonicalModelData Λ} {r t : ℝ} {g g' : MetricField}
    (hm : IsCanonicalNormalChartOf Λ g M.hN_can r M.E_can M.φ_can M.ψ_can)
    (hn : IsCanonicalNormalChartOf Λ g' N.hN_can t N.E_can N.φ_can N.ψ_can)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin) (hz : h.base 0 = 0)
    (hp : IsCalibratedAffinePhysicalArrow C D t N.E_can N.φ_can N.ψ_can h A) :
    j6ePathParent C D M N r t h A 0 := by
  obtain ⟨ha, hb, he, _, hs, ht, _, _, _, _, _, _, _, hh⟩ := hp
  have hφ0 := hm.2.2.2.1
  have hψ0 := hm.2.2.2.2.2.2.1
  have hψ : AnalyticAt ℂ N.ψ_can (h.base 0) := by rw [hz]; exact hn.2.2.2.2.2.1
  let G := fun u => N.ψ_can (h.base (M.φ_can u))
  have hG : AnalyticAt ℂ G 0 := (hψ.comp ha).comp_of_eq hm.2.2.1 hφ0
  have hG0 : G 0 ∈ Metric.ball (0 : Point) t := by
    dsimp only [G]
    rw [hφ0]
    exact hb
  have hgood : ∀ᶠ u in 𝓝 (0 : Point),
      u ∈ Metric.ball (0 : Point) r ∧ AnalyticAt ℂ G u ∧ G u ∈ Metric.ball (0 : Point) t := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hm.1.1, hG.eventually_analyticAt,
      hG.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hG0)] with u hu ha' hb'
    exact ⟨hu, ha', hb'⟩
  obtain ⟨s, hs0, hsmall⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨ha, he, hs, ht, hh, ?_, ?_⟩
  · refine ⟨Metric.ball (0 : Point) s, Metric.isOpen_ball,
      (convex_ball (0 : Point) s).isPreconnected, ?_,
      fun _ hu => (hsmall hu).1, fun _ hu => (hsmall hu).2.1,
      fun _ hu => (hsmall hu).2.2⟩
    intro l _
    rw [hψ0, smul_zero]
    exact Metric.mem_ball_self hs0
  · have hA0 : FullSpinGroup.vectorAction A 0 = 0 := (FullSpinGroup.vectorAction A).map_zero
    rw [hψ0, hA0]
    exact ⟨_, _, (spin.2.2.2.2.1 Λ N.hN_can t N.E_can _ hn.1 hn.2.1 hb).2.2.2.2.2.2.2⟩

private theorem fixedSpin
    (spin : T_8_3_spin_transport_and_lift_v1)
    {Λ : ℂ} {h : MetricField} {r : ℝ} {E : Point → Matrix Index Index ℂ}
    (hh : IsMarkedNormalEinsteinOn Λ h r) (he : IsRadialFrameOn h r E)
    {A B C : FullSpinGroup.Spin}
    (hc : IsArrowComposite h r E 0 A 0 B 0 C) : C = A * B := by
  obtain ⟨K, hK, eq⟩ := hc
  have hA0 : FullSpinGroup.vectorAction A 0 = 0 := (FullSpinGroup.vectorAction A).map_zero
  rw [hA0] at hK
  have h0 := (spin.2.2.2.2.1 Λ h r E 0 hh he (Metric.mem_ball_self hh.1)).2.2.2.1
  have hu := (spin.2.2.2.2.2.1 Λ h r E hh he).1 _ _ _ _ _ _ hK h0
  rw [eq, hu.2, one_mul]

private theorem oldAt {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {x : MPt} (P : MPt → MPt) (hp : P 0 = x)
    (hid : x = 0 → P = id)
    (h : ∀ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0),
      ∃ r : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
        Thm912ReindexedRootV1 P o r ∧ (P = id → HEq o r))
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) :
    ∃ root : H4OriginalRootAtEndpointV1 (α := α) (h4ReindexPointV1 O P) 0,
      (x = 0 → HEq old root) ∧
      ∃ o : H4OriginalRootAtEndpointV1 (α := α) O (P 0), HEq old o ∧ Thm912ReindexedRootV1 P o root := by
  subst x
  obtain ⟨r, hr, hie⟩ := h old
  exact ⟨r, fun hz => hie (hid hz), old, HEq.rfl, hr⟩

set_option maxHeartbeats 750000 in
private theorem S_9_12_original_marked_paths_v1_projective_v1_v1
    (parent : T_9_12_original_moving_parent_v1_projective_v1)
    (edge : T_9_12_original_spin_step_v1)
    (spin : T_8_3_spin_transport_and_lift_v1)
    (path : T_j_6e_designated_path_naturality_v1) :
    T_9_12_original_marked_paths_v1_projective_v1 := by
  intro Can β hAll k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G sites F p x Λ hL hs O hW M
  have stage : ∀ v,
      (∃ old : H4OriginalRootAtEndpointV1 (α := α v) (O v) (x v),
        h4EndpointKeepsRootAtlasV1 (F v).base.rootAtlas (p,x v) old) ∧
      ∃ e : MPt ≃L[ℂ] MPt,
        let P := thm912MarkInV1 (x v) e
        let Q := h4ReindexPointV1 (O v) P
        ((e : MPt →L[ℂ] MPt) =
          (Matrix.toLin' (thm912OriginalFrameV1 (M v))).toContinuousLinearMap ∧
          P 0 = x v ∧ (x v = 0 → P = id) ∧
          CalibratedAffineRecovers (opToCalibratedAffine Q)
            (ActualNonlinearMetricPullback.pullback P (M v).g)) ∧
        IsIndependentOperatorObjectV2 Λ Q ∧
        ∀ old : H4OriginalRootAtEndpointV1 (α := α v) (O v) (x v),
        ∃ root : H4OriginalRootAtEndpointV1 (α := α v) Q 0,
          (x v = 0 → HEq old root) ∧ ∃ o : H4OriginalRootAtEndpointV1 (α := α v) (O v) (P 0),
            HEq old o ∧ Thm912ReindexedRootV1 P o root := by
    intro v
    obtain ⟨W, hw, hx⟩ := hW v
    have aux := parent (F v) p (x v) (hs v) W hw hx
    rw [hL v] at aux
    obtain ⟨_, _, _, hroot, e, he, h0, _, _, _, ha, hid, hp, hf⟩ := aux (M v)
    let P := thm912MarkInV1 (x v) e
    have hjet : HasFDerivAt P (Matrix.toLin' (thm912OriginalFrameV1 (M v) *
        FullSpinGroup.vectorMatrix 1)).toContinuousLinearMap 0 := by
      rw [FullSpinGroup.vectorMatrix_one, mul_one, ← he]
      exact e.toContinuousLinearMap.hasFDerivAt.const_add _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hread⟩ := hf P 1 (ha 0).1 h0 hjet
    exact ⟨hroot, e, ⟨he, h0, fun hz => (hid hz).1, hp.2⟩, hp.1,
      oldAt P h0 (fun hz => (hid hz).1) hread⟩
  let e := fun v => (stage v).2.choose
  let P := fun v => thm912MarkInV1 (x v) (e v)
  let Q := fun v => h4ReindexPointV1 (O v) (P v)
  have he := fun v => (stage v).2.choose_spec.1
  have hQ : ∀ v, IsIndependentOperatorObjectV2 Λ (Q v) := fun v => (stage v).2.choose_spec.2.1
  refine ⟨⟨fun v => (stage v).1.choose, fun v => (stage v).1.choose_spec⟩, e, he, hQ, ?_⟩
  intro old
  have hroot := fun v => (stage v).2.choose_spec.2.2 (old v)
  let root := fun v => (hroot v).choose
  refine ⟨root, fun v => (hroot v).choose_spec, ?_⟩
  intro B N r C
  have hv := fun w => hAll.1.2.2 Λ (Q w) (root w) (hQ w)
  have hc := fun w => (retainedBeta (hv w)).2.1
  refine ⟨fun w => ⟨hv w, (hv w).2.1 _ (he w).2.2.2⟩, ?_⟩
  intro n v h A hh l X
  have step := fun i : Fin n => edge _ _ (h i) (A i) (hh i)
    (e (v i.castSucc)) (e (v i.succ)) (he (v i.castSucc)).1 (he (v i.succ)).1
  let K := fun i => (step i).2.2.choose
  let Z := fun i => K i * A i
  have lifted := fun i => (step i).2.2.choose_spec
  have hp : ∀ i : Fin n,
      IsCalibratedAffinePhysicalArrow (C (v i.castSucc)) (C (v i.succ)) (r (v i.succ))
        (N (v i.succ)).E_can (N (v i.succ)).φ_can (N (v i.succ)).ψ_can (l i) (Z i) :=
    fun i => (lifted i).2.2.2 _ _ _ _ _ _ (hc (v i.succ))
  let Y := j6ePathBase (fun i => (l i).base)
  have zero : ∀ i, Y i 0 = 0 := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      change (l i).base (Y i.castSucc 0) = 0
      rw [ih]
      exact (step i).1
  have raw : ∀ i z, P (v i) (Y i z) = X i (P (v 0) z) := by
    intro i
    induction i using Fin.induction with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro z
      change P (v i.succ) ((l i).base (Y i.castSucc z)) = (h i).base (X i.castSucc (P (v 0) z))
      rw [← ih z]
      exact (step i).2.1 _
  have hp0 : ∀ i : Fin n, j6ePathParent (C (v i.castSucc)) (C (v i.succ))
      (N (v i.castSucc)) (N (v i.succ)) (r (v i.castSucc)) (r (v i.succ))
      (l i) (Z i) (Y i.castSucc 0) := by
    intro i
    rw [zero]
    exact markedParent spin (M := N (v i.castSucc)) (N := N (v i.succ))
      (hc _) (hc _) _ _ (step i).1 (hp i)
  obtain ⟨δ, hδ, use⟩ := path Can β hAll Λ (V := Fin (n+1)) (fun i => ι (v i))
    (fun i => α (v i)) (fun i => Q (v i)) (fun i => root (v i)) (fun i => hQ (v i))
  obtain ⟨H, S, hcomp, hsquare⟩ := use n id l Z hp hp0
  have hb : ∀ i, (H i).base = Y i := fun i => (hcomp.2.2.1 i).1
  have hz : ∀ i, (H i).base 0 = 0 := fun i => by rw [hb, zero]
  have hψ : ∀ w, (N w).ψ_can 0 = 0 := fun w => (hc w).2.2.2.2.2.2.1
  refine ⟨K, H, S, hcomp, ?_, ?_⟩
  · intro i
    have hspin : IsArrowComposite (N (v i.succ)).hN_can (r (v i.succ)) (N (v i.succ)).E_can
        ((N (v i.succ)).ψ_can ((l i).base 0)) (Z i)
        ((N (v i.castSucc)).ψ_can (Y i.castSucc 0)) (S i.castSucc)
        ((N (v i.succ)).ψ_can (Y i.succ 0)) (S i.succ) := (hcomp.2.2.2 i).2.2
    have h0 : (l i).base 0 = 0 := (step i).1
    rw [h0, zero, zero, hψ, hψ] at hspin
    have hs' := fixedSpin spin (hc (v i.succ)).1 (hc (v i.succ)).2.1 hspin
    refine ⟨(lifted i).1, hs', ?_⟩
    rw [hs']
    exact (lifted i).2.1 _
  · intro i
    have h0 : ∀ w, P w 0 = x w := fun w => (he w).2.1
    have hraw := raw i 0
    rw [zero, h0, h0] at hraw
    refine ⟨hz i, hraw.symm, by rw [hb]; exact raw i, hsquare i ?_⟩
    change (N (v i)).ψ_can ((H i).base 0) ∈ Metric.ball (0 : Point) (δ i)
    rw [hz, hψ]
    exact Metric.mem_ball_self (hδ i).1


end ProjectiveStep1
end

-- Local proposition from T_9_12_supplied_diagram_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

/-- Every supplied joint graph and every prefix of every prescribed
physical path, including repeated visits, for the given simultaneous
comparison. The hypotheses on the original physical presentation
are explicit in Thm912SuppliedDiagramAtV1Projective. -/
private def T_9_12_supplied_diagram_v1_projective_v1 : Prop :=
  ∀ (Can : J6eCanonicalModelAssignment) (β : J6eObjectBetaAssignment Can),
    J6eSharedBetaNaturalityAt Can β → Thm912SuppliedDiagramAtV1Projective Can β
end

-- Proof adapted from S_9_12_supplied_diagram_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep2
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

set_option maxHeartbeats 750000 in
private theorem S_9_12_supplied_diagram_v1_projective_v1_v1
    (core : T_9_12_designated_point_cores_v1)
    (paths : T_9_12_original_marked_paths_v1_projective_v1)
    (sky : T_9_12_full_sky_closed_stars_v1_projective_v1) : T_9_12_supplied_diagram_v1_projective_v1 := by
  intro Can β hAll k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G
    Z E U J I _ _ _ _ _ D hD ha Ω n v t K h A hK hadm hread X Y sites
  have site := core hD ha n v t K (fun j i y => (h j i y.1).base y.2) hK hadm hread
  refine ⟨site.1, ?_⟩
  intro F hsep
  have hs : ∀ j, ∀ y ∈ K j, ∀ i, Y j i y ∈ (F (v j i)).base.pointCore := by
    intro j y hy i
    exact (F (v j i)).base.pointCore_sites (site.2.1 j y hy i).1
  obtain ⟨b,hb,margin⟩ := site.2.2 (fun j i => (F (v j i)).skyParent)
    (fun j i => (F (v j i)).skyParent_open)
    (fun j y hy i => (F (v j i)).skyParent_core (hs j y hy i))
  refine ⟨fun w => sky (F w) (hsep w), fun j y hy i => ⟨hs j y hy i, (site.2.1 j y hy i).2⟩,
    b,hb,margin,?_⟩
  intro p Λ Occ x O occ hL hw M steps
  have marked := paths Can β hAll (V := Occ)
    (ι := fun w => ι w.val.1) (α := fun w => α w.val.1) (γ := fun w => γ w.val.1)
    (V₀ := fun w => V₀ w.val.1) (E₀ := fun w => E₀ w.val.1)
    (U₀ := fun w => U₀ w.val.1) (C₀ := fun w => C₀ w.val.1)
    (D₀ := fun w => D₀ w.val.1) (L := fun w => L w.val.1)
    (G := fun w => G w.val.1) (sites := fun w => sites w.val.1)
    (fun w => F w.val.1) p x Λ hL (fun w => (F w.val.1).base.pointCore_sites w.property) hw M
  obtain ⟨old0,e,he,hQ,go⟩ := marked
  let P := fun w => thm912MarkInV1 (x w) (e w)
  refine ⟨old0,e,he,hQ,?_⟩
  intro old
  obtain ⟨root,hr,hvalid,hpath⟩ := go old
  refine ⟨root,hr,hvalid,?_⟩
  intro j z hz u l
  obtain ⟨R',H,S,hcomp,hspin,hsq⟩ :=
    hpath (n j) (occ j z hz) (fun i => h j i p) (fun i => A j i p) (steps j z hz)
  refine ⟨R', H, S, hcomp, hspin, ?_⟩
  intro i
  have hi := hsq i
  have hx : P (u i) 0 = X j i (p,z) := (he (u i)).2.1
  refine ⟨hi.1, hx.trans (site.2.1 j (p,z) hz i).2, hi.2.2.1, ?_, hi.2.2.2⟩
  intro q hq
  exact (hi.2.2.1 q).trans (margin j (p,z) hz (p,P (u 0) q) hq i).2.2.1


end ProjectiveStep2
end

-- Proof adapted from S_9_12_physical_diagram_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep3
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology
open scoped BigOperators Matrix

-- Keep the frame supplied by the path theorem. Its affine inverse is
-- analytic everywhere and reduces to the identity at the unmoved mark.
private theorem physicalInverse (x : MPt) (e : MPt ≃L[ℂ] MPt)
    (h : x = 0 → thm912MarkInV1 x e = id) :
    let P := thm912MarkInV1 x e
    let R' := thm912MarkOutV1 x e
    R' x = 0 ∧ Function.LeftInverse R' P ∧ Function.RightInverse R' P ∧
    (∀ z, AnalyticAt ℂ P z ∧ AnalyticAt ℂ R' z) ∧ (x = 0 → P = id ∧ R' = id) := by
  intro P R'
  have left : Function.LeftInverse R' P := by
    intro z
    simp [P, R', thm912MarkInV1, thm912MarkOutV1]
  have right : Function.RightInverse R' P := by
    intro z
    simp [P, R', thm912MarkInV1, thm912MarkOutV1]
  refine ⟨by simp [R', thm912MarkOutV1], left, right, ?_, ?_⟩
  · intro z
    exact ⟨analyticAt_const.add (e.toContinuousLinearMap.analyticAt _),
      (e.symm.toContinuousLinearMap.analyticAt _).comp (analyticAt_id.sub analyticAt_const)⟩
  · intro hx
    have hp : P = id := h hx
    refine ⟨hp, ?_⟩
    rw [hp] at left
    exact funext left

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

set_option maxHeartbeats 1000000 in
/-- Apply the original chart and transport theorems to the given data.
Use the marked diagram once, then read each of its roots on the finite
cover chosen for its original family. -/
private theorem S_9_12_physical_diagram_v1_projective_v1_v1
    (supplied : T_9_12_supplied_diagram_v1_projective_v1)
    (short : T_9_12_original_short_chart_v1_projective_v1)
    (spin : T_9_12_original_spin_step_exists_v1)
    (cover : T_9_12_quantized_beta_cover_v1_projective_v1) : T_9_12_physical_diagram_v1_projective_v1 := by
  intro Can β hAll k V ι α γ V₀ E₀ U₀ C₀ _ _ _ _ _ _ _ a Tin R D₀ L G
    Z E U J I _ _ _ _ _ D hD ha Ω n v t K h A hK hadm hread X Y sites
  have diagram := supplied Can β hAll (V := V) (ι := ι) (α := α) (γ := γ)
    (V₀ := V₀) (E₀ := E₀) (U₀ := U₀) (C₀ := C₀) (R := R) (D₀ := D₀)
    (L := L) (G := G) D hD ha n v t K h A hK hadm hread
  refine ⟨diagram.1, ?_⟩
  intro F hsep
  choose Nwin W hw using fun w => cover Can β hAll.1.1 hAll.1.2.2 (F w)
  obtain ⟨hsky,hcore,b,hb,hmargin,go⟩ := diagram.2 F hsep
  refine ⟨Nwin,W,hw,hsky,hcore,b,hb,hmargin,?_⟩
  intro p Λ Occ x O occ hL hparent M inside edges
  have hs : ∀ w : Occ, (p,x w) ∈ (F w.val.1).base.pointCore :=
    fun w => (F w.val.1).base.pointCore_sites w.property
  have hO : ∀ w, IsIndependentOperatorObjectV2 Λ (O w) := by
    intro w
    rw [← hL w]
    let B := (F w.val.1).base
    exact B.fibre p (B.pointParent_subset (B.pointCore_subset (hs w))).1
  have cal := fun w => (short.1 (hO w)).2 (M w)
  let mark : ∀ w, Thm912OriginalMarkV1 Λ (O w) (x w) := fun w =>
    ⟨(M w).g,(M w).hN,(M w).r,(M w).E,(M w).phi,(M w).psi,(cal w).1,
      ((cal w).2 _ (inside w)).1,((cal w).2 _ (inside w)).2⟩
  have steps : ∀ j z (hz : (p,z) ∈ K j) (i : Fin (n j)),
      Thm912OriginalStepV1 (mark (occ j z hz i.castSucc)) (mark (occ j z hz i.succ))
        (h j i p) (A j i p) := by
    intro j z hz i
    obtain ⟨hxy,hphys,hiso,hact,hseg⟩ := edges j z hz i
    exact spin (mark (occ j z hz i.castSucc)) (mark (occ j z hz i.succ))
      (h j i p) (A j i p) hxy hphys hiso hact hseg
  obtain ⟨hOld,e,he,hQ,paths⟩ := go p Λ hL hparent mark steps
  let P := fun w => thm912MarkInV1 (x w) (e w)
  let R' := fun w => thm912MarkOutV1 (x w) (e w)
  have inv := fun w => physicalInverse (x w) (e w) (he w).2.2.1
  refine ⟨hOld,e,?_,hQ,?_⟩
  · intro w
    obtain ⟨hR,left,right,han,hid⟩ := inv w
    exact ⟨(he w).1,(he w).2.1,hR,left,right,han,hid,(he w).2.2.2⟩
  intro old
  obtain ⟨root,hr,hvalid,hpaths⟩ := paths old
  refine ⟨root,hr,hvalid,?_,hpaths⟩
  intro w
  exact physicalSky (hw w.val.1) (p,x w) (hs w) Λ (hL w) (P w) (R' w)
    (he w).2.1 (inv w).1 ((inv w).2.2.2.1 (x w)).2 (inv w).2.2.1 (root w) (hQ w)


end ProjectiveStep3
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_9_12_physical_diagram_v1_projective_v1_v1
    (arg0 : T_h_4c2d_full_incidence_restriction_and_lifts_v1_projective_v1)
    (arg1 : T_9_12_original_moving_parent_v1_projective_v1)
    (arg2 : T_9_12_original_spin_step_v1)
    (arg3 : T_8_3_spin_transport_and_lift_v1)
    (arg4 : T_j_6e_designated_path_naturality_v1)
    (arg5 : T_9_12_designated_point_cores_v1)
    (arg6 : T_9_12_original_short_chart_v1_projective_v1)
    (arg7 : T_9_12_original_spin_step_exists_v1)
    (arg8 : T_9_12_quantized_beta_cover_v1_projective_v1) :
    T_9_12_physical_diagram_v1_projective_v1 := by
  have aux0 : T_9_12_full_sky_closed_stars_v1_projective_v1 := @ProjectiveStep0.S_9_12_full_sky_closed_stars_v1_projective_v1_v1 (@arg0)
  have aux1 : T_9_12_original_marked_paths_v1_projective_v1 := @ProjectiveStep1.S_9_12_original_marked_paths_v1_projective_v1_v1 (@arg1) (@arg2) (@arg3) (@arg4)
  have aux2 : T_9_12_supplied_diagram_v1_projective_v1 := @ProjectiveStep2.S_9_12_supplied_diagram_v1_projective_v1_v1 (@arg5) (@aux1) (@aux0)
  exact @ProjectiveStep3.S_9_12_physical_diagram_v1_projective_v1_v1 (@aux2) (@arg6) (@arg7) (@arg8)

end ProjectiveTwistorEinsteinGerms.Cards
end
