module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_raw_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_unmarked_metric_recovery_v1
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
Translate the base mark and change its frame before recovering the metric.
Both operations act on the same incidence and lifted vertical derivative.
Pointwise uniqueness identifies the matrix read in the original coordinates
with each local analytic representative. Applying uniqueness in the given
frame then identifies the pulled back matrix with the marked form.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

private lemma cal_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma cal_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h12 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨h12.1, by rw [← h12.2, h1.2, h2.2]⟩

private lemma cal_atlasInChart_of_same {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} {i : ι} (hSame : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have h := cal_atlasSame_trans hAt (cal_atlasSame_symm hAt hSame) (⟨hp, rfl⟩ : AtlasSame O φ p (i, atlasCoord φ p i))
  exact ⟨h.1, h.2⟩

private lemma cal_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := cal_atlasInChart_of_same hAt (⟨hk.1.self_of_nhds, rfl⟩ : AtlasSame O φ (g x₀) (k, atlasCoord φ (g x₀) k)) hi
  have hCont : ContinuousAt (fun x => atlasCoord φ (g x) k) x₀ := hk.2.continuousAt
  have hEv : ∀ᶠ x in 𝓝 x₀, AtlasInChart O (g x) k ∧ atlasCoord φ (g x) k ∈ O k i :=
    hk.1.and (hCont.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1))
  refine ⟨hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).1, ?_⟩
  have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) :=
    hEv.mono fun x hx => (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 hx.1 hx.2).2.symm
  have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ :=
    (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
  exact hComp.congr_of_eventuallyEq hEq

private lemma cal_atlasMap_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {i : ι}
    (hEx : ∃ k, IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  obtain ⟨k, hk⟩ := hEx
  exact cal_atlasHolAt_inChart hAt hk hi

private lemma cal_skyKod_pullback {ι : Type} {U O φ α Q}
    (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {F : MPt → MPt} {x : MPt} {a b : Bool} {z : ℂ × ℂ} {i : ι}
    (hFD : DifferentiableAt ℂ F x)
    (hHol : ∃ k, IsAtlasHolAt O φ (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2) (F x, z) k)
    (hi : AtlasInChart O (Q (F x) a b z) i) (v : MPt) :
    skyKod φ α (fun u => Q (F u)) x v a b z i =
      skyKod φ α Q (F x) (fderiv ℂ F x v) a b z i := by
  have hQAt := cal_atlasMap_inChart hAt hHol hi
  have hFixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) (F x) := (hasFDerivAt_prodMk_left (F x) z).differentiableAt
  have hQx : DifferentiableAt ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x) := by
    simpa only [Function.comp_def] using hQAt.2.comp (F x) hFixZ
  unfold skyKod
  have hComp : HasFDerivAt (fun u : MPt => atlasCoord φ (Q (F u) a b z) i)
      ((fderiv ℂ (fun u : MPt => atlasCoord φ (Q u a b z) i) (F x)).comp (fderiv ℂ F x)) x :=
    hQx.hasFDerivAt.comp x hFD.hasFDerivAt
  rw [hComp.fderiv, ContinuousLinearMap.comp_apply]

private lemma withAngles {F : MPt → MPt} {x : MPt} (h : DifferentiableAt ℂ F x)
    (z : ℂ × ℂ) :
    DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2)) (x, z) :=
  (h.comp (x, z) differentiableAt_fst).prodMk differentiableAt_snd

private lemma baseDerivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : MPt → MPt} {x : MPt} {z : ℂ × ℂ} (hF : DifferentiableAt ℂ F x)
    (f : MPt × (ℂ × ℂ) → E) (hf : DifferentiableAt ℂ f (F x, z))
    (v : MPt) (w : ℂ × ℂ) :
    fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f (F p.1, p.2)) (x, z) (v, w) =
      fderiv ℂ f (F x, z) (fderiv ℂ F x v, w) := by
  have hPair : HasFDerivAt (fun p : MPt × (ℂ × ℂ) => (F p.1, p.2))
      (((fderiv ℂ F x).comp (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod
        (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))) (x, z) :=
    (hF.hasFDerivAt.comp (x, z) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  exact congrArg (fun l : MPt × (ℂ × ℂ) →L[ℂ] E => l (v, w))
    (hf.hasFDerivAt.comp (x, z) hPair).fderiv

private def readsAt {ι : Type} (C : CalibratedAffineTuple ι) (x : MPt)
    (A : Matrix Index Index ℂ) : Prop :=
  ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
    ∀ (v : MPt) (w : ℂ × ℂ),
      fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q p.1 a b p.2) i)
        (x, z) (v, w) = 0 →
      ∀ u : MPt, metricPair A v u = affineVerticalPairing C x a b z i v w u

private lemma transportedReading {ι : Type} {C : CalibratedAffineTuple ι}
    (hAt : IsHoloAtlas 5 C.U C.O C.phi) {F : MPt → MPt} {x : MPt}
    (hF : DifferentiableAt ℂ F x)
    (hHol : ∀ a b z, ∃ k, IsAtlasHolAt C.O C.phi
      (fun p : MPt × (ℂ × ℂ) => C.Q p.1 a b p.2) (F x, z) k)
    (hL : Thm912LiftAtV1 C (F x)) (J : Matrix Index Index ℂ)
    (hJ : ∀ v, J.mulVec v = fderiv ℂ F x v) (A : Matrix Index Index ℂ) :
    readsAt (calibratedAffineBasePullback F C) x A ↔
      Thm912PairingInFrameV1 C (F x) J A := by
  have hData (a b : Bool) (z : ℂ × ℂ) (i : ι) (hi : AtlasInChart C.O (C.Q (F x) a b z) i)
      (v : MPt) (w : ℂ × ℂ) :
      fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q (F p.1) a b p.2) i)
        (x, z) (v, w) =
        fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q p.1 a b p.2) i)
          (F x, z) (J.mulVec v, w) ∧
      ∀ u : MPt, affineVerticalPairing (calibratedAffineBasePullback F C) x a b z i v w u =
        affineVerticalPairing C (F x) a b z i (J.mulVec v) w (J.mulVec u) := by
    have hd := (cal_atlasMap_inChart hAt (hHol a b z) hi).2
    rw [hJ v]
    refine ⟨baseDerivative (z := z) hF _ hd v w, fun u => ?_⟩
    have ht := baseDerivative (z := z) hF _ (hL.1 a b z i hi) v w
    unfold affineVerticalPairing
    dsimp only [calibratedAffineBasePullback]
    rw [hJ u]
    exact congrArg₂ (· * ·) ht (cal_skyKod_pullback hAt hF (hHol a b z) hi u)
  constructor
  · intro h a b z i hi v w hk u
    obtain ⟨hq, hp⟩ := hData a b z i hi v w
    exact (hp u).symm.trans (h a b z i hi v w (hq.trans hk) u).symm
  · intro h a b z i hi v w hk u
    obtain ⟨hq, hp⟩ := hData a b z i hi v w
    exact (h a b z i hi v w (hq.symm.trans hk) u).symm.trans (hp u).symm

/-- In an arbitrary invertible frame, derive local recovery and pointwise
uniqueness from the original incidence and lift, without a metric field. -/
private lemma recoverInFrame (hMetric : T_9_12_unmarked_metric_recovery_v1)
    {κ : Type} {Λ : ℂ} {C₂ : CalibratedAffineTuple κ} {W : Set MPt}
    (hObj₂ : IsCalibratedAffineObject Λ C₂) (ho : IsOpen W)
    (hHol2 : ∀ a b, IsAtlasHolOn C₂.O C₂.phi (W ×ˢ Set.univ)
      (fun p : MPt × (ℂ × ℂ) => C₂.Q p.1 a b p.2))
    (hSky : ∀ x ∈ W, IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x)
    (hLift : ∀ x ∈ W, Thm912LiftAtV1 C₂ x)
    (y : MPt) (hy : y ∈ W) (e : MPt ≃L[ℂ] MPt) (J : Matrix Index Index ℂ)
    (hJ : ∀ v, J.mulVec v = e v) :
    (∃ G : MetricField, (∀ i j, AnalyticAt ℂ (fun z => G z i j) 0) ∧
      ∀ᶠ z in 𝓝 (0 : MPt), (∀ i j, G z i j = G z j i) ∧ (G z).det ≠ 0 ∧
        Thm912PairingInFrameV1 C₂ (y + e z) J (G z)) ∧
    ∀ A B, Thm912PairingInFrameV1 C₂ y J A → Thm912PairingInFrameV1 C₂ y J B → A = B := by
  let F := fun z => y + e z
  have hFzero : F 0 = y := by simp [F]
  have hF0 : F 0 ∈ W := hFzero.symm ▸ hy
  have hFAn : AnalyticAt ℂ F 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have hd : ∀ z, HasFDerivAt F (e : MPt →L[ℂ] MPt) z :=
    fun _ => e.toContinuousLinearMap.hasFDerivAt.const_add y
  have hJacEv : ∀ᶠ z in 𝓝 (0 : MPt), Function.Bijective (fderiv ℂ F z) :=
    Eventually.of_forall fun z => by rw [(hd z).fderiv]; exact e.bijective
  have hF0Sky : ∀ᶠ x in 𝓝 (F 0), IsSkyAt C₂.O C₂.phi C₂.alpha C₂.c C₂.Q x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hSky x hx)
  have hF0Lift : ∀ᶠ x in 𝓝 (F 0), Thm912LiftAtV1 C₂ x :=
    eventually_of_mem (ho.mem_nhds hF0) (fun x hx => hLift x hx)
  let W_F : Set MPt := {x | AnalyticAt ℂ F x} ∩ F ⁻¹' W
  have hWF_mem : W_F ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem hFAn.eventually_analyticAt
      (hFAn.continuousAt.tendsto.eventually (ho.mem_nhds hF0))
  have hT_F : Tendsto F (𝓝 (0 : MPt)) (𝓝 (F 0)) := hFAn.continuousAt.tendsto
  -- 1. `IsSkyIncidence` for `pb F C₂`
  let Cpb := calibratedAffineBasePullback F C₂
  have hIncPb : IsSkyIncidence Cpb.U Cpb.O Cpb.phi Cpb.alpha Cpb.c Cpb.Q := by
    refine ⟨hObj₂.1.1, hObj₂.1.2.1, ⟨W_F, hWF_mem, fun a b ⟨x, z⟩ ⟨⟨hxAn, hxHol⟩, _⟩ => ?_⟩, ?_⟩
    · obtain ⟨k, hk1, hk2⟩ := hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩
      have hPairD := withAngles (F := F) (x := x) hxAn.differentiableAt z
      refine ⟨k, hPairD.continuousAt.tendsto.eventually hk1, ?_⟩
      exact hk2.comp (x, z) hPairD
    · filter_upwards [hT_F.eventually hF0Sky, hFAn.eventually_analyticAt, hJacEv,
        hT_F.eventually (ho.mem_nhds hF0)] with x hSkyx hxAn hxDet hxHol
      obtain ⟨hFinj, hFsurj⟩ := hxDet
      have hKodEq : ∀ v a b z i, AtlasInChart C₂.O (C₂.Q (F x) a b z) i →
          skyKod C₂.phi C₂.alpha (fun u => C₂.Q (F u)) x v a b z i =
            skyKod C₂.phi C₂.alpha C₂.Q (F x) (fderiv ℂ F x v) a b z i :=
        fun v a b z i hi => cal_skyKod_pullback hObj₂.1.1 hxAn.differentiableAt
          (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hi v
      refine ⟨hSkyx.1, hSkyx.2.1, hSkyx.2.2.1, hSkyx.2.2.2.1, ?_, ?_, ?_⟩
      · intro v hv
        have h0 : fderiv ℂ F x v = 0 := hSkyx.2.2.2.2.1 (fderiv ℂ F x v) fun a b z j hj => by
          rw [← hKodEq v a b z j hj]; exact hv a b z j hj
        exact hFinj (h0.trans (map_zero _).symm)
      · intro s hs
        obtain ⟨v', hv'⟩ := hSkyx.2.2.2.2.2.1 s hs
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨v, fun a b z j hj => ?_⟩
        dsimp only [Cpb, calibratedAffineBasePullback]
        rw [hKodEq v a b z j hj, hv]; exact hv' a b z j hj
      · intro a b z j hj y
        obtain ⟨⟨v', w⟩, hvw⟩ := hSkyx.2.2.2.2.2.2 a b z j hj y
        obtain ⟨v, hv⟩ := hFsurj v'
        refine ⟨(v, w), ?_⟩
        have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hj
        have hComp := baseDerivative (z := z) hxAn.differentiableAt _ hQAt.2 v w
        rw [hv] at hComp
        exact hComp.trans hvw
  -- 2. `IsCalibratedAffineSkyLift` for `pb F C₂`
  have hLiftPb : IsCalibratedAffineSkyLift Cpb.O Cpb.phi Cpb.c Cpb.Q Cpb.a Cpb.tau := by
    filter_upwards [hT_F.eventually hF0Lift, hFAn.eventually_analyticAt, hJacEv,
      hT_F.eventually (ho.mem_nhds hF0)] with x hLx hxAn hxDet hxHol
    obtain ⟨hFinj, _⟩ := hxDet
    have hPairD := withAngles (F := F) (x := x) hxAn.differentiableAt
    refine ⟨?_, hLx.2.1, hLx.2.2.1, hLx.2.2.2.1, ?_⟩
    · intro a b z i hi
      exact (hLx.1 a b z i hi).comp (x, z) (hPairD z)
    · intro a b z i hi v w hker hvw
      have hQAt := cal_atlasMap_inChart hObj₂.1.1 (hHol2 a b (F x, z) ⟨hxHol, mem_univ _⟩) hi
      have hCompQ := baseDerivative (z := z) hxAn.differentiableAt _ hQAt.2 v w
      have hCompT := baseDerivative (z := z) hxAn.differentiableAt _ (hLx.1 a b z i hi) v w
      have hvw' : (fderiv ℂ F x v, w) ≠ 0 := fun h0 => hvw (Prod.ext
        (hFinj ((congrArg Prod.fst h0).trans (map_zero _).symm))
        (show w = 0 from congrArg Prod.snd h0))
      exact fun h0 => hLx.2.2.2.2 a b z i hi (fderiv ℂ F x v) w
        (hCompQ.symm.trans hker) hvw' (hCompT.symm.trans h0)
  obtain ⟨⟨G,hG⟩, unique⟩ := hMetric κ Cpb hIncPb hObj₂.2.2.2.1 hLiftPb
  have hr (z : MPt) (hz : F z ∈ W) (A : Matrix Index Index ℂ) :
      readsAt Cpb z A ↔ Thm912PairingInFrameV1 C₂ (F z) J A :=
    transportedReading hObj₂.1.1 (hd z).differentiableAt
      (fun a b u => hHol2 a b (F z,u) ⟨hz, mem_univ _⟩) (hLift _ hz) J
      (fun v => by rw [(hd z).fderiv]; exact hJ v) A
  refine ⟨⟨G, hG.1, ?_⟩, ?_⟩
  · filter_upwards [hG.2, hT_F.eventually (ho.mem_nhds hF0)] with z h hz
    exact ⟨h.1, h.2.1, (hr z hz _).mp h.2.2⟩
  · intro A B hA hB
    have hr0 := hr 0 hF0
    rw [hFzero] at hr0
    exact unique A B ((hr0 A).mpr hA) ((hr0 B).mpr hB)

private lemma inUnitFrame {ι : Type} {C : CalibratedAffineTuple ι}
    {x : MPt} {A : Matrix Index Index ℂ} :
    Thm912PairingInFrameV1 C x 1 A ↔ readsAt C x A := by
  simp only [Thm912PairingInFrameV1, readsAt, Matrix.one_mulVec]
  constructor <;> intro h a b z i hi v w hk u <;> exact (h a b z i hi v w hk u).symm

private lemma inGivenFrame {ι : Type} {C : CalibratedAffineTuple ι}
    {x : MPt} {A : Matrix Index Index ℂ} (h : readsAt C x A)
    (J : Matrix Index Index ℂ) :
    Thm912PairingInFrameV1 C x J (Jᵀ * A * J) := by
  intro a b z i hi v w hk u
  rw [← h a b z i hi (J.mulVec v) w hk (J.mulVec u)]
  unfold metricPair
  symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem S_9_12_raw_parent_v1_v1 (hMetric : T_9_12_unmarked_metric_recovery_v1) :
    T_9_12_raw_parent_v1 := by
  intro ι Λ O hO
  let C := opToCalibratedAffine O
  have hc : IsCalibratedAffineObject Λ C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Select once from the vertical data alone. The default is never used
  -- on a supplied parent, and no regularity of a choice is assumed.
  let reads := fun (y : MPt) (A : Matrix Index Index ℂ) => Thm912PairingInFrameV1 C y 1 A
  let g : MetricField := fun y => if h : ∃ A, reads y A then h.choose else 0
  refine ⟨g, ?_⟩
  intro x Z e M
  have localData (y : MPt) (hy : y ∈ Z) :=
    recoverInFrame hMetric hc M.isOpen M.hol M.sky M.lift y hy
      (ContinuousLinearEquiv.refl ℂ MPt) 1 (fun v => Matrix.one_mulVec v)
  have hg (y : MPt) (hy : y ∈ Z) : reads y (g y) := by
    obtain ⟨G, _, hG⟩ := (localData y hy).1
    have h : ∃ A, reads y A := by
      refine ⟨G 0, ?_⟩
      change Thm912PairingInFrameV1 C y 1 (G 0)
      simpa only [map_zero, add_zero] using hG.self_of_nhds.2.2
    dsimp only [g]
    rw [dite_eq_left h]
    exact h.choose_spec
  have heq (y : MPt) (hy : y ∈ Z) (A : Matrix Index Index ℂ) (hA : reads y A) :
      g y = A := (localData y hy).2 _ _ (hg y hy) hA
  have props (y : MPt) (hy : y ∈ Z) :
      (∀ i j, AnalyticAt ℂ (fun z => g z i j) y) ∧
      (∀ i j, g y i j = g y j i) ∧ (g y).det ≠ 0 := by
    obtain ⟨G, ha, hG⟩ := (localData y hy).1
    have hsub : Tendsto (fun z : MPt => z - y) (𝓝 y) (𝓝 0) := by
      simpa only [sub_self] using
        (show ContinuousAt (fun z : MPt => z - y) y from
          continuousAt_id.sub continuousAt_const).tendsto
    have hmatch : (fun z => G (z - y)) =ᶠ[𝓝 y] g := by
      filter_upwards [M.isOpen.mem_nhds hy, hsub.eventually hG] with z hz h
      have hr : Thm912PairingInFrameV1 C (y + (z - y)) 1 (G (z - y)) := h.2.2
      rw [add_comm y, sub_add_cancel] at hr
      exact (heq z hz _ hr).symm
    refine ⟨?_, ?_⟩
    · intro i j
      have h : AnalyticAt ℂ (fun z => G (z - y) i j) y := by
        simpa only [zero_add] using (ha i j).comp_sub y
      exact h.congr (hmatch.mono fun z hz => congrArg (fun B : Matrix Index Index ℂ => B i j) hz)
    · have h0 : G 0 = g y := by simpa only [sub_self] using hmatch.eq_of_nhds
      rw [← h0]
      exact ⟨hG.self_of_nhds.1, hG.self_of_nhds.2.1⟩
  have uniq (Z' : Set MPt) (g' : MetricField) (h : ∀ y ∈ Z', reads y (g' y)) :
      EqOn g g' (Z ∩ Z') := fun y hy => heq y hy.1 (g' y) (h y hy.2)
  refine ⟨⟨M.isOpen, M.zero, M.point, M.connected, M.hol, M.sky, ?_, M.extension,
    fun y hy => (props y hy).1, fun y hy => (props y hy).2.1,
    fun y hy => (props y hy).2.2, ?_, M.rulings⟩, uniq, ?_⟩
  · intro y hy
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := M.lift y hy
    exact ⟨h₁,h₂,h₃,h₄,h₅,inUnitFrame.mp (hg y hy)⟩
  · let J := LinearMap.toMatrix' (e : MPt →L[ℂ] MPt).toLinearMap
    have hu := (recoverInFrame hMetric hc M.isOpen M.hol M.sky M.lift x M.point e J
      (fun v => LinearMap.toMatrix'_mulVec _ v)).2
    exact hu _ _ (inGivenFrame (inUnitFrame.mp (hg x M.point)) J) M.pairing
  · intro x' Z' g' e' M'
    exact uniq Z' g' fun y hy => inUnitFrame.mpr (M'.lift y hy).2.2.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
