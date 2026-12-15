module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_joint_compact_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_polarization_application_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_supplied_short_affine_rays_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_metric_ricci_bridge_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_five_point_polarization_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Set Filter Metric
open scoped Topology Matrix

private abbrev Ang := ℂ × ℂ

private theorem cmSameChart {ι : Type} (C : CalibratedAffineTuple ι)
    (h : IsHoloAtlas 5 C.U C.O C.phi) {p q : ι × (Fin 5 → ℂ)}
    (same : AtlasSame C.O C.phi p q) (i : ι) :
    (AtlasInChart C.O p i ↔ AtlasInChart C.O q i) ∧
      (AtlasInChart C.O p i → atlasCoord C.phi p i = atlasCoord C.phi q i) := by
  have back : q.2 ∈ C.O q.1 p.1 := by
    rw [← same.2]
    exact h.2.2.2.2.1 p.1 q.1 same.1
  have backEq : C.phi q.1 p.1 q.2 = p.2 := by
    rw [← same.2]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 same.1
  have tr := h.2.2.2.2.2.2.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hp
    exact (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
  · intro hq
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).1
  · intro hp
    have hq : q.2 ∈ C.O q.1 i := (tr q.1 p.1 i q.2 back (by rwa [backEq])).1
    exact (tr p.1 q.1 i p.2 same.1 (by rwa [same.2])).2.symm.trans
      (congrArg (C.phi q.1 i) same.2)

private theorem cmSpinorAnalytic (a : Bool) (z : ℂ) : AnalyticAt ℂ (p1Spinor a) z := by
  refine AnalyticAt.pi fun j => ?_
  by_cases hj : j = p1Hat a
  · simpa [p1Spinor, hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
  · have he : (fun t => p1Spinor a t j) = id := by
      funext t
      simp [p1Spinor, hj]
    rw [he]
    exact analyticAt_id

/-- The original incidence chart can be any visible label, including labels
selected at the four corners. -/
private theorem cmReadIncidence {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} {P : Set (E × MPt)} {C : E → CalibratedAffineTuple ι}
    {Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)}
    (h : H1RelativeContactSkyCoordinatesV1 B P C Qh)
    (a b : Bool) (i : ι) (p : (E × MPt) × Ang) (hp : p.1 ∈ P)
    (hi : AtlasInChart (C p.1.1).O ((C p.1.1).Q p.1.2 a b p.2) i) :
    let y (i : ι) (q : (E × MPt) × Ang) := atlasCoord (C q.1.1).phi ((C q.1.1).Q q.1.2 a b q.2) i
    AnalyticAt ℂ (y i) p := by
  intro y
  let lift (q : (E × MPt) × Ang) : H1SkyHomogeneousPtV1 E :=
    (q.1, (p1Spinor a q.2.1, p1Spinor b q.2.2))
  have hΛ : (lift p).2.1 ≠ 0 := by
    intro he
    have hj := congrFun he (p1Hat a)
    simp [lift, p1Spinor] at hj
  have hPi : (lift p).2.2 ≠ 0 := by
    intro he
    have hj := congrFun he (p1Hat b)
    simp [lift, p1Spinor] at hj
  obtain ⟨j,hjVis,hjAn⟩ := h.homogeneous_read (lift p) hp hΛ hPi
  have ha : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2.1) p :=
    analyticAt_fst.comp (analyticAt_snd : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2) p)
  have hb : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2.2) p :=
    analyticAt_snd.comp (analyticAt_snd : AnalyticAt ℂ (fun q : (E × MPt) × Ang => q.2) p)
  have hLift : AnalyticAt ℂ lift p := analyticAt_fst.prod
    (((cmSpinorAnalytic a p.2.1).comp_of_eq ha rfl).prod ((cmSpinorAnalytic b p.2.2).comp_of_eq hb rfl))
  have hBase : ∀ᶠ q : (E × MPt) × Ang in 𝓝 p, q.1 ∈ P :=
    continuous_fst.continuousAt.preimage_mem_nhds (h.open_base.mem_nhds hp)
  have hRead : ∀ᶠ q in 𝓝 p, AtlasInChart (C q.1.1).O ((C q.1.1).Q q.1.2 a b q.2) j ∧
      y j q = atlasCoord (C q.1.1).phi (Qh (lift q)) j := by
    filter_upwards [hBase,hLift.continuousAt.preimage_mem_nhds hjVis] with q hq hqj
    have he := cmSameChart (C q.1.1) (h.atlas q.1 hq) (h.same_sky q.1 hq a b q.2) j
    exact ⟨he.1.mp hqj,(he.2 hqj).symm⟩
  have hJ : AnalyticAt ℂ (y j) p :=
    (analyticAt_congr (hRead.mono fun _ hh => hh.2)).mpr (hjAn.comp_of_eq hLift rfl)
  let rel (q : (E × MPt) × Ang) : E × (Fin 5 → ℂ) := (q.1.1,y j q)
  have hRel : rel p ∈ h1RelativeContactOverlapV1 B C j i := by
    have hs : AtlasSame (C p.1.1).O (C p.1.1).phi ((C p.1.1).Q p.1.2 a b p.2) (j,y j p) :=
      ⟨hRead.self_of_nhds.1,rfl⟩
    exact ⟨(h.parent hp).1,(cmSameChart (C p.1.1) (h.atlas p.1 hp) hs i).1.mp hi⟩
  have hRelAn : AnalyticAt ℂ rel p := (analyticAt_fst.comp analyticAt_fst).prod hJ
  have hCoord : ∀ᶠ q in 𝓝 p, y i q = (C q.1.1).phi j i (y j q) := by
    filter_upwards [hBase,hRead,hRelAn.continuousAt.preimage_mem_nhds ((h.overlap_open j i).mem_nhds hRel)]
      with q hq hjq hiq
    have hs : AtlasSame (C q.1.1).O (C q.1.1).phi ((C q.1.1).Q q.1.2 a b q.2) (j,y j q) := ⟨hjq.1,rfl⟩
    have he := cmSameChart (C q.1.1) (h.atlas q.1 hq) hs i
    exact he.2 (he.1.mpr hiq.2)
  exact (analyticAt_congr hCoord).mpr ((h.transition_an j i _ hRel).comp_of_eq hRelAn rfl)

private theorem cmOldLift {ι : Type} (C : CalibratedAffineTuple ι)
    (hInc : IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q)
    (hLift : IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau) :
    ∀ᶠ x in 𝓝 (0 : MPt), H1ActualAffineSkyLiftAtV1 C x (C.tau x) := by
  filter_upwards [hInc.2.2.2, hLift] with x hAt hτ
  refine ⟨?_, ?_, ?_, hτ.2.2.2.1⟩
  · intro a b i z hz
    exact ((hτ.1 a b z i hz).comp z
      ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  · intro b z i hr hi
    have hSame := hAt.1 false b z true b (z.1⁻¹,z.2)
      ⟨Or.inr ⟨by decide,hr,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact hτ.2.1 b z i hr hi ((cmSameChart C hInc.1 hSame i).1.mp hi)
  · intro a z i hz hi
    have hSame := hAt.1 a false z a true (z.1,z.2⁻¹)
      ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩
    exact hτ.2.2.1 a z i hz hi ((cmSameChart C hInc.1 hSame i).1.mp hi)

private theorem cmMetricPairRow (M : Matrix Index Index ℂ) (v : MPt) (k : Index) :
    metricPair M v (Pi.single k 1) = ∑ l : Index, v l * M l k := by
  simp [metricPair, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite]

private theorem cmVelocity {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {ray : E × ℂ → Y} {p : E} {v : Y} {q : Y → Z} {τ : Y → ℂ}
    (hray : AnalyticAt ℂ ray (p,0)) (hseed : ray (p,0) = v)
    (hq : DifferentiableAt ℂ q v) (ht : DifferentiableAt ℂ τ v)
    (hqray : ∀ᶠ u in 𝓝 (0 : ℂ), q (ray (p,u)) = q v)
    (htray : ∀ᶠ u in 𝓝 (0 : ℂ), τ (ray (p,u)) = τ v + u) :
    fderiv ℂ q v (fderiv ℂ ray (p,0) (0,1)) = 0 ∧
    fderiv ℂ τ v (fderiv ℂ ray (p,0) (0,1)) = 1 := by
  have hline : HasDerivAt (fun u : ℂ => (p,u)) (0,1) 0 := by
    exact ((hasFDerivAt_const p (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))).hasDerivAt
  have hpath := hray.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline
  have hdq : HasFDerivAt q (fderiv ℂ q v) (ray (p,0)) := by
    rw [hseed]
    exact hq.hasFDerivAt
  have hdt : HasFDerivAt τ (fderiv ℂ τ v) (ray (p,0)) := by
    rw [hseed]
    exact ht.hasFDerivAt
  have hq' := hdq.comp_hasDerivAt (0 : ℂ) hpath
  have ht' := hdt.comp_hasDerivAt (0 : ℂ) hpath
  exact ⟨(((hasDerivAt_const (0 : ℂ) (q v)).congr_of_eventuallyEq hqray).unique hq').symm,
    ((((hasDerivAt_id (0 : ℂ)).const_add (τ v)).congr_of_eventuallyEq htray).unique ht').symm⟩

private theorem cmShort {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {B : Set E} {P P' : Set (E × MPt)} {C : E → CalibratedAffineTuple ι}
    {Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)}
    (hShort : T_h_1_supplied_short_affine_rays_v1)
    (hRel : H1RelativeContactSkyCoordinatesV1 B P C Qh) (hSub : P' ⊆ P)
    (s₀ : E) (Λ : ℂ) (hCal : IsCalibratedAffineObject Λ (C s₀))
    (a b : Bool) (i : ι) (T : (E × MPt) × Ang → ℂ)
    (hT : AnalyticOnNhd ℂ T (h1ActualAffineSkyWindowV1 P' (fun p : E × MPt => C p.1) Prod.snd a b i))
    (hOpen : IsOpen (h1ActualAffineSkyWindowV1 P' (fun p : E × MPt => C p.1) Prod.snd a b i))
    (hMid : ((s₀,0),(0,0)) ∈ h1ActualAffineSkyWindowV1 P' (fun p : E × MPt => C p.1) Prod.snd a b i)
    (hEq : (fun v : MPt × Ang => T ((s₀,v.1),v.2)) =ᶠ[𝓝 ((0 : MPt),(0,0))]
      h1RayAffineCoord C a b i s₀) :
    ∃ (r : ℝ) (ray : (E × MPt) × ℂ → MPt × Ang),
      0 < r ∧ AnalyticOnNhd ℂ ray (ball (s₀, (0 : MPt)) r ×ˢ ball (0 : ℂ) r) ∧
      ∀ p ∈ ball (s₀, (0 : MPt)) r,
        ray (p,0) = (p.2,(0,0)) ∧ ∀ u ∈ ball (0 : ℂ) r,
          let v := ray (p,u)
          ((p.1,v.1),v.2) ∈ h1ActualAffineSkyWindowV1 P' (fun p : E × MPt => C p.1) Prod.snd a b i ∧
          h1RayIncidenceCoord C a b i p.1 v = h1RayIncidenceCoord C a b i p.1 (p.2,(0,0)) ∧
          T ((p.1,v.1),v.2) = T (p,(0,0)) + u := by
  let W := h1ActualAffineSkyWindowV1 P' (fun p : E × MPt => C p.1) Prod.snd a b i
  let seed (p : E × MPt) : MPt × Ang := (p.2,(0,0))
  let p₀ : E × MPt := (s₀,0)
  let mid : (E × MPt) × Ang := (p₀,(0,0))
  let F (p : E × MPt) : CalibratedAffineTuple ι :=
    { C p.1 with tau := fun x _ _ z _ => T ((p.1,x),z) }
  let q := h1RayIncidenceCoord F a b i
  let τ := h1RayAffineCoord F a b i
  let y (v : (E × MPt) × Ang) := h1RayIncidenceCoord C a b i v.1.1 (v.1.2,v.2)
  let read (v : (E × MPt) × (MPt × Ang)) : (E × MPt) × Ang := ((v.1.1,v.2.1),v.2.2)
  have hY : AnalyticAt ℂ y mid := cmReadIncidence hRel a b i mid (hSub hMid.1) hMid.2
  have hRead : AnalyticAt ℂ read (p₀,seed p₀) :=
    ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd)).prod
      (analyticAt_snd.comp analyticAt_snd)
  have hJ : AnalyticAt ℂ (fun v : (E × MPt) × (MPt × Ang) => (q v.1 v.2,τ v.1 v.2))
      (p₀,seed p₀) := (hY.prod (hT mid hMid)).comp_of_eq hRead rfl
  have hVis : ∀ᶠ v : (E × MPt) × (MPt × Ang) in 𝓝 (p₀,seed p₀),
      AtlasInChart (F v.1).O ((F v.1).Q v.2.1 a b v.2.2) i := by
    have hNear : ∀ᶠ v in 𝓝 (p₀,seed p₀), read v ∈ W :=
      hRead.continuousAt.preimage_mem_nhds (hOpen.mem_nhds hMid)
    exact hNear.mono fun _ hv => hv.2
  let clock (pu : (E × MPt) × ℂ) := T (pu.1,(0,0)) + pu.2
  have hClock : AnalyticAt ℂ clock (p₀,0) :=
    ((hT mid hMid).comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl).add analyticAt_snd
  have hClock' : deriv (fun u => clock (p₀,u)) 0 ≠ 0 := by
    have hDeriv : HasDerivAt (fun u => clock (p₀,u)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).const_add (T (p₀,(0,0)))
    rw [hDeriv.deriv]
    exact one_ne_zero
  have hKer : ∀ v, fderiv ℂ (q p₀) (seed p₀) v = 0 → v ≠ 0 →
      fderiv ℂ (τ p₀) (seed p₀) v ≠ 0 := by
    intro v hq hv
    change fderiv ℂ (fun w : MPt × Ang => T ((s₀,w.1),w.2)) (0,(0,0)) v ≠ 0
    rw [hEq.fderiv_eq]
    exact (hShort.2 (C s₀) Λ a b i (0,0) hCal hMid.2).2 v hq hv
  obtain ⟨r, m, M, R, ray, hr, _, _, _, _, hRay, hFlow⟩ :=
    hShort.1 F a b i p₀ seed clock hJ hVis (analyticAt_snd.prod analyticAt_const)
      hClock (Eventually.of_forall (fun _ => by simp [clock, h1RayAffineCoord, F, seed])) hClock' hKer
  have hp : p₀ ∈ ball p₀ r := mem_ball_self hr
  let readRay (pu : (E × MPt) × ℂ) : (E × MPt) × Ang := ((pu.1.1,(ray pu).1),(ray pu).2)
  have hAt : AnalyticAt ℂ ray (p₀,0) := hRay _ ⟨hp,mem_ball_self hr⟩
  have hReadRay : ContinuousAt readRay (p₀,0) :=
    ((continuous_fst.continuousAt.comp continuous_fst.continuousAt).prodMk
      (continuous_fst.continuousAt.comp hAt.continuousAt)).prodMk
      (continuous_snd.continuousAt.comp hAt.continuousAt)
  have hReadMid : readRay (p₀,0) = mid := by
    simp [readRay, (hFlow p₀ hp).1, seed, mid, p₀]
  have hEv : ∀ᶠ pu in 𝓝 (p₀,(0 : ℂ)), readRay pu ∈ W :=
    hReadRay.preimage_mem_nhds (by rw [hReadMid]; exact hOpen.mem_nhds hMid)
  obtain ⟨d, hd, hBall⟩ := Metric.mem_nhds_iff.mp hEv
  refine ⟨min r d, ray, lt_min hr hd, hRay.mono (Set.prod_mono
    (ball_subset_ball (min_le_left _ _)) (ball_subset_ball (min_le_left _ _))), ?_⟩
  intro p hp'
  have hF := hFlow p (ball_subset_ball (min_le_left _ _) hp')
  refine ⟨hF.1, ?_⟩
  intro u hu
  have hu' : u ∈ ball (0 : ℂ) r := ball_subset_ball (min_le_left _ _) hu
  have hW : readRay (p,u) ∈ W := hBall (by
    rw [← ball_prod_same]
    exact ⟨ball_subset_ball (min_le_right _ _) hp',ball_subset_ball (min_le_right _ _) hu⟩)
  exact ⟨hW,(hF.2 u hu').2.2.1,(hF.2 u hu').2.2.2.1⟩

/-- On one relative parent at a marked parameter, the four original Kodaira rows
and the velocities in the same affine torsor give a holomorphic representative.
Its agreement with the original clock, and hence with every actual recovered
metric, is a physical germ for each parameter in the parameter ball. -/
private def cmLocalCornerMetric : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (B : Set E) (P : Set (E × MPt)) (L : E → ℂ) (C : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)) (s₀ : E),
    H1RelativeContactSkyCoordinatesV1 B P C Qh → (s₀, (0 : MPt)) ∈ P →
    (∀ s ∈ B, IsCalibratedAffineObject (L s) (C s)) →
    ∃ (r : ℝ) (corner : Index → ι)
      (T : Bool → Bool → ι → (E × MPt) × (ℂ × ℂ) → ℂ)
      (ray : Index → (E × MPt) × ℂ → MPt × (ℂ × ℂ)),
      let U := Metric.ball s₀ r ×ˢ Metric.ball (0 : MPt) r
      let V : (E × MPt) → Matrix Index Index ℂ :=
        fun p j k => (fderiv ℂ (ray j) (p,0) (0,1)).1 k
      let K := h1SkyKodCornersV1 (fun p : E × MPt => C p.1) Prod.snd corner
      let G := fun p => (V p)⁻¹ * K p
      0 < r ∧ U ⊆ P ∧
      (∀ j, AnalyticOnNhd ℂ (ray j) (U ×ˢ Metric.ball (0 : ℂ) r)) ∧
      (∀ p ∈ U, ∀ j : Index,
        let a := decide (j.1 = 1)
        let b := decide (j.2 = 1)
        let i := corner j
        ray j (p,0) = (p.2,(0,0)) ∧
        ∀ u ∈ Metric.ball (0 : ℂ) r,
          let v := ray j (p,u)
          (p.1,v.1) ∈ P ∧ AtlasInChart (C p.1).O ((C p.1).Q v.1 a b v.2) i ∧
          h1RayIncidenceCoord C a b i p.1 v = h1RayIncidenceCoord C a b i p.1 (p.2,(0,0)) ∧
          T a b i ((p.1,v.1),v.2) = T a b i (p,(0,0)) + u) ∧
      (∀ s ∈ Metric.ball s₀ r, ∀ j : Index,
        let a := decide (j.1 = 1)
        let b := decide (j.2 = 1)
        let i := corner j
        (fun v : MPt × (ℂ × ℂ) => T a b i ((s,v.1),v.2)) =ᶠ[𝓝 ((0 : MPt),(0,0))]
          h1RayAffineCoord C a b i s) ∧
      (∀ p ∈ U, (V p).det ≠ 0 ∧ (G p).det ≠ 0) ∧
      (∀ j k, AnalyticOnNhd ℂ (fun p => G p j k) U) ∧
      (∀ s ∈ Metric.ball s₀ r, G (s,0) = FixedTangent.metric) ∧
      ∀ s ∈ Metric.ball s₀ r, ∀ g : MetricField, CalibratedAffineRecovers (C s) g →
        (fun x => G (s,x)) =ᶠ[𝓝 (0 : MPt)] g


private theorem cmLocalCornerMetric_proof
    (hRelative : T_h_1_relative_sky_polarization_application_v1)
    (hFive : T_h_1_actual_five_point_polarization_v1)
    (hShort : T_h_1_supplied_short_affine_rays_v1) : cmLocalCornerMetric := by
  intro E ι _ _ _ B P L C Qh s₀ hRel hp₀ hCal
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  let p₀ : E × MPt := (s₀,0)
  let a (j : Index) := decide (j.1 = 1)
  let b (j : Index) := decide (j.2 = 1)
  let C' := fun p : E × MPt => C p.1
  let site : E × MPt → MPt := Prod.snd
  obtain ⟨P',corner,ref,hOpen,hMid,hSub,hCorner,hRef,hK,_,hInput,T,hT,_,hTEq⟩ :=
    hRelative B P C Qh hRel p₀ hp₀
  let W := h1ActualAffineSkyWindowV1 P' C' site
  let K := h1SkyKodCornersV1 C' site corner
  let t (j : Index) := T (a j) (b j) (corner j)
  have hKdet (p : E × MPt) (hp : p ∈ P') : (K p).det ≠ 0 :=
    ((hFive P' C' site corner ref hOpen (fun p hp => hRel.atlas p (hSub hp))
      (fun p hp => hRel.sky p (hSub hp)) hInput.open_window hCorner hRef hK).1 p hp).1
  have hKan (p : E × MPt) (hp : p ∈ P') (j k : Index) : AnalyticAt ℂ (fun w => K w j k) p :=
    (hK _ _ _ k _ (hCorner p hp j)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hParentCal (p : E × MPt) (hp : p ∈ P') : IsCalibratedAffineObject (L p.1) (C p.1) :=
    hCal p.1 (hRel.parent (hSub hp)).1
  have hOld (s : E) (hs : (s,0) ∈ P') (j : Index) :
      (fun v : MPt × Ang => t j ((s,v.1),v.2)) =ᶠ[𝓝 ((0 : MPt),(0,0))]
        h1RayAffineCoord C (a j) (b j) (corner j) s := by
    have hc := hParentCal (s,0) hs
    let slice (v : MPt × Ang) : (E × MPt) × Ang := ((s,v.1),v.2)
    have hSlice : ContinuousAt slice (0,(0,0)) :=
      (continuousAt_const.prodMk continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hv : ∀ᶠ v : MPt × Ang in 𝓝 ((0 : MPt),(0,0)), slice v ∈ W (a j) (b j) (corner j) :=
      hSlice.preimage_mem_nhds ((hInput.open_window _ _ _).mem_nhds (hCorner (s,0) hs j))
    have hFirst : ContinuousAt (Prod.fst : MPt × Ang → MPt) (0,(0,0)) := continuous_fst.continuousAt
    have hGerm := hFirst.tendsto.eventually (cmOldLift (C s) hc.1 hc.2.2.2.2.1)
    filter_upwards [hv,hGerm] with v hv hl
    exact hTEq (s,v.1) hv.1 hl _ _ _ _ hv.2
  have hLocal (j : Index) := cmShort hShort hRel hSub s₀ (L s₀) (hParentCal p₀ hMid)
    (a j) (b j) (corner j) (t j) (hT _ _ _) (hInput.open_window _ _ _) (hCorner p₀ hMid j) (hOld s₀ hMid j)
  choose ρ ray hρ hRay hFlow using hLocal
  let d : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
  have hd : 0 < d := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hρ j
  have hdρ (j : Index) : d ≤ ρ j := Finset.inf'_le ρ (Finset.mem_univ j)
  let V : (E × MPt) → Matrix Index Index ℂ :=
    fun p j k => (fderiv ℂ (ray j) (p,0) (0,1)).1 k
  let G := fun p => (V p)⁻¹ * K p
  let q (j : Index) := h1RayIncidenceCoord C (a j) (b j) (corner j)
  let τ (s : E) (j : Index) (v : MPt × Ang) := t j ((s,v.1),v.2)
  let seed (p : E × MPt) : MPt × Ang := (p.2,(0,0))
  let vel (p : E × MPt) (j : Index) := fderiv ℂ (ray j) (p,0) (0,1)
  have hLarge (p : E × MPt) (hp : p ∈ ball p₀ d) : p ∈ P' := by
    let j : Index := (0,0)
    have hF := hFlow j p (ball_subset_ball (hdρ j) hp)
    have hW := (hF.2 0 (mem_ball_self (hρ j))).1
    rw [hF.1] at hW
    exact hW.1
  have hVan (p : E × MPt) (hp : p ∈ ball p₀ d) (j k : Index) : AnalyticAt ℂ (fun w => V w j k) p := by
    have hr := hRay j (p,0) ⟨ball_subset_ball (hdρ j) hp,mem_ball_self (hρ j)⟩
    have ha : AnalyticAt ℂ (fun w : E × MPt => vel w j) p :=
      ((ContinuousLinearMap.apply ℂ (MPt × Ang) ((0 : E × MPt),(1 : ℂ))).analyticAt _).comp_of_eq
        (hr.fderiv.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) rfl
    exact analyticAt_pi_iff.mp (analyticAt_fst.comp ha) k
  have hVel (p : E × MPt) (hp : p ∈ ball p₀ d) (j : Index) :
      fderiv ℂ (q j p.1) (seed p) (vel p j) = 0 ∧
      fderiv ℂ (τ p.1 j) (seed p) (vel p j) = 1 := by
    have hS := hCorner p (hLarge p hp) j
    have hY := cmReadIncidence hRel (a j) (b j) (corner j) (p,(0,0)) (hSub hS.1) hS.2
    let cut (v : MPt × Ang) : (E × MPt) × Ang := ((p.1,v.1),v.2)
    have hCut : AnalyticAt ℂ cut (seed p) :=
      (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
    have hq : AnalyticAt ℂ (q j p.1) (seed p) := hY.comp_of_eq hCut rfl
    have ht : AnalyticAt ℂ (τ p.1 j) (seed p) := (hT _ _ _ _ hS).comp_of_eq hCut rfl
    have hr := hRay j (p,0) ⟨ball_subset_ball (hdρ j) hp,mem_ball_self (hρ j)⟩
    have hF := hFlow j p (ball_subset_ball (hdρ j) hp)
    have hN : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ ball (0 : ℂ) (ρ j) :=
      Metric.isOpen_ball.mem_nhds (mem_ball_self (hρ j))
    exact cmVelocity hr hF.1 hq.differentiableAt ht.differentiableAt
      (hN.mono fun u hu => (hF.2 u hu).2.1) (hN.mono fun u hu => (hF.2 u hu).2.2)
  have hMatrix (p : E × MPt) (hp : p ∈ ball p₀ d) (M : Matrix Index Index ℂ)
      (hRead : ∀ j, τ p.1 j =ᶠ[𝓝 (seed p)] h1RayAffineCoord C (a j) (b j) (corner j) p.1)
      (hPair : ∀ j u, metricPair M (vel p j).1 u =
        affineVerticalPairing (C p.1) p.2 (a j) (b j) (0,0) (corner j) (vel p j).1 (vel p j).2 u) :
      V p * M = K p := by
    ext j k
    have ht := (hVel p hp j).2
    rw [(hRead j).fderiv_eq] at ht
    have hh := hPair j (Pi.single k 1)
    change metricPair M (vel p j).1 (Pi.single k 1) =
      fderiv ℂ (h1RayAffineCoord C (a j) (b j) (corner j) p.1) (seed p) (vel p j) * K p j k at hh
    rw [ht, one_mul, cmMetricPairRow] at hh
    exact hh
  have hAtMark (s : E) (hs : (s,0) ∈ ball p₀ d) : V (s,0) * FixedTangent.metric = K (s,0) := by
    have hP := hLarge (s,0) hs
    have hc := hParentCal (s,0) hP
    apply hMatrix (s,0) hs FixedTangent.metric (hOld s hP)
    intro j u
    exact (hc.2.2.2.2.2.2.2.2.1 (a j) (b j) (0,0) (corner j) (hCorner (s,0) hP j).2
      (vel (s,0) j).1 (vel (s,0) j).2 (hVel (s,0) hs j).1 u).symm
  have hc : p₀ ∈ ball p₀ d := mem_ball_self hd
  have hVmid : (V p₀).det ≠ 0 := by
    intro hZero
    have hEq := congrArg Matrix.det (hAtMark s₀ hc)
    rw [Matrix.det_mul, hZero, zero_mul] at hEq
    exact hKdet p₀ hMid hEq.symm
  have hVD := (AnalyticMatrixInverse.analyticAt_det V (hVan p₀ hc)).continuousAt.eventually_ne hVmid
  obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp hVD
  let r := min d e
  have hr : 0 < r := lt_min hd he
  let U := ball s₀ r ×ˢ ball (0 : MPt) r
  have hU p : p ∈ U ↔ p ∈ ball p₀ r := by rw [show U = ball p₀ r from ball_prod_same _ _ _]
  have hSm p (hp : p ∈ U) : p ∈ ball p₀ d := ball_subset_ball (min_le_left _ _) ((hU p).mp hp)
  have hVdet p (hp : p ∈ U) : (V p).det ≠ 0 := hE (ball_subset_ball (min_le_right _ _) ((hU p).mp hp))
  have hGet p (hp : p ∈ U) (M : Matrix Index Index ℂ) (hMul : V p * M = K p) : G p = M := by
    have hEq := congrArg ((V p)⁻¹ * ·) hMul
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hVdet p hp)), Matrix.one_mul] at hEq
    exact hEq.symm
  refine ⟨r,corner,T,ray,hr,fun p hp => hSub (hLarge p (hSm p hp)),?_,?_,?_,?_,?_,?_,?_⟩
  · intro j p hp
    exact hRay j p ⟨ball_subset_ball (hdρ j) (hSm p.1 hp.1),
      ball_subset_ball ((min_le_left d e).trans (hdρ j)) hp.2⟩
  · intro p hp j
    have hF := hFlow j p (ball_subset_ball (hdρ j) (hSm p hp))
    refine ⟨hF.1,?_⟩
    intro u hu
    obtain ⟨hW,hq,ht⟩ := hF.2 u (ball_subset_ball ((min_le_left d e).trans (hdρ j)) hu)
    exact ⟨hSub hW.1,hW.2,hq,ht⟩
  · intro s hs j
    exact hOld s (hLarge (s,0) (hSm (s,0) ⟨hs,mem_ball_self hr⟩)) j
  · intro p hp
    refine ⟨hVdet p hp,?_⟩
    change ((V p)⁻¹ * K p).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero (hVdet p hp)) (hKdet p (hLarge p (hSm p hp)))
  · intro j k p hp
    change AnalyticAt ℂ (fun w => ∑ l : Index, (V w)⁻¹ j l * K w l k) p
    exact Finset.analyticAt_fun_sum _ fun l _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component V (hVan p (hSm p hp)) (hVdet p hp) j l).mul
        (hKan p (hLarge p (hSm p hp)) l k)
  · intro s hs
    have hp : (s,0) ∈ U := ⟨hs,mem_ball_self hr⟩
    exact hGet (s,0) hp FixedTangent.metric (hAtMark s (hSm (s,0) hp))
  · intro s hs g hg
    have hp : (s,0) ∈ U := ⟨hs,mem_ball_self hr⟩
    have hOld' (j : Index) : ∀ᶠ x in 𝓝 (0 : MPt),
        τ s j =ᶠ[𝓝 (x,(0,0))] h1RayAffineCoord C (a j) (b j) (corner j) s := by
      have hS : ContinuousAt (fun x : MPt => (x, ((0,0) : Ang))) 0 :=
        continuousAt_id.prodMk continuousAt_const
      exact hS.tendsto.eventually ((hOld s (hLarge (s,0) (hSm (s,0) hp)) j).eventually_nhds)
    filter_upwards [Filter.eventually_all.mpr hOld', hg.2, isOpen_ball.mem_nhds (mem_ball_self hr : (0 : MPt) ∈ ball 0 r)]
      with x hx hgx hxBall
    have hpx : (s,x) ∈ U := ⟨hs,hxBall⟩
    have hxD := hSm (s,x) hpx
    apply hGet (s,x) hpx (g x)
    apply hMatrix (s,x) hxD (g x) hx
    intro j u
    exact hgx.2.2 (a j) (b j) (0,0) (corner j) (hCorner (s,x) (hLarge (s,x) hxD) j).2
      (vel (s,x) j).1 (vel (s,x) j).2 (hVel (s,x) hxD j).1 u

private theorem cmExists {ι : Type} (hDecode : T_5_7_d78_metric_ricci_bridge_v1)
    {Λ : ℂ} {C : CalibratedAffineTuple ι} (hCal : IsCalibratedAffineObject Λ C) :
    ∃ g : MetricField, CalibratedAffineRecovers C g := by
  obtain ⟨g, hRec, _⟩ := (hDecode.2.2.1 ι C hCal.1 hCal.2.2.2.1 hCal.2.2.2.2.1
    hCal.2.2.2.2.2.2.2.2.1).1
  exact ⟨g,hRec⟩

theorem S_9_10_joint_compact_metric_v1_v1
    (hRelative : T_h_1_relative_sky_polarization_application_v1)
    (hFive : T_h_1_actual_five_point_polarization_v1)
    (hShort : T_h_1_supplied_short_affine_rays_v1)
    (hDecode : T_5_7_d78_metric_ricci_bridge_v1) : T_9_10_joint_compact_metric_v1 := by
  intro E ι _ _ _ B K P L C Qh hRel hCompact hK hCal
  classical
  by_cases hNonempty : K.Nonempty
  · have hLocal (c : K) : ∃ (d : ℝ) (g : E × MPt → Matrix Index Index ℂ),
        let O := ball c.val d
        let U := O ×ˢ ball (0 : MPt) d
        0 < d ∧ U ⊆ P ∧
        (∀ j k, AnalyticOnNhd ℂ (fun p => g p j k) U) ∧ (∀ p ∈ U, (g p).det ≠ 0) ∧
        (∀ s ∈ O, g (s,0) = FixedTangent.metric) ∧
        ∀ s ∈ O, ∀ g₀ : MetricField, CalibratedAffineRecovers (C s) g₀ →
          (fun x => g (s,x)) =ᶠ[𝓝 (0 : MPt)] g₀ := by
      obtain ⟨d, corner, _, ray, hd, hU, _, _, _, hdet, han, hmark, hrec⟩ :=
        cmLocalCornerMetric_proof hRelative hFive hShort B P L C Qh c.val hRel (hK c.val c.property) hCal
      let V : (E × MPt) → Matrix Index Index ℂ :=
        fun p j k => (fderiv ℂ (ray j) (p,0) (0,1)).1 k
      let rows := h1SkyKodCornersV1 (fun p : E × MPt => C p.1) Prod.snd corner
      exact ⟨d, fun p => (V p)⁻¹ * rows p, hd, hU, han, fun p hp => (hdet p hp).2, hmark, hrec⟩
    choose d g hd hParent han hdet hmark hrec using hLocal
    let O (c : K) := ball c.val (d c)
    obtain ⟨I,hCover⟩ := hCompact.elim_finite_subcover O (fun _ => isOpen_ball)
      (fun s hs => mem_iUnion.mpr ⟨⟨s,hs⟩,mem_ball_self (hd ⟨s,hs⟩)⟩)
    let Ω : Set E := ⋃ c : ↥I, O c.val
    have hΩ : IsOpen Ω := isOpen_iUnion fun _ => isOpen_ball
    have hKO : K ⊆ Ω := by
      intro s hs
      obtain ⟨c,hc⟩ := mem_iUnion.mp (hCover hs)
      obtain ⟨hi,hc⟩ := mem_iUnion.mp hc
      exact mem_iUnion.mpr ⟨⟨c,hi⟩,hc⟩
    have hI : I.Nonempty := by
      obtain ⟨s,hs⟩ := hNonempty
      obtain ⟨c,_⟩ := mem_iUnion.mp (hKO hs)
      exact ⟨c.val,c.property⟩
    let r := I.inf' hI d
    have hr : 0 < r := (Finset.lt_inf'_iff hI).mpr fun c _ => hd c
    let X := ball (0 : MPt) r
    let U := Ω ×ˢ X
    have hX (c : ↥I) : X ⊆ ball (0 : MPt) (d c.val) :=
      ball_subset_ball (Finset.inf'_le d c.property)
    have h0 : (0 : MPt) ∈ X := mem_ball_self hr
    let chart (s : E) (hs : s ∈ Ω) : ↥I := Classical.choose (mem_iUnion.mp hs)
    have hChart (s : E) (hs : s ∈ Ω) : s ∈ O (chart s hs).val := Classical.choose_spec (mem_iUnion.mp hs)
    let G (p : E × MPt) : Matrix Index Index ℂ :=
      if hp : p.1 ∈ Ω then g (chart p.1 hp).val p else 0
    have hKeep (c : ↥I) (p : E × MPt) (hs : p.1 ∈ O c.val) (hx : p.2 ∈ X) : p ∈ P :=
      hParent c.val ⟨hs,hX c hx⟩
    have hU : U ⊆ P := fun p hp => hKeep (chart p.1 hp.1) p (hChart p.1 hp.1) hp.2
    have hDecoder (s : E) (hs : s ∈ Ω) : ∃ g₀ : MetricField, CalibratedAffineRecovers (C s) g₀ := by
      have hp : (s, (0 : MPt)) ∈ P := hU ⟨hs,h0⟩
      exact cmExists hDecode (hCal s (hRel.parent hp).1)
    have hSlice (s : E) (c : ↥I) (hs : s ∈ O c.val) (j k : Index) :
        AnalyticOnNhd ℂ (fun x => g c.val (s,x) j k) X := by
      intro x hx
      exact (han c.val j k (s,x) ⟨hs,hX c hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hOverlap (s : E) (c e : ↥I) (hc : s ∈ O c.val) (he : s ∈ O e.val) (x : MPt) (hx : x ∈ X) :
        g c.val (s,x) = g e.val (s,x) := by
      have hs : s ∈ Ω := mem_iUnion.mpr ⟨c,hc⟩
      obtain ⟨g₀,hg₀⟩ := hDecoder s hs
      have hGerm := (hrec c.val s hc g₀ hg₀).trans (hrec e.val s he g₀ hg₀).symm
      ext j k
      exact (hSlice s c hc j k).eqOn_of_preconnected_of_eventuallyEq (hSlice s e he j k)
        (convex_ball (0 : MPt) r).isPreconnected h0
        (hGerm.mono fun y hy => congrArg (fun M : Matrix Index Index ℂ => M j k) hy) hx
    have hGOn (p : E × MPt) (c : ↥I) (hc : p.1 ∈ O c.val) (hx : p.2 ∈ X) : G p = g c.val p := by
      have hs : p.1 ∈ Ω := mem_iUnion.mpr ⟨c,hc⟩
      rw [show G p = g (chart p.1 hs).val p from dite_eq_left hs]
      exact hOverlap p.1 (chart p.1 hs) c (hChart p.1 hs) hc p.2 hx
    have hAn (j k : Index) : AnalyticOnNhd ℂ (fun p => G p j k) U := by
      intro p hp
      let c := chart p.1 hp.1
      have hc := hChart p.1 hp.1
      have hn : ∀ᶠ q in 𝓝 p, q ∈ O c.val ×ˢ X :=
        (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hc,hp.2⟩
      exact (analyticAt_congr (hn.mono fun q hq =>
        congrArg (fun M : Matrix Index Index ℂ => M j k) (hGOn q c hq.1 hq.2))).mpr
        (han c.val j k p ⟨hc,hX c hp.2⟩)
    have hSame (s : E) (hs : s ∈ Ω) (g₀ : MetricField) (hg₀ : CalibratedAffineRecovers (C s) g₀) :
        (fun x => G (s,x)) =ᶠ[𝓝 (0 : MPt)] g₀ := by
      let c := chart s hs
      have hc := hChart s hs
      have hNear : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ X := isOpen_ball.mem_nhds h0
      have hPiece : (fun x => G (s,x)) =ᶠ[𝓝 (0 : MPt)] (fun x => g c.val (s,x)) :=
        hNear.mono fun x hx => hGOn (s,x) c hc hx
      exact hPiece.trans (hrec c.val s hc g₀ hg₀)
    have hGAn (s : E) (hs : s ∈ Ω) (j k : Index) : AnalyticOnNhd ℂ (fun x => G (s,x) j k) X :=
      fun x hx => (hAn j k (s,x) ⟨hs,hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hRecover (s : E) (hs : s ∈ Ω) : CalibratedAffineRecovers (C s) (fun x => G (s,x)) := by
      obtain ⟨g₀,hg₀⟩ := hDecoder s hs
      refine ⟨fun j k => hGAn s hs j k 0 h0,?_⟩
      filter_upwards [hSame s hs g₀ hg₀,hg₀.2] with x hx hgx
      simpa only [hx] using hgx
    refine ⟨Ω,r,G,hΩ,hKO,hr,hU,hAn,?_,?_⟩
    · intro p hp
      let c := chart p.1 hp.1
      have hc := hChart p.1 hp.1
      refine ⟨?_,?_⟩
      · rw [hGOn p c hc hp.2]
        exact hdet c.val p ⟨hc,hX c hp.2⟩
      · intro j k
        exact (hGAn p.1 hp.1 j k).eqOn_of_preconnected_of_eventuallyEq (hGAn p.1 hp.1 k j)
          (convex_ball (0 : MPt) r).isPreconnected h0
          ((hRecover p.1 hp.1).2.mono fun _ hx => hx.1 j k) hp.2
    · intro s hs
      let c := chart s hs
      have hc := hChart s hs
      exact ⟨(hGOn (s,0) c hc h0).trans (hmark c.val s hc),hRecover s hs,hSame s hs⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hNonempty] at *
    exact ⟨∅,1,0,by simp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
