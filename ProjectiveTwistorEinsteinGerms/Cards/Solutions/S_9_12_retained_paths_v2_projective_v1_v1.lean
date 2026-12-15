module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_retained_paths_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_original_root_near_retained_center_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_whole_sky_atlas_neighbourhood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/- The local inverse calculation of S_j_6e_designated_path_composition_v1_v1
is needed at the image of the marked point, possibly away from zero. -/
private theorem retainedRightInverse (φ ψ : Point → Point) (a : Point)
    (hφ : AnalyticAt ℂ φ a) (hψ : AnalyticAt ℂ ψ (φ a))
    (hleft : (fun x => ψ (φ x)) =ᶠ[𝓝 a] id) :
    (fun z => φ (ψ z)) =ᶠ[𝓝 (φ a)] id := by
  have hcomp_d : (fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a) = ContinuousLinearMap.id ℂ Point := by
    have hd := (hψ.differentiableAt.hasFDerivAt.comp a hφ.differentiableAt.hasFDerivAt).fderiv
    rw [← hd]
    change fderiv ℂ (fun x => ψ (φ x)) a = ContinuousLinearMap.id ℂ Point
    rw [Filter.EventuallyEq.fderiv_eq hleft, fderiv_id]
  let Mφ := ActualNonlinearMetricPullback.jacobian φ a
  let Mψ := ActualNonlinearMetricPullback.jacobian ψ (φ a)
  have hmul1 : Mψ * Mφ = 1 := by
    have h1 := LinearMap.toMatrix'_comp (fderiv ℂ ψ (φ a)).toLinearMap (fderiv ℂ φ a).toLinearMap
    change LinearMap.toMatrix' (fderiv ℂ ψ (φ a)).toLinearMap *
        LinearMap.toMatrix' (fderiv ℂ φ a).toLinearMap = 1
    rw [← h1]
    have h2 : ((fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a)).toLinearMap = LinearMap.id := by
      rw [hcomp_d]; rfl
    change LinearMap.toMatrix' ((fderiv ℂ ψ (φ a)).comp (fderiv ℂ φ a)).toLinearMap = 1
    rw [h2]; exact LinearMap.toMatrix'_id
  have hdetφ : Mφ.det ≠ 0 := by
    intro hz
    have h1 := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv_eq : Mψ = Mφ⁻¹ := by
    calc Mψ = Mψ * 1 := (Matrix.mul_one Mψ).symm
      _ = Mψ * (Mφ * Mφ⁻¹) := by rw [Matrix.mul_nonsing_inv Mφ (isUnit_iff_ne_zero.mpr hdetφ)]
      _ = (Mψ * Mφ) * Mφ⁻¹ := (Matrix.mul_assoc Mψ Mφ Mφ⁻¹).symm
      _ = Mφ⁻¹ := by rw [hmul1, Matrix.one_mul]
  have hmul2 : Mφ * Mψ = 1 := by
    rw [hinv_eq]
    exact Matrix.mul_nonsing_inv Mφ (isUnit_iff_ne_zero.mpr hdetφ)
  let L_eq : Point ≃L[ℂ] Point :=
    (LinearEquiv.ofLinearMap (Matrix.toLin' Mφ) (Matrix.toLin' Mψ)
      (by rw [← Matrix.toLin'_mul, hmul2, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hmul1, Matrix.toLin'_one])).toContinuousLinearEquiv
  have hLeq : (L_eq : Point →L[ℂ] Point) = fderiv ℂ φ a := by
    apply ContinuousLinearMap.ext; intro v
    change (LinearMap.toMatrix' (fderiv ℂ φ a).toLinearMap).mulVec v = fderiv ℂ φ a v
    exact LinearMap.toMatrix'_mulVec (fderiv ℂ φ a).toLinearMap v
  have hstrict : HasStrictFDerivAt φ (L_eq : Point →L[ℂ] Point) a := by
    rw [hLeq]; exact hφ.hasStrictFDerivAt
  let e := hstrict.toOpenPartialHomeomorph φ
  have ha_src : a ∈ e.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hφa_tgt : φ a ∈ e.target := e.map_source ha_src
  have hesymm_φa : e.symm (φ a) = a := e.left_inv ha_src
  have htend : Tendsto e.symm (𝓝 (φ a)) (𝓝 a) := by
    have hc := (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hφa_tgt)).tendsto
    rw [hesymm_φa] at hc
    exact hc
  filter_upwards [e.open_target.mem_nhds hφa_tgt, htend.eventually hleft] with z hz hle
  have hrinv : φ (e.symm z) = z := e.right_inv hz
  change ψ (φ (e.symm z)) = e.symm z at hle
  rw [hrinv] at hle
  change φ (ψ z) = z
  rw [hle, hrinv]

private theorem retainedChartAt {Λ : ℂ} {g hN : MetricField} {r : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    (hC : IsCanonicalNormalChartOf Λ g hN r E φ ψ) {y : Point}
    (hy : ψ y ∈ Metric.ball (0 : Point) r) (he : φ (ψ y) = y) :
    AnalyticAt ℂ ψ y ∧ (∀ᶠ z in 𝓝 y, φ (ψ z) = z) := by
  have ht := hC.2.2.2.2.2.2.2.2.2.2
  have hb := ht _ hy
  have hi : (fun x => ψ (φ x)) =ᶠ[𝓝 (ψ y)] id :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun x hx => (ht x hx).2.2.1
  have hr := retainedRightInverse φ ψ (ψ y) hb.1 hb.2.1 hi
  rw [he] at hr
  have ha := hb.2.1
  rw [he] at ha
  exact ⟨ha, hr⟩

/- The chart on the target is pulled back along the original edge, so
the neighbourhood theorem covers the whole moving target sky as well.
The analytic normal map, its connected segment parent and the initialized
double shift all come from this edge and its prescribed spin. -/
set_option maxHeartbeats 500000 in
private theorem retainedEdgeNear
    (sky : T_4_3_whole_sky_atlas_neighbourhood) (spin : T_8_3_spin_transport_and_lift_v1)
    {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {M N : J6eCanonicalModelData Λ} {r t : ℝ} {g g' : MetricField}
    (hc : IsCalibratedAffineObject Λ C)
    (hm : j6eCalPullbackAdm Λ C g M.hN_can r M.E_can M.φ_can M.ψ_can)
    (hn : j6eCalPullbackAdm Λ D g' N.hN_can t N.E_can N.φ_can N.ψ_can)
    (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin)
    (hp : IsCalibratedAffinePhysicalArrow C D t N.E_can N.φ_can N.ψ_can h A) :
    ∃ b > 0, Metric.ball (0 : MPt) b ⊆ {x | j6ePathParent C D M N r t h A x} := by
  obtain ⟨ha, hb, he, hd, hs, ht, _, _, _, _, _, _, _, hh⟩ := hp
  have hpull := (hn.2 h.base A ha hb he hd).1
  have hsrc := sky ι C.U C.O C.phi C.alpha C.c C.Q h.Vsrc hc.1 hs
  have htgt := sky κ D.U D.O D.phi D.alpha D.c (calibratedAffineBasePullback h.base D).Q
    h.Vtgt hpull.1 ht
  obtain ⟨hψ, hinv⟩ := retainedChartAt hn.1 hb he
  have hφ0 := hm.1.2.2.2.1
  have hψ0 := hm.1.2.2.2.2.2.2.1
  let G := fun u => N.ψ_can (h.base (M.φ_can u))
  have hG : AnalyticAt ℂ G 0 := (hψ.comp ha).comp_of_eq hm.1.2.2.1 hφ0
  have hG0 : G 0 ∈ Metric.ball (0 : Point) t := by
    dsimp only [G]
    rw [hφ0]
    exact hb
  have hgood : ∀ᶠ u in 𝓝 (0 : Point),
      u ∈ Metric.ball (0 : Point) r ∧ AnalyticAt ℂ G u ∧ G u ∈ Metric.ball (0 : Point) t := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hm.1.1.1, hG.eventually_analyticAt,
      hG.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hG0)] with u hu ha' hb'
    exact ⟨hu, ha', hb'⟩
  obtain ⟨s, hs0, hsmall⟩ := Metric.eventually_nhds_iff.mp hgood
  obtain ⟨d, c, K, hd0, _, _, _, _, shift⟩ :=
    (spin.2.2.2.2.2.1 Λ N.hN_can t N.E_can hn.1.1 hn.1.2.1).2 _ hb
  have hA : Continuous (FullSpinGroup.vectorAction A) :=
    (Matrix.toLin' (FullSpinGroup.vectorMatrix A)).toContinuousLinearMap.continuous
  have hA0 : FullSpinGroup.vectorAction A 0 = 0 := (FullSpinGroup.vectorAction A).map_zero
  have hT := hm.1.2.2.2.2.2.1.continuousAt.tendsto
  rw [hψ0] at hT
  have hAT := hA.continuousAt.tendsto.comp hT
  rw [hA0] at hAT
  apply Metric.mem_nhds_iff.mp
  filter_upwards [ha.eventually_analyticAt, ha.continuousAt.eventually hinv, hsrc, htgt,
    hh.eventually_nhds, hT.eventually (Metric.ball_mem_nhds _ hs0),
    hAT.eventually (Metric.ball_mem_nhds _ hd0)] with x hx hi hxS hxT hxH hxB hxA
  refine ⟨hx, hi, ⟨hs.1, ?_⟩, ⟨ht.1, ?_⟩, hxH, ?_, ?_⟩
  · rintro _ ⟨a,b,z,rfl⟩
    exact hxS a b z
  · rintro _ ⟨a,b,z,rfl⟩
    exact hxT a b z
  · refine ⟨Metric.ball (0 : Point) s, Metric.isOpen_ball,
      (convex_ball (0 : Point) s).isPreconnected, ?_,
      fun u hu => (hsmall hu).1, fun u hu => (hsmall hu).2.1,
      fun _ hu => (hsmall hu).2.2⟩
    intro l hl
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl.1]
    rw [dist_zero_right] at hxB
    exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans_lt hxB
  · exact ⟨_, _, shift _ (Metric.mem_ball_self hd0) _ hxA⟩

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

/- All perturbations in a finite list of prescribed open parents can
use one radius. This includes the empty list of outgoing edges. -/
private theorem retainedCommonBall {I : Type} [Finite I] (f : I → MPt → MPt) (U : I → Set MPt)
    (hf : ∀ i, ContinuousAt (f i) 0) (hu : ∀ i, U i ∈ 𝓝 (f i 0)) :
    ∃ b > 0, ∀ z ∈ Metric.ball (0 : MPt) b, ∀ i, Metric.ball (f i z) b ⊆ U i := by
  have hall : ∀ᶠ p : MPt × MPt in 𝓝 (0,0), ∀ i, f i p.1 + p.2 ∈ U i := by
    rw [Filter.eventually_all]
    intro i
    have hc : ContinuousAt (fun p : MPt × MPt => f i p.1 + p.2) (0,0) :=
      ((hf i).comp (f := Prod.fst) continuous_fst.continuousAt).add continuous_snd.continuousAt
    exact hc.preimage_mem_nhds (by simpa using hu i)
  obtain ⟨b, hb, h⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨b, hb, ?_⟩
  intro z hz i y hy
  have hdist : dist (z, y - f i z) ((0,0) : MPt × MPt) < b := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hz, by simpa only [dist_zero_right, ← dist_eq_norm] using (show dist y (f i z) < b from hy)⟩
  have hh := h hdist i
  change f i z + (y - f i z) ∈ U i at hh
  rw [add_comm, sub_add_cancel] at hh
  exact hh

/- Choose the same extension at every occurrence of an endpoint, pinning
the zero fibre to the supplied root even if another extension is available. -/
private theorem retainedPinnedChoice {V : Type} (Y : V → Set MPt)
    (T : V → MPt → Type) (keep : ∀ v x, T v x → Prop)
    (root : ∀ v, T v 0) (hroot : ∀ v, keep v 0 (root v))
    (hex : ∀ v x, x ∈ Y v → ∃ r, keep v x r) :
    ∃ old : ∀ v x, x ∈ Y v → T v x,
      (∀ v (h0 : (0 : MPt) ∈ Y v), old v 0 h0 = root v) ∧
      ∀ v x (hx : x ∈ Y v), keep v x (old v x hx) := by
  have he : ∀ v x, x ∈ Y v → ∃ r, keep v x r ∧ (∀ h : x = 0, (h ▸ r) = root v) := by
    intro v x hx
    by_cases hz : x = 0
    · subst x
      exact ⟨root v, hroot v, fun _ => rfl⟩
    obtain ⟨r,hr⟩ := hex v x hx
    exact ⟨r, hr, fun h => (hz h).elim⟩
  choose old hkeep hzero using he
  exact ⟨old, fun v h => hzero v 0 h rfl, hkeep⟩

set_option maxHeartbeats 900000 in
theorem S_9_12_retained_paths_v2_projective_v1_v1
    (near : T_h_4c2c_original_root_near_retained_center_v1_projective_v1)
    (site : T_h_4c2c_retained_endpoint_root_from_bounded_family_v1_projective_v1)
    (sky : T_4_3_whole_sky_atlas_neighbourhood)
    (spin : T_8_3_spin_transport_and_lift_v1) : T_9_12_retained_paths_v2_projective_v1 := by
  intro Can β hAll paths Λ V _ k ι α γ V₀ E U C₀ _ _ _ _ _ _ _ a Tin R D L G sites F p hp hL O C
  have hnear := fun v => near (F v) (p v) (hp v)
  have hO : ∀ v, IsIndependentOperatorObjectV2 Λ (O v) := by
    intro v
    rw [← hL v]
    exact (hnear v).1
  let W := fun v => (hnear v).2.choose
  have hw := fun v => (hnear v).2.choose_spec
  have hw0 : ∀ v, (0 : MPt) ∈ W v := fun v => (hw v).2.1
  have hlocal := fun v x (hx : x ∈ W v) => (hw v).2.2 x hx
  have hzero := fun v => (hlocal v 0 (hw0 v)).2.2.2.2.2.2
  refine ⟨hO, W, fun v => ⟨(hw v).1, hw0 v⟩,
    ⟨fun v => (hzero v).choose, fun v => (hzero v).choose_spec⟩, ?_⟩
  intro root hroot B M r Y edge
  have hb := fun v => retainedBeta (hAll.1.2.2 Λ (O v) (root v) (hO v))
  have hm := fun v => (hb v).2.1
  have hY : ∀ v x, x ∈ Y v → (p v,x) ∈ (F v).pointParent ∧
      ∃ K : H4OriginalRootAtEndpointV1 (α := α v) (O v) x,
        h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,x) K := by
    intro v x hx
    rcases hx with hwx | ⟨hβ, hcore, hcan⟩
    · have hy := hlocal v x hwx
      exact ⟨hy.1, hy.2.2.2.2.2.2⟩
    exact ⟨(F v).pointCore_subset hcore,
      site.2 (F v) (p v,x) hcore ((hb v).1 x hβ) hcan⟩
  obtain ⟨old, ho0, ho⟩ := retainedPinnedChoice Y
    (fun v x => H4OriginalRootAtEndpointV1 (α := α v) (O v) x)
    (fun v x K => h4EndpointKeepsRootAtlasV1 (F v).rootAtlas (p v,x) K)
    root hroot (fun v x hx => (hY v x hx).2)
  obtain ⟨d, hd, hpaths⟩ := paths Λ ι α O root hO
  have hβ := fun v => hAll.2.2.1 Λ (O v) (root v) (hO v)
  let δ := fun v => min (d v) (hβ v).choose
  have hδ : ∀ v, 0 < δ v := fun v => lt_min (hd v).1 (hβ v).choose_spec.1
  refine ⟨δ,old,?_,?_,?_⟩
  · intro v
    refine ⟨hδ v, (min_le_left _ _).trans (hd v).2, ho0 v,
      fun x hx => ⟨(hY v x hx).1, ho v x hx⟩, ?_⟩
    have hT := (hm v).2.2.2.2.2.1.continuousAt.tendsto
    rw [(hm v).2.2.2.2.2.2.1] at hT
    have hnearW : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W v ∧
        (M v).ψ_can x ∈ Metric.ball (0 : Point) (δ v) := by
      filter_upwards [(hw v).1.mem_nhds (hw0 v),
        hT.eventually (Metric.ball_mem_nhds _ (hδ v))] with x hx hu
      exact ⟨hx,hu⟩
    obtain ⟨b,hb0,hs⟩ := Metric.eventually_nhds_iff.mp hnearW
    exact ⟨b,hb0,fun _ hx => (hs hx).1,fun _ hx => (hs hx).2⟩
  · intro u v h A hphys
    have hc : IsCalibratedAffineObject Λ (C u) := (hO u).2.2.2.2.2.2.2.2.2.2.2.2.1
    exact retainedEdgeNear (M := M u) (N := M v) sky spin hc (hb u).2 (hb v).2 h A hphys
  intro n v h A X P hphys hedge hvertex
  have he : ∀ i : Fin n, P i ∈ 𝓝 (X i.castSucc 0) := fun i => Metric.mem_nhds_iff.mpr (hedge i)
  have hp0 : ∀ i : Fin n, X i.castSucc 0 ∈ P i := fun i => mem_of_mem_nhds (he i)
  obtain ⟨H,S,hHS,hsq⟩ := hpaths n v h A hphys hp0
  have physX (i : Fin (n+1)) := (hHS.2.2.1 i).2
  have eqX (i : Fin (n+1)) : (H i).base = X i := (hHS.2.2.1 i).1
  have hXY : ∀ i, X i 0 ∈ Y (v i) := by
    intro i
    rcases (hvertex i).1 with hwx | hsite
    · exact Or.inl hwx
    have hφ := (physX i).2.2.1
    rw [eqX i] at hφ
    exact Or.inr ⟨((hβ (v i)).choose_spec.2.2.1 _
      (Metric.ball_subset_ball (min_le_right _ _) (hvertex i).2) hφ).1, hsite⟩
  refine ⟨H, S, hHS, ?_, ?_⟩
  · intro i
    have hs := hsq i (by
      rw [eqX i]
      exact Metric.ball_subset_ball (min_le_left _ _) (hvertex i).2)
    exact ⟨hs, hs.2.2.2.2.2.1 _ (old (v i)) (by rw [eqX i]; exact hXY i)⟩
  have hX : ∀ i, ContinuousAt (X i) 0 := by
    intro i
    rw [← eqX i]
    exact (physX i).1.continuousAt
  let Z := fun i z => (M (v i)).ψ_can (X i z)
  have hZ : ∀ i, ContinuousAt (Z i) 0 := by
    intro i
    have ha := (retainedChartAt (hm (v i)) (physX i).2.1 (physX i).2.2.1).1
    rw [eqX i] at ha
    exact ha.continuousAt.comp (hX i)
  obtain ⟨b, hb0, hxb⟩ := retainedCommonBall X
    (fun i => {x | (p (v i),x) ∈ (F (v i)).pointParent}) hX (by
      intro i
      have hc : Continuous (fun x : MPt => (p (v i),x)) := continuous_const.prodMk continuous_id
      exact ((F (v i)).pointParent_open.preimage hc).mem_nhds (hY _ _ (hXY i)).1)
  obtain ⟨c,hc0,hzc⟩ := retainedCommonBall Z (fun i => Metric.ball (0 : Point) (δ (v i)))
    hZ (fun i => Metric.isOpen_ball.mem_nhds (hvertex i).2)
  obtain ⟨e,he0,hpe⟩ := retainedCommonBall (fun i : Fin n => X i.castSucc) P
    (fun i => hX i.castSucc) he
  let ε := min b (min c e)
  have h1 : ε ≤ b := min_le_left _ _
  have h2 : ε ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : ε ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, lt_min hb0 (lt_min hc0 he0), ?_⟩
  intro z hz
  exact ⟨fun i => ⟨fun _ hx => hxb z (Metric.ball_subset_ball h1 hz) i
      (Metric.ball_subset_ball h1 hx),
    (Metric.ball_subset_ball h2).trans (hzc z (Metric.ball_subset_ball h2 hz) i)⟩,
    fun i => (Metric.ball_subset_ball h3).trans (hpe z (Metric.ball_subset_ball h3 hz) i)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
