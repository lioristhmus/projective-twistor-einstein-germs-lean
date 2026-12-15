module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_relative_entry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_family_root_sheaf_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_generated_family_slit_action_v1
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-- Bound the pair of derivatives below on the entire unit sphere and
then restrict to the kernel. This accommodates varying kernels and
empty labelled cores without choosing any local kernel vectors. -/
private theorem compact_vertical_bound {I X E F : Type}
    [Fintype I] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : I → Set X) (Y : I → X → E →L[ℂ] F) (T : I → X → E →L[ℂ] ℂ)
    (hK : ∀ i, IsCompact (K i))
    (hY : ∀ i, ContinuousOn (Y i) (K i)) (hT : ∀ i, ContinuousOn (T i) (K i))
    (hne : ∀ i p, p ∈ K i → ∀ v, Y i p v = 0 → v ≠ 0 → T i p v ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ i p, p ∈ K i → ∀ v, ‖v‖ = 1 → Y i p v = 0 → m ≤ ‖T i p v‖ := by
  have hi (i : I) : ∃ m : ℝ, 0 < m ∧
      ∀ p ∈ K i, ∀ v, ‖v‖ = 1 → Y i p v = 0 → m ≤ ‖T i p v‖ := by
    let S := K i ×ˢ Metric.sphere (0 : E) 1
    let f := fun z : X × E => ‖Y i z.1 z.2‖ + ‖T i z.1 z.2‖
    have hs : IsCompact S := (hK i).prod (isCompact_sphere _ _)
    have hy : ContinuousOn (fun z : X × E => Y i z.1) S :=
      (hY i).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have ht : ContinuousOn (fun z : X × E => T i z.1) S :=
      (hT i).comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hf : ContinuousOn f S :=
      (hy.clm_apply continuous_snd.continuousOn).norm.add
        (ht.clm_apply continuous_snd.continuousOn).norm
    have hmem (p : X) (hp : p ∈ K i) (v : E) (hv : ‖v‖ = 1) : (p,v) ∈ S :=
      ⟨hp, by simpa [Metric.mem_sphere] using hv⟩
    rcases S.eq_empty_or_nonempty with he | hn
    · refine ⟨1,zero_lt_one,fun p hp v hv _ => ?_⟩
      have h := hmem p hp v hv
      rw [he] at h
      exact False.elim h
    obtain ⟨z,hz,hmin⟩ := hs.exists_isMinOn hn hf
    have hu : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
    have hnz : z.2 ≠ 0 := fun h => one_ne_zero (hu.symm.trans (by rw [h,norm_zero]))
    refine ⟨f z, ?_, fun p hp v hv he => ?_⟩
    · by_cases he : Y i z.1 z.2 = 0
      · exact add_pos_of_nonneg_of_pos (norm_nonneg _)
          (norm_pos_iff.mpr (hne i z.1 hz.1 z.2 he hnz))
      · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr he) (norm_nonneg _)
    · simpa [f,he] using hmin (hmem p hp v hv)
  have hfin (s : Finset I) : ∃ m : ℝ, 0 < m ∧
      ∀ i ∈ s, ∀ p ∈ K i, ∀ v, ‖v‖ = 1 → Y i p v = 0 → m ≤ ‖T i p v‖ := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | insert i s _ ih =>
      obtain ⟨m,hm,hm'⟩ := ih
      obtain ⟨b,hb,hb'⟩ := hi i
      refine ⟨min b m,lt_min hb hm,?_⟩
      intro j hj p hp v hv he
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact (min_le_left _ _).trans (hb' p hp v hv he)
      · exact (min_le_right _ _).trans (hm' j hs p hp v hv he)
  obtain ⟨m,hm,hm'⟩ := hfin Finset.univ
  exact ⟨m,hm,fun i => hm' i (Finset.mem_univ i)⟩

private abbrev AngularSite (k : ℕ) := H1PassivePointV1 k × H3ModQ
private abbrev FibreSite := MPt × (ℂ × ℂ)
private def evalSite {k : ℕ} (p : AngularSite k) : H1PassivePointV1 k × (ℂ × ℂ) :=
  (p.1,(p.2 0,p.2 1))

private lemma evalSite_an {k : ℕ} (p : AngularSite k) : AnalyticAt ℂ evalSite p := by
  have h (i : Fin 2) : AnalyticAt ℂ (fun u : AngularSite k => u.2 i) p :=
    ((ContinuousLinearMap.proj i : H3ModQ →L[ℂ] ℂ).analyticAt _).comp analyticAt_snd
  exact analyticAt_fst.prod ((h 0).prod (h 1))

/-- A jointly analytic local formula identifying each individual fibre
germ along the core suffices for continuity of the fibre differential. -/
private lemma continuous_fibre_deriv {k : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F]
    (K : Set (AngularSite k)) (f : AngularSite k → FibreSite → F)
    (h : ∀ p ∈ K, ∃ g : H1PassivePointV1 k × (ℂ × ℂ) → F,
        AnalyticAt ℂ g (evalSite p) ∧
        ∀ᶠ u in 𝓝[K] p, f u =ᶠ[𝓝 (u.1.2,(u.2 0,u.2 1))] (fun z => g ((u.1.1,z.1),z.2))) :
    ContinuousOn (fun p => fderiv ℂ (f p) (p.1.2,(p.2 0,p.2 1))) K := by
  intro p hp
  obtain ⟨g,hg,hgerm⟩ := h p hp
  let L := ((0 : FibreSite →L[ℂ] H1PassiveParameterV1 k).prod
    (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).prod (ContinuousLinearMap.snd ℂ MPt (ℂ × ℂ))
  have he := (evalSite_an p).continuousAt
  have hc : ContinuousAt (fun u : AngularSite k => (fderiv ℂ g (evalSite u)).comp L) p :=
    (hg.fderiv.continuousAt.comp he).clm_comp continuousAt_const
  refine hc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
  have hn : ∀ᶠ u in 𝓝[K] p, AnalyticAt ℂ g (evalSite u) :=
    (he.eventually hg.eventually_analyticAt).filter_mono nhdsWithin_le_nhds
  filter_upwards [hgerm,hn] with u hu hgu
  have hl : HasFDerivAt (fun z : FibreSite => ((u.1.1,z.1),z.2)) L (u.1.2,(u.2 0,u.2 1)) :=
    ((hasFDerivAt_const u.1.1 _).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have ha := hgu.differentiableAt.hasFDerivAt.comp
    (f := fun z : FibreSite => ((u.1.1,z.1),z.2)) (u.1.2,(u.2 0,u.2 1)) hl
  exact (hu.fderiv_eq (𝕜 := ℂ)).trans ha.fderiv

theorem S_h_1_generated_relative_entry_v1_v1
    (hSheaf : T_h_1_generated_family_root_sheaf_v1)
    (hAtlas : T_h_1_generated_family_slit_action_v1) :
    T_h_1_generated_relative_entry_v1 := by
  intro k ι V E U C _ _ _ _ _ a Tin R D L O ha hD hR hRT Ω K₀ sites A
    hL hFibre hOpt param P K σ hParam hParamSub hParamK hP hPsub hSites
    hPatch hK hCore hWhole hLocal hChart hTrans torsorParent hTo hTa hTc hTv hTn n opParent hOp
  have hObj (s : H1PassivePointV1 k) (hs : s ∈ P) :
      IsIndependentOperatorObjectV2 (L s.1.1 s.1.2) (A s) :=
    hFibre s.1 (hParamSub (hPsub hs).1)
  have hStd (s : H1PassivePointV1 k) (hs : s ∈ P) :
      OpIsLocallyStandardModuleAtV2 (A s) s.2 := (hLocal s hs).2.2.2.2.2.1
  have hLaw (s : H1PassivePointV1 k) (hs : s ∈ P) :
      h4HasOrder0SymbolLawAt (A s) s.2 := (hLocal s hs).2.2.2.2.2.2.1
  let M (i : ι) := {p : AngularSite k | p.1 ∈ P ∧
    ((p.2 0,p.2 1),(1 : ℂ)) ∈ (A p.1).modDom p.1.2 i}
  let W (i : ι) := {u : H1PassivePointV1 k × (ℂ × ℂ) | u.1 ∈ P ∧
    AtlasInChart (A u.1).OY ((A u.1).Q u.1.2 (σ i).1 (σ i).2 u.2) i}
  have hW (i : ι) : IsOpen (W i) := (hChart i).1
  have hEq (i : ι) : M i = evalSite ⁻¹' W i := by
    ext p
    change (p.1 ∈ P ∧ ((p.2 0,p.2 1),(1 : ℂ)) ∈ (A p.1).modDom p.1.2 i) ↔
      (p.1 ∈ P ∧ AtlasInChart (A p.1).OY ((A p.1).Q p.1.2 (σ i).1 (σ i).2 (p.2 0,p.2 1)) i)
    by_cases hp : p.1 ∈ P
    · rw [(hStd p.1 hp).2.1 i _ 1,hPatch p.1 hp i]
      simp only [ne_eq,one_ne_zero,not_false_eq_true,true_and]
    · simp [hp]
  have hOpen (i : ι) : IsOpen (M i) := by
    rw [hEq]
    exact (hW i).preimage (continuous_iff_continuousAt.mpr fun p => (evalSite_an p).continuousAt)
  have hKM (i : ι) : K i ⊆ M i := fun p hp =>
    ⟨hSites (hCore i p hp).1,(hCore i p hp).2⟩
  have hKW (i : ι) (p : AngularSite k) (hp : p ∈ K i) : evalSite p ∈ W i := by
    have hm := hKM i hp
    rw [hEq] at hm
    exact hm
  obtain ⟨p₀,hp₀⟩ := ha.2.2.1
  have hs₀ : ((p₀,0),0) ∈ sites :=
    ⟨⟨hp₀,Metric.mem_closedBall_self (zero_le_one.trans hR)⟩,rfl⟩
  obtain ⟨i₀,_⟩ := hWhole _ hs₀ false false (0,0)
  obtain ⟨χ,hSym,_⟩ := hSheaf i₀ P A Prod.snd K hP hK
    (fun i => by change K i ⊆ interior (M i); rw [(hOpen i).interior_eq]; exact hKM i)
    (fun s hs => ⟨⟨_,hObj s hs⟩,hLocal s hs⟩)
  let y (i : ι) (p : AngularSite k) :=
    let B := A p.1
    let τ := B.modPatch i
    atlasCoord B.phiY (B.Q p.1.2 τ.1 τ.2 (p.2 0,p.2 1)) i
  let Y (i : ι) (u : H1PassivePointV1 k × (ℂ × ℂ)) :=
    atlasCoord (A u.1).phiY ((A u.1).Q u.1.2 (σ i).1 (σ i).2 u.2) i
  have hY (i : ι) : AnalyticOnNhd ℂ (Y i) (W i) := (hChart i).2.1
  have hy (i : ι) (p : AngularSite k) (hp : p.1 ∈ P)
      (hm : ((p.2 0,p.2 1),(1 : ℂ)) ∈ (A p.1).modDom p.1.2 i) :
      AnalyticAt ℂ (y i) p := by
    have hw : evalSite p ∈ W i := by
      change p ∈ evalSite ⁻¹' W i
      rw [← hEq]
      exact ⟨hp,hm⟩
    have hcomp := (hY i _ hw).comp (evalSite_an p)
    refine hcomp.congr ?_
    filter_upwards [(hOpen i).mem_nhds (show p ∈ M i from ⟨hp,hm⟩)] with u hu
    simp only [Function.comp_apply,y,Y,evalSite,hPatch u.1 hu.1 i]
  obtain ⟨α,finite,B,K',g,hX,hC,hCA,hCover,hSt,hg,hJ,hN,_,hM,_,_,_,hCoord⟩ :=
    hAtlas χ hSym hLaw hy
  let := finite
  let yf (i : ι) (p : AngularSite k) (z : FibreSite) :=
    atlasCoord (A p.1).phiY ((A p.1).Q z.1 (σ i).1 (σ i).2 z.2) i
  let tf (i : ι) (p : AngularSite k) (z : FibreSite) :=
    (A p.1).tau z.1 (σ i).1 (σ i).2 z.2 i
  let dY (i : ι) (p : AngularSite k) := fderiv ℂ (yf i p) (p.1.2,(p.2 0,p.2 1))
  let dT (i : ι) (p : AngularSite k) := fderiv ℂ (tf i p) (p.1.2,(p.2 0,p.2 1))
  have hDY (i : ι) : ContinuousOn (dY i) (K i) := by
    refine continuous_fibre_deriv (K i) (yf i) (fun p hp => ⟨Y i,hY i _ (hKW i p hp),?_⟩)
    exact Eventually.of_forall fun _ => EventuallyEq.rfl
  have hDT (i : ι) : ContinuousOn (dT i) (K i) :=
    continuous_fibre_deriv (K i) (tf i) (hChart i).2.2.1
  have hv (i : ι) (p : AngularSite k) (hp : p ∈ K i) (v : FibreSite) :
      dY i p v = 0 → v ≠ 0 → dT i p v ≠ 0 := by
    have hcal : IsCalibratedAffineObject (L p.1.1.1 p.1.1.2) (opToCalibratedAffine (A p.1)) :=
      (hObj p.1 (hKM i hp).1).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hsky := hcal.2.2.2.2.1.self_of_nhds
    have hchart : AtlasInChart (A p.1).OY
        ((A p.1).Q p.1.2 (σ i).1 (σ i).2 (p.2 0,p.2 1)) i := (hKW i p hp).2
    have hz : p.1.2 = 0 := (hCore i p hp).1.2
    dsimp only [dY,dT]
    rw [hz] at hchart ⊢
    exact hsky.2.2.2.2 (σ i).1 (σ i).2 (p.2 0,p.2 1) i hchart v.1 v.2
  obtain ⟨m,hm,hbound⟩ := compact_vertical_bound K dY dT hK hDY hDT hv
  have hskyJoint (c : α) : AnalyticOnNhd ℂ (fun p : AngularSite k =>
      (A p.1).skyFrame p.1.2 (B.index c) (p.2 0,p.2 1)) (B.X c ×ˢ B.V c) := by
    rintro ⟨s,q⟩ ⟨hs,hq⟩
    obtain ⟨Z,hZ⟩ := B.lift c s hs
    have hη : (![q 0,q 1] : H3ModQ) = q := by ext j; fin_cases j <;> rfl
    have hz : ((q 0,q 1),(1 : ℂ)) ∈ h1SymbolCone (B.V c) :=
      ⟨by change (![q 0,q 1] : H3ModQ) ∈ B.V c; rw [hη]; exact hq, one_ne_zero⟩
    have hw : evalSite (s,q) ∈ W (B.index c) := by
      change (s,q) ∈ evalSite ⁻¹' W (B.index c)
      rw [← hEq]
      exact ⟨hX c hs,hZ.2.2.2.2.2.1 hz⟩
    have han := (hChart (B.index c)).2.2.2 (evalSite (s,q)) hw
    exact han.comp (evalSite_an (s,q))
  let H : H1BoundedIndependentFamilyV2 (α := α) (β := Fin n) a Tin R D L O sites := {
    parameter_open := ha.1
    parameter_compact := ha.2.1
    parameter_nonempty := ha.2.2.1
    parameter_retained := ha.2.2.2.1
    amplitude_lower := hR
    amplitude_upper := hRT
    diagram := hD
    label_an := hL
    fibre := hFibre
    optical_mark_an := hOpt
    pointParent := P
    pointParent_open := hP
    pointParent_subset := fun _ hs => ⟨hParamSub (hPsub hs).1,mem_univ _⟩
    pointCore := sites
    pointCore_compact := (ha.2.1.prod (isCompact_closedBall _ _)).prod isCompact_singleton
    pointCore_subset := hSites
    pointCore_sites := Subset.rfl
    pointCore_center := fun _ hs => ⟨hs,rfl⟩
    pointCore_params := by
      ext s
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hx.1
      · exact fun hs => ⟨(s,0),⟨hs,rfl⟩,rfl⟩
    labelledCore := K
    labelledCore_compact := hK
    labelledCore_actual := hCore
    incidence_margin := by
      refine ⟨m,hm,?_⟩
      intro i p hp Q x q τ
      change ∀ v : FibreSite, ‖v‖ = 1 →
        fderiv ℂ (fun z : FibreSite => atlasCoord (A p.1).phiY
          ((A p.1).Q z.1 ((A p.1).modPatch i).1 ((A p.1).modPatch i).2 z.2) i) (x,q) v = 0 →
        m ≤ ‖fderiv ℂ (fun z : FibreSite => (A p.1).tau z.1
          ((A p.1).modPatch i).1 ((A p.1).modPatch i).2 z.2 i) (x,q) v‖
      rw [hPatch p.1 (hKM i hp).1 i]
      exact hbound i p hp
    whole_sky := by
      intro s hs l r q
      obtain ⟨i,v,hv',hkv⟩ := hWhole s hs l r q
      refine ⟨i,v,?_,hkv⟩
      change P1P1Same l r q ((A s).modPatch i).1 ((A s).modPatch i).2 (v 0,v 1)
      rw [hPatch s (hSites hs) i]
      exact hv'
    rootAtlas := B
    rootParent_inside := hX
    rootCore := K'
    rootCore_compact := hC
    rootCore_actual := hCA
    rootCore_covers := hCover
    locally_standard := hStd
    atlas_standard := hSt
    localGenerator := g
    localGenerator_actual := hg
    localGenerator_joint := hJ
    localGenerator_nonzero := hN
    flat_transition_joint := χ.flat_transition_joint
    coneVector_joint := χ.coneFrame_analytic
    coneVector_margins := by
      refine ⟨1,1,zero_lt_one,le_rfl,?_⟩
      intro s hs
      change 1 ≤ ‖(A s).coneFrame s.2‖ ∧ ‖(A s).coneFrame s.2‖ ≤ 1
      simp [(hLocal s (hSites hs)).2.2.1]
    skyFrame_joint := hskyJoint
    root_margins := hM
    opParent := opParent
    overlap_cover := hOp }
  let H' : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := Fin n) a Tin R D L O sites := {
    base := H
    param := param
    param_open := hParam
    param_subset := hParamSub
    param_retained := hParamK
    skyParent := P
    skyParent_open := hP
    skyParent_core := hSites
    skyParent_subset := fun _ hs => ⟨hs,hPsub hs⟩
    sky_at := fun s hs => (hLocal s hs).1
    transition_an := hTrans
    torsorParent := torsorParent
    torsorParent_open := hTo
    torsorParent_actual := hTa
    torsorParent_conic := hTc
    torsorParent_covers := hTv
    torsor_neg1_an := hTn
    coord_action_an := fun c j => (hCoord c j).1
    modPatch_locally_constant := by
      intro c s hs
      have hp := hX c hs
      filter_upwards [hP.mem_nhds hp] with u hu
      exact (hPatch u hu (B.index c)).trans (hPatch s hp (B.index c)).symm }
  exact ⟨α,finite,H',rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
