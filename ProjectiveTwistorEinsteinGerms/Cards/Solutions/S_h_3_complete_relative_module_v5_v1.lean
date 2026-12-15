module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_supplied_family_readout_v5

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_relative_module_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_slit_moving_point_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_initial_at_every_parameter_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_initial_family_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_point_pullback_v5

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_whole_sky_neighbourhood_v5

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_single_sky_module_extension_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_homogeneous_origin_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_joint_chart_coherence_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix

private lemma onePositiveRadius {X : Type} (s : Finset X) {ε lo hi : ℝ}
    {Q : Prop} {P : ℝ → ℝ → ℝ → X → Prop}
    (he : 0 < ε) (hl : 0 < lo) (hu : lo ≤ hi) (hq : Q)
    (h : ∀ t ∈ s, ∀ᶠ η in 𝓝[>] (0 : ℝ), P η lo hi t) :
    ∃ η lo hi : ℝ, 0 < ε ∧ 0 < η ∧ η ≤ ε ∧ 0 < lo ∧ lo ≤ hi ∧ Q ∧
      ∀ t ∈ s, P η lo hi t := by
  have hx : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t : ↥s, P η lo hi t :=
    eventually_all.mpr fun t => h t t.property
  have hp : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have hq' : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)
  obtain ⟨η,hη,hu',hp'⟩ := (hp.and (hq'.and hx)).exists
  exact ⟨η,lo,hi,he,hη,hu'.le,hl,hu,hq,fun t ht => hp' ⟨t,ht⟩⟩

private lemma smallOriginImage {B : Type} [NormedAddCommGroup B]
    {D : Set B} (hD : IsCompact D) {δ : ℝ} (hδ : 0 < δ)
    {F : B × MPt → MPt} (hF : ∀ b ∈ D, ContinuousAt F (b,0) ∧ F (b,0) = 0) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ b ∈ D, ∀ x ∈ ball (0 : MPt) η, dist (F (b,x)) 0 < δ := by
  have hsub : D ×ˢ ({0} : Set MPt) ⊆ interior (F ⁻¹' ball (0 : MPt) δ) := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    change x = 0 at hx
    subst x
    obtain ⟨ha,he⟩ := hF b hb
    apply mem_interior_iff_mem_nhds.mpr
    exact ha.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [he];exact mem_ball_self hδ))
  obtain ⟨V,W,_,hw,hv,hz,hc⟩ := generalized_tube_lemma hD isCompact_singleton isOpen_interior hsub
  obtain ⟨r,hr,hrw⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hz (mem_singleton (0 : MPt))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with η hη b hb x hx
  have hh : (b,x) ∈ F ⁻¹' ball (0 : MPt) δ :=
    interior_subset (hc (show (b,x) ∈ V ×ˢ W from ⟨hv hb, hrw (ball_subset_ball hη.le hx)⟩))
  exact hh

private theorem commonWindow (pull : T_h_1_slit_moving_point_pullback_v1)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {k N m : ℕ} {γ : Type} [Fintype γ] {a₀ : GenerationInput k} {Tin : ℝ}
    {Δ : ConditionedDiagramData k Empty Empty Empty Empty}
    {Y : GenerationParam k → ℂ → IndependentOperatorTuple (Fin N)}
    {sites : Set (H1PassivePointV1 k)} {f : GenerationParam k → ℂ → ℂ}
    (H : H1BoundedIndependentFamilyRelativeV2 (α := γ) (β := Fin m)
      a₀ Tin 1 Δ f Y sites)
    (e : GenerationParam k ≃L[ℂ] B) (U : Set B) (ε : ℝ) (F : B × MPt → MPt)
    (hU : IsOpen U)
    (hA : AnalyticOnNhd ℂ F (U ×ˢ ball (0 : MPt) ε))
    (hmap : ∀ p ∈ U ×ˢ ball (0 : MPt) ε, ((e.symm p.1,(1 : ℂ)),F p) ∈ H.skyParent) :
    let Z := fun b => Y (e.symm b) 1
    let ξ := fun p : B × MPt => ((e.symm p.1,(1 : ℂ)),F p)
    ∃ S : Set (B × MPt),
      IsOpen S ∧ S = U ×ˢ ball (0 : MPt) ε ∧
      MapsTo ξ S H.skyParent ∧
      (∀ p ∈ S, OpIsLocallyStandardModuleAtV2 (Z p.1) (F p)) ∧
      AnalyticOnNhd ℂ (fun p => (Z p.1).coneFrame (F p)) S ∧
      ∃ R : H1SlitProjectiveCalibrationAtlasV1 (α := γ)
          (fun p : B × MPt => Z p.1) F (fun p i q => p ∈ S ∧ (ξ p,q) ∈ H.base.labelledCore i),
        R.flat = H.base.rootAtlas.flat ∘ ξ ∧
        ∀ c, R.index c = H.base.rootAtlas.index c ∧
          R.X c = S ∩ ξ ⁻¹' H.base.rootAtlas.X c ∧ R.V c = H.base.rootAtlas.V c ∧
          (∀ p, R.standard c p = H.base.rootAtlas.standard c (ξ p)) ∧
          (∀ p q, (R.line c).frame.line (p,q) = (H.base.rootAtlas.line c).frame.line (ξ p,q)) ∧
          (∀ p q, (R.line c).frame.relativeSquare (p,q) =
            (H.base.rootAtlas.line c).frame.relativeSquare (ξ p,q)) ∧
          (∀ p, (R.line c).frame.baseFrame p = (H.base.rootAtlas.line c).frame.baseFrame (ξ p)) ∧
          (∀ p ∈ R.X c, ∀ q ∈ R.V c,
            opModPrincipal 0 (R.standard c p (H.base.localGenerator c (ξ p))) (q 0,q 1) 1 ≠ 0) ∧
          h4JointModuleFamilyV1 (R.X c) (R.V c) 0
            (fun p => R.standard c p (H.base.localGenerator c (ξ p))) ∧
          AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
            (Z p.1.1).skyFrame (F p.1) (R.index c) (p.2 0,p.2 1)) (R.X c ×ˢ R.V c) ∧
          ∀ j : Fin 5, AnalyticOnNhd ℂ (fun p : (B × MPt) × H3ModQ =>
            h1CoordSymbolActionReadV2 H.base c j (ξ p.1,p.2)) (R.X c ×ˢ R.V c) := by
  intro Z ξ
  let T := U ×ˢ ball (0 : MPt) ε
  let S := T ∩ ξ ⁻¹' H.skyParent
  have hξ : AnalyticOnNhd ℂ ξ T := fun _ hp =>
    (((e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst).prod
      analyticAt_const).prod (hA _ hp)
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hp =>
    inter_mem ((hU.prod isOpen_ball).mem_nhds hp.1)
      ((hξ _ hp.1).continuousAt.preimage_mem_nhds (H.skyParent_open.mem_nhds hp.2))
  obtain ⟨R,hi,hX,hV,ht,hflat,hl,hs,hb,_⟩ :=
    pull H.base.rootAtlas S ξ hS (fun _ hp => hξ _ hp.1)
  refine ⟨S,hS,Set.Subset.antisymm (fun _ hp => hp.1) (fun _ hp => ⟨hp,hmap _ hp⟩),
    fun _ hp => hp.2,?_,?_,R,hflat,?_⟩
  · exact fun p hp => H.base.locally_standard _ (H.skyParent_subset hp.2).1
  · exact fun p hp => (H.base.coneVector_joint (ξ p) (H.skyParent_subset hp.2).1).comp
      (f := ξ) (x := p) (hξ _ hp.1)
  intro c
  refine ⟨hi c,hX c,hV c,fun p => congrFun (congrFun ht c) p,hl c,hs c,hb c,?_⟩
  rw [hi c,hV c,hX c,ht]
  have ax {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (p : (B × MPt) × E) (hp : p.1 ∈ S) :
      AnalyticAt ℂ (fun t : (B × MPt) × E => (ξ t.1,t.2)) p :=
    ((hξ p.1 hp.1).comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨hlocal,han,hgeo⟩ := H.base.localGenerator_joint c
  refine ⟨fun p hp q hq => H.base.localGenerator_nonzero c (ξ p) hp.2 q hq,
    ⟨fun p hp => hlocal (ξ p) hp.2,?_,?_⟩,?_,?_⟩
  · intro r p hp
    exact (han r (ξ p.1,p.2) ⟨hp.1.2,hp.2⟩).comp
      (f := fun t => (ξ t.1,t.2)) (x := p) (ax p hp.1.1)
  · intro K W hk hks hw hws
    have hki := hk.image_of_continuousOn
      (show ContinuousOn ξ K from fun p hp => (hξ p (hks hp).1.1).continuousAt.continuousWithinAt)
    obtain ⟨M,A,hM,hA',hbound⟩ := hgeo (ξ '' K) W hki
      (image_subset_iff.mpr fun _ hp => (hks hp).2) hw hws
    exact ⟨M,A,hM,hA',fun p hp => hbound (ξ p) (mem_image_of_mem _ hp)⟩
  · intro p hp
    exact (H.base.skyFrame_joint c (ξ p.1,p.2) ⟨hp.1.2,hp.2⟩).comp
      (f := fun t => (ξ t.1,t.2)) (x := p) (ax p hp.1.1)
  · intro j p hp
    exact (H.coord_action_an c j (ξ p.1,p.2) ⟨hp.1.2,hp.2⟩).comp
      (f := fun t => (ξ t.1,t.2)) (x := p) (ax p hp.1.1)

theorem S_h_3_complete_relative_module_v5_v1
    (single : T_h_3_single_sky_module_extension_v4)
    (coords : T_h_3_relative_homogeneous_origin_v5)
    (origin : T_h_3_initial_at_every_parameter_v5)
    (family : T_h_3_relative_initial_family_v5)
    (pull : T_h_3_relative_point_pullback_v5)
    (whole : T_h_3_whole_sky_neighbourhood_v5)
    (joint : T_h_1_slit_moving_point_pullback_v1)
    (reads : T_h_3_supplied_family_readout_v5)
    (agree : T_h_3_joint_chart_coherence_v5) :
    T_h_3_complete_relative_module_v5 := by
  classical
  intro P src pick unit ret Extension
  have complete : ∀ {B ι : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
      (Ω K : Set B) (V : Set (B × MPt)) (L : B → ℂ)
      (O : B → IndependentOperatorTuple ι) (Qh : H1SkyHomogeneousPtV1 B → ι × (Fin 5 → ℂ)),
      H1RelativeContactSkyCoordinatesV1 Ω V (fun b => opToCalibratedAffine (O b)) Qh →
      K.Nonempty → IsCompact K → (∀ b ∈ K, (b,(0 : MPt)) ∈ V) →
      (∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (O b))) →
      ∀ marks : Set B, (∀ b ∈ Ω, b ∈ marks → H3OriginAlgebraV4 (L b) (O b)) →
      Extension Ω K V L O marks := by
    intro B ι _ _ _ Ω K V L O Qh hq hne hw hV hc marks active
    dsimp only [Extension]
    obtain ⟨k,e,W,r,g₀,a,hW,hKW,hWc,hWΩ,hr,hwr,hg₀,h0,ha,he,hL,hRec,
      ha',u,v,W',Tin,d,N,m,γ,fin,Δ,Y,hT,hd,hW',hA',hΔ,H,hsep,hcore,hsky,
      hloc,ρ,g₁,hρ,hg₁,h1,s₀,U,ε,hε,hcov,hchart⟩ :=
      family src (fun y hy => unit y hy) ret Ω K V L O Qh hq hne hw hV hc
    let _ := fin
    obtain ⟨δ,lo,hi,hδ,hlo,hhi,htube⟩ := whole H
    refine ⟨k,e,W,r,g₀,a,hW,hKW,hWc,hWΩ,hr,hwr,hg₀,h0,ha,he,hL,hRec,
      ha',u,v,W',Tin,d,N,m,γ,fin,Δ,Y,hT,hd,hW',hA',hΔ,H,hsep,hcore,hsky,
      hloc,ρ,g₁,hρ,hg₁,h1,s₀,U,ε,?_⟩
    refine onePositiveRadius s₀ hε hlo hhi hcov ?_
    intro t ht
    obtain ⟨hU,htU,hUc,hUW,F,G,hFG,_,hb⟩ := hchart t ht
    have hf : ∀ b ∈ closure (U t), ContinuousAt F (b,0) ∧ F (b,0) = 0 :=
      fun b hb' => ⟨(hFG (b,0) ⟨hb',mem_closedBall_self hε.le⟩).1.continuousAt,(hb b hb').1.2.1⟩
    filter_upwards [smallOriginImage hUc (lt_min hδ hd) hf,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with η hη hηε
    refine ⟨hU,htU,hUc,hUW,F,G,hFG,?_,?_,?_,?_⟩
    · refine agree W L g₀ g₁ ?_ (U t) ε F G hU (fun _ h => hUW (subset_closure h)) hε
        (fun b hb' => (hb b (subset_closure hb')).1) ?_
      · intro b hb'
        exact ⟨(h0 b hb').2, (h1 b hb').2.2.1, (h1 b hb').2.2.2.1,
          (h1 b hb').2.2.2.2.1⟩
      · intro y hy
        obtain ⟨hf,hg,hgf,hfg,_⟩ := hFG y ⟨subset_closure hy.1,ball_subset_closedBall hy.2⟩
        exact ⟨hf,hg,hgf,hfg⟩
    · intro b hb' x hx
      have hm : e.symm b ∈ a.retained := by
        rw [he]
        exact (show e (e.symm b) ∈ closure W by
          rw [ContinuousLinearEquiv.apply_symm_apply]
          exact subset_closure (hUW hb'))
      have hpt := H.base.pointCore_center (e.symm b,1)
        ⟨hm,mem_closedBall_zero_iff.mpr (norm_one (α := ℂ)).le⟩
      apply htube _ hpt ((e.symm b,1),F (b,x))
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact lt_of_lt_of_le (hη b hb' x hx) (min_le_left _ _)
    · refine commonWindow joint H e (U t) η F hU ?_ ?_
      · intro p hp
        exact (hFG p ⟨subset_closure hp.1,ball_subset_closedBall (ball_subset_ball hηε.le hp.2)⟩).1
      · rintro ⟨b,x⟩ ⟨hb',hx⟩
        have hm : e.symm b ∈ a.retained := by
          rw [he]
          exact (show e (e.symm b) ∈ closure W by
            rw [ContinuousLinearEquiv.apply_symm_apply]
            exact subset_closure (hUW (subset_closure hb')))
        rw [hsky]
        exact ⟨⟨hW' hm,mem_ball_zero_iff.mpr ((norm_one (α := ℂ)).trans_lt hT)⟩,
          lt_of_lt_of_le (hη b (subset_closure hb') x hx) (min_le_right _ _)⟩
    intro b hbt
    have hbW := hUW hbt
    have hbΩ := hWΩ (subset_closure hbW)
    obtain ⟨hiso,h,g,R,hRoot,hh,hg',hF,hG,hgf,hfg,Ct,hn,hflat,hidx,hft,hcomp⟩ := hb b hbt
    exact ⟨hiso,h,g,R,hRoot,hh,hg',hF,hG,hgf,hfg,
      pull (L b) (O b) (Y (e.symm b) 1) h g (fun x => F (b,x)) (hc b hbΩ)
        (h1 b hbW).1 hh hg' hF hgf, Ct,hn,hflat,hidx,hft, fun hm => hcomp (active b hbΩ hm)⟩
  refine ⟨reads, @complete, ?_, ?_⟩
  · intro B ι _ _ _ s A hA
    obtain ⟨Q,hg,hclass,_⟩ := single s A hA
    refine ⟨Q,hg,hclass,?_⟩
    intro Ω L C τ c hop hz hΩ hS hcal hshift hτ hc J O₀ h0
    have hQ : Q (0,0) = s.central.sky := hg.1
    have he : h4ReindexPointV1 J (fun _ => 0) = A.central := by
      simp only [J,h4ReindexPointV1,H3InitialSimpleV4.along,H3InitialSimpleV4.central,
        Function.comp_def,hQ,hτ,hc]
    have corig : H3OriginAlgebraV4 (L 0) O₀ := by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,hM,_⟩ := hA
      have hm : OpIsLocallyStandardModuleAtV2 O₀ 0 := by
        change OpIsLocallyStandardModuleAtV2 (h4ReindexPointV1 J (fun _ => 0)) 0
        rw [he]
        exact hM
      refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,?_,h10,h11,h12,?_,hm,?_⟩
      · exact ⟨univ, univ_mem, isOpen_univ, fun x _ a d z => h9 (Q (0,x) a d z)⟩
      · rw [h0]
        exact hcal 0 hz
      · exact Eventually.of_forall fun _ _ _ _ => Iff.rfl
    -- Place the given affine family in the ambient type without constraining
    -- any extra module away from the marked parameter.
    let F := fun b : B => if b = 0 then O₀ else
      { O₀ with
        UY := (C b).U, OY := (C b).O, phiY := (C b).phi, alphaY := (C b).alpha
        cY := (C b).c, Q := (C b).Q, u1Shift := (C b).a, tau := (C b).tau
        e0 := (C b).e0, beta0 := (C b).beta0 }
    have hF : ∀ b, opToCalibratedAffine (F b) = C b := by
      intro b
      by_cases hb : b = 0
      · subst b
        simpa [F] using h0
      · simp only [F, ite_eq_right hb, opToCalibratedAffine]
    refine ⟨he,corig,⟨F,by simp [F],hF⟩,?_⟩
    have copy : (fun b => opToCalibratedAffine (F b)) = C := funext hF
    have hcalF : ∀ b ∈ Ω, IsCalibratedAffineObject (L b) (opToCalibratedAffine (F b)) :=
      fun b hb => (hF b).symm ▸ hcal b hb
    have hh := coords s Q hg Ω L F hop hz hΩ
    obtain ⟨K,V,Qh,hK,hkc,hV,hrel⟩ := hh (by
      intro b hb
      have hu := hS b hb
      rw [← hF b] at hu
      exact hu) hcalF (by
        intro i j
        change AnalyticOnNhd ℂ (fun p : B × (Fin 5 → ℂ) =>
          (opToCalibratedAffine (F p.1)).a i j p.2) _
        simp only [hF]
        exact hshift i j)
    rw [copy] at hrel
    refine ⟨K,V,Qh,hK,hkc,hV,hrel,?_⟩
    intro O hO hC
    have hcO : (fun b => opToCalibratedAffine (O b)) = C := funext hC
    refine ⟨by rwa [hO], ?_⟩
    refine complete Ω K V L O Qh (by rwa [hcO]) ⟨0,mem_of_mem_nhds hK⟩ hkc hV ?_ {0} ?_
    · intro b hb
      rw [hC]
      exact hcal b hb
    · intro b _ hb
      obtain rfl : b = 0 := hb
      rwa [hO]
  · intro B ι _ _ _ s Q hg Ω L S A τ c lift hop hz ho hS hA hshift J O hc
    obtain ⟨hinit,K,V,Qh,hK,hw,hV,hq⟩ :=
      origin s Q hg Ω L S A τ c lift hop hz ho hS hA hshift hc
    exact ⟨hinit,K,V,Qh,hK,hw,hV,hq,
      complete Ω K V L O Qh hq ⟨0,mem_of_mem_nhds hK⟩ hw hV hc univ
        (fun b hb _ => (hinit b hb).2.2.1)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
