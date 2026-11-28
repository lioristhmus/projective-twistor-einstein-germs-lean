module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_north_gradient
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_marked_sky_angle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_north_center_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_north_graph_covector_apply
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

private def northSkyPoint (q : K5Dir) : P9Pt := ![0, 0, q 0, 0, q 1]

private def northHitForm (q : K5Dir) : P9Pt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) + q 0 • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
    q 1 • (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ)

private theorem northHitForm_apply (northGraphCovector_apply : T_6_3_north_graph_covector_apply) (q : K5Dir) (w : P9Pt) :
    northHitForm q w = northGraphCovector q (hitBase (true, true) w) := by
  rw [northGraphCovector_apply]
  simp [northHitForm, hitBase, p1Hat, p1Other]

private theorem northCovector_null (northGraphCovector_apply : T_6_3_north_graph_covector_apply) (q : K5Dir) :
    northGraphCovector q (nullDir (true, true) (-q 0, -q 1)) = 0 := by
  rw [northGraphCovector_apply]
  simp [nullDir, p1Spinor, p1Hat]
  ring

private theorem graphFlatReadout (f : K5Dir → ℂ) (q : K5Dir) :
    northHitForm q (generationFlatToPhysical (k5Jet1 f q)) = f q := by
  simp [northHitForm, generationFlatToPhysical, k5Jet1]
  ring

private theorem flatForwardDiff (z : P9Pt) : DifferentiableAt ℂ generationFlatToPhysical z := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> simp [generationFlatToPhysical] <;> fun_prop

private theorem graphPointDiff (f : MPt × K5Dir → ℂ) (q : K5Dir)
    (hf : AnalyticAt ℂ f (0, q)) :
    DifferentiableAt ℂ (fun x => k5Jet1 (fun q' => f (x, q')) q) 0 := by
  have hf0 : DifferentiableAt ℂ (fun x => f (x, q)) 0 :=
    DifferentiableAt.comp (g := f) (f := fun x : MPt => (x, q)) (0 : MPt)
      hf.differentiableAt (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q).differentiableAt
  have hg (j : Fin 2) : DifferentiableAt ℂ
      (fun x => fderiv ℂ (fun q' => f (x, q')) q (Pi.single j 1)) 0 := by
    let V : MPt × K5Dir := (0, Pi.single j 1)
    let H := fun p : MPt × K5Dir => fderiv ℂ f p V
    have hd : DifferentiableAt ℂ H (0, q) :=
      (((ContinuousLinearMap.apply ℂ ℂ V).analyticAt _).comp (f := fderiv ℂ f)
        hf.fderiv).differentiableAt
    have hr : DifferentiableAt ℂ (fun x => fderiv ℂ f (x, q) V) 0 :=
      DifferentiableAt.comp (g := H) (f := fun x : MPt => (x, q)) (0 : MPt)
        hd (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q).differentiableAt
    apply hr.congr_of_eventuallyEq
    have k : Tendsto (fun x : MPt => (x, q)) (𝓝 (0 : MPt)) (𝓝 (0, q)) :=
      (continuous_id.continuousAt.prodMk continuous_const.continuousAt).tendsto
    filter_upwards [k.eventually hf.eventually_analyticAt] with x hx
    have c := hx.differentiableAt.hasFDerivAt.comp q (hasFDerivAt_prodMk_right (𝕜 := ℂ) x q)
    simpa [V, Function.comp_def] using
      congrArg (fun L : K5Dir →L[ℂ] ℂ => L (Pi.single j 1)) c.fderiv
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · exact hf0.sub ((hg 0).const_mul (q 0))
  · exact hg 0
  · exact differentiableAt_const _
  · exact (hg 1).neg
  · exact differentiableAt_const _

private theorem normalizedBranchLocal (localBranch : T_4_2_sky_local)
    {ι : Type} (e : ι ≃ Bool × Bool) (i : ι)
    (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (ρ R K T : ℝ)
    (data : IsHitFlowData g F γ ρ R K T)
    (φ : ι → ι → P9Pt → P9Pt) (transitions : IsHitTransition F γ T R e φ)
    (x : MPt → MPt) (u : MPt → ℂ × ℂ)
    (X0 : x 0 = 0) (dx : ContinuousAt x 0) (du : ContinuousAt u 0)
    (h₁ : ‖(u 0).1‖ ≤ 1) (h₂ : ‖(u 0).2‖ ≤ 1) :
    (fun y => atlasCoord φ (skyFamily F γ T R e (x y) (e i).1 (e i).2 (u y)) i)
      =ᶠ[𝓝 0] fun y => (skyBranch F γ T R (x y) (e i) (u y)).1 := by
  have hR := data.1
  have hzero : ‖(0 : MPt)‖ < R / 5 := by simp; linarith
  have onBranch := (localBranch g F γ ρ R K T R T ι e φ data hR le_rfl data.2.1 le_rfl
    transitions 0 (e i).1 (e i).2 (u 0) hzero).2
  have paired := (dx.prodMk du).tendsto
  rw [X0] at paired
  have hc : skyChart (e i).1 (e i).2 (u 0) = e i := by
    simp [skyChart, p1Normal, h₁, h₂]
  filter_upwards [paired.eventually onBranch] with y hy
  simpa [AtlasSame, atlasCoord, hc] using hy.2.2.2.2

/-- In the four-evaluation coordinates, the normalized scalar graph has the
full flat spatial gradient at each north–north central direction of norm
at most one. The same physical inverse branch is specified on a germ. -/
private theorem centralStoredNorthGradient (centralMarkedSkyAngle : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_central_marked_sky_angle) (centralSkyBranchReadout : T_4_2_sky_branch → T_4_2_central_sky_branch_readout) (launchNorthCenterReadout : T_6_3_launch_north_center_readout) (northGraphCovector_apply : T_6_3_north_graph_covector_apply)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) normalized)
    (center : IsActualCentralStorage D Y normalized)
    (geom : IsStoredRayGeometry D Y normalized)
    (analytic : IsNorthStorageAnalytic D Y)
    (q : K5Dir) (hq : ‖q‖ ≤ 1)
    (small : ‖storedNorthOldAngle Y 0 q‖ < D.directionRadius)
    (sameInverse : IsActualNorthInverse P Y F γ R T q)
    (v : MPt) :
    fderiv ℂ (fun x => Y (.graph (false, false)) (x, q)) 0 v = northGraphCovector q v := by
  let e := P.physicalChart
  let i := storedNorthChart
  let c := e i
  let Φ := hitTransition F γ T R e
  let X := storedEval Y true
  let U := fun x => storedNorthOldAngle Y x q
  let w := fun x => storedNorthPhysicalPoint P Y F γ R T x q
  let graph := fun p : MPt × K5Dir => Y (.graph i) p
  let z := fun x : MPt => k5Jet1 (fun q' => graph (x, q')) q
  let M := storedMoser Y i false
  let J := storedMoser Y i true
  have c0 : c = (true, true) := present.2.2.2.1 i
  have readout := launchNorthCenterReadout P D Y normalized Λ g F γ A R T dom stored center q
    (hq.trans_lt dom.2.1) small
  obtain ⟨rpos, ang, _, _, tube, moserCore, _, pointCores, _, _, parents⟩ := dom
  have hq' := hq.trans_lt ang
  have zeroIn : (0 : MPt) ∈ Metric.ball 0 D.pointRadius := Metric.mem_ball_self rpos
  obtain ⟨Uₛ, Oₛ, φₛ, αₛ, cₛ, Qₛ, Gₛ, Hₛ, Iₛ, Yₛ, Tₛ⟩ := normalized
  obtain ⟨_, X0, _, dX, _, moser0, _⟩ := center
  change X 0 = 0 at X0
  change HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0 at dX
  have hUₛ : Uₛ = D.chart := geom.1
  obtain ⟨_, _, hStored⟩ := stored
  have hpoint (x : MPt) (hx : x ∈ Metric.ball (0 : MPt) D.pointRadius) :
      AtlasInChart (fun i j => hitOverlap F γ T R (e i) (e j))
        (skyFamily F γ T R e (X x) c.1 c.2 (U x)) i ∧
      J (w x) = z x := by
    obtain ⟨_, _, _, _, step⟩ := hStored x hx
    obtain ⟨hOld, _, _, _, _, _, hj⟩ := step i q hq'
    exact ⟨hOld, hj⟩
  have z0 : z 0 = northSkyPoint q := readout.2
  have hn (j : Fin 2) : ‖q j‖ < D.directionRadius := (norm_le_pi_norm _ _).trans_lt hq'
  have zSky : ModelSkyIn D (northSkyPoint q) :=
    ⟨⟨rfl, rfl, rfl⟩, hn 0, hn 1⟩
  have zIn : northSkyPoint q ∈ D.chart i := by
    obtain ⟨δ, hδ, hTube⟩ := tube
    apply hTube i
    exact ⟨by simpa [northSkyPoint] using hδ, by simpa [northSkyPoint] using hδ,
      by simpa [northSkyPoint] using hδ, hn 0, hn 1⟩
  obtain ⟨m0, _, dm0, _⟩ := moser0 i (northSkyPoint q) (by rwa [hUₛ]) zSky
  change M (northSkyPoint q) = generationFlatToPhysical (northSkyPoint q) at m0
  change fderiv ℂ M (northSkyPoint q) = fderiv ℂ generationFlatToPhysical (northSkyPoint q) at dm0
  have near : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ Metric.ball (0 : MPt) D.pointRadius :=
    Metric.ball_mem_nhds _ rpos
  have coincide : w =ᶠ[𝓝 0] M ∘ z := by
    filter_upwards [near, sameInverse] with x hx hy
    change M (J (w x)) = w x at hy
    exact ((hpoint x hx).2 ▸ hy).symm
  have w0 : w 0 = ![0, 0, 0, -q 0, -q 1] := by
    rw [coincide.self_of_nhds, Function.comp_apply, z0, m0]
    simp [generationFlatToPhysical, northSkyPoint]
  have hAt := (hpoint 0 zeroIn).1
  rw [X0] at hAt
  have oldAngle : U 0 = hitDir (w 0) := by
    change U 0 = hitDir (atlasCoord Φ
      (skyFamily F γ T R e (X 0) c.1 c.2 (U 0)) i)
    rw [X0]
    exact (centralMarkedSkyAngle branch est e i g F γ ρ R K T data Φ tr (U 0) hAt).2
  have oldBase : U 0 = (-q 0, -q 1) := by
    simpa [w0, hitDir] using oldAngle
  have absU (j : Fin 2) : ‖q j‖ ≤ 1 := (norm_le_pi_norm _ _).trans hq
  have u₁ : ‖(U 0).1‖ ≤ 1 := by simpa [oldBase] using absU 0
  have u₂ : ‖(U 0).2‖ ≤ 1 := by simpa [oldBase] using absU 1
  obtain ⟨graphCore, _, angleCore⟩ := (pointCores 0 zeroIn).2.2 i q hq'
  have parent {s : StoredRayComponent} {p : StoredRayArgument s}
      (hp : p ∈ D.core s) : p ∈ D.parent s := (parents s).2.2.1 hp
  have dU : DifferentiableAt ℂ U 0 := by
    have da (s : Fin 2) : DifferentiableAt ℂ
        (fun x : MPt => Y (.graphDirectionInverse i s) (x, q)) 0 :=
      DifferentiableAt.comp (g := Y (.graphDirectionInverse i s)) (f := fun x : MPt => (x, q))
        (0 : MPt) (analytic.2.1 s (0, q) (parent (angleCore s))).differentiableAt
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q).differentiableAt
    exact (da 0).prodMk (da 1)
  have branchGerm := normalizedBranchLocal localBranch e i g F γ ρ R K T data Φ tr
    X U X0 dX.continuousAt dU.continuousAt u₁ u₂
  have null : northGraphCovector q (nullDir c (U 0)) = 0 := by
    rw [c0, oldBase]
    exact (northCovector_null northGraphCovector_apply) q
  have read := centralSkyBranchReadout branch g F γ ρ R K T data c X U X0 dX dU
    (u₁.trans_lt (by norm_num)) (u₂.trans_lt (by norm_num)) (northGraphCovector q) null v
  have readW : fderiv ℂ (northHitForm q ∘ w) 0 v = northGraphCovector q v := by
    have equal : (northHitForm q ∘ w) =ᶠ[𝓝 0]
        fun x => northGraphCovector q (hitBase c (skyBranch F γ T R (X x) c (U x)).1) := by
      filter_upwards [branchGerm] with y hy
      change w y = (skyBranch F γ T R (X y) c (U y)).1 at hy
      change northHitForm q (w y) = _
      rw [hy, c0, (northHitForm_apply northGraphCovector_apply)]
    rw [equal.fderiv_eq]
    exact read
  have dZ : DifferentiableAt ℂ z 0 := graphPointDiff graph q (analytic.1 _ (parent graphCore))
  have dM : DifferentiableAt ℂ M (z 0) := by
    rw [z0, differentiableAt_pi]
    intro s
    exact (analytic.2.2 s _ (parent (moserCore i s zIn))).differentiableAt
  have diffFlat := flatForwardDiff (z 0)
  have dm : fderiv ℂ M (z 0) = fderiv ℂ generationFlatToPhysical (z 0) := by simpa [z0] using dm0
  have dc (Q : P9Pt → P9Pt) (dQ : DifferentiableAt ℂ Q (z 0)) :
      fderiv ℂ (northHitForm q ∘ Q ∘ z) 0 =
        (northHitForm q).comp ((fderiv ℂ Q (z 0)).comp (fderiv ℂ z 0)) :=
    ((northHitForm q).hasFDerivAt.comp 0 (dQ.hasFDerivAt.comp 0 dZ.hasFDerivAt)).fderiv
  have agree : fderiv ℂ (northHitForm q ∘ M ∘ z) 0 =
      fderiv ℂ (northHitForm q ∘ generationFlatToPhysical ∘ z) 0 := by
    rw [dc M dM, dc generationFlatToPhysical diffFlat, dm]
  have eqFlat : (northHitForm q ∘ generationFlatToPhysical ∘ z) =
      (fun x => Y (.graph i) (x, q)) := by
    funext x
    exact graphFlatReadout (fun q' => graph (x, q')) q
  have sameRead : (northHitForm q ∘ w) =ᶠ[𝓝 0] northHitForm q ∘ M ∘ z :=
    coincide.mono fun _ hx => congrArg (northHitForm q) hx
  rw [sameRead.fderiv_eq, agree, eqFlat] at readW
  exact readW

/-- The card `T_6_3_central_stored_north_gradient`. -/
theorem S_6_3_central_stored_north_gradient_v1
    (h1 : T_4_2_central_marked_sky_angle)
    (h2 : T_4_2_central_sky_branch_readout)
    (h3 : T_6_3_launch_north_center_readout)
    (h4 : T_6_3_north_graph_covector_apply)
    (h5 : T_4_2_sky_branch)
    (h6 : T_4_2_hit_estimates)
    (h7 : T_4_2_sky_local) :
    T_6_3_central_stored_north_gradient := by
  unfold T_6_3_central_stored_north_gradient
  intro P present D Y normalized Λ g F γ A ρ R K T data tr dom stored center geom analytic q hq small sameInverse v
  exact @centralStoredNorthGradient (fun _ _ => h1) (fun _ => h2) h3 h4 h5 h6 h7 P present D Y normalized Λ g F γ A ρ R K T data tr dom stored center geom analytic q hq small sameInverse v

end ProjectiveTwistorEinsteinGerms.Cards
