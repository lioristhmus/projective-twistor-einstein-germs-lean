module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tv_launch_ray_field_ne_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_sky_branch_value
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

private theorem tvGraphCovector_apply (c : Bool × Bool) (q : K5Dir) (v : MPt) :
    tvGraphCovector c q v = v (p1Other c.1, p1Other c.2) + q 0 * v (p1Hat c.1, p1Other c.2) +
      q 1 * v (p1Other c.1, p1Hat c.2) + q 0 * q 1 * v (p1Hat c.1, p1Hat c.2) :=
  rfl

private theorem tvOther_ne_hat (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> decide

private theorem tvHat_ne_other (a : Bool) : p1Hat a ≠ p1Other a := fun h => tvOther_ne_hat a h.symm

private theorem tvHitBase_hh (c : Bool × Bool) (w : P9Pt) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

private theorem tvHitBase_oh (c : Bool × Bool) (w : P9Pt) :
    hitBase c w (p1Other c.1, p1Hat c.2) = w 0 := by
  simp [hitBase, tvOther_ne_hat]

private theorem tvHitBase_ho (c : Bool × Bool) (w : P9Pt) :
    hitBase c w (p1Hat c.1, p1Other c.2) = w 1 := by
  simp [hitBase, tvOther_ne_hat, tvHat_ne_other]

private theorem tvHitBase_oo (c : Bool × Bool) (w : P9Pt) :
    hitBase c w (p1Other c.1, p1Other c.2) = w 2 := by
  simp [hitBase, tvOther_ne_hat]

private theorem tvHitForm_apply (c : Bool × Bool) (q : K5Dir) (w : P9Pt) :
    tvHitForm q w = tvGraphCovector c q (hitBase c w) := by
  rw [tvGraphCovector_apply, tvHitBase_oo, tvHitBase_ho, tvHitBase_oh, tvHitBase_hh]
  simp [tvHitForm]

private theorem tvNull_hh (c : Bool × Bool) (a b : ℂ) :
    nullDir c (a, b) (p1Hat c.1, p1Hat c.2) = 1 := by
  simp [nullDir, p1Spinor]

private theorem tvNull_oh (c : Bool × Bool) (a b : ℂ) :
    nullDir c (a, b) (p1Other c.1, p1Hat c.2) = a := by
  simp [nullDir, p1Spinor, tvOther_ne_hat]

private theorem tvNull_ho (c : Bool × Bool) (a b : ℂ) :
    nullDir c (a, b) (p1Hat c.1, p1Other c.2) = b := by
  simp [nullDir, p1Spinor, tvOther_ne_hat]

private theorem tvNull_oo (c : Bool × Bool) (a b : ℂ) :
    nullDir c (a, b) (p1Other c.1, p1Other c.2) = a * b := by
  simp [nullDir, p1Spinor, tvOther_ne_hat]

private theorem tvGraphCovector_null (c : Bool × Bool) (q : K5Dir) :
    tvGraphCovector c q (nullDir c (-q 0, -q 1)) = 0 := by
  rw [tvGraphCovector_apply, tvNull_oo, tvNull_ho, tvNull_oh, tvNull_hh]
  ring

private theorem tvGraphCovector_single (c : Bool × Bool) (q : K5Dir) :
    tvGraphCovector c q (Pi.single (p1Other c.1, p1Other c.2) 1) = 1 := by
  have h1 : (p1Hat c.1, p1Other c.2) ≠ (p1Other c.1, p1Other c.2) := fun h =>
    tvHat_ne_other c.1 (congrArg Prod.fst h)
  have h2 : (p1Other c.1, p1Hat c.2) ≠ (p1Other c.1, p1Other c.2) := fun h =>
    tvHat_ne_other c.2 (congrArg Prod.snd h)
  have h3 : (p1Hat c.1, p1Hat c.2) ≠ (p1Other c.1, p1Other c.2) := fun h =>
    tvHat_ne_other c.1 (congrArg Prod.fst h)
  rw [tvGraphCovector_apply, Pi.single_eq_same, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
    Pi.single_eq_of_ne h3]
  ring

private theorem tvGraphFlatReadout (f : K5Dir → ℂ) (q : K5Dir) :
    tvHitForm q (generationFlatToPhysical (k5Jet1 f q)) = f q := by
  simp [tvHitForm, generationFlatToPhysical, k5Jet1]
  ring

private theorem tvFlatDiff (z : P9Pt) : DifferentiableAt ℂ generationFlatToPhysical z := by
  rw [differentiableAt_pi]
  intro i
  fin_cases i <;> simp [generationFlatToPhysical] <;> fun_prop

private def tvSkyPoint (q : K5Dir) : P9Pt := ![0, 0, q 0, 0, q 1]

private theorem tvBranchLocal (localBranch : T_4_2_sky_local)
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

/-- Chart-general central gradient. At the mark, the stored scalar graph of chart `i` at an
angle `‖q‖ ≤ 1` whose stored direction inverse is `-q` has spatial gradient `ℓ_{c,q}`, with
`c = P.physicalChart i`. -/
private theorem tv_centralStoredGradient (centralSkyBranchReadout : T_4_2_sky_branch → T_4_2_central_sky_branch_readout) (centralSkyBranchValue : T_4_2_sky_branch → T_4_2_central_sky_branch_value)
    (branch : T_4_2_sky_branch) (localBranch : T_4_2_sky_local)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (normalized : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D) {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)}
    (moser : IsPrescribedMoser P α D Y)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T)
      normalized)
    (center : IsActualCentralStorage D Y normalized)
    (geom : IsStoredRayGeometry D Y normalized)
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1)
    (angle : centralStoredAngle Y i q = -q)
    (regM : ∀ s (z : P9Pt), z ∈ D.core (.moser i false s) →
      DifferentiableAt ℂ (fun u : P9Pt => Y (.moser i false s) u) z)
    (regJ : ∀ s (z : P9Pt), z ∈ D.core (.moser i true s) →
      DifferentiableAt ℂ (fun u : P9Pt => Y (.moser i true s) u) z)
    (regW : ∀ s (y : MPt × K5Dir), y ∈ D.core (.graphDirectionInverse i s) →
      DifferentiableAt ℂ (fun u : MPt × K5Dir => Y (.graphDirectionInverse i s) u) y)
    (v : MPt) :
    fderiv ℂ (fun x => Y (.graph i) (x, q)) 0 v = tvGraphCovector (P.physicalChart i) q v := by
  let e := P.physicalChart
  let c := e i
  let X := storedEval Y true
  let U : MPt → ℂ × ℂ := fun x =>
    (Y (.graphDirectionInverse i 0) (x, q), Y (.graphDirectionInverse i 1) (x, q))
  let w : MPt → P9Pt := fun x =>
    atlasCoord (hitTransition F γ T R e) (skyFamily F γ T R e (X x) c.1 c.2 (U x)) i
  obtain ⟨rpos, ang, _, chartOpen, tube, moserCore, _, pointCores, _⟩ := dom
  have hq' : ‖q‖ < D.directionRadius := hq.trans_lt ang
  have absU (j : Fin 2) : ‖q j‖ ≤ 1 := (norm_le_pi_norm _ _).trans hq
  have hn (j : Fin 2) : ‖q j‖ < D.directionRadius := (norm_le_pi_norm _ _).trans_lt hq'
  have zeroIn : (0 : MPt) ∈ Metric.ball 0 D.pointRadius := Metric.mem_ball_self rpos
  -- the stored direction inverse at the mark
  have U0 : U 0 = (-q 0, -q 1) := by
    have h0 : Y (.graphDirectionInverse i 0) (0, q) = -q 0 := congrFun angle 0
    have h1 : Y (.graphDirectionInverse i 1) (0, q) = -q 1 := congrFun angle 1
    simp only [U, h0, h1]
  have u₁ : ‖(U 0).1‖ ≤ 1 := by rw [U0, norm_neg]; exact absU 0
  have u₂ : ‖(U 0).2‖ ≤ 1 := by rw [U0, norm_neg]; exact absU 1
  have dU : DifferentiableAt ℂ U 0 := by
    have da (s : Fin 2) : DifferentiableAt ℂ
        (fun x : MPt => Y (.graphDirectionInverse i s) (x, q)) 0 :=
      DifferentiableAt.comp (g := fun u : MPt × K5Dir => Y (.graphDirectionInverse i s) u)
        (f := fun x : MPt => (x, q))
        (0 : MPt) (regW s (0, q) (((pointCores 0 zeroIn).2.2 i q hq').2.2 s))
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) (0 : MPt) q).differentiableAt
    exact (da 0).prodMk (da 1)
  -- the model sky point and the central storage
  have zSky : ModelSkyIn D (tvSkyPoint q) := ⟨⟨rfl, rfl, rfl⟩, hn 0, hn 1⟩
  have zIn : (tvSkyPoint q) ∈ D.chart i := by
    obtain ⟨δ, hδ, hTube⟩ := tube
    apply hTube i
    exact ⟨by simpa [tvSkyPoint] using hδ, by simpa [tvSkyPoint] using hδ,
      by simpa [tvSkyPoint] using hδ, hn 0, hn 1⟩
  obtain ⟨Uₛ, Oₛ, φₛ, αₛ, cₛ, Qₛ, Gₛ, Hₛ, Iₛ, Yₛ, Tₛ⟩ := normalized
  obtain ⟨_, X0, _, dX, _, moser0, _⟩ := center
  change X 0 = 0 at X0
  change HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0 at dX
  have hUₛ : Uₛ = D.chart := geom.1
  obtain ⟨m0, j0, dm0, _⟩ := moser0 i (tvSkyPoint q) (by rwa [hUₛ]) zSky
  -- the graph clause: `M⁻¹ (w x) = j¹f_{i,x}(q)`
  obtain ⟨_, _, hStored⟩ := stored
  have hw (x : MPt) (hx : x ∈ Metric.ball (0 : MPt) D.pointRadius) :
      storedMoser Y i true (w x) = k5Jet1 (fun q' => Y (.graph i) (x, q')) q := by
    obtain ⟨_, _, _, _, step⟩ := hStored x hx
    obtain ⟨_, _, _, _, _, _, hj⟩ := step i q hq'
    exact hj
  have hf : (fun x => Y (.graph i) (x, q)) =ᶠ[𝓝 0]
      fun x => tvHitForm q (generationFlatToPhysical (storedMoser Y i true (w x))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : MPt) rpos] with x hx
    rw [hw x hx]
    exact (tvGraphFlatReadout (fun q' => Y (.graph i) (x, q')) q).symm
  -- the physical sky branch
  have hR : 0 < R := data.1
  have hRT : 3 * R ≤ T := data.2.1
  obtain ⟨-, branchDiff⟩ := branch g F γ ρ R K T R T data hR le_rfl hRT le_rfl
  have branchGerm := tvBranchLocal localBranch e i g F γ ρ R K T data
    (hitTransition F γ T R e) tr X U X0 dX.continuousAt dU.continuousAt u₁ u₂
  have hRx : ‖X 0‖ < R / 5 := by rw [X0, norm_zero]; linarith
  have hopen : IsOpen {p : MPt × (ℂ × ℂ) | ‖p.1‖ < R / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
  have hq₁ : ‖(U 0).1‖ < 5 / 4 := u₁.trans_lt (by norm_num)
  have hq₂ : ‖(U 0).2‖ < 5 / 4 := u₂.trans_lt (by norm_num)
  have hmem : (X 0, U 0) ∈ {p : MPt × (ℂ × ℂ) |
      ‖p.1‖ < R / 5 ∧ ‖p.2.1‖ < 5 / 4 ∧ ‖p.2.2‖ < 5 / 4} := ⟨hRx, hq₁, hq₂⟩
  have atBranch : DifferentiableAt ℂ
      (fun y : MPt × (ℂ × ℂ) => skyBranch F γ T R y.1 c y.2) (X 0, U 0) :=
    (branchDiff c _ hmem).differentiableAt (hopen.mem_nhds hmem)
  have hdB : DifferentiableAt ℂ (fun x : MPt => skyBranch F γ T R (X x) c (U x)) 0 :=
    DifferentiableAt.comp (g := fun y : MPt × (ℂ × ℂ) => skyBranch F γ T R y.1 c y.2)
      (f := fun x : MPt => (X x, U x)) (0 : MPt) atBranch (dX.differentiableAt.prodMk dU)
  have dw : DifferentiableAt ℂ w 0 := hdB.fst.congr_of_eventuallyEq branchGerm
  have hw0 : w 0 = (skyBranch F γ T R (X 0) c (U 0)).1 := branchGerm.self_of_nhds
  have hv := centralSkyBranchValue branch g F γ ρ R K T data c (-q 0, -q 1)
    (by rw [norm_neg]; exact (absU 0).trans_lt (by norm_num))
    (by rw [norm_neg]; exact (absU 1).trans_lt (by norm_num))
  have flat0 : generationFlatToPhysical (tvSkyPoint q) = ![0, 0, 0, -q 0, -q 1] := by
    simp [generationFlatToPhysical, tvSkyPoint]
  have w0 : w 0 = generationFlatToPhysical (tvSkyPoint q) := by
    rw [flat0, hw0, X0, U0]
    exact congrArg Prod.fst hv
  -- the Moser inverse: `D flat(z₀) ∘ D M⁻¹(flat z₀) = id`
  obtain ⟨_, _, hmos⟩ := moser
  have dM : DifferentiableAt ℂ (storedMoser Y i false) (tvSkyPoint q) := by
    rw [differentiableAt_pi]
    intro s
    exact regM s (tvSkyPoint q) (moserCore i s zIn)
  have dJ : DifferentiableAt ℂ (storedMoser Y i true) (generationFlatToPhysical (tvSkyPoint q)) := by
    rw [differentiableAt_pi]
    intro s
    have hc : storedMoser Y i false (tvSkyPoint q) ∈ D.core (.moser i true s) :=
      (hmos i (tvSkyPoint q) zIn).2.2.2.2.2.1 s
    rw [m0] at hc
    exact regJ s _ hc
  have leftInv : (storedMoser Y i true ∘ storedMoser Y i false) =ᶠ[𝓝 (tvSkyPoint q)] id := by
    filter_upwards [(chartOpen i).mem_nhds zIn] with y hy
    exact (hmos i y hy).2.2.1
  have dJ' : DifferentiableAt ℂ (storedMoser Y i true) (storedMoser Y i false (tvSkyPoint q)) := by
    rw [m0]
    exact dJ
  have hJM : (fderiv ℂ (storedMoser Y i true) (storedMoser Y i false (tvSkyPoint q))).comp
      (fderiv ℂ (storedMoser Y i false) (tvSkyPoint q)) = ContinuousLinearMap.id ℂ P9Pt := by
    rw [← (dJ'.hasFDerivAt.comp (tvSkyPoint q) dM.hasFDerivAt).fderiv, leftInv.fderiv_eq, fderiv_id]
  rw [m0, dm0] at hJM
  have hAB (u : P9Pt) : fderiv ℂ generationFlatToPhysical (tvSkyPoint q)
      (fderiv ℂ (storedMoser Y i true) (generationFlatToPhysical (tvSkyPoint q)) u) = u := by
    have hlin : ((fderiv ℂ (storedMoser Y i true) (generationFlatToPhysical (tvSkyPoint q)) :
        P9Pt →ₗ[ℂ] P9Pt) ∘ₗ (fderiv ℂ generationFlatToPhysical (tvSkyPoint q) : P9Pt →ₗ[ℂ] P9Pt)) =
        LinearMap.id :=
      LinearMap.ext fun u' => by simpa using DFunLike.congr_fun hJM u'
    have h2 := (LinearMap.comp_eq_id_comm ℂ P9Pt).mpr hlin
    simpa using LinearMap.congr_fun h2 u
  have hΦH : (tvHitForm q).comp ((fderiv ℂ generationFlatToPhysical (tvSkyPoint q)).comp
      (fderiv ℂ (storedMoser Y i true) (generationFlatToPhysical (tvSkyPoint q)))) = tvHitForm q :=
    ContinuousLinearMap.ext fun u => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hAB u]
  have hFlat : HasFDerivAt generationFlatToPhysical (fderiv ℂ generationFlatToPhysical (tvSkyPoint q))
      (storedMoser Y i true (generationFlatToPhysical (tvSkyPoint q))) := by
    rw [j0]
    exact (tvFlatDiff (tvSkyPoint q)).hasFDerivAt
  have hΦ : HasFDerivAt
      (fun u => tvHitForm q (generationFlatToPhysical (storedMoser Y i true u)))
      (tvHitForm q) (w 0) := by
    have hc := (tvHitForm q).hasFDerivAt.comp (generationFlatToPhysical (tvSkyPoint q))
      (hFlat.comp (generationFlatToPhysical (tvSkyPoint q)) dJ.hasFDerivAt)
    rw [hΦH] at hc
    rw [w0]
    exact hc
  have hfd : HasFDerivAt (fun x => Y (.graph i) (x, q)) ((tvHitForm q).comp (fderiv ℂ w 0)) 0 :=
    (hΦ.comp (0 : MPt) dw.hasFDerivAt).congr_of_eventuallyEq hf
  -- the readout of the physical branch
  have kills : tvGraphCovector c q (nullDir c (U 0)) = 0 := by
    rw [U0]
    exact tvGraphCovector_null c q
  have hRead := centralSkyBranchReadout branch g F γ ρ R K T data c X U X0 dX dU hq₁ hq₂
    (tvGraphCovector c q) kills v
  have hHw : (fun x => tvHitForm q (w x)) =ᶠ[𝓝 0]
      fun x => tvGraphCovector c q (hitBase c (skyBranch F γ T R (X x) c (U x)).1) := by
    filter_upwards [branchGerm] with y hy
    change w y = (skyBranch F γ T R (X y) c (U y)).1 at hy
    rw [tvHitForm_apply c, hy]
  have e1 : fderiv ℂ (fun x => tvHitForm q (w x)) 0 = (tvHitForm q).comp (fderiv ℂ w 0) :=
    ((tvHitForm q).hasFDerivAt.comp (0 : MPt) dw.hasFDerivAt).fderiv
  rw [hfd.fderiv, ← e1, hHw.fderiv_eq]
  exact hRead

private theorem tvMulVec_ne_zero (A : Matrix Index Index ℂ) (hA : A.det ≠ 0) {v : Index → ℂ}
    (hv : v ≠ 0) : (Matrix.transpose A)⁻¹.mulVec v ≠ 0 := by
  intro h
  apply hv
  have hU : IsUnit (Matrix.transpose A).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hA
  calc v = (Matrix.transpose A * (Matrix.transpose A)⁻¹).mulVec v := by
        rw [Matrix.mul_nonsing_inv (A := Matrix.transpose A) hU, Matrix.one_mulVec]
    _ = (Matrix.transpose A).mulVec ((Matrix.transpose A)⁻¹.mulVec v) := by
        rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h, Matrix.mulVec_zero]

private theorem tvSlice {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {y : E} (hy : y ∈ parent) :
    DifferentiableAt ℂ (fun u : E => Yc p 0 u) y := by
  have hA : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), y) :=
    h (p, (0 : ℂ), y) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hy))
  have hf : DifferentiableAt ℂ (fun u : E => (p, (0 : ℂ), u)) y :=
    (differentiableAt_const p).prodMk ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)
  exact DifferentiableAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun u : E => (p, (0 : ℂ), u)) y hA.differentiableAt hf

/-- **`hV0` from the analytic predicates.** At amplitude zero the stored ray field of chart `i`
at an angle `‖q‖ ≤ 1` does not vanish at the mark. -/
private theorem tv_launchRayField_ne_zero (centralSkyBranchReadout : T_4_2_sky_branch → T_4_2_central_sky_branch_readout) (centralSkyBranchValue : T_4_2_sky_branch → T_4_2_central_sky_branch_value) (centralStoredAngle_on_direction_ball : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → (T_4_2_sky_branch) → (T_4_2_hit_estimates) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y p 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y p 0) S) → (IsStoredRayGeometry D (Y p 0) S) → (∀ s, StoredRayAnalyticOn base Tc D Y s) → ∀ (i : K5Chart), (∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i q‖ < D.directionRadius) → ∀ q : K5Dir, ‖q‖ < D.directionRadius → centralStoredAngle (Y p 0) i q = -q ∧
      centralStoredPhysicalHit P (Y p 0) F γ R T i q ∈ storedMoser (Y p 0) i false '' D.chart i)) (launchSeedOfCentralDirection : T_6_3_launch_seed_of_central_direction)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hWit : IsCartanGenerationWitness P a W) (hB : IsLaunchAnalyticNormalization P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1) :
    launchRayField (B.Y p 0) (W.metric p 0) i q 0 ≠ 0 := by
  have hB' := hB
  obtain ⟨⟨-, -, hnb⟩, dB, hTc, hTcb, -, hreg, -, -, hamp⟩ := hB'
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  obtain ⟨-, hMos, hN, hAux, hG, -, hC, -, -, -, -, hCD, -⟩ :=
    hamp p hp 0 (Metric.mem_closedBall_self hTc0)
  obtain ⟨-, -, -, -, -, hWp⟩ := hWit
  have hsub0 : (0 : ℂ) ∈ closedBall (0 : ℂ) W.Tb := mem_closedBall_self (by linarith)
  obtain ⟨-, -, -, hD0, -, htr0, hray0, -⟩ := hWp p (hnb hp) 0 hsub0
  rw [hray0] at hN
  have hq' : ‖q‖ < B.D.directionRadius := hq.trans_lt dB.2.1
  have angle : centralStoredAngle (B.Y p 0) i q = -q :=
    (centralStoredAngle_on_direction_ball B.nearby p hp B.Tc hTc0 branch est P B.D
      B.Y (B.ray p 0) _ _ _ _ _ _ _ _ _ hD0 htr0 dB hN hC hG hreg i
      (launchSeedOfCentralDirection dB hCD i) q hq').1
  obtain ⟨-, -, -, -, -, -, -, -, _, _, parents⟩ := id dB
  have regM : ∀ s (z : P9Pt), z ∈ B.D.core (.moser i false s) →
      DifferentiableAt ℂ (fun u : P9Pt => B.Y p 0 (.moser i false s) u) z := fun s z hz =>
    tvSlice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.moser i false s)) (Yc := fun p' ε => B.Y p' ε (.moser i false s))
      (hreg (.moser i false s)) hp hTc0 ((parents (.moser i false s)).2.2.1 hz)
  have regJ : ∀ s (z : P9Pt), z ∈ B.D.core (.moser i true s) →
      DifferentiableAt ℂ (fun u : P9Pt => B.Y p 0 (.moser i true s) u) z := fun s z hz =>
    tvSlice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.moser i true s)) (Yc := fun p' ε => B.Y p' ε (.moser i true s))
      (hreg (.moser i true s)) hp hTc0 ((parents (.moser i true s)).2.2.1 hz)
  have regW : ∀ s (y : MPt × K5Dir), y ∈ B.D.core (.graphDirectionInverse i s) →
      DifferentiableAt ℂ (fun u : MPt × K5Dir => B.Y p 0 (.graphDirectionInverse i s) u) y :=
    fun s y hy =>
    tvSlice (E := MPt × K5Dir) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.graphDirectionInverse i s))
      (Yc := fun p' ε => B.Y p' ε (.graphDirectionInverse i s))
      (hreg (.graphDirectionInverse i s)) hp hTc0
      ((parents (.graphDirectionInverse i s)).2.2.1 hy)
  have grad := (tv_centralStoredGradient centralSkyBranchReadout centralSkyBranchValue) branch localBranch P B.D (B.Y p 0) (B.ray p 0)
    _ _ _ _ _ _ _ _ _ hD0 htr0 dB hMos hN hC hG i q hq angle regM regJ regW
  obtain ⟨det, -⟩ := hAux 0 (Metric.mem_ball_self dB.1)
  have hv : (fun l => fderiv ℂ (fun y : MPt => B.Y p 0 (.graph i) (y, q)) 0 (Pi.single l 1)) ≠ 0 := by
    intro h0
    have h1 : fderiv ℂ (fun y : MPt => B.Y p 0 (.graph i) (y, q)) 0
        (Pi.single (p1Other (P.physicalChart i).1, p1Other (P.physicalChart i).2) 1) = 0 :=
      congrFun h0 _
    rw [grad, tvGraphCovector_single] at h1
    exact one_ne_zero h1
  exact tvMulVec_ne_zero _ det hv

/-- The card `T_6_3_tv_launch_ray_field_ne_zero`. -/
theorem S_6_3_tv_launch_ray_field_ne_zero_v1
    (h1 : T_4_2_central_sky_branch_readout)
    (h2 : T_4_2_central_sky_branch_value)
    (h3 : T_6_3_central_stored_angle_on_direction_ball)
    (h4 : T_6_3_launch_seed_of_central_direction)
    (h5 : T_4_2_sky_branch)
    (h6 : T_4_2_hit_estimates)
    (h7 : T_4_2_sky_local) :
    T_6_3_tv_launch_ray_field_ne_zero := by
  unfold T_6_3_tv_launch_ray_field_ne_zero
  intro k P a W B hWit hB p hp i q hq
  exact @tv_launchRayField_ne_zero (fun _ => h1) (fun _ => h2) (by unfold T_6_3_central_stored_angle_on_direction_ball at h3; intro a1 a2 a3 a4 a5 a6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30; exact @h3 a1 a2 a3 a4 a5 a6 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30) h4 h5 h6 h7 k P a W B hWit hB p hp i q hq

end ProjectiveTwistorEinsteinGerms.Cards
