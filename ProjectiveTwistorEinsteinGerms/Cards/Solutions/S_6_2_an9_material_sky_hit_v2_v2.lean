module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an9_material_sky_hit_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_2_an9_material_sky_hit_v2` (Section 6.2, block AN9)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators Matrix

private structure msh_PhysicalHitReadout where
  frame : Point → Matrix Index Index ℂ
  path : Point → Point → ℂ → Point
  x : Point
  k : Point
  w : Fin 5 → ℂ
  speed : ℂ
  time : ℂ
  buffer : ℝ

private def msh_PhysicalHitReadout.point (h : msh_PhysicalHitReadout) :=
  h.path h.x h.k h.time

private def msh_PhysicalHitReadout.velocity (h : msh_PhysicalHitReadout) : Point :=
  ((h.frame h.point)⁻¹).mulVec (deriv (h.path h.x h.k) h.time)

private def msh_PhysicalHitReadout.valid (h : msh_PhysicalHitReadout) (d : Bool × Bool) : Prop :=
  canonHitAt h.frame h.path h.buffer h.x h.k d h.w h.speed h.time ∧
  (h.frame h.point).det ≠ 0 ∧ h.speed ≠ 0

private theorem msh_otherHat (b : Bool) : p1Other b ≠ p1Hat b := by
  cases b <;> decide

private theorem msh_physicalHitCoordinates (h : msh_PhysicalHitReadout) (d : Bool × Bool)
    (hh : h.valid d) :
    let a := p1Hat d.1
    let b := p1Hat d.2
    let A := p1Other d.1
    let B := p1Other d.2
    h.point (A, b) = h.w 0 ∧ h.point (a, B) = h.w 1 ∧ h.point (A, B) = h.w 2 ∧
    h.velocity (a, b) = h.speed ∧
    h.velocity (A, b) / h.velocity (a, b) = h.w 3 ∧
    h.velocity (a, B) / h.velocity (a, b) = h.w 4 := by
  obtain ⟨⟨_, hy, hv⟩, hd, hs⟩ := hh
  change h.point = hitBase d h.w at hy
  have vel : h.velocity = h.speed • nullDir d (hitDir h.w) := by
    unfold msh_PhysicalHitReadout.velocity
    rw [hv]
    unfold canonDir
    rw [← hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  simp [hy, vel, hitBase, hitDir, nullDir, p1Spinor, msh_otherHat, hs]

private theorem msh_isOpen_materialSkyDomain {E : Type} [TopologicalSpace E] {Ω : Set E}
    (hΩ : IsOpen Ω) (r : ℝ) : IsOpen (materialSkyDomain Ω r) :=
  (hΩ.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd.fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.snd.fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.snd.snd.norm continuous_const)))

private theorem msh_materialSkyPosition_analyticAt {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (q : MaterialSkyParameter E) :
    AnalyticAt ℂ (fun q : MaterialSkyParameter E => q.2.1) q :=
  analyticAt_fst.comp (f := Prod.snd) analyticAt_snd

private theorem msh_materialSkyVelocity_analyticAt {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {Ω : Set E} {R : ℝ}
    {F : E × Point → Matrix Index Index ℂ}
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun py => F py i j) (Ω ×ˢ Metric.ball 0 R))
    (c : Bool × Bool) {q : MaterialSkyParameter E}
    (hp : q.1 ∈ Ω) (hx : ‖q.2.1‖ < R) : AnalyticAt ℂ (materialSkyVelocity F c) q := by
  have hpx : AnalyticAt ℂ (fun q : MaterialSkyParameter E => (q.1, q.2.1)) q :=
    analyticAt_fst.prod (msh_materialSkyPosition_analyticAt q)
  have hz : AnalyticAt ℂ (fun q : MaterialSkyParameter E => q.2.2) q :=
    analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
  have h1 (j : SpinIndex) : AnalyticAt ℂ
      (fun q : MaterialSkyParameter E => p1Spinor c.1 q.2.2.1 j) q := by
    by_cases hj : j = p1Hat c.1
    · simpa [p1Spinor, hj] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : MaterialSkyParameter E => (1 : ℂ)) q)
    · simpa [p1Spinor, hj, Function.comp_def] using
        (analyticAt_fst.comp (f := fun q : MaterialSkyParameter E => q.2.2) hz)
  have h2 (j : SpinIndex) : AnalyticAt ℂ
      (fun q : MaterialSkyParameter E => p1Spinor c.2 q.2.2.2 j) q := by
    by_cases hj : j = p1Hat c.2
    · simpa [p1Spinor, hj] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : MaterialSkyParameter E => (1 : ℂ)) q)
    · simpa [p1Spinor, hj, Function.comp_def] using
        (analyticAt_snd.comp (f := fun q : MaterialSkyParameter E => q.2.2) hz)
  apply analyticAt_pi_iff.mpr
  intro i
  unfold materialSkyVelocity Matrix.mulVec dotProduct
  apply Finset.analyticAt_fun_sum
  intro j _
  exact ((hF i j _ ⟨hp, mem_ball_zero_iff.mpr hx⟩).comp
    (f := fun q : MaterialSkyParameter E => (q.1, q.2.1)) hpx).fun_mul ((h1 j.1).fun_mul (h2 j.2))

private theorem msh_materialSkyFlow_timeDerivative {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E]
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {c : Bool × Bool} {q : MaterialSkyParameter E} {t : ℂ}
    (joint : AnalyticAt ℂ (materialSkyFlow F Γ c) (q, t)) :
    HasDerivAt (fun t : ℂ => Γ (q.1, q.2.1, materialSkyVelocity F c q, t))
      (fderiv ℂ (materialSkyFlow F Γ c) (q, t) (0, 1)) t := by
  have ins : HasDerivAt (fun s : ℂ => (q, s)) (0, 1) t :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) q t).hasDerivAt
  exact joint.differentiableAt.hasFDerivAt.comp_hasDerivAt t ins

private theorem msh_jointMaterialSkyHitTime {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (implicit : T_4_2_hit_implicit) (est : T_4_2_sky_branch_estimates)
    (branch : T_4_2_sky_branch) (osgood : T_holo_osgood)
    {Ω : Set E} (hΩ : IsOpen Ω) (g : E → MetricField)
    (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point)
    {ρ R K T r Tm : ℝ}
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun py => F py i j) (Ω ×ˢ Metric.ball 0 R))
    (hΓ : AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom R K T))
    (hr : 0 < r) (hrR : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T) (c : Bool × Bool) :
    AnalyticOnNhd ℂ (materialSkyFlow F Γ c) (materialSkyDomain Ω r ×ˢ Metric.ball 0 Tm) ∧
    AnalyticOnNhd ℂ (fun q => (materialSkyBranch F Γ Tm r c q).2.2) (materialSkyDomain Ω r) := by
  let U := materialSkyDomain Ω r
  let H := materialSkyFlow F Γ c
  let v := materialSkyVelocity F c
  let i : Index := (p1Hat c.1, p1Hat c.2)
  let a : MaterialSkyParameter E → ℂ := fun q => v q i
  let Φ : MaterialSkyParameter E × ℂ → ℂ := fun qt => H qt i
  have hU : IsOpen U := msh_isOpen_materialSkyDomain hΩ r
  have hXR (q : MaterialSkyParameter E) (hq : q ∈ U) : ‖q.2.1‖ < R := by
    have hx := hq.2.1
    linarith
  have ve (q : MaterialSkyParameter E) (hq : q ∈ U) : ‖v q‖ < K ∧ 15 / 16 ≤ ‖a q‖ := by
    have e := est (g q.1) (fun y => F (q.1, y)) (fun x k t => Γ (q.1, x, k, t))
      ρ R K T r Tm (data _ hq.1) hr hrR h3 hTm q.2.1 c q.2.2 hq.2.1 hq.2.2.1 hq.2.2.2
    exact ⟨e.2.1, e.2.2.1⟩
  have joint : AnalyticOnNhd ℂ H (U ×ˢ Metric.ball 0 Tm) := by
    intro qt hqt
    let ins : MaterialSkyParameter E × ℂ → E × (Point × Point × ℂ) :=
      fun qt => (qt.1.1, qt.1.2.1, v qt.1, qt.2)
    have hp : AnalyticAt ℂ (fun qt : MaterialSkyParameter E × ℂ => qt.1.1) qt :=
      analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
    have hx : AnalyticAt ℂ (fun qt : MaterialSkyParameter E × ℂ => qt.1.2.1) qt :=
      (msh_materialSkyPosition_analyticAt qt.1).comp (f := Prod.fst) analyticAt_fst
    have hins : AnalyticAt ℂ ins qt :=
      hp.prod (hx.prod
        (((msh_materialSkyVelocity_analyticAt hF c hqt.1.1 (hXR _ hqt.1)).comp
          (f := Prod.fst) analyticAt_fst).prod analyticAt_snd))
    have mem : ins qt ∈ Ω ×ˢ flowDom R K T :=
      ⟨hqt.1.1, hXR _ hqt.1, (ve _ hqt.1).1, (mem_ball_zero_iff.mp hqt.2).trans_le hTm⟩
    exact (hΓ _ mem).comp (f := ins) hins
  refine ⟨joint, ?_⟩
  have differentiable (q : MaterialSkyParameter E) (hq : q ∈ U) (t : ℂ) (ht : ‖t‖ < Tm) :
      DifferentiableAt ℂ Φ (q, t) :=
    ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt _ |>.comp (f := H)
      (joint _ ⟨hq, mem_ball_zero_iff.mpr ht⟩)).differentiableAt
  have derivative (q : MaterialSkyParameter E) (hq : q ∈ U) (t : ℂ) (ht : ‖t‖ < Tm) :
      ‖deriv (fun s => Φ (q, s)) t - a q‖ ≤ ‖a q‖ / 2 := by
    let γ : Point → Point → ℂ → Point := fun x k t => Γ (q.1, x, k, t)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvel, _⟩ := data q.1 hq.1
    have path := msh_materialSkyFlow_timeDerivative (joint _ ⟨hq, mem_ball_zero_iff.mpr ht⟩)
    have comp := (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t path
    have read : deriv (fun s => Φ (q, s)) t = deriv (γ q.2.1 (v q)) t i := by
      rw [path.deriv]
      exact comp.deriv
    rw [read]
    have small := (hvel q.2.1 (v q) t (hXR _ hq) (ve _ hq).1 (ht.trans_le hTm)).1
    have coord : ‖deriv (γ q.2.1 (v q)) t i - a q‖ ≤ 1 / 100 :=
      (norm_le_pi_norm ((deriv (γ q.2.1 (v q))) t - v q) i).trans small
    linarith [(ve _ hq).2]
  have start (q : MaterialSkyParameter E) (hq : q ∈ U) : 2 * ‖Φ (q, 0)‖ < ‖a q‖ * Tm := by
    obtain ⟨_, _, _, _, _, _, geo, _⟩ := data q.1 hq.1
    have hzero := (geo.2 q.2.1 (v q) (hXR _ hq) (ve _ hq).1).1
    have hΦ : Φ (q, 0) = q.2.1 i := congrFun hzero i
    rw [hΦ]
    have hx := hq.2.1
    have hT : 0 ≤ Tm := by linarith
    calc
      2 * ‖q.2.1 i‖ ≤ 2 * ‖q.2.1‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (by norm_num)
      _ < (15 / 16) * Tm := by linarith
      _ ≤ ‖a q‖ * Tm := mul_le_mul_of_nonneg_right (ve _ hq).2 hT
  obtain ⟨unique, existsTime⟩ := implicit (MaterialSkyParameter E) U Φ a Tm (15 / 16) hU
    (by norm_num) differentiable (fun q hq => (ve q hq).2) derivative
  obtain ⟨τ, hτ, root⟩ := existsTime start
  have same (q : MaterialSkyParameter E) (hq : q ∈ U) :
      (materialSkyBranch F Γ Tm r c q).2.2 = τ q := by
    have actual := ((branch (g q.1) (fun y => F (q.1, y)) (fun x k t => Γ (q.1, x, k, t))
      ρ R K T r Tm (data _ hq.1) hr hrR h3 hTm).1 q.2.1 c q.2.2 hq.2.1 hq.2.2.1 hq.2.2.2).1.2.2
    have hτsmall : ‖τ q‖ < Tm := (root q hq).1.trans_lt
      ((div_lt_iff₀ (by linarith [(ve q hq).2] : 0 < ‖a q‖)).mpr (by simpa [mul_comm] using start q hq))
    apply unique q hq _ _ actual.1 hτsmall
    have hray : Φ (q, (materialSkyBranch F Γ Tm r c q).2.2) = 0 := by
      have pos := congrFun actual.2.1 i
      simpa [Φ, H, v, i, materialSkyFlow, materialSkyVelocity, materialSkyBranch, hitBase] using pos
    exact hray.trans (root q hq).2.symm
  intro q hq
  apply (osgood (MaterialSkyParameter E) U τ hU hτ q hq).congr
  filter_upwards [hU.mem_nhds hq] with z hz
  exact (same z hz).symm

private theorem msh_materialFrame_det_ne {M A : Matrix Index Index ℂ}
    (ortho : Aᵀ * M * A = FixedTangent.metric) : A.det ≠ 0 := by
  intro hz
  have hd := congrArg Matrix.det ortho
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hz, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

private theorem msh_jointMaterialSkyBranch {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    (implicit : T_4_2_hit_implicit) (est : T_4_2_sky_branch_estimates)
    (branch : T_4_2_sky_branch) (osgood : T_holo_osgood)
    {Ω : Set E} (hΩ : IsOpen Ω) (g : E → MetricField)
    (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point)
    {ρ R K T r Tm : ℝ}
    (data : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T)
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun py => F py i j) (Ω ×ˢ Metric.ball 0 R))
    (hΓ : AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom R K T))
    (hr : 0 < r) (hrR : r ≤ R) (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T) (c : Bool × Bool) :
    AnalyticOnNhd ℂ (materialSkyBranch F Γ Tm r c) (materialSkyDomain Ω r) := by
  let U := materialSkyDomain Ω r
  let H := materialSkyFlow F Γ c
  let B := materialSkyBranch F Γ Tm r c
  let τ : MaterialSkyParameter E → ℂ := fun q => (B q).2.2
  let th : MaterialSkyParameter E → MaterialSkyParameter E × ℂ := fun q => (q, τ q)
  let y : MaterialSkyParameter E → Point := fun q => H (th q)
  let dtH : MaterialSkyParameter E × ℂ → Point :=
    fun qt => fderiv ℂ H qt ((0 : MaterialSkyParameter E), 1)
  let v : MaterialSkyParameter E → Point := fun q => dtH (th q)
  let A : MaterialSkyParameter E → Matrix Index Index ℂ := fun q => F (q.1, y q)
  let V : MaterialSkyParameter E → Point := fun q => ((A q)⁻¹).mulVec (v q)
  let read (q : MaterialSkyParameter E) : msh_PhysicalHitReadout :=
    { frame := fun y => F (q.1, y)
      path := fun x k t => Γ (q.1, x, k, t)
      x := q.2.1
      k := materialSkyVelocity F c q
      w := (B q).1
      speed := (B q).2.1
      time := τ q
      buffer := Tm }
  have hU : IsOpen U := msh_isOpen_materialSkyDomain hΩ r
  obtain ⟨jointH, jointτ⟩ := msh_jointMaterialSkyHitTime implicit est branch osgood hΩ g F Γ
    data hF hΓ hr hrR h3 hTm c
  have sky (q : MaterialSkyParameter E) (hq : q ∈ U) :
      skyHits (read q).frame (read q).path Tm r q.2.1 c q.2.2 (read q).w (read q).speed (read q).time :=
    ((branch (g q.1) (read q).frame (read q).path ρ R K T r Tm (data _ hq.1) hr hrR h3 hTm).1
      q.2.1 c q.2.2 hq.2.1 hq.2.2.1 hq.2.2.2).1
  have hTime (q : MaterialSkyParameter E) (hq : q ∈ U) : th q ∈ U ×ˢ Metric.ball 0 Tm :=
    ⟨hq, mem_ball_zero_iff.mpr (sky q hq).2.2.1⟩
  have hY (q : MaterialSkyParameter E) (hq : q ∈ U) : ‖y q‖ < R := by
    have hp : (read q).point = hitBase c (read q).w := (sky q hq).2.2.2.1
    change ‖(read q).point‖ < R
    rw [hp]
    exact (sky q hq).1.1.trans_le hrR
  have hDet (q : MaterialSkyParameter E) (hq : q ∈ U) : (A q).det ≠ 0 := by
    obtain ⟨_, _, _, _, _, frame, _⟩ := data q.1 hq.1
    exact msh_materialFrame_det_ne (frame.2 (y q) (mem_ball_zero_iff.mpr (hY q hq))).2.1
  have coords (q : MaterialSkyParameter E) (hq : q ∈ U) :
      let a := p1Hat c.1
      let b := p1Hat c.2
      let α := p1Other c.1
      let β := p1Other c.2
      y q (α, b) = (B q).1 0 ∧ y q (a, β) = (B q).1 1 ∧ y q (α, β) = (B q).1 2 ∧
      V q (a, b) = (B q).2.1 ∧
      V q (α, b) / V q (a, b) = (B q).1 3 ∧ V q (a, β) / V q (a, b) = (B q).1 4 := by
    have hValid : (read q).valid c := ⟨(sky q hq).2.2, hDet q hq, (sky q hq).2.1⟩
    have speed := (msh_materialSkyFlow_timeDerivative (jointH _ (hTime q hq))).deriv
    have same : (read q).velocity = V q := by
      change ((A q)⁻¹).mulVec (deriv (fun t : ℂ => Γ (q.1, q.2.1, materialSkyVelocity F c q, t)) (τ q)) = V q
      rw [speed]
    have samePoint : (read q).point = y q := rfl
    have sameChart : (read q).w = (B q).1 := rfl
    have sameSpeed : (read q).speed = (B q).2.1 := rfl
    simpa only [same, samePoint, sameChart, sameSpeed] using msh_physicalHitCoordinates (read q) c hValid
  intro q hq
  have atTh : AnalyticAt ℂ th q := analyticAt_id.prod (jointτ q hq)
  have atY : AnalyticAt ℂ y q := (jointH _ (hTime q hq)).comp (f := th) atTh
  have atDt : AnalyticAt ℂ dtH (th q) :=
    ((ContinuousLinearMap.apply ℂ Point ((0 : MaterialSkyParameter E), (1 : ℂ))).analyticAt _).comp
      (f := fderiv ℂ H) (jointH _ (hTime q hq)).fderiv
  have atVelo : AnalyticAt ℂ v q := atDt.comp (f := th) atTh
  have atA (i j : Index) : AnalyticAt ℂ (fun q => A q i j) q :=
    (hF i j _ ⟨hq.1, mem_ball_zero_iff.mpr (hY q hq)⟩).comp
      (f := fun q : MaterialSkyParameter E => (q.1, y q)) (analyticAt_fst.prod atY)
  have atV (i : Index) : AnalyticAt ℂ (fun q => V q i) q := by
    dsimp only [V, Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component A atA (hDet q hq) i j).fun_mul
        (analyticAt_pi_iff.mp atVelo j)
  let a := p1Hat c.1
  let b := p1Hat c.2
  let α := p1Other c.1
  let β := p1Other c.2
  have hn : V q (a, b) ≠ 0 := (coords q hq).2.2.2.1 ▸ (sky q hq).2.1
  let C (q : MaterialSkyParameter E) : Fin 5 → ℂ :=
    ![y q (α, b), y q (a, β), y q (α, β), V q (α, b) / V q (a, b), V q (a, β) / V q (a, b)]
  have atC : AnalyticAt ℂ C q := by
    have eY := analyticAt_pi_iff.mp atY
    have eV (i : Index) : AnalyticAt ℂ (fun q => V q i / V q (a, b)) q :=
      (atV i).fun_mul ((atV (a, b)).inv hn) |>.congr
        (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact eY (α, b)
    · exact eY (a, β)
    · exact eY (α, β)
    · exact eV (α, b)
    · exact eV (a, β)
  apply (atC.prod ((atV (a, b)).prod (jointτ q hq))).congr
  filter_upwards [hU.mem_nhds hq] with z hz
  obtain ⟨h0, h1, h2, hS, h3, h4⟩ := coords z hz
  have hc : C z = (B z).1 := by
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  exact Prod.ext hc (Prod.ext hS rfl)

theorem S_6_2_an9_material_sky_hit_v2_v2
    (implicit : T_4_2_hit_implicit)
    (est : T_4_2_sky_branch_estimates)
    (branch : T_4_2_sky_branch)
    (osgood : T_holo_osgood) :
    T_6_2_an9_material_sky_hit_v2 := by
  intro Wfn Tb Tin original P k a ha i
  let W := Wfn P k a ha
  let Ω : Set (GenerationParam k × ℂ) := a.base ×ˢ Metric.ball 0 Tin
  let g (p : GenerationParam k × ℂ) := W.metric p.1 p.2
  let F (py : (GenerationParam k × ℂ) × Point) := W.frame py.1.1 py.1.2 py.2
  let Γ (q : (GenerationParam k × ℂ) × (Point × Point × ℂ)) :=
    W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2
  obtain ⟨eqTb, eqTin, witness, extend, γanalytic, _⟩ := original P k a ha
  have hb : 1 < W.Tb := witness.1
  have hbt : W.Tb < W.Tin := witness.2.1
  rw [eqTb] at hb
  rw [eqTb, eqTin] at hbt
  have ht : 0 < Tin := by linarith
  have hData (p : GenerationParam k × ℂ) (hp : p ∈ Ω) :
      IsHitFlowData (g p) (fun y => F (p, y)) (fun x v t => Γ (p, x, v, t))
        W.radius W.chartRadius W.velocityBound W.timeRadius := by
    let b := max Tb ‖p.2‖
    have hB : 1 < b := hb.trans_le (le_max_left _ _)
    have hSmall : b < Tin := max_lt hbt (mem_ball_zero_iff.mp hp.2)
    obtain ⟨_, _, _, _, _, data⟩ := extend b hB hSmall
    have he : p.2 ∈ Metric.closedBall (0 : ℂ) b := mem_closedBall_zero_iff.mpr (le_max_right _ _)
    exact (data p.1 hp.1 p.2 he).2.2.2.1
  obtain ⟨p, hp⟩ := ha.2.2.1
  have p0 : (p, (0 : ℂ)) ∈ Ω := ⟨ha.2.2.2.1 hp, Metric.mem_ball_self ht⟩
  obtain ⟨hr, h3, hsmall, _⟩ := hData (p, 0) p0
  have hF (i' j' : Index) : AnalyticOnNhd ℂ (fun py => F py i' j') (Ω ×ˢ Metric.ball 0 W.chartRadius) := by
    intro py hpy
    let flat : (GenerationParam k × ℂ) × Point → GenerationParam k × ℂ × Point :=
      fun v => (v.1.1, v.1.2, v.2)
    have insert : AnalyticAt ℂ flat py :=
      (analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).prod
        ((analyticAt_snd.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd)
    have amp : py.1.2 ∈ Metric.ball (0 : ℂ) W.Tin := by rw [eqTin]; exact hpy.1.2
    exact (witness.2.2.2.2.1 i' j' (flat py)
      ⟨hpy.1.1, amp, Metric.ball_subset_ball hsmall.le hpy.2⟩).comp (f := flat) insert
  exact msh_jointMaterialSkyBranch implicit est branch osgood (ha.1.prod Metric.isOpen_ball) g F Γ
    hData hF γanalytic hr le_rfl h3 le_rfl (P.physicalChart i)

end ProjectiveTwistorEinsteinGerms.Cards
