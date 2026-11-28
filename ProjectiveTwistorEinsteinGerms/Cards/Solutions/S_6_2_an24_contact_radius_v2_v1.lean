module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an24_contact_radius_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-!
# Proof of `T_6_2_an24_contact_radius_v2` (Section 6.2, block AN24)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields PlaneWaves Filter Set Metric
open scoped Topology

/-! ### Private physical overlap buffer and hit-branch helpers -/

private def cr_rechartHitAngle (a b : Bool) (s : ℂ) : ℂ := if a = b then s else s⁻¹

private def cr_rechartHitDirection (c d : Bool × Bool) (w : P9Pt) : ℂ × ℂ :=
  (cr_rechartHitAngle c.1 d.1 (w 3), cr_rechartHitAngle c.2 d.2 (w 4))

private def cr_physicalSkyOverlapBuffer (r : ℝ) (c d : Bool × Bool) (w : P9Pt) : Prop :=
  ‖hitBase c w‖ < r / 5 ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4 ∧
  (c.1 ≠ d.1 → w 3 ≠ 0) ∧ (c.2 ≠ d.2 → w 4 ≠ 0) ∧
  ‖(cr_rechartHitDirection c d w).1‖ < 5 / 4 ∧ ‖(cr_rechartHitDirection c d w).2‖ < 5 / 4

private theorem cr_sameRechartedHitAngle (a b : Bool) (s : ℂ) (unit : a ≠ b → s ≠ 0) :
    P1Same a s b (cr_rechartHitAngle a b s) := by
  by_cases h : a = b
  · exact Or.inl ⟨h, by simp [cr_rechartHitAngle, h]⟩
  · exact Or.inr ⟨h, unit h, by simp [cr_rechartHitAngle, h]⟩

private theorem cr_rechartHitAngleAnalytic (a b : Bool) (s : ℂ) (unit : a ≠ b → s ≠ 0) :
    AnalyticAt ℂ (cr_rechartHitAngle a b) s := by
  by_cases h : a = b
  · have eqf : cr_rechartHitAngle a b = id := funext fun z => ite_eq_left h
    rw [eqf]
    exact analyticAt_id
  · have eqf : cr_rechartHitAngle a b = fun z : ℂ => z⁻¹ := funext fun z => ite_eq_right h
    rw [eqf]
    exact analyticAt_id.inv (unit h)

private theorem cr_physicalSkyOverlapBuffer_near {r : ℝ} {c d : Bool × Bool} {w : P9Pt}
    (hw : cr_physicalSkyOverlapBuffer r c d w) :
    ∀ᶠ v in 𝓝 w, cr_physicalSkyOverlapBuffer r c d v := by
  obtain ⟨hx, h3, h4, u3, u4, d3, d4⟩ := hw
  have hb : Continuous (hitBase c) := by
    apply continuous_pi
    intro p
    simp only [hitBase]
    split_ifs <;> first | exact continuous_const | exact continuous_apply _
  have coord (j : Fin 5) : ContinuousAt (fun v : P9Pt => v j) w := (continuous_apply j).continuousAt
  have units (j : Fin 5) (a b : Bool) (h : a ≠ b → w j ≠ 0) :
      ∀ᶠ v : P9Pt in 𝓝 w, a ≠ b → v j ≠ 0 := by
    by_cases eq : a = b
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    · exact ((coord j).eventually_ne (h eq)).mono fun _ nonzero _ => nonzero
  have a := (cr_rechartHitAngleAnalytic c.1 d.1 (w 3) u3).continuousAt.comp
    (f := fun v : P9Pt => v 3) (coord 3)
  have b := (cr_rechartHitAngleAnalytic c.2 d.2 (w 4) u4).continuousAt.comp
    (f := fun v : P9Pt => v 4) (coord 4)
  filter_upwards [hb.continuousAt.norm.eventually_lt continuousAt_const hx,
    (coord 3).norm.eventually_lt continuousAt_const h3, (coord 4).norm.eventually_lt continuousAt_const h4,
    units 3 _ _ u3, units 4 _ _ u4, a.norm.eventually_lt continuousAt_const d3,
    b.norm.eventually_lt continuousAt_const d4] with v x h k u v' l m
  exact ⟨x, h, k, u, v', l, m⟩

private theorem cr_physicalTransitionFromSkyGluing (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (e : K5Chart ≃ Bool × Bool) (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (data : IsHitFlowData g F γ ρ R K T) (choice : IsHitTransition F γ T R e φ)
    (i j : K5Chart) (w : P9Pt) (inside : cr_physicalSkyOverlapBuffer R (e i) (e j) w) :
    w ∈ hitOverlap F γ T R (e i) (e j) ∧
      φ i j w = (skyBranch F γ T R (hitBase (e i) w) (e j) (cr_rechartHitDirection (e i) (e j) w)).1 := by
  obtain ⟨hx, h3, h4, u3, u4, d3, d4⟩ := inside
  have r := data.1
  have hr : ‖hitBase (e i) w‖ < R := by linarith
  have ht : 0 < T := by linarith [data.2.1]
  have bound := data.2.2.2.2.2.2.2.1 (e i) _ (hitDir w) hr
    (show ‖w 3‖ < 2 by linarith) (show ‖w 4‖ < 2 by linarith)
  have init := data.2.2.2.2.2.2.1.2 _ _ hr bound
  have hits : skyHits F γ T R (hitBase (e i) w) (e i) (hitDir w) w 1 0 := by
    refine ⟨⟨hr, by linarith, by linarith⟩, one_ne_zero, by simpa using ht, init.1, ?_⟩
    simpa only [one_smul, canonDir] using init.2.1
  have src := ((branch g F γ ρ R K T R T data r le_rfl data.2.1 le_rfl).1
    _ _ (hitDir w) hx h3 h4).2 w 1 0 hits
  have eqang : P1P1Same (e i).1 (e i).2 (hitDir w) (e j).1 (e j).2 (cr_rechartHitDirection (e i) (e j) w) :=
    ⟨cr_sameRechartedHitAngle _ _ _ u3, cr_sameRechartedHitAngle _ _ _ u4⟩
  have both := glue g F γ ρ R K T R T K5Chart e φ data r le_rfl data.2.1 le_rfl choice
    _ _ _ _ _ hx h3 h4 d3 d4 eqang
  simpa only [AtlasSame, Equiv.symm_apply_apply, ← src.1] using both

private theorem cr_compactPhysicalHitAngles (P : GenerationPresentation)
    (present : IsGenerationPresentation P) (i j : K5Chart) (z : P9Pt) :
    cr_rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z) =
      (-(k5Transition i j z 2), -(k5Transition i j z 4)) := by
  rw [present.2.2.2.1 i, present.2.2.2.1 j]
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cr_rechartHitDirection, cr_rechartHitAngle, generationFlatToPhysical, k5Transition,
      k5FlipPi, k5FlipKappa]

private theorem cr_compactModelsInPhysicalBuffer (P : GenerationPresentation)
    (present : IsGenerationPresentation P)
    (i j : K5Chart) (z : P9Pt) (h : CompactModelSkyOverlap i j z)
    {r : ℝ} (hr : 0 < r) : cr_physicalSkyOverlapBuffer r (P.physicalChart i) (P.physicalChart j)
      (generationFlatToPhysical z) := by
  obtain ⟨⟨flat, h₂, h₄⟩, over, ⟨_, k₂, k₄⟩⟩ := h
  obtain ⟨f₀, f₁, f₃⟩ := flat
  have origin : hitBase (P.physicalChart i) (generationFlatToPhysical z) = 0 := by
    funext p
    simp [hitBase, generationFlatToPhysical, f₀, f₁, f₃]
  have unit₃ : (P.physicalChart i).1 ≠ (P.physicalChart j).1 → z 2 ≠ 0 := by
    intro ne
    apply over.2
    intro eq
    apply ne
    rw [present.2.2.2.1 i, present.2.2.2.1 j]
    exact congrArg Bool.not eq
  have unit₄ : (P.physicalChart i).2 ≠ (P.physicalChart j).2 → z 4 ≠ 0 := by
    intro ne
    apply over.1
    intro eq
    apply ne
    rw [present.2.2.2.1 i, present.2.2.2.1 j]
    exact congrArg Bool.not eq
  unfold cr_physicalSkyOverlapBuffer
  rw [origin, cr_compactPhysicalHitAngles P present i j z]
  refine ⟨by simpa using (div_pos hr (by norm_num : (0 : ℝ) < 5)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [generationFlatToPhysical] using h₂.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
  · simpa [generationFlatToPhysical] using h₄.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
  · simpa [generationFlatToPhysical] using unit₃
  · simpa [generationFlatToPhysical] using unit₄
  · simpa using k₂.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
  · simpa using k₄.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)

private theorem cr_markedPhysicalOrigin (c : Bool × Bool) (z : P9Pt) (hz : CompactModelSky z) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  funext t
  obtain ⟨h₀, h₁, h₃⟩ := hz.1
  simp [hitBase, generationFlatToPhysical, h₀, h₁, h₃]

private theorem cr_compactPhysicalTransitionMark (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt) (data : IsHitFlowData g F γ ρ R K T)
    (choice : IsHitTransition F γ T R P.physicalChart φ) (i j : K5Chart) (z : P9Pt)
    (hz : CompactModelSkyOverlap i j z) :
    φ i j (generationFlatToPhysical z) = generationFlatToPhysical (k5Transition i j z) := by
  let w := generationFlatToPhysical z
  let v := generationFlatToPhysical (k5Transition i j z)
  let d := P.physicalChart j
  have f := (cr_physicalTransitionFromSkyGluing branch glue P.physicalChart φ data choice i j w
    (cr_compactModelsInPhysicalBuffer P present i j z hz data.1)).2
  have ang : cr_rechartHitDirection (P.physicalChart i) d w = hitDir v := by
    simpa [hitDir, v, w, d, generationFlatToPhysical] using cr_compactPhysicalHitAngles P present i j z
  have x0 := cr_markedPhysicalOrigin (P.physicalChart i) z hz.1
  have y0 := cr_markedPhysicalOrigin d (k5Transition i j z) hz.2.2
  have xeq : hitBase (P.physicalChart i) w = hitBase d v := x0.trans y0.symm
  rw [ang, xeq] at f
  have h3 : ‖v 3‖ < 5 / 4 := by
    simpa [v, generationFlatToPhysical] using hz.2.2.2.1.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
  have h4 : ‖v 4‖ < 5 / 4 := by
    simpa [v, generationFlatToPhysical] using hz.2.2.2.2.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)
  have hx : ‖hitBase d v‖ < R / 5 := by rw [y0, norm_zero]; exact div_pos data.1 (by norm_num)
  have hr : ‖hitBase d v‖ < R := by rw [y0, norm_zero]; exact data.1
  have ht : 0 < T := by linarith [data.1, data.2.1]
  have bound := data.2.2.2.2.2.2.2.1 d _ (hitDir v) hr
    (show ‖v 3‖ < 2 by linarith) (show ‖v 4‖ < 2 by linarith)
  have init := data.2.2.2.2.2.2.1.2 _ _ hr bound
  have hits : skyHits F γ T R (hitBase d v) d (hitDir v) v 1 0 := by
    refine ⟨⟨hr, by linarith, by linarith⟩, one_ne_zero, by simpa using ht, init.1, ?_⟩
    simpa only [one_smul, canonDir] using init.2.1
  have uniq := ((branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).1
    _ _ (hitDir v) hx h3 h4).2 v 1 0 hits
  exact f.trans uniq.1.symm

private def cr_cauchyRechartVelocityScale (c d : Bool × Bool) (w : P9Pt) : ℂ :=
  (if c.1 = d.1 then 1 else (w 3)⁻¹) * (if c.2 = d.2 then 1 else (w 4)⁻¹)

private theorem cr_cauchyRechartSpinor (c d : Bool) (z : ℂ)
    (unit : c ≠ d → z ≠ 0) (i : SpinIndex) :
    p1Spinor d (cr_rechartHitAngle c d z) i =
      (if c = d then 1 else z⁻¹) * p1Spinor c z i := by
  by_cases h : c = d
  · subst d
    simp [cr_rechartHitAngle]
  · have nz := unit h
    cases c <;> cases d <;> fin_cases i <;>
      simp_all [cr_rechartHitAngle, p1Spinor, p1Hat]

private theorem cr_cauchyRechartNullDirection (c d : Bool × Bool) (w : P9Pt)
    (unit₁ : c.1 ≠ d.1 → w 3 ≠ 0) (unit₂ : c.2 ≠ d.2 → w 4 ≠ 0) :
    nullDir d (cr_rechartHitDirection c d w) =
      cr_cauchyRechartVelocityScale c d w • nullDir c (hitDir w) := by
  funext j
  simp only [nullDir, cr_rechartHitDirection, hitDir, cr_cauchyRechartVelocityScale, Pi.smul_apply, smul_eq_mul]
  rw [cr_cauchyRechartSpinor c.1 d.1 _ unit₁, cr_cauchyRechartSpinor c.2 d.2 _ unit₂]
  ring

private theorem cr_cauchyPhysicalHitDataFromBranch
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (estimates : T_4_2_hit_estimates) (skyEstimates : T_4_2_sky_branch_estimates)
    (restart : T_4_2_flow_reparam)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (flow : IsHitFlowData g F γ ρ R K T)
    (e : K5Chart ≃ Bool × Bool)
    (selection : IsHitTransition F γ T R e (hitTransition F γ T R e))
    (i j : K5Chart) (w : P9Pt) (inside : cr_physicalSkyOverlapBuffer R (e i) (e j) w) :
    let b := hitBase (e i) w
    let u := cr_rechartHitDirection (e i) (e j) w
    let τ := (skyBranch F γ T R b (e j) u).2.2
    let h := hitTime F γ T e (hitTransition F γ T R e) i j w
    h = cr_cauchyRechartVelocityScale (e i) (e j) w * τ ∧
      ‖h‖ ≤ (10 / 3 : ℝ) * ‖b‖ ∧ (b = 0 → h = 0) ∧
      cr_cauchyRechartVelocityScale (e i) (e j) w *
        hitSpeed F γ T e (hitTransition F γ T R e) i j w = (skyBranch F γ T R b (e j) u).2.1 := by
  intro b u τ h
  let c := e i
  let d := e j
  let a := cr_cauchyRechartVelocityScale c d w
  let k := canonDir F c w
  let v := hitTransition F γ T R e i j w
  let key := (p1Hat d.1, p1Hat d.2)
  obtain ⟨over, hitBranch⟩ := cr_physicalTransitionFromSkyGluing branch glue e _ flow selection i j w inside
  obtain ⟨hx, h₁, h₂, n₁, n₂, u₁, u₂⟩ := inside
  have bound₁ : ‖(if c.1 = d.1 then 1 else (w 3)⁻¹ : ℂ)‖ ≤ 5 / 4 := by
    by_cases q : c.1 = d.1
    · norm_num [q]
    · simp only [q, ite_false]
      have different : (e i).1 ≠ (e j).1 := q
      exact le_of_lt (by simpa [cr_rechartHitDirection, cr_rechartHitAngle, different] using u₁)
  have bound₂ : ‖(if c.2 = d.2 then 1 else (w 4)⁻¹ : ℂ)‖ ≤ 5 / 4 := by
    by_cases q : c.2 = d.2
    · norm_num [q]
    · simp only [q, ite_false]
      have different : (e i).2 ≠ (e j).2 := q
      exact le_of_lt (by simpa [cr_rechartHitDirection, cr_rechartHitAngle, different] using u₂)
  have aBound : ‖a‖ ≤ (25 / 16 : ℝ) := by
    unfold a cr_cauchyRechartVelocityScale
    rw [norm_mul]
    calc
      _ ≤ (5 / 4 : ℝ) * (5 / 4 : ℝ) := mul_le_mul bound₁ bound₂ (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  let target := skyBranch F γ T R b d u
  have targetHit := ((branch g F γ ρ R K T R T flow flow.1 le_rfl flow.2.1 le_rfl).1 b d u hx u₁ u₂).1
  have targetEst := skyEstimates g F γ ρ R K T R T flow flow.1 le_rfl flow.2.1 le_rfl b d u hx u₁ u₂
  have tBound : ‖τ‖ ≤ 32 / 15 * ‖b‖ := (targetEst.2.2.2 target.1 target.2.1 τ targetHit).1
  have bound : ‖a * τ‖ ≤ (10 / 3 : ℝ) * ‖b‖ := by
    rw [norm_mul]
    calc
      _ ≤ (25 / 16 : ℝ) * (32 / 15 * ‖b‖) :=
        mul_le_mul aBound tBound (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have buffer : ‖a * τ‖ < T := by linarith [flow.1, flow.2.1]
  have zero : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; linarith [flow.1, flow.2.1]
  have scale : (F b).mulVec (nullDir d u) = a • k := by
    rw [cr_cauchyRechartNullDirection c d w n₁ n₂, Matrix.mulVec_smul]
    rfl
  have geometry := flow
  obtain ⟨_, _, _, _, physical, _, geod, velocity, stay, _, _, _, injective⟩ := geometry
  have bk : ‖k‖ < K := velocity c b (hitDir w) over.1.1 over.1.2.1 over.1.2.2
  have start := geod.2 b k over.1.1 bk
  have bk' : ‖a • deriv (γ b k) 0‖ < K := by rw [start.2.1, ← scale]; exact targetEst.2.1
  have restartRead := restart g γ ρ R K T
    (fun x hx => ⟨(physical x hx).1, (physical x hx).2.2⟩)
    geod stay b k 0 a over.1.1 bk zero
    (by rw [start.1]; exact over.1.1) bk' τ targetHit.2.2.1 (by simpa only [zero_add] using buffer)
  have atTarget : γ b k (a * τ) = hitBase d v := by
    rw [start.1, start.2.1, ← scale, zero_add] at restartRead
    exact restartRead.1.symm.trans (targetHit.2.2.2.1.trans (congrArg (hitBase d) hitBranch).symm)
  obtain ⟨targetChart, s, t, ht, unique⟩ := selection i j w over
  obtain ⟨speed, actual⟩ :
      ∃ speed, canonHitAt F γ T b k d v speed h :=
    Classical.epsilon_spec (show ∃ t', ∃ s', canonHitAt F γ T b k d v s' t' from ⟨t, s, ht⟩)
  have pivot := ((estimates g F γ ρ R K T flow).2.2 R T le_rfl le_rfl c d w v speed h
    over.1 (selection i j w over).1 actual).2.2.2
  have eq : h = a * τ := injective key b k over.1.1 bk
    ((by norm_num : (1 : ℝ) / 50 < 1 / 8).trans pivot) h (a * τ) actual.1 buffer
    (congrFun (actual.2.1.trans atTarget.symm) key)
  refine ⟨eq, eq.symm ▸ bound, ?_, ?_⟩
  · intro hb
    have n : ‖h‖ ≤ 0 := by simpa only [hb, norm_zero, mul_zero, eq] using bound
    exact norm_eq_zero.mp (le_antisymm n (norm_nonneg h))
  · let sHit := hitSpeed F γ T e (hitTransition F γ T R e) i j w
    obtain ⟨tHit, atSpeed⟩ : ∃ t', canonHitAt F γ T b k d v sHit t' :=
      Classical.epsilon_spec (show ∃ s', ∃ t', canonHitAt F γ T b k d v s' t' from ⟨s, t, ht⟩)
    have eqTime : tHit = h := (unique v sHit tHit targetChart atSpeed).2.trans
      (unique v speed h targetChart actual).2.symm
    have actualVelocity : deriv (γ b k) h = sHit • canonDir F d v := eqTime ▸ atSpeed.2.2
    have branchVelocity : deriv (γ b ((F b).mulVec (nullDir d u))) τ = target.2.1 • canonDir F d v := by
      rw [show v = target.1 from hitBranch]
      exact targetHit.2.2.2.2
    have scaled : target.2.1 • canonDir F d v = (a * sHit) • canonDir F d v := by
      rw [start.1, start.2.1, ← scale, zero_add] at restartRead
      calc
        _ = deriv (γ b ((F b).mulVec (nullDir d u))) τ := branchVelocity.symm
        _ = a • deriv (γ b k) h := by rw [eq]; exact restartRead.2
        _ = _ := by rw [actualVelocity, smul_smul]
    have vBound : ‖canonDir F d v‖ < K :=
      velocity d (hitBase d v) (hitDir v) targetChart.1 targetChart.2.1 targetChart.2.2
    have initial := geod.2 (hitBase d v) (canonDir F d v) targetChart.1 vBound
    have self : canonHitAt F γ T (hitBase d v) (canonDir F d v) d v 1 0 :=
      ⟨zero, initial.1, by simpa only [one_smul] using initial.2.1⟩
    have low := ((estimates g F γ ρ R K T flow).2.2 R T le_rfl le_rfl
      d d v v 1 0 targetChart targetChart self).2.2.2
    have vUnit : canonDir F d v key ≠ 0 := by
      intro hz
      change (1 / 8 : ℝ) < ‖canonDir F d v key‖ at low
      rw [hz, norm_zero] at low
      norm_num at low
    have scalarEq := congrFun scaled key
    change target.2.1 * canonDir F d v key = (a * sHit) * canonDir F d v key at scalarEq
    exact (mul_right_cancel₀ vUnit scalarEq).symm

/-! ### Private AN24 contact gate helpers -/

private theorem cr_scaleFactorAnalytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (w : E → ℂ) (z : E) (a b : Bool) (analytic : AnalyticAt ℂ w z)
    (unit : a ≠ b → w z ≠ 0) :
    AnalyticAt ℂ (fun y => if a = b then (1 : ℂ) else (w y)⁻¹) z := by
  by_cases eq : a = b
  · have hf : (fun y => if a = b then (1 : ℂ) else (w y)⁻¹) = fun _ => (1 : ℂ) :=
      funext fun _ => ite_eq_left eq
    rw [hf]
    exact analyticAt_const
  · have hf : (fun y => if a = b then (1 : ℂ) else (w y)⁻¹) = fun y => (w y)⁻¹ :=
      funext fun _ => ite_eq_right eq
    rw [hf]
    exact analytic.inv (unit eq)

private theorem cr_scaleFactorUnit (s : ℂ) (a b : Bool) (unit : a ≠ b → s ≠ 0) :
    (if a = b then (1 : ℂ) else s⁻¹) ≠ 0 := by
  by_cases eq : a = b
  · rw [ite_eq_left eq]
    exact one_ne_zero
  · rw [ite_eq_right eq]
    exact inv_ne_zero (unit eq)

private theorem cr_rehitGermAt
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (estimates : T_4_2_hit_estimates) (skyEstimates : T_4_2_sky_branch_estimates)
    (restart : T_4_2_flow_reparam) (speed : T_4_2_hit_speed)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (openΩ : IsOpen Ω)
    (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point)
    (e : K5Chart ≃ Bool × Bool) (ρ R K T : ℝ)
    (geometry : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t))
        ρ R K T ∧
      IsHitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R e
        (hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R e))
    (joint : ∀ j, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (e j)) (materialSkyDomain Ω R))
    (M : K5Chart → E × P9Pt → P9Pt) (i j : K5Chart)
    (q : E × P9Pt) (hq : q.1 ∈ Ω) (holM : AnalyticAt ℂ (M i) q)
    (buffer : cr_physicalSkyOverlapBuffer R (e i) (e j) (M i q)) :
    AnalyticAt ℂ (fun z : E × P9Pt => hitTransition (fun y => F (z.1, y))
      (fun x k t => Γ (z.1, x, k, t)) T R e i j (M i z)) q ∧
    AnalyticAt ℂ (fun z : E × P9Pt => hitContactScale (fun y => F (z.1, y))
      (fun x k t => Γ (z.1, x, k, t)) T e
      (hitTransition (fun y => F (z.1, y)) (fun x k t => Γ (z.1, x, k, t)) T R e) i j (M i z)) q ∧
    hitContactScale (fun y => F (q.1, y)) (fun x k t => Γ (q.1, x, k, t)) T e
      (hitTransition (fun y => F (q.1, y)) (fun x k t => Γ (q.1, x, k, t)) T R e) i j
      (M i q) ≠ 0 := by
  let Z := E × P9Pt
  let lift := fun z : Z => (z.1, hitBase (e i) (M i z), cr_rechartHitDirection (e i) (e j) (M i z))
  let B := fun z : Z => materialSkyBranch F Γ T R (e j) (lift z)
  let a := fun z : Z => cr_cauchyRechartVelocityScale (e i) (e j) (M i z)
  let sp := fun z : Z => hitSpeed (fun y => F (z.1, y)) (fun x k t => Γ (z.1, x, k, t)) T e
    (hitTransition (fun y => F (z.1, y)) (fun x k t => Γ (z.1, x, k, t)) T R e) i j (M i z)
  have coord (r : Fin 5) : AnalyticAt ℂ (fun z : Z => M i z r) q :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) r).analyticAt _).comp holM
  have bA : AnalyticAt ℂ (fun z : Z => hitBase (e i) (M i z)) q := by
    apply analyticAt_pi_iff.mpr
    intro v
    simp only [hitBase]
    split_ifs <;> first | exact analyticAt_const | exact coord _
  have angles : AnalyticAt ℂ (fun z : Z => cr_rechartHitDirection (e i) (e j) (M i z)) q :=
    ((cr_rechartHitAngleAnalytic _ _ _ buffer.2.2.2.1).comp (f := fun z : Z => M i z 3) (coord 3)).prod
      ((cr_rechartHitAngleAnalytic _ _ _ buffer.2.2.2.2.1).comp (f := fun z : Z => M i z 4) (coord 4))
  have holLift : AnalyticAt ℂ lift q := analyticAt_fst.prod (bA.prod angles)
  have valid : lift q ∈ materialSkyDomain Ω R :=
    ⟨hq, buffer.1, buffer.2.2.2.2.2.1, buffer.2.2.2.2.2.2⟩
  have holB : AnalyticAt ℂ B q := (joint j (lift q) valid).comp (f := lift) holLift
  have holA : AnalyticAt ℂ a q :=
    (cr_scaleFactorAnalytic (fun z : Z => M i z 3) q _ _ (coord 3) buffer.2.2.2.1).fun_mul
      (cr_scaleFactorAnalytic (fun z : Z => M i z 4) q _ _ (coord 4) buffer.2.2.2.2.1)
  have aUnit (z : Z) (hz : cr_physicalSkyOverlapBuffer R (e i) (e j) (M i z)) : a z ≠ 0 :=
    mul_ne_zero (cr_scaleFactorUnit _ _ _ hz.2.2.2.1) (cr_scaleFactorUnit _ _ _ hz.2.2.2.2.1)
  have nearΩ : ∀ᶠ z in 𝓝 q, z.1 ∈ Ω :=
    continuous_fst.continuousAt.eventually_mem (openΩ.mem_nhds hq)
  have nearBuffer : ∀ᶠ z in 𝓝 q, cr_physicalSkyOverlapBuffer R (e i) (e j) (M i z) :=
    holM.continuousAt.tendsto.eventually (cr_physicalSkyOverlapBuffer_near buffer)
  have near := nearΩ.and nearBuffer
  have exactPoint : (fun z : Z => (B z).1) =ᶠ[𝓝 q] (fun z : Z => hitTransition
      (fun y => F (z.1, y)) (fun x k t => Γ (z.1, x, k, t)) T R e i j (M i z)) :=
    near.mono fun z hz => (cr_physicalTransitionFromSkyGluing branch glue e _
      (geometry z.1 hz.1).1 (geometry z.1 hz.1).2 i j (M i z) hz.2).2.symm
  have exactSpeed (z : Z) (hz : z.1 ∈ Ω)
      (good : cr_physicalSkyOverlapBuffer R (e i) (e j) (M i z)) : a z * sp z = (B z).2.1 :=
    (cr_cauchyPhysicalHitDataFromBranch branch glue estimates skyEstimates restart
      (g z.1) (fun y => F (z.1, y)) (fun x k t => Γ (z.1, x, k, t)) ρ R K T (geometry z.1 hz).1 e
      (geometry z.1 hz).2 i j (M i z) good).2.2.2
  have speedFormula : AnalyticAt ℂ (fun z : Z => (B z).2.1 / a z) q :=
    (analyticAt_fst.comp (analyticAt_snd.comp holB)).fun_div holA (aUnit q buffer)
  have holSp : AnalyticAt ℂ sp q := by
    refine speedFormula.congr ?_
    refine near.mono fun z hz => ((eq_div_iff (aUnit z hz.2)).2 ?_).symm
    rw [mul_comm]
    exact exactSpeed z hz.1 hz.2
  have geo := geometry q.1 hq
  have over := (cr_physicalTransitionFromSkyGluing branch glue e _ geo.1 geo.2 i j (M i q) buffer).1
  have spNe : sp q ≠ 0 :=
    ((speed (g q.1) (fun y => F (q.1, y)) (fun x k t => Γ (q.1, x, k, t)) ρ R K T R T K5Chart e
      _ geo.1 geo.1.1 le_rfl geo.1.2.1 le_rfl geo.2).1 i j (M i q) over).1
  exact ⟨(analyticAt_fst.comp holB).congr exactPoint, holSp.inv spNe, inv_ne_zero spNe⟩

private def cr_ContactGate {E : Type} (Ω : Set E) (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point) (T R : ℝ) (e : K5Chart ≃ Bool × Bool)
    (M : K5Chart → E × P9Pt → P9Pt) (O Tg : K5Chart → Set (E × P9Pt)) (i j : K5Chart)
    (q : E × P9Pt) : Prop :=
  q.1 ∈ Ω ∧ q ∈ O i ∧ cr_physicalSkyOverlapBuffer R (e i) (e j) (M i q) ∧
    (q.1, hitTransition (fun y => F (q.1, y)) (fun x k t => Γ (q.1, x, k, t)) T R e i j
      (M i q)) ∈ Tg j

private theorem cr_contactGate_isOpen
    (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (estimates : T_4_2_hit_estimates) (skyEstimates : T_4_2_sky_branch_estimates)
    (restart : T_4_2_flow_reparam) (speed : T_4_2_hit_speed)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : Set E) (openΩ : IsOpen Ω)
    (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
    (Γ : E × (Point × Point × ℂ) → Point)
    (e : K5Chart ≃ Bool × Bool) (ρ R K T : ℝ)
    (M : K5Chart → E × P9Pt → P9Pt) (O Tg : K5Chart → Set (E × P9Pt))
    (openO : ∀ i, IsOpen (O i)) (openTg : ∀ i, IsOpen (Tg i))
    (anM : ∀ i, AnalyticOnNhd ℂ (M i) (O i))
    (geometry : ∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t))
        ρ R K T ∧
      IsHitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R e
        (hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R e))
    (joint : ∀ j, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (e j)) (materialSkyDomain Ω R))
    (i j : K5Chart) :
    IsOpen {z : E × P9Pt | cr_ContactGate Ω F Γ T R e M O Tg i j z} := by
  refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
  have holM := anM i q hq.2.1
  have hol := (cr_rehitGermAt branch glue estimates skyEstimates restart speed Ω openΩ g F Γ e
    ρ R K T geometry joint M i j q hq.1 holM hq.2.2.1).1
  have pair : ContinuousAt (fun z : E × P9Pt => (z.1, hitTransition (fun y => F (z.1, y))
      (fun x k t => Γ (z.1, x, k, t)) T R e i j (M i z))) q :=
    continuous_fst.continuousAt.prodMk hol.continuousAt
  filter_upwards [continuous_fst.continuousAt.eventually_mem (openΩ.mem_nhds hq.1),
    (openO i).mem_nhds hq.2.1,
    holM.continuousAt.tendsto.eventually (cr_physicalSkyOverlapBuffer_near hq.2.2.1),
    pair.eventually_mem ((openTg j).mem_nhds hq.2.2.2)] with z h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private theorem cr_uniformPairRadius {E : Type} [TopologicalSpace E] (C : Set E) (S : Set P9Pt)
    (G : Set (E × P9Pt)) (cC : IsCompact C) (cS : IsCompact S) (openG : IsOpen G)
    (seed : C ×ˢ S ⊆ G) :
    ∃ (A : Set E) (r : ℝ), IsOpen A ∧ C ⊆ A ∧ 0 < r ∧
      ∀ p ∈ A, ∀ s ∈ S, ∀ z, dist z s < r → (p, z) ∈ G := by
  let U := {q : (E × P9Pt) × P9Pt | (q.1.1, q.1.2 + q.2) ∈ G}
  have openU : IsOpen U :=
    openG.preimage (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))
  have core : (C ×ˢ S) ×ˢ ({0} : Set P9Pt) ⊆ U := by
    rintro ⟨⟨p, s⟩, v⟩ ⟨hps, hv⟩
    obtain rfl := mem_singleton_iff.mp hv
    change (p, s + 0) ∈ G
    rw [add_zero]
    exact seed hps
  obtain ⟨A₁, B, openA₁, openB, keepA₁, keepB, sub⟩ :=
    generalized_tube_lemma (cC.prod cS) isCompact_singleton openU core
  obtain ⟨r, positive, small⟩ :=
    Metric.mem_nhds_iff.mp (openB.mem_nhds (keepB (mem_singleton (0 : P9Pt))))
  obtain ⟨A, S', openA, _, keepA, keepS, sub'⟩ := generalized_tube_lemma cC cS openA₁ keepA₁
  refine ⟨A, r, openA, keepA, positive, ?_⟩
  intro p hp s hs z hz
  have near : z - s ∈ ball (0 : P9Pt) r :=
    mem_ball_zero_iff.mpr (by simpa only [dist_eq_norm] using hz)
  have hsum := sub (mk_mem_prod (sub' (mk_mem_prod hp (keepS hs))) (small near))
  change (p, s + (z - s)) ∈ G at hsum
  rwa [← add_sub_assoc, add_comm s z, add_sub_cancel_right] at hsum

private theorem cr_skyTransition (i j : K5Chart) (z : P9Pt) (sky : z ∈ k5Sky) :
    k5Transition i j z ∈ k5Sky ∧
    k5Transition i j z 2 = (if i.2 = j.2 then z 2 else (z 2)⁻¹) ∧
    k5Transition i j z 4 = (if i.1 = j.1 then z 4 else (z 4)⁻¹) := by
  obtain ⟨z0, z1, z3⟩ := sky
  by_cases pi : i.1 = j.1 <;> by_cases kappa : i.2 = j.2 <;>
    simp_all [k5Transition, k5FlipPi, k5FlipKappa, k5Sky]

private theorem cr_unitDirection {u : ℂ} (inSource : ‖u‖ ≤ 1) :
    (u ≠ 0 ∧ ‖u⁻¹‖ ≤ 1) ↔ ‖u‖ = 1 := by
  constructor
  · rintro ⟨nz, inTarget⟩
    have lower := mul_le_mul_of_nonneg_right inTarget (norm_nonneg u)
    rw [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz), one_mul] at lower
    exact le_antisymm inSource lower
  · intro one
    refine ⟨?_, ?_⟩
    · intro zero
      change ‖u‖ = (1 : ℝ) at one
      rw [zero, norm_zero] at one
      exact zero_ne_one one
    · rw [norm_inv, one, inv_one]

private theorem cr_closedDirection (s : Fin 5) (a b : Bool) :
    IsClosed {z : P9Pt | a ≠ b → ‖z s‖ = 1} := by
  by_cases eq : a = b
  · have full : {z : P9Pt | a ≠ b → ‖z s‖ = 1} = univ := by
      ext z
      simp [eq]
    rw [full]
    exact isClosed_univ
  · have sphere : {z : P9Pt | a ≠ b → ‖z s‖ = 1} = {z : P9Pt | ‖z s‖ = 1} := by
      ext z
      simp [eq]
    rw [sphere]
    exact isClosed_eq (continuous_apply s).norm continuous_const

private theorem cr_compactOverlap_of_unit (i j : K5Chart) (z : P9Pt) (source : CompactModelSky z)
    (u4 : i.1 ≠ j.1 → ‖z 4‖ = 1) (u2 : i.2 ≠ j.2 → ‖z 2‖ = 1) :
    CompactModelSkyOverlap i j z := by
  obtain ⟨sky, t2, t4⟩ := cr_skyTransition i j z source.1
  have g4 (ne : i.1 ≠ j.1) := (cr_unitDirection source.2.2).mpr (u4 ne)
  have g2 (ne : i.2 ≠ j.2) := (cr_unitDirection source.2.1).mpr (u2 ne)
  refine ⟨source, ⟨fun ne => (g4 ne).1, fun ne => (g2 ne).1⟩, sky, ?_, ?_⟩
  · by_cases eq : i.2 = j.2
    · rw [t2, ite_eq_left eq]
      exact source.2.1
    · rw [t2, ite_eq_right eq]
      exact (g2 eq).2
  · by_cases eq : i.1 = j.1
    · rw [t4, ite_eq_left eq]
      exact source.2.2
    · rw [t4, ite_eq_right eq]
      exact (g4 eq).2

private theorem cr_modelSkyCompact : IsCompact {z : P9Pt | CompactModelSky z} := by
  let K := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  let j := fun q : ℂ × ℂ => (![0, 0, q.1, 0, q.2] : P9Pt)
  have hj : Continuous j := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [j] <;> fun_prop
  have eq : {z : P9Pt | CompactModelSky z} = j '' K := by
    ext z
    constructor
    · rintro ⟨⟨z0, z1, z3⟩, z2, z4⟩
      refine ⟨(z 2, z 4), ⟨?_, ?_⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_zero_right] using z2
      · simpa [Metric.mem_closedBall, dist_zero_right] using z4
      · funext k
        fin_cases k <;> simp [j, z0, z1, z3]
    · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
      exact ⟨⟨rfl, rfl, rfl⟩, by change ‖r‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hr,
        by change ‖s‖ ≤ 1; simpa [Metric.mem_closedBall, dist_zero_right] using hs⟩
  rw [eq]
  exact ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).image hj

private theorem cr_compactModelSkyOverlap_isCompact (i j : K5Chart) :
    IsCompact {z : P9Pt | CompactModelSkyOverlap i j z} := by
  let S := {z : P9Pt | CompactModelSky z}
  let U := {z : P9Pt | i.1 ≠ j.1 → ‖z 4‖ = 1}
  let V := {z : P9Pt | i.2 ≠ j.2 → ‖z 2‖ = 1}
  have core : {z : P9Pt | CompactModelSkyOverlap i j z} = (S ∩ U) ∩ V := by
    ext z
    constructor
    · rintro ⟨source, gates, target⟩
      obtain ⟨_, t2, t4⟩ := cr_skyTransition i j z source.1
      refine ⟨⟨source, ?_⟩, ?_⟩
      · intro ne
        have small := target.2.2
        rw [t4, ite_eq_right ne] at small
        exact (cr_unitDirection source.2.2).mp ⟨gates.1 ne, small⟩
      · intro ne
        have small := target.2.1
        rw [t2, ite_eq_right ne] at small
        exact (cr_unitDirection source.2.1).mp ⟨gates.2 ne, small⟩
    · rintro ⟨⟨source, u4⟩, u2⟩
      exact cr_compactOverlap_of_unit i j z source u4 u2
  rw [core]
  exact (cr_modelSkyCompact.inter_right (cr_closedDirection 4 i.1 j.1)).inter_right
    (cr_closedDirection 2 i.2 j.2)

private theorem cr_unitPoint (u : ℂ) (ht : 0 < ‖u‖) :
    ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 ∧ ‖u - (‖u‖⁻¹ : ℝ) • u‖ = |‖u‖ - 1| := by
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_cancel₀ ht.ne']
  · have e1 : u - (‖u‖⁻¹ : ℝ) • u = ((1 : ℝ) - ‖u‖⁻¹) • u := by
      rw [sub_smul, one_smul]
    have e2 : (1 - ‖u‖⁻¹) * ‖u‖ = ‖u‖ - 1 := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ ht.ne']
    rw [e1, norm_smul, Real.norm_eq_abs, ← e2, abs_mul, abs_of_pos ht]

private theorem cr_nearUnitDisc (u : ℂ) (flip : Prop) {η Rd : ℝ} (hη : 0 < η)
    (hRd : 1 < Rd) (hu : ‖u‖ < Rd) (hflip : flip → η < ‖u‖) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (flip → ‖v‖ = 1) ∧ ‖u - v‖ < max (1 - η) (Rd - 1) := by
  by_cases big : flip ∨ 1 < ‖u‖
  · have ht : 0 < ‖u‖ := by
      rcases big with h | h
      · exact hη.trans (hflip h)
      · linarith
    obtain ⟨one, d⟩ := cr_unitPoint u ht
    refine ⟨(‖u‖⁻¹ : ℝ) • u, one.le, fun _ => one, ?_⟩
    rw [d, abs_sub_lt_iff]
    constructor
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · rcases big with h | h
      · exact lt_of_lt_of_le (by linarith [hflip h]) (le_max_left _ _)
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  · rw [not_or, not_lt] at big
    refine ⟨u, big.2, fun h => (big.1 h).elim, ?_⟩
    rw [sub_self, norm_zero]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

private theorem cr_thickening_near {δ Rd η m : ℝ} (hη : 0 < η) (hRd : 1 < Rd)
    (i j : K5Chart) (z : P9Pt) (hz : z ∈ thickening m (launchOverlapCore δ Rd η i j)) :
    ∃ s, CompactModelSkyOverlap i j s ∧ dist z s < m + max δ (max (1 - η) (Rd - 1)) := by
  obtain ⟨x, hx, hzx⟩ := mem_thickening_iff.mp hz
  obtain ⟨⟨x0, x1, x3, x2, x4⟩, f2, f4⟩ := hx
  obtain ⟨v2, b2, u2, d2⟩ := cr_nearUnitDisc (x 2) (i.2 ≠ j.2) hη hRd x2 f2
  obtain ⟨v4, b4, u4, d4⟩ := cr_nearUnitDisc (x 4) (i.1 ≠ j.1) hη hRd x4 f4
  let s : P9Pt := ![0, 0, v2, 0, v4]
  have sky : CompactModelSky s := ⟨⟨rfl, rfl, rfl⟩, b2, b4⟩
  have over : CompactModelSkyOverlap i j s :=
    cr_compactOverlap_of_unit i j s sky (fun h => u4 h) (fun h => u2 h)
  have Kpos : 0 < max δ (max (1 - η) (Rd - 1)) :=
    lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
  have hxs : dist x s < max δ (max (1 - η) (Rd - 1)) := by
    rw [dist_eq_norm]
    refine (pi_norm_lt_iff Kpos).mpr fun b => ?_
    fin_cases b
    · change ‖x 0 - 0‖ < _
      rw [sub_zero]
      exact lt_of_lt_of_le x0 (le_max_left _ _)
    · change ‖x 1 - 0‖ < _
      rw [sub_zero]
      exact lt_of_lt_of_le x1 (le_max_left _ _)
    · change ‖x 2 - v2‖ < _
      exact lt_of_lt_of_le d2 (le_max_right _ _)
    · change ‖x 3 - 0‖ < _
      rw [sub_zero]
      exact lt_of_lt_of_le x3 (le_max_left _ _)
    · change ‖x 4 - v4‖ < _
      exact lt_of_lt_of_le d4 (le_max_right _ _)
  exact ⟨s, over, (dist_triangle z x s).trans_lt (add_lt_add hzx hxs)⟩

theorem S_6_2_an24_contact_radius_v2_v1
    (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    (estimates : T_4_2_hit_estimates)
    (skyEstimates : T_4_2_sky_branch_estimates)
    (restart : T_4_2_flow_reparam)
    (speed : T_4_2_hit_speed) :
    T_6_2_an24_contact_radius_v2 := by
  intro E _ _ P present Ω C openΩ CΩ compact g F Γ ρ R K T geometry joint M O Tg openO openTg
    anM mark center
  let G := fun l : K5Chart × K5Chart =>
    {q : E × P9Pt | cr_ContactGate Ω F Γ T R P.physicalChart M O Tg l.1 l.2 q}
  have openG (l : K5Chart × K5Chart) : IsOpen (G l) :=
    cr_contactGate_isOpen branch glue estimates skyEstimates restart speed Ω openΩ g F Γ
      P.physicalChart ρ R K T M O Tg openO openTg anM geometry joint l.1 l.2
  have seed (l : K5Chart × K5Chart) :
      C ×ˢ {z : P9Pt | CompactModelSkyOverlap l.1 l.2 z} ⊆ G l := by
    rintro ⟨p, s⟩ ⟨hp, hs⟩
    have hs' : CompactModelSkyOverlap l.1 l.2 s := hs
    have geo := geometry p (CΩ hp)
    have mi := (mark l.1 p hp s hs'.1).2
    refine ⟨CΩ hp, (mark l.1 p hp s hs'.1).1, ?_, ?_⟩
    · rw [mi]
      exact cr_compactModelsInPhysicalBuffer P present l.1 l.2 s hs' geo.1.1
    · have eq : hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R
          P.physicalChart l.1 l.2 (M l.1 (p, s)) =
          generationFlatToPhysical (k5Transition l.1 l.2 s) := by
        rw [mi]
        exact cr_compactPhysicalTransitionMark branch glue P present _ geo.1 geo.2 l.1 l.2 s hs'
      change (p, hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R
        P.physicalChart l.1 l.2 (M l.1 (p, s))) ∈ Tg l.2
      rw [eq]
      exact center l.2 p hp _ hs'.2.2
  have perPair (l : K5Chart × K5Chart) := cr_uniformPairRadius C _ (G l) compact
    (cr_compactModelSkyOverlap_isCompact l.1 l.2) (openG l) (seed l)
  choose A r hA using perPair
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min r
  refine ⟨Ω ∩ ⋂ l, A l, r l₀, openΩ.inter (isOpen_iInter_of_finite fun l => (hA l).1),
    fun p hp => ⟨CΩ hp, mem_iInter.mpr fun l => (hA l).2.1 hp⟩, fun p hp => hp.1,
    (hA l₀).2.2.1, ?_⟩
  intro δ Rd η m hη hRd h1 h3 h2 i j p hp z hz
  obtain ⟨s, hs, hds⟩ := cr_thickening_near hη hRd i j z hz
  have hK : max δ (max (1 - η) (Rd - 1)) < r l₀ - m :=
    max_lt (by linarith) (max_lt (by linarith) (by linarith))
  have hzs : dist z s < r l₀ := by linarith
  have gate : cr_ContactGate Ω F Γ T R P.physicalChart M O Tg i j (p, z) :=
    (hA (i, j)).2.2.2 p (mem_iInter.mp hp.2 (i, j)) s hs z (hzs.trans_le (hl₀ (i, j)))
  obtain ⟨hl, hs₁, hs₂⟩ := cr_rehitGermAt branch glue estimates skyEstimates restart speed Ω
    openΩ g F Γ P.physicalChart ρ R K T geometry joint M i j (p, z) gate.1
    (anM i (p, z) gate.2.1) gate.2.2.1
  exact ⟨gate.2.1, hl, gate.2.2.2, hs₁, hs₂⟩

end ProjectiveTwistorEinsteinGerms.Cards
