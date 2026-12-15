module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_subunit_sky_match
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_local_cross_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_flow_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_hit_slice_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_moving_subunit_sky_match
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

private theorem phase_direction_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (r : ℝ)
    (hF : IsRadialFrameOn g r F) (d : Bool × Bool)
    (x : E → Point) (D : E → ℂ × ℂ) (u : E)
    (dx : DifferentiableAt ℂ x u) (dz : DifferentiableAt ℂ D u) (hx : ‖x u‖ < r) :
    DifferentiableAt ℂ (fun v => (F (x v)).mulVec (nullDir d (D v))) u := by
  have ds (a : Bool) (i : SpinIndex) (z : ℂ) :
      DifferentiableAt ℂ (fun t => p1Spinor a t i) z := by
    unfold p1Spinor
    split_ifs <;> fun_prop
  rw [differentiableAt_pi]
  intro m
  change DifferentiableAt ℂ (fun v => ∑ i, F (x v) m i *
    (p1Spinor d.1 (D v).1 i.1 * p1Spinor d.2 (D v).2 i.2)) u
  apply DifferentiableAt.fun_sum
  intro i _
  exact (((hF.2 _ (mem_ball_zero_iff.mpr hx)).1 m i).differentiableAt.comp u dx).mul
    (((ds _ _ _).comp u dz.fst).mul ((ds _ _ _).comp u dz.snd))

theorem S_4_3_phase_subunit_sky_match_v1 (hCross : T_4_3_local_cross_hit)
    (hVel : T_4_3_joint_flow_velocity) (hSlice : T_4_3_hit_slice_coordinates)
    (hMatch : T_4_3_moving_subunit_sky_match) : T_4_3_phase_subunit_sky_match := by
  intro g F γ ρ r r₁ K Tm hr₁ hle hT hF hf hg hstay hbound κ U O φ Q lab ha hU hOverlap hQ
    i j z₀ w D τ u₀ d e p k₀ hx₀ hz₀ hz₁ hz₂ dw dD dτ hτ₀ hp hsmall hcut₁ hcut₂ hFlight
  have hr := hr₁.trans_le hle
  have w₀ : w u₀ ∈ canonChart r d := by
    rw [← hU i]
    exact hFlight.self_of_nhds.1
  obtain ⟨σ,b,v,hσ₀,hb₀,hσ,hb,hActual⟩ :=
    hCross g F γ ρ r K Tm hr hT hF hf hg hstay hbound d e (w u₀) w₀ hx₀ hp hcut₁ hcut₂
  let x := fun u => hitBase d (w u)
  let h := fun u => canonDir F d (w u)
  let k := fun (u : MPt × (ℂ × ℂ)) => (F u.1).mulVec (nullDir d (D u))
  let W := fun u => deriv (γ (x u) (h u)) (τ u)
  let pp := (p1Hat d.1,p1Hat d.2)
  let a := fun u => k u pp / W u pp
  obtain ⟨_,_,dSlice,_,_⟩ := hSlice d
  have dx : DifferentiableAt ℂ x u₀ := ((dSlice (w u₀)).fst).comp u₀ dw
  have dh : DifferentiableAt ℂ h u₀ :=
    phase_direction_diff g F r hF d x (fun u => hitDir (w u)) u₀ dx
      (((dSlice (w u₀)).snd).comp u₀ dw) w₀.1
  have hLaunch : ‖h u₀‖ < K := hbound d (x u₀) (hitDir (w u₀)) w₀.1 w₀.2.1 w₀.2.2
  have dW : DifferentiableAt ℂ W u₀ := by
    have hmem : (x u₀,h u₀,τ u₀) ∈ flowDom r K Tm :=
      ⟨w₀.1,hLaunch,hFlight.self_of_nhds.2.1⟩
    simpa only [W,Function.comp_def] using (hVel g r K Tm γ hf _ hmem).comp u₀ (dx.prodMk (dh.prodMk dτ))
  have dk : DifferentiableAt ℂ k u₀ :=
    phase_direction_diff g F r hF d Prod.fst D u₀ differentiableAt_fst dD (by simpa [u₀] using hr)
  have hcenter : W u₀ = k u₀ := by
    change deriv (γ (x u₀) (h u₀)) (τ u₀) = k u₀
    rw [hτ₀,(hf.2 _ _ w₀.1 hLaunch).2.1]
    change (F (hitBase d (w u₀))).mulVec (nullDir d (hitDir (w u₀))) =
      (F u₀.1).mulVec (nullDir d (D u₀))
    rw [hx₀,hz₀]
  have hk₀' : k u₀ pp = 1 := by
    change (F 0).mulVec (nullDir d (D u₀)) pp = 1
    simp [hF.1,pp,nullDir,p1Spinor]
  have hv₀ : W u₀ pp ≠ 0 := by rw [hcenter,hk₀']; exact one_ne_zero
  have da : ContinuousAt a u₀ :=
    (differentiableAt_pi.mp dk pp).continuousAt.div (differentiableAt_pi.mp dW pp).continuousAt hv₀
  have ha₀ : a u₀ = 1 := by simp [a,hcenter,hk₀']
  have haNear : ∀ᶠ u in 𝓝 u₀, a u ≠ 0 := da.eventually_ne (by rw [ha₀]; exact one_ne_zero)
  let t := fun u => (σ (w u) - τ u) / a u
  have dt : ContinuousAt t u₀ :=
    ((hσ.comp dw.continuousAt).sub dτ.continuousAt).div da (by rw [ha₀]; exact one_ne_zero)
  have ht₀ : t u₀ = 0 := by simp [t,hσ₀,hτ₀]
  have htNear : ∀ᶠ u in 𝓝 u₀, ‖t u‖ < Tm :=
    dt.norm.eventually_lt continuousAt_const (by simpa [ht₀] using hT)
  have db : ContinuousAt (fun u => b (w u)) u₀ := hb.comp dw.continuousAt
  have htime : ∀ᶠ u in 𝓝 u₀, ‖a u * b (w u)‖ * (Tm + ‖t u‖) < Tm := by
    exact ((da.mul db).norm.mul (continuousAt_const.add dt.norm)).eventually_lt continuousAt_const
      (by simpa [ha₀,hb₀,ht₀] using (mul_lt_mul_of_pos_right hsmall hT))
  have hxNear : ∀ᶠ u : MPt × (ℂ × ℂ) in 𝓝 u₀, ‖u.1‖ < r₁ :=
    continuous_fst.continuousAt.norm.eventually_lt continuousAt_const (by simpa [u₀] using hr₁)
  have hz₁Near : ∀ᶠ u in 𝓝 u₀, ‖(D u).1‖ < 1 :=
    dD.fst.continuousAt.norm.eventually_lt continuousAt_const hz₁
  have hz₂Near : ∀ᶠ u in 𝓝 u₀, ‖(D u).2‖ < 1 :=
    dD.snd.continuousAt.norm.eventually_lt continuousAt_const hz₂
  have hvNear := (differentiableAt_pi.mp dW pp).continuousAt.eventually_ne hv₀
  have hkNear := (differentiableAt_pi.mp dk pp).continuousAt.eventually_ne
    (show k u₀ pp ≠ 0 by rw [hk₀']; exact one_ne_zero)
  have hvRestart : ∀ᶠ u in 𝓝 u₀, a u • W u = k u := by
    filter_upwards [hFlight,hvNear,hkNear] with u hu hv hk
    obtain ⟨c,hc⟩ := hu.2.2.2
    have hpEq : W u pp = c * k u pp := congrFun hc pp
    have hcNe : c ≠ 0 := by
      intro h
      exact hv (by simp [hpEq,h])
    have hprod : a u * c = 1 := by
      change (k u pp / W u pp) * c = 1
      rw [hpEq]
      field_simp [hcNe,hk]
    have hc' : W u = c • k u := hc
    rw [hc',smul_smul,hprod,one_smul]
  have hAlt := dw.continuousAt.tendsto.eventually hActual
  filter_upwards [hFlight,hAlt,haNear,htNear,htime,hxNear,hz₁Near,hz₂Near,hvRestart]
    with u hu hcut hane htn hfuel hxn hz₁n hz₂n hrestart
  obtain ⟨hm,s,ts,_,hit⟩ := hQ u.1 hxn d.1 d.2 (D u)
  have hn₁ : p1Normal d.1 (D u).1 = (d.1,(D u).1) := by
    simp [p1Normal,hz₁n.le]
  have hn₂ : p1Normal d.2 (D u).2 = (d.2,(D u).2) := by
    simp [p1Normal,hz₂n.le]
  rw [hn₁,hn₂] at hit
  have hv : v (w u) ∈ U j := by rw [hU]; exact hcut.2.1
  have hkk : ‖k u‖ < K := hbound d u.1 (D u) (hxn.trans_le hle)
    (hz₁n.trans (by norm_num)) (hz₂n.trans (by norm_num))
  exact hMatch g F γ ρ r K Tm (fun x hx => ⟨(hg x hx).1,(hg x hx).2.2⟩) hf hstay
    κ U O φ lab ha hU hbound (fun i j w v hw hv => (hOverlap i j w v hw hv).mpr)
    i j (Q u.1 d.1 d.2 (D u)).1 (w u) (v (w u)) (Q u.1 d.1 d.2 (D u)).2
    u.1 (k u) (a u) (b (w u)) s (τ u) (σ (w u)) ts hu.1 hv hm hu.2.1
    (hxn.trans_le hle) hkk hu.2.2.1 hrestart hane hcut.2.2.1 htn hfuel hcut.2.2.2 hit

end ProjectiveTwistorEinsteinGerms.Cards
