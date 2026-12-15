module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_local_cross_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_family_flow_component
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_transverse_time
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_hit_slice_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_flow_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_chart_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_metric_conservation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators Matrix

private theorem cross_launch_diff (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (r : ℝ) (hF : IsRadialFrameOn g r F) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (dx : DifferentiableAt ℂ (hitBase c) w) (hw : ‖hitBase c w‖ < r) :
    DifferentiableAt ℂ (canonDir F c) w := by
  have ds (a : Bool) (s : SpinIndex) (z : ℂ) : DifferentiableAt ℂ (fun t => p1Spinor a t s) z := by
    unfold p1Spinor
    split_ifs <;> fun_prop
  have dz (i : Fin 5) : DifferentiableAt ℂ (fun z : Fin 5 → ℂ => z i) w :=
    differentiableAt_pi.mp differentiableAt_id i
  rw [differentiableAt_pi]
  intro m
  change DifferentiableAt ℂ (fun u => ∑ b, F (hitBase c u) m b *
    (p1Spinor c.1 (u 3) b.1 * p1Spinor c.2 (u 4) b.2)) w
  apply DifferentiableAt.fun_sum
  intro b _
  exact (((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w dx).mul
    (((ds _ _ _).comp w (dz 3)).mul ((ds _ _ _).comp w (dz 4)))

theorem S_4_3_local_cross_hit_v1 (hC : T_4_3_family_flow_component)
    (hClock : T_4_3_plaque_transverse_time) (hSlice : T_4_3_hit_slice_coordinates)
    (hJ : T_4_3_joint_flow_velocity) (hRead : T_4_3_fixed_chart_null_readout)
    (hCons : T_4_2_geodesic_metric_conservation) (hNull : T_4_2_null_readout) :
    T_4_3_local_cross_hit := by
  intro g F γ ρ r K Tm hr hT hF hflow hg hstay hbound c d w₀ p k₀ hw hx₀ hk₀ hz₁ hz₂
  let x := hitBase c
  let k := canonDir F c
  obtain ⟨_,_,dx,_,_⟩ := hSlice c
  have hbase : Differentiable ℂ x := fun w => (dx w).fst
  have hang : Differentiable ℂ hitDir := fun w => (dx w).snd
  have hchart : ∀ᶠ w in 𝓝 w₀, w ∈ canonChart r c := by
    have hx : ∀ᶠ w in 𝓝 w₀, ‖x w‖ < r :=
      ((hbase w₀).continuousAt.norm).eventually_lt continuousAt_const hw.1
    have hz₁ : ∀ᶠ w in 𝓝 w₀, ‖(hitDir w).1‖ < 2 :=
      ((hang w₀).fst.continuousAt.norm).eventually_lt continuousAt_const hw.2.1
    have hz₂ : ∀ᶠ w in 𝓝 w₀, ‖(hitDir w).2‖ < 2 :=
      ((hang w₀).snd.continuousAt.norm).eventually_lt continuousAt_const hw.2.2
    filter_upwards [hx,hz₁,hz₂] with w h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  have hK (w : Fin 5 → ℂ) (hw : w ∈ canonChart r c) : ‖k w‖ < K :=
    hbound c (x w) (hitDir w) hw.1 hw.2.1 hw.2.2
  have hdiff : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ x w ∧ DifferentiableAt ℂ k w :=
    hchart.mono fun w h => ⟨hbase w,cross_launch_diff g F r hF c w (hbase w) h.1⟩
  let H := fun u : (Fin 5 → ℂ) × ℂ => γ (x u.1) (k u.1) u.2 p
  have h := hC g γ r K Tm hflow hT x k w₀ p hw.1 (hK w₀ hw) hdiff
  have hzero : H (w₀,0) = 0 := h.2.1.trans (congrFun hx₀ p)
  have htrans : deriv (fun t : ℂ => H (w₀,t)) 0 ≠ 0 := h.2.2.symm ▸ hk₀
  obtain ⟨e,he,heq,de,hroot⟩ := hClock w₀ H h.1 htrans
  rw [hzero] at de hroot
  let j := fun w : Fin 5 → ℂ => (w,(0 : ℂ))
  let σ := fun w : Fin 5 → ℂ => (e.symm (j w)).2
  have he₀ : e (w₀,0) = (w₀,0) := by rw [heq,hzero]
  have hBack : e.symm (w₀,0) = (w₀,0) := by
    calc
      e.symm (w₀,0) = e.symm (e (w₀,0)) := congrArg e.symm he₀.symm
      _ = (w₀,0) := e.left_inv he
  have hσ₀ : σ w₀ = 0 := congrArg Prod.snd hBack
  have dj : Differentiable ℂ j := differentiable_id.prodMk (differentiable_const (0 : ℂ))
  have hj : Tendsto j (𝓝 w₀) (𝓝 (w₀,0)) := (dj w₀).continuousAt.tendsto
  have dσ : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ σ w := by
    have hde := hj.eventually (de.eventually (by decide))
    exact hde.mono fun w h => ((h.differentiableAt (by decide)).comp w (dj w)).snd
  have tσ : Tendsto σ (𝓝 w₀) (𝓝 (0 : ℂ)) := by
    rw [← hσ₀]
    exact dσ.self_of_nhds.continuousAt.tendsto
  have htime : ∀ᶠ w in 𝓝 w₀, ‖σ w‖ < Tm :=
    (tσ.eventually (ball_mem_nhds _ hT)).mono fun _ h => mem_ball_zero_iff.mp h
  let X := fun w => γ (x w) (k w) (σ w)
  let V := fun w => deriv (γ (x w) (k w)) (σ w)
  have hinitial := hflow.2 (x w₀) (k w₀) hw.1 (hK w₀ hw)
  have hX₀ : X w₀ = 0 := by change γ (x w₀) (k w₀) (σ w₀) = 0; rw [hσ₀,hinitial.1]; exact hx₀
  have hV₀ : V w₀ = k₀ := by change deriv (γ (x w₀) (k w₀)) (σ w₀) = _; rw [hσ₀,hinitial.2.1]
  have hDom : IsOpen (flowDom r K Tm) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hnext : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ X w ∧ DifferentiableAt ℂ V w ∧
      metricPair (g (X w)) (V w) (V w) = 0 := by
    filter_upwards [hchart,htime,hdiff,dσ] with w hw ht hd hs
    have hu : (x w,k w,σ w) ∈ flowDom r K Tm := ⟨hw.1,hK w hw,ht⟩
    have df := hd.1.prodMk (hd.2.prodMk hs)
    have dγ : DifferentiableAt ℂ (fun u : Point × Point × ℂ => γ u.1 u.2.1 u.2.2)
        (x w,k w,σ w) := hflow.1.differentiableAt (hDom.mem_nhds hu)
    have dV : DifferentiableAt ℂ (fun u : Point × Point × ℂ => deriv (γ u.1 u.2.1) u.2.2)
        (x w,k w,σ w) := hJ g r K Tm γ hflow _ hu
    have dx' : DifferentiableAt ℂ X w := by simpa only [X,Function.comp_def] using dγ.comp w df
    have dv' : DifferentiableAt ℂ V w := by simpa only [V,Function.comp_def] using dV.comp w df
    refine ⟨dx',dv',?_⟩
    change metricPair (g (γ (x w) (k w) (σ w))) (deriv (γ (x w) (k w)) (σ w))
      (deriv (γ (x w) (k w)) (σ w)) = 0
    rw [hCons g ρ r K Tm γ hg hflow hstay _ _ _ hw.1 (hK w hw) ht]
    have hFmetric := (hF.2 (x w) (mem_ball_zero_iff.mpr hw.1)).2.1
    let n := nullDir c (hitDir w)
    have hnull := hNull.1 c (hitDir w)
    change metricPair metric n n = 0 at hnull
    rw [← hFmetric] at hnull
    unfold metricPair at hnull
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose] at hnull
    exact hnull
  have hVp : V w₀ p ≠ 0 := by rwa [hV₀]
  obtain ⟨z,b,hb₀,hz₀,hread⟩ := hRead g r F hr hF X V w₀ d hX₀ hVp hnext
  rw [hV₀] at hb₀ hz₀
  obtain ⟨P,_,_,_,hcoords⟩ := hSlice d
  let w' := fun w => P (X w,z w)
  have hxNear : ∀ᶠ w in 𝓝 w₀, ‖X w‖ < r :=
    hnext.self_of_nhds.1.continuousAt.norm.eventually_lt continuousAt_const (by simp [hX₀,hr])
  have z₁Near : ∀ᶠ w in 𝓝 w₀, ‖(z w).1‖ < 2 :=
    hread.self_of_nhds.1.fst.continuousAt.norm.eventually_lt continuousAt_const (by rwa [hz₀,hb₀])
  have z₂Near : ∀ᶠ w in 𝓝 w₀, ‖(z w).2‖ < 2 :=
    hread.self_of_nhds.1.snd.continuousAt.norm.eventually_lt continuousAt_const (by rwa [hz₀,hb₀])
  refine ⟨σ,b,w',hσ₀,hb₀,dσ.self_of_nhds.continuousAt,hread.self_of_nhds.2.1.continuousAt,?_⟩
  filter_upwards [hchart,htime,hj.eventually hroot,hread,hxNear,z₁Near,z₂Near] with w hw ht hm hb hx h₁ h₂
  have hxCut : X w p = 0 := hm.2
  have hhit := hcoords (X w,z w) hxCut
  have hx' : hitBase d (w' w) = X w := congrArg Prod.fst hhit
  have hz' : hitDir (w' w) = z w := congrArg Prod.snd hhit
  have hchart' : w' w ∈ canonChart r d := by
    change ‖hitBase d (w' w)‖ < r ∧ ‖(hitDir (w' w)).1‖ < 2 ∧ ‖(hitDir (w' w)).2‖ < 2
    rw [hx',hz']
    exact ⟨hx,h₁,h₂⟩
  refine ⟨hw,hchart',hb.2.2.1,ht,hx'.symm,?_⟩
  change V w = b w • (F (hitBase d (w' w))).mulVec (nullDir d (hitDir (w' w)))
  rw [hx',hz']
  exact hb.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards
