module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_open_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp Filter Topology Metric Set
open scoped Matrix
private theorem shortSlice_hitBase_diff (c : Bool × Bool) : Differentiable ℂ (hitBase c) := by
  intro w
  rw [differentiableAt_pi]
  intro p
  have hl : ∀ i : Fin 5, DifferentiableAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => differentiableAt_pi.mp differentiableAt_id i
  show DifferentiableAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact differentiableAt_const 0
  · exact hl 0
  · exact hl 1
  · exact hl 2

private theorem shortSlice_nullDir_diff (c : Bool × Bool) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => nullDir c (w 3, w 4)) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  have hl : ∀ i : Fin 5, Differentiable ℂ (fun w : Fin 5 → ℂ => w i) :=
    fun i w => differentiableAt_pi.mp differentiableAt_id i
  intro w
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 (w 3)).comp w (hl 3 w)).mul ((hs c.2 p.2 (w 4)).comp w (hl 4 w))

/-- The chart direction is holomorphic where the frame is. -/
private theorem shortSlice_canonDir_diff (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hfun : canonDir F c = fun w => (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hfun, differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  have h1 := ((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (shortSlice_hitBase_diff c w)
  have h2 := differentiableAt_pi.mp (shortSlice_nullDir_diff c w) b
  exact h1.mul h2

theorem S_4_2_short_open_slice_v1 (est : T_4_2_hit_estimates) (spin : T_4_2_null_readout) :
    T_4_2_short_open_slice := by
  intro g F γ ρ₀ R K T r hf c w t hw ht O P hP ho
  dsimp only
  intro rep
  let X := hitBase c
  let K₀ := canonDir F c
  let A := fun w' => (X w',K₀ w',t)
  let G := fun b : Point × Point × ℂ => γ b.1 b.2.1 b.2.2
  let V := fun w' => deriv (γ (X w') (K₀ w')) t
  have eh := (est g F γ ρ₀ R K T hf).1
  obtain ⟨_,_,_,_,_,hF,_,_,_,ha,_,hvel,_⟩ := hf
  have hx : Continuous X := (shortSlice_hitBase_diff c).continuous
  have hk : ContinuousAt K₀ w := (shortSlice_canonDir_diff g F R hF c w hw.1).continuousAt
  have hac : ContinuousAt A w := hx.continuousAt.prodMk (hk.prodMk continuousAt_const)
  have hdom (w' : Fin 5 → ℂ) (h : w' ∈ canonChart R c) : A w' ∈ flowDom R K T :=
    ⟨h.1,(eh c w' h.1 h.2.1 h.2.2).2.2,ht⟩
  have ehit : ∀ᶠ w' in 𝓝 w, w' ∈ canonChart R c := by
    have hopen : IsOpen (canonChart R c) := (isOpen_lt hx.norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3:Fin 5)).norm continuous_const).inter
       (isOpen_lt (continuous_apply (4:Fin 5)).norm continuous_const))
    exact hopen.mem_nhds hw
  have hpos : ContinuousAt (fun w' => G (A w')) w := (ha _ (hdom w hw)).continuousAt.comp hac
  let e : Point × Point × ℂ := (0,0,1)
  have hd (w' : Fin 5 → ℂ) (h : w' ∈ canonChart R c) : V w' = fderiv ℂ G (A w') e := by
    have hG : HasFDerivAt G (fderiv ℂ G (A w')) (A w') := (ha _ (hdom w' h)).differentiableAt.hasFDerivAt
    exact (hG.comp_hasDerivAt t
      ((hasDerivAt_const t (X w')).prodMk ((hasDerivAt_const t (K₀ w')).prodMk (hasDerivAt_id t)))).deriv
  have hv : ContinuousAt V w := by
    have dc : ContinuousAt (fun b => fderiv ℂ G b e) (A w) :=
      ((ContinuousLinearMap.apply ℂ Point e).continuous.tendsto _).comp (ha.fderiv _ (hdom w hw)).continuousAt
    exact (dc.comp hac).congr_of_eventuallyEq (ehit.mono fun w' h => hd w' h)
  obtain ⟨q,hq,hxq,hvq⟩ := rep
  have hcone : IsOpen ((Quotient.mk (shortLineSetoid g r)) ⁻¹' O) := ho.preimage continuous_quotient_mk'
  obtain ⟨U,hU,hUeq⟩ := isOpen_induced_iff.mp hcone
  have hUq : (G (A w), V w) ∈ U := by
    have hm : q ∈ (Quotient.mk (shortLineSetoid g r)) ⁻¹' O  := by
      change Quotient.mk _ q ∈ O
      exact hq.symm ▸ hP
    rw [← hUeq] at hm
    change (q.val.1,q.val.2) ∈ U at hm
    simpa only [hxq,hvq] using hm
  have hball : ‖(toLp 2 (G (A w)) : EuclideanSpace ℂ Index)‖ < r  := by
    have h := q.property.1
    rw [hxq] at h
    exact h
  have hkeep := (hpos.prodMk hv).tendsto (hU.mem_nhds hUq)
  have hsp := ((PiLp.continuous_toLp 2 _).continuousAt.comp hpos).norm.eventually_lt continuousAt_const hball
  have hn : V w ≠ 0  := by
    have h := q.property.2.1
    rw [hvq] at h
    exact h
  filter_upwards [ehit,hkeep,hsp,hv.eventually_ne hn] with w' hm hu hb hn'
  let x := X w'
  let k := K₀ w'
  let v := nullDir c (hitDir w')
  have hnull : metricPair (g x) k k = 0 := by
    have he : metricPair (((F x)ᵀ * g x) * F x) v v = metricPair (g x) k k := by
      unfold metricPair
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
      rfl
    rw [← he,(hF.2 x (mem_ball_zero_iff.mpr hm.1)).2.1]
    exact spin.1 c (hitDir w')
  let z : ShortNullCone g r := ⟨(G (A w'), V w'),hb,hn',
    (hvel x k t hm.1 (hdom w' hm).2.1 ht).2.trans hnull⟩
  refine ⟨Quotient.mk _ z,?_,z,rfl,rfl,rfl⟩
  change z ∈ (Quotient.mk (shortLineSetoid g r)) ⁻¹' O
  rw [← hUeq]
  exact hu
end ProjectiveTwistorEinsteinGerms.Cards
