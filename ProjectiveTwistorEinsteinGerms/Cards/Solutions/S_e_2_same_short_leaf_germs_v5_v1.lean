module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_same_short_leaf_germs_v5
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology Matrix

private theorem shortJets {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {f g : X → Y} {s : Set X}
    (ho : IsOpen s) (ha : AnalyticOnNhd ℂ f s) (he : EqOn f g s) :
    ∀ x ∈ s, f =ᶠ[𝓝 x] g ∧ ∀ k : ℕ, h5JetEq k x f g := by
  intro x hx
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact he hy
  exact ⟨h, fun _ => ⟨ha x hx, (ha x hx).congr h,
    fun j _ => (h.iteratedFDeriv ℂ j).self_of_nhds⟩⟩

variable {g : MetricField} {E : Point → Matrix Index Index ℂ}
    {R₁ r₁ ε₁ R₂ r₂ ε₂ : ℝ}
    {U₁ U₂ : Bool → Set (Fin 3 → ℂ)}
    {O₁ O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}

/-- A small product about (0,z) is mapped by the second graph into the first
hit box. Along each slice the derivative of the first hit then vanishes. -/
private theorem shortCross
    (h₁ : IsE2ShortLeafData g E R₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (h₂ : IsE2ShortLeafData g E R₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U₁ a ∩ U₂ a) :
    ∀ᶠ q : (Fin 2 → ℂ) × (Fin 3 → ℂ) in 𝓝 (0,z),
      H₁ a (Γ₂ a q.1 q.2) = q.2 ∧
      Γ₂ a q.1 q.2 ∈ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 2 ∧
      e1AlphaFree a (Γ₂ a q.1 q.2).1 = q.1 ∧ q.2 ∈ U₁ a := by
  let G := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₂ a q.1 q.2
  let B := ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) 2
  let D := ball (0 : Fin 2 → ℂ) (2*r₂) ×ˢ (U₁ a ∩ U₂ a)
  have d₁ := h₁.2.2.2.2.2.1 a
  have d₂ := h₂.2.2.2.2.2.1 a
  have h0 : (0 : Fin 2 → ℂ) ∈ ball 0 (2*r₂) :=
    mem_ball_self (mul_pos zero_lt_two (h₂.2.1.trans h₂.2.2.1))
  have hG : ContinuousAt G (0,z) := (d₂.1 (0,z) ⟨h0,hz.2⟩).continuousAt
  have hB : G (0,z) ∈ B := by
    change Γ₂ a 0 z ∈ B
    rw [(d₂.2.2.1 z hz.2).1]
    exact ⟨(d₁.2.2.1 z hz.1).2.1,(d₁.2.2.1 z hz.1).2.2.1⟩
  have ho : IsOpen D := isOpen_ball.prod
    ((h₁.2.2.2.2.1.1 a).inter (h₂.2.2.2.2.1.1 a))
  have hN : D ∩ G ⁻¹' B ∈ 𝓝 (0,z) := inter_mem (ho.mem_nhds ⟨h0,hz⟩)
    (hG.preimage_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds hB))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hN
  rw [← ball_prod_same] at hsub
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (show ((0 : Fin 2 → ℂ),z) ∈ ball 0 δ ×ˢ ball z δ from
      ⟨mem_ball_self hδ,mem_ball_self hδ⟩)] with q hq
  have hmem := hsub hq
  have hw := hmem.1.2
  have hfree := (d₂.2.2.2.1 q.2 hw.2 q.1 hmem.1.1).2.2.1
  refine ⟨?_,hmem.2,hfree,hw.1⟩
  let F := fun μ : Fin 2 → ℂ => H₁ a (Γ₂ a μ q.2)
  have hder (μ : Fin 2 → ℂ) (hμ : μ ∈ ball 0 δ) : HasFDerivAt F (0 : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ)) μ := by
    have hm := hsub (show (μ,q.2) ∈ ball 0 δ ×ˢ ball z δ from ⟨hμ,hq.2⟩)
    have hd := (d₂.2.2.2.1 q.2 hw.2 μ hm.1.1).2.2.2
    have hc := ((d₁.2.1 (Γ₂ a μ q.2) hm.2).differentiableAt.hasFDerivAt).comp μ hd
    have hz' := d₁.2.2.2.2.1 (Γ₂ a μ q.2) hm.2
    suffices fderiv ℂ F μ = 0 by
      rw [← this]
      exact (show DifferentiableAt ℂ F μ from hc.differentiableAt).hasFDerivAt
    change fderiv ℂ (H₁ a ∘ (fun t => Γ₂ a t q.2)) μ = 0
    rw [hc.fderiv]
    symm
    apply ContinuousLinearMap.ext
    intro v
    change 0 = fderiv ℂ (H₁ a) (Γ₂ a μ q.2)
      (v 0 • e1AlphaFieldNorm g E a 0 (Γ₂ a μ q.2) +
       v 1 • e1AlphaFieldNorm g E a 1 (Γ₂ a μ q.2))
    rw [map_add, map_smul, map_smul, hz' 0, hz' 1, smul_zero, smul_zero, zero_add]
  have hh : F q.1 = F 0 := isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (0 : Fin 2 → ℂ) δ).isPreconnected
    (fun μ hμ => (hder μ hμ).differentiableAt.differentiableWithinAt)
    (fun μ hμ => (hder μ hμ).fderiv) hq.1 (mem_ball_self hδ)
  refine hh.trans ?_
  change H₁ a (Γ₂ a 0 q.2) = q.2
  rw [(d₂.2.2.1 q.2 hw.2).1,(d₁.2.2.1 q.2 hw.1).2.2.2]

private theorem shortGerms
    (h₁ : IsE2ShortLeafData g E R₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (h₂ : IsE2ShortLeafData g E R₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (a : Bool) (z : Fin 3 → ℂ) (hz : z ∈ U₁ a ∩ U₂ a) :
    ((fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2) =ᶠ[𝓝 (0,z)]
      fun q => Γ₂ a q.1 q.2) ∧ H₁ a =ᶠ[𝓝 (e1AlphaSection a z)] H₂ a := by
  have hc := shortCross h₁ h₂ a z hz
  have d₁ := h₁.2.2.2.2.2.1 a
  have d₂ := h₂.2.2.2.2.2.1 a
  constructor
  · filter_upwards [hc] with q hq
    have hu : H₁ a (Γ₂ a q.1 q.2) ∈ U₁ a := by rw [hq.1]; exact hq.2.2.2
    have hv := (d₁.2.2.2.2.2 _ hq.2.1 hu).2
    rw [hq.2.2.1,hq.1] at hv
    exact hv
  · let p := e1AlphaSection a z
    have hs := d₂.2.2.1 z hz.2
    have hp : p ∈ ball (0 : Point) r₂ ×ˢ ball (0 : ℂ) 2 := ⟨hs.2.1,hs.2.2.1⟩
    have hf : e1AlphaFree a p.1 = 0 := by
      have h0 : (0 : Fin 2 → ℂ) ∈ ball 0 (2*r₂) :=
        mem_ball_self (mul_pos zero_lt_two (h₂.2.1.trans h₂.2.2.1))
      have he := (d₂.2.2.2.1 z hz.2 0 h0).2.2.1
      rw [hs.1] at he
      exact he
    have hfree : ContinuousAt (fun u : Point × ℂ => e1AlphaFree a u.1) p := by
      cases a
      · exact continuousAt_pi.mpr (fun A =>
          (continuous_apply (A,(1 : SpinIndex))).continuousAt.comp continuousAt_fst)
      · exact continuousAt_pi.mpr (fun A =>
          (continuous_apply (A,(0 : SpinIndex))).continuousAt.comp continuousAt_fst)
    have hH := (d₂.2.1 p hp).continuousAt
    have hHz : H₂ a p = z := hs.2.2.2
    have ht : Tendsto (fun u : Point × ℂ => (e1AlphaFree a u.1, H₂ a u)) (𝓝 p) (𝓝 (0,z)) := by
      have hi : Tendsto (fun u : Point × ℂ => (e1AlphaFree a u.1, H₂ a u))
          (𝓝 p) (𝓝 (e1AlphaFree a p.1,H₂ a p)) := (hfree.prodMk hH).tendsto
      rwa [hf,hHz] at hi
    have hU := hH.preimage_mem_nhds ((h₂.2.2.2.2.1.1 a).mem_nhds
      (show H₂ a p ∈ U₂ a by rw [hHz]; exact hz.2))
    filter_upwards [ht.eventually hc, (isOpen_ball.prod isOpen_ball).mem_nhds hp, hU]
      with u hu hu' hu''
    have he : H₁ a (Γ₂ a (e1AlphaFree a u.1) (H₂ a u)) = H₂ a u := hu.1
    rwa [(d₂.2.2.2.2.2 u hu' hu'').2] at he

/-- Holomorphy of the opposite transition follows from the initialized
section, reciprocal direction and analytic hit. -/
private theorem shortOppAnalytic
    (h : IsE2ShortLeafData g E R₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁) (a : Bool) :
    AnalyticOnNhd ℂ (φ₁ a (!a)) (O₁ a (!a)) := by
  intro z hz
  have d := h.2.2.2.2.2.1 a
  have hu := (h.2.2.2.2.1.2.1 a (!a)).2 hz
  have hd := h.2.2.2.2.2.2.1 a z hz
  have h0 : (0 : Fin 2 → ℂ) ∈ ball 0 (2*r₁) :=
    mem_ball_self (mul_pos zero_lt_two (h.2.1.trans h.2.2.1))
  have hs : AnalyticAt ℂ (e1AlphaSection a) z := by
    have hg : AnalyticAt ℂ (fun w => Γ₁ a 0 w) z :=
      (d.1 (0,z) ⟨h0,hu⟩).comp (f := fun w : Fin 3 → ℂ => ((0 : Fin 2 → ℂ),w))
        (x := z) (analyticAt_const.prod analyticAt_id)
    apply hg.congr
    filter_upwards [(h.2.2.2.2.1.1 a).mem_nhds hu] with w hw
    exact (d.2.2.1 w hw).1
  let J := fun w => ((e1AlphaSection a w).1,(e1AlphaSection a w).2⁻¹)
  have hJ : AnalyticAt ℂ J z := by
    have hfst : AnalyticAt ℂ (fun w => (e1AlphaSection a w).1) z := analyticAt_fst.comp hs
    have hsnd : AnalyticAt ℂ (fun w => (e1AlphaSection a w).2) z := analyticAt_snd.comp hs
    exact hfst.prod (hsnd.inv hd.1)
  have hc : AnalyticAt ℂ (fun w => H₁ (!a) (J w)) z :=
    ((h.2.2.2.2.2.1 (!a)).2.1 (J z) ⟨(d.2.2.1 z hu).2.1,hd.2.1⟩).comp
      (f := J) (x := z) hJ
  apply hc.congr
  filter_upwards [(h.2.2.2.2.1.2.1 a (!a)).1.mem_nhds hz] with w hw
  exact (h.2.2.2.2.2.2.1 a w hw).2.2

/-- First compare the initialized graphs and hits at each section point.
Continue each graph separately in its free variable, so the transverse opens
need not be connected. Continue hits on the common product of balls and
evaluate them at the reciprocal section to compare opposite transitions. -/
theorem S_e_2_same_short_leaf_germs_v5_v1 : T_e_2_same_short_leaf_germs_v5 := by
  intro g E R₁ r₁ ε₁ R₂ r₂ ε₂ U₁ U₂ O₁ O₂ φ₁ φ₂ H₁ H₂ Γ₁ Γ₂ h₁ h₂ a
  let D := ball (0 : Fin 2 → ℂ) (2*r₁) ∩ ball 0 (2*r₂)
  let Z := U₁ a ∩ U₂ a
  let B := (ball (0 : Point) r₁ ∩ ball 0 r₂) ×ˢ ball (0 : ℂ) 2
  let G₁ := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2
  let G₂ := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₂ a q.1 q.2
  have d₁ := h₁.2.2.2.2.2.1 a
  have d₂ := h₂.2.2.2.2.2.1 a
  have hD : (0 : Fin 2 → ℂ) ∈ D :=
    ⟨mem_ball_self (mul_pos zero_lt_two (h₁.2.1.trans h₁.2.2.1)),
      mem_ball_self (mul_pos zero_lt_two (h₂.2.1.trans h₂.2.2.1))⟩
  have hZ : IsOpen Z := (h₁.2.2.2.2.1.1 a).inter (h₂.2.2.2.2.1.1 a)
  have hcentral : ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ), ![0,0,ζ] ∈ Z := by
    intro ζ hζ
    exact ⟨(h₁.2.2.2.2.2.2.2.2.2.1 a ζ hζ).2,(h₂.2.2.2.2.2.2.2.2.2.1 a ζ hζ).2⟩
  have hsec (z) (hz : z ∈ Z) : e1AlphaSection a z ∈ B :=
    ⟨⟨(d₁.2.2.1 z hz.1).2.1,(d₂.2.2.1 z hz.2).2.1⟩,(d₁.2.2.1 z hz.1).2.2.1⟩
  have hG₁ : AnalyticOnNhd ℂ G₁ (D ×ˢ Z) := fun q hq => d₁.1 q ⟨hq.1.1,hq.2.1⟩
  have hG₂ : AnalyticOnNhd ℂ G₂ (D ×ˢ Z) := fun q hq => d₂.1 q ⟨hq.1.2,hq.2.2⟩
  have hge : EqOn G₁ G₂ (D ×ˢ Z) := by
    rintro ⟨μ,z⟩ ⟨hμ,hz⟩
    let i := fun t : Fin 2 → ℂ => (t,z)
    have hi (t) : AnalyticAt ℂ i t := analyticAt_id.prod analyticAt_const
    have ha : AnalyticOnNhd ℂ (G₁ ∘ i) D :=
      fun t ht => (hG₁ (i t) ⟨ht,hz⟩).comp (hi t)
    have hb : AnalyticOnNhd ℂ (G₂ ∘ i) D :=
      fun t ht => (hG₂ (i t) ⟨ht,hz⟩).comp (hi t)
    have hc : IsPreconnected D :=
      ((convex_ball (0 : Fin 2 → ℂ) (2*r₁)).inter (convex_ball 0 (2*r₂))).isPreconnected
    have he : G₁ ∘ i =ᶠ[𝓝 0] G₂ ∘ i :=
      (hi 0).continuousAt.tendsto.eventually (shortGerms h₁ h₂ a z hz).1
    exact ha.eqOn_of_preconnected_of_eventuallyEq hb hc hD he hμ
  have hg := shortJets ((isOpen_ball.inter isOpen_ball).prod hZ) hG₁ hge
  have hA (b : Bool) : AnalyticOnNhd ℂ (H₁ b) B := fun p h =>
    (h₁.2.2.2.2.2.1 b).2.1 p ⟨h.1.1,h.2⟩
  have hhe (b : Bool) : EqOn (H₁ b) (H₂ b) B := by
    have hC : AnalyticOnNhd ℂ (H₂ b) B := fun p h =>
      (h₂.2.2.2.2.2.1 b).2.1 p ⟨h.1.2,h.2⟩
    have hc : IsPreconnected B :=
      (((convex_ball (0 : Point) r₁).inter (convex_ball 0 r₂)).prod (convex_ball (0 : ℂ) 2)).isPreconnected
    have hz' : ![0,0,(0 : ℂ)] ∈ U₁ b ∩ U₂ b :=
      ⟨(h₁.2.2.2.2.2.2.2.2.2.1 b 0 (mem_ball_self (by norm_num))).2,
       (h₂.2.2.2.2.2.2.2.2.2.1 b 0 (mem_ball_self (by norm_num))).2⟩
    have hs' := (h₁.2.2.2.2.2.1 b).2.2.1 _ hz'.1
    have ht' := (h₂.2.2.2.2.2.1 b).2.2.1 _ hz'.2
    have hm : e1AlphaSection b ![0,0,(0 : ℂ)] ∈ B :=
      ⟨⟨hs'.2.1,ht'.2.1⟩,hs'.2.2.1⟩
    exact (hA b).eqOn_of_preconnected_of_eventuallyEq hC hc hm
      (shortGerms h₁ h₂ b _ hz').2
  have hh := shortJets ((isOpen_ball.inter isOpen_ball).prod isOpen_ball) (hA a) (hhe a)
  refine ⟨?_,hg,hh,?_,hcentral,?_⟩
  · intro z hz
    have hg' := hg (0,z) ⟨hD,hz⟩
    have hh' := hh _ (hsec z hz)
    exact ⟨hg'.1,hh'.1,fun k => ⟨hg'.2 k,hh'.2 k⟩⟩
  · have hO₁ := h₁.2.2.2.2.1.2.1 a (!a)
    have hO₂ := h₂.2.2.2.2.1.2.1 a (!a)
    refine shortJets (hO₁.1.inter hO₂.1) (fun z hz => shortOppAnalytic h₁ a z hz.1) ?_
    intro z hz
    have hp := hsec z ⟨hO₁.2 hz.1,hO₂.2 hz.2⟩
    have hs₁ := h₁.2.2.2.2.2.2.1 a z hz.1
    have hs₂ := h₂.2.2.2.2.2.2.1 a z hz.2
    rw [← hs₁.2.2,← hs₂.2.2]
    exact hhe (!a) ⟨hp.1,hs₁.2.1⟩
  · intro ζ hζ
    have hlo : (4 / 3 : ℝ)⁻¹ < ‖ζ‖ := by rw [hζ]; norm_num
    have hhi : ‖ζ‖ < (4 / 3 : ℝ) := by rw [hζ]; norm_num
    exact ⟨(h₁.2.2.2.2.2.2.2.2.2.2 ζ hlo hhi).1,(h₂.2.2.2.2.2.2.2.2.2.2 ζ hlo hhi).1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
