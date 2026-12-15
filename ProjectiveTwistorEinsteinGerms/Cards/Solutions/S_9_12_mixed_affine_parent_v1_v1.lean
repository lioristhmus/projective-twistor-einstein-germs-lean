module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_affine_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_join_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 4000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology

/- Choose an inner target ball mapping into the source window. The
source ball need not map into this smaller target ball. -/
private lemma mixedAffineBox {A : Type} [MetricSpace A]
    {s : A} {w z : P9Pt} {a : ℝ} {U : Set A} {V : Set P9Pt}
    {g : A → P9Pt → P9Pt} (ha : 0 < a) (hu : U ∈ 𝓝 s) (hv : V ∈ 𝓝 z)
    (hg : ContinuousAt (fun x : A × P9Pt => g x.1 x.2) (s,w)) (hgz : g s w = z) :
    ∃ η ε : ℝ, 0 < η ∧ η ≤ ε ∧ ε ≤ a ∧ ball s η ⊆ U ∧ ball z ε ⊆ V ∧
      ∀ t ∈ ball s η, MapsTo (g t) (ball w η) (ball z ε) := by
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hv
  let ε := min r a
  have hε : 0 < ε := lt_min hr ha
  have hmem : ∀ᶠ x : A × P9Pt in 𝓝 (s,w), g x.1 x.2 ∈ ball z ε :=
    hg.preimage_mem_nhds (isOpen_ball.mem_nhds (show g s w ∈ ball z ε by
      rw [hgz]; exact mem_ball_self hε))
  obtain ⟨d,hd,hbox⟩ := Metric.eventually_nhds_iff.mp hmem
  refine ⟨min ε (min b d),ε,lt_min hε (lt_min hb hd),min_le_left _ _,min_le_right _ _,
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hb',
    (ball_subset_ball (min_le_left _ _)).trans hr',?_⟩
  intro t ht y hy
  have h : min ε (min b d) ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  apply hbox (y := (t,y))
  rw [Prod.dist_eq]
  exact max_lt ((mem_ball.mp ht).trans_le h) ((mem_ball.mp hy).trans_le h)

private lemma mixedAffineJets {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {x : A} {f g : A → E}
    (hg : AnalyticAt ℂ g x) (he : f =ᶠ[𝓝 x] g) (n : ℕ) : h5JetEq n x f g :=
  ⟨hg.congr he.symm,hg,fun j _ => (he.iteratedFDeriv ℂ j).eq_of_nhds⟩

private lemma mixedAffineGerm {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {x : A} {f g : A → E}
    (hf : AnalyticAt ℂ f x) (he : f =ᶠ[𝓝 x] g) (n : ℕ) : h5JetEq n x f g :=
  ⟨hf,hf.congr he,fun j _ => (he.iteratedFDeriv ℂ j).eq_of_nhds⟩

private lemma mixedAffineCancel {c : ℂ} (hc : c ≠ 0) (d u : ℂ) :
    c * (c⁻¹ * u + d) + -c * d = u ∧
    c⁻¹ * (c * u + -c * d) + d = u := by
  rw [neg_mul, mul_add, mul_inv_cancel_left₀ hc, mul_add, inv_mul_cancel_left₀ hc,
    mul_neg, inv_mul_cancel_left₀ hc]
  constructor <;> ring

private lemma mixedAffineRead {τ c t u m a b v : ℂ} (hτ : τ = u⁻¹ * v + b)
    (ht : v = m⁻¹ * t + a) (hc : c = u * m) :
    τ - c⁻¹ * t = u⁻¹ * a + b ∧
    ∀ r : ℂ, c⁻¹ * r + (τ - c⁻¹ * t) = u⁻¹ * (m⁻¹ * r + a) + b := by
  rw [hτ,ht,hc,mul_inv_rev]
  constructor
  · ring
  · intro r
    ring

/-- Retain the mixed contact graph, then pull the analytic generated
clock back by the parameter chart. Prove cancellation on open products
before passing to jets. Identify these same representatives on each
fibre by composing the two actual calibrated transitions. -/
theorem S_9_12_mixed_affine_parent_v1_v1
    (parent : T_9_12_mixed_parent_v1)
    (join : T_9_12_mixed_clock_join_v1) : T_9_12_mixed_affine_parent_v1 := by
  intro m k ι P a W B ℓ ℓMax K Cc Tb Tin O Ω R T G A φ γ center δ r H τH
    ha hP hw hW hB hH e s₀ p D S Y E ψ agrees ready hready I z₀ hz₀ σ j hj M X q U f τ c
  obtain ⟨ρ,g,h⟩ := parent hP hW hB hH e s₀ hready I z₀ hz₀ j hj
  let Param := H1PassiveParameterV1 k
  let N := ball s₀ ρ
  let Z := ball z₀ ρ
  let Z' := ball (f s₀ z₀) ρ
  have hρ : 0 < ρ := h.1
  have af := h.2.2.1
  have ag := h.2.2.2.1
  have ac := h.2.2.2.2.1
  have aτ := h.2.2.2.2.2.1
  have hfw := h.2.2.2.2.2.2.1
  have hold := h.2.2.2.2.2.2.2.2.1
  obtain ⟨Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hedge⟩ := h.2.2.2.2.2.2.2.2.2
  refine ⟨ρ,g,hρ,h.2.1,af,ag,ac,aτ,hfw,h.2.2.2.2.2.2.2.1,hold,
    Δ,a₀,b₀,L,Tgt,V,W',kQ,kInv,hedge,?_⟩
  obtain ⟨V₁,V₂,t,hjoin⟩ := join ha hP hw hB.1 (p s₀) hready.self_of_nhds.1 I z₀ hz₀
  have hV₁ : p ⁻¹' V₁ ∈ 𝓝 s₀ :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (hjoin.1.mem_nhds hjoin.2.1)
  have hΔ : Δ ∈ 𝓝 s₀ := hedge.1.mem_nhds hedge.2.1
  have hV₂ : V₂ ∈ 𝓝 z₀ := hjoin.2.2.2.1.mem_nhds hjoin.2.2.2.2.1
  have h₀ := (hfw s₀ (mem_ball_self hρ) z₀ (mem_ball_self hρ)).2.1
  obtain ⟨η,ε,hη,hηε,hεa,hNs,hZ₁,hg⟩ :=
    mixedAffineBox (g := g) hedge.2.2.2.1 (inter_mem hΔ hV₁) hV₂
      (ag (s₀,f s₀ z₀) ⟨mem_ball_self hρ,mem_ball_self hρ⟩).continuousAt h₀
  let Ns := ball s₀ η
  let Z₁ := ball z₀ ε
  let Z₂ := ball (f s₀ z₀) η
  let clock := fun s z => t (p s,z)
  let d := fun s z => τ s z - (c s z)⁻¹ * clock s z
  let dInv := fun s w => -(c s (g s w)) * d s (g s w)
  let fw := fun s z (u : ℂ) => (c s z)⁻¹ * u + d s z
  let bw := fun s w (u : ℂ) => c s (g s w) * u + dInv s w
  have hN : Ns ⊆ N := fun _ hs => hedge.2.2.1 (hNs hs).1
  have hε : ε ≤ ρ := hεa.trans hedge.2.2.2.2.1
  have hZ : Z₁ ⊆ Z := ball_subset_ball hε
  have hZ' : Z₂ ⊆ Z' := ball_subset_ball (hηε.trans hε)
  have nz (s : Param) (hs : s ∈ Ns) (z : P9Pt) (hz : z ∈ Z₁) :
      c s z ≠ 0 := (hfw s (hN hs) z (hZ hz)).2.2.1
  have aclock : AnalyticOnNhd ℂ (fun x : Param × P9Pt => clock x.1 x.2) (Ns ×ˢ Z₁) := by
    intro x hx
    have hr : AnalyticAt ℂ (fun y : Param × P9Pt => (p y.1,y.2)) x :=
      ((e.symm.toContinuousLinearMap.analyticAt x.1).comp analyticAt_fst).prod analyticAt_snd
    exact (hjoin.2.2.2.2.2.1 (p x.1,x.2) ⟨(hNs hx.1).2,hZ₁ hx.2⟩).comp
      (f := fun y : Param × P9Pt => (p y.1,y.2)) hr
  have aci : AnalyticOnNhd ℂ (fun x : Param × P9Pt => (c x.1 x.2)⁻¹) (Ns ×ˢ Z₁) :=
    fun x hx => (ac x ⟨hN hx.1,hZ hx.2⟩).inv (nz _ hx.1 _ hx.2)
  have ad : AnalyticOnNhd ℂ (fun x : Param × P9Pt => d x.1 x.2) (Ns ×ˢ Z₁) :=
    fun x hx => (aτ x ⟨hN hx.1,hZ hx.2⟩).sub ((aci x hx).mul (aclock x hx))
  let rev := fun x : Param × P9Pt => (x.1,g x.1 x.2)
  have arev : AnalyticOnNhd ℂ rev (Ns ×ˢ Z₂) :=
    fun x hx => analyticAt_fst.prod (ag x ⟨hN hx.1,hZ' hx.2⟩)
  have hrev : MapsTo rev (Ns ×ˢ Z₂) (Ns ×ˢ Z₁) :=
    fun _ hx => ⟨hx.1,hg _ hx.1 hx.2⟩
  have acg : AnalyticOnNhd ℂ (fun x : Param × P9Pt => c x.1 (g x.1 x.2)) (Ns ×ˢ Z₂) :=
    fun x hx => (ac (rev x) ⟨hN hx.1,hZ (hrev hx).2⟩).comp (arev x hx)
  have adi : AnalyticOnNhd ℂ (fun x : Param × P9Pt => dInv x.1 x.2) (Ns ×ˢ Z₂) :=
    fun x hx => (acg x hx).neg.mul ((ad (rev x) (hrev hx)).comp (arev x hx))
  refine ⟨η,ε,t,hη,hηε,hεa,fun _ hs => (hNs hs).1,hg,aclock,ad,adi,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (((aci x.1 hx.1).comp analyticAt_fst).mul analyticAt_snd).add
      ((ad x.1 hx.1).comp analyticAt_fst)
  · intro x hx
    exact (((acg x.1 hx.1).comp analyticAt_fst).mul analyticAt_snd).add
      ((adi x.1 hx.1).comp analyticAt_fst)
  · have front (s : Param) (hs : s ∈ Ns) (z : P9Pt) (hz : z ∈ Z₁) :
        fw s z (clock s z) = τ s z ∧ bw s (f s z) (τ s z) = clock s z ∧
        ∀ u, bw s (f s z) (fw s z u) = u := by
      have hgf := (hfw s (hN hs) z (hZ hz)).2.1
      have h1 : fw s z (clock s z) = τ s z := by
        dsimp only [fw,d]
        ring
      have h2 (u : ℂ) : bw s (f s z) (fw s z u) = u := by
        dsimp only [bw,dInv]
        rw [hgf]
        exact (mixedAffineCancel (nz s hs z hz) (d s z) u).1
      exact ⟨h1,by rw [← h1]; exact h2 _,h2⟩
    intro s hs z hz
    have hm : Ns ×ˢ Z₁ ∈ 𝓝 (s,z) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hs,hz⟩
    have hh := front s hs z hz
    refine ⟨hh.1,hh.2.1,hh.2.2,fun n => ⟨?_,?_,?_⟩⟩
    · refine mixedAffineJets (aτ (s,z) ⟨hN hs,hZ hz⟩) ?_ n
      exact eventually_of_mem hm fun _ hx => (front _ hx.1 _ hx.2).1
    · refine mixedAffineJets (aclock (s,z) ⟨hs,hz⟩) ?_ n
      exact eventually_of_mem hm fun _ hx => (front _ hx.1 _ hx.2).2.1
    · intro u
      refine mixedAffineJets analyticAt_snd ?_ n
      exact eventually_of_mem (continuousAt_fst.preimage_mem_nhds hm) fun _ hx =>
        (front _ hx.1 _ hx.2).2.2 _
  · have back (s : Param) (hs : s ∈ Ns) (w : P9Pt) (hw' : w ∈ Z₂) :
        bw s w (τ s (g s w)) = clock s (g s w) ∧ ∀ u, fw s (g s w) (bw s w u) = u := by
      have hne := nz s hs _ (hg s hs hw')
      have h1 : fw s (g s w) (clock s (g s w)) = τ s (g s w) := by
        dsimp only [fw,d]
        ring
      rw [← h1]
      exact ⟨(mixedAffineCancel hne (d s (g s w)) _).1,
        fun u => (mixedAffineCancel hne (d s (g s w)) u).2⟩
    intro s hs w hw'
    have hm : Ns ×ˢ Z₂ ∈ 𝓝 (s,w) :=
      (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hs,hw'⟩
    have hh := back s hs w hw'
    refine ⟨hh.1,hh.2,fun n => ⟨?_,?_⟩⟩
    · have ht : AnalyticAt ℂ (fun x : Param × P9Pt => clock x.1 (g x.1 x.2)) (s,w) :=
        (aclock (rev (s,w)) (hrev ⟨hs,hw'⟩)).comp (arev (s,w) ⟨hs,hw'⟩)
      refine mixedAffineJets ht ?_ n
      exact eventually_of_mem hm fun _ hx => (back _ hx.1 _ hx.2).1
    · intro u
      refine mixedAffineJets analyticAt_snd ?_ n
      exact eventually_of_mem (continuousAt_fst.preimage_mem_nhds hm) fun _ hx =>
        (back _ hx.1 _ hx.2).2 _
  · intro s hs z₁ hz₁ hsky C Hc hC htransition hshift Q l hl hsrc y a' u b actual
    have hr := ((hold s (hN hs) z₁ (hZ hz₁) hsky).2.2.2 C Hc hC).2 l ⟨hl,hsrc⟩
    have ht := hjoin.2.2.2.2.2.2 (p s) (hNs hs).2 C hC.1 hC.2.2.1 hC.2.1
      htransition hshift z₁ (hZ₁ hz₁) hsky
    have both : ∀ᶠ z in 𝓝 z₁,
        C.tau (X s z) I.2 I.1 (q s z) l =
          (Y s (.multiplier I l false) z)⁻¹ * clock s z + a' z ∧
        d s z = actual z ∧
        ∀ v, fw s z v = (u z)⁻¹ * ((Y s (.multiplier I l false) z)⁻¹ * v + a' z) + b z := by
      filter_upwards [hr.2,ht] with z hx hy
      have hz := (hy l hx.1.1).2.2
      have htail := hx.2.2.2.2.2.2.2.2.2.2
      exact ⟨hz,mixedAffineRead htail.1 hz htail.2.1⟩
    refine ⟨both,?_⟩
    intro n
    have hd : AnalyticAt ℂ (d s) z₁ :=
      (ad (s,z₁) ⟨hs,hz₁⟩).comp (f := fun z => (s,z)) (analyticAt_const.prod analyticAt_id)
    have hf : AnalyticAt ℂ (f s) z₁ :=
      (af (s,z₁) ⟨hN hs,hZ hz₁⟩).comp (f := fun z => (s,z)) (analyticAt_const.prod analyticAt_id)
    have hc : AnalyticAt ℂ (c s) z₁ :=
      (ac (s,z₁) ⟨hN hs,hZ hz₁⟩).comp (f := fun z => (s,z)) (analyticAt_const.prod analyticAt_id)
    refine ⟨mixedAffineGerm hd ?_ n,mixedAffineGerm hf ?_ n,mixedAffineGerm hc ?_ n⟩
    · exact both.mono fun _ hx => hx.2.1
    · exact hr.2.mono fun _ hx => hx.2.2.2.2.2.2.2.2.1.symm
    · exact hr.2.mono fun _ hx => hx.2.2.2.2.2.2.2.2.2.2.2.1

end ProjectiveTwistorEinsteinGerms.Cards
end
