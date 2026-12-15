module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_framed_return_on_open_base_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_generated_identity_parent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_framed_return_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 17000000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix

theorem S_h_4_framed_return_on_open_base_v6_v1
    (raw : T_h_4_generated_identity_parent_v6)
    (glued : T_h_4_joint_framed_return_v6) :
    T_h_4_framed_return_on_open_base_v6 := by
  classical
  intro Can β pres src pick payload ret D ι _ _ _ seed S A init hA hS ana
  obtain ⟨Q,hc,h0,hi,hg,hgrid,classifies,o⟩ := raw Can β src payload ret seed S A init hA hS ana
  refine ⟨Q,hc,h0,hi,hg,hgrid,@classifies,?_⟩
  intro Ω L τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang tests back
  have q := o Ω L τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang tests
  obtain ⟨G,W,V₀,a⟩ := q.2.2
  obtain ⟨K,V,Qh,h⟩ := a.2.2.2.2.2.2.2.2.2.2
  refine ⟨q.1,q.2.1,G,W,V₀,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.2.2.1,
    K,V,Qh,h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro B ne cB sub
  obtain ⟨σ,E,fs,fe,H,r,η,t,hb⟩ := h.2.2.2.2 B ne cB sub
  refine ⟨σ,E,fs,fe,H,r,η,t,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2.1,hb.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ hb.2.2.2.2.2.2.2
  intro k h1x0
  refine Exists.imp ?_ h1x0
  intro e h1x1
  refine Exists.imp ?_ h1x1
  intro W₀ h1x2
  refine Exists.imp ?_ h1x2
  intro r₀ h1x3
  refine Exists.imp ?_ h1x3
  intro g₀ h1x4
  refine Exists.imp ?_ h1x4
  intro a₀ h1
  refine ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1,h1.2.2.2.2.1,h1.2.2.2.2.2.1,h1.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.2.2.1,h1.2.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ h1.2.2.2.2.2.2.2.2.2.2.2.2
  intro ha₀ h2x0
  refine Exists.imp ?_ h2x0
  intro u h2x1
  refine Exists.imp ?_ h2x1
  intro v h2x2
  refine Exists.imp ?_ h2x2
  intro d h2x3
  refine Exists.imp ?_ h2x3
  intro N h2x4
  refine Exists.imp ?_ h2x4
  intro Y h2
  refine ⟨h2.1,h2.2.1,?_⟩

  intro I J' B' M _ _ _ _ r₁ Δ good
  refine Exists.imp ?_ (h2.2.2 r₁ Δ good)
  intro W₁ h3x0
  refine Exists.imp ?_ h3x0
  intro Tin h3x1
  refine Exists.imp ?_ h3x1
  intro m h3x2
  refine Exists.imp ?_ h3x2
  intro γ h3x3
  refine Exists.imp ?_ h3x3
  intro fin h3
  refine ⟨h3.1,h3.2.1,h3.2.2.1,h3.2.2.2.1,h3.2.2.2.2.1,h3.2.2.2.2.2.1,h3.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ h3.2.2.2.2.2.2.2
  intro H₀ h4
  refine ⟨h4.1,h4.2.1,h4.2.2.1,h4.2.2.2.1,h4.2.2.2.2.1,h4.2.2.2.2.2.1,h4.2.2.2.2.2.2.1,h4.2.2.2.2.2.2.2.1,h4.2.2.2.2.2.2.2.2.1,?_⟩
  refine Exists.imp ?_ h4.2.2.2.2.2.2.2.2.2
  intro ρ h5x0
  refine Exists.imp ?_ h5x0
  intro g₁ h5
  refine ⟨h5.1,h5.2.1,h5.2.2.1,?_⟩
  refine Exists.imp ?_ h5.2.2.2
  intro s h6x0
  refine Exists.imp ?_ h6x0
  intro U h6x1
  refine Exists.imp ?_ h6x1
  intro ε h6x2
  refine Exists.imp ?_ h6x2
  intro η₀ h6x3
  refine Exists.imp ?_ h6x3
  intro lo h6x4
  refine Exists.imp ?_ h6x4
  intro hi h6x5
  refine Exists.imp ?_ h6x5
  intro δ h6
  refine ⟨h6.1,h6.2.1,h6.2.2.1,h6.2.2.2.1,h6.2.2.2.2.1,h6.2.2.2.2.2.1,h6.2.2.2.2.2.2.1,h6.2.2.2.2.2.2.2.1,h6.2.2.2.2.2.2.2.2.1,h6.2.2.2.2.2.2.2.2.2.1,?_⟩
  intro j hj
  have h7 := h6.2.2.2.2.2.2.2.2.2.2 j hj
  refine ⟨h7.1,h7.2.1,h7.2.2.1,h7.2.2.2.1,?_⟩
  refine Exists.imp ?_ h7.2.2.2.2
  intro F h8x0
  refine Exists.imp ?_ h8x0
  intro G₁ h8
  refine ⟨h8.1,h8.2.1,h8.2.2.1,h8.2.2.2.1,h8.2.2.2.2.1,?_⟩
  obtain ⟨hmap,each,pool,retained⟩ := h8.2.2.2.2.2
  refine ⟨hmap,?_,each,pool,retained⟩
  intro b bm
  let _ : Fintype γ := fin
  let ξ := fun y : D => (e.symm y,(1 : ℂ))
  let Z := fun b => Y (e.symm b) 1
  have ax : AnalyticAt ℂ ξ b := (e.symm.analyticAt _).prod analyticAt_const
  have bW := h7.2.2.2.1 (subset_closure bm.2)
  have bΩ := h1.2.2.2.1 (subset_closure bW)
  have eO (u : D) (hu : u ∈ Ω) : O u = O₀ u := by
    dsimp only [O]
    rw [Set.indicator_of_mem hu]
    rfl
  have zero : F (b,0) = 0 := (retained b (subset_closure bm.2)).1.2.1
  refine glued H₀ ξ O F hmap b H R G B r η t Ω back L hb.2.2.1 hb.1 hb.2.1
    bm.1 a.1 (fun μ m => (a.2.2.2.1 μ m).2.2.2.2.2) bΩ q.1 ?_ ax (fun i => loc i b bΩ) zero
    (h8.2.1 (b,0) ⟨subset_closure bm.2,mem_closedBall_self h6.2.2.2.1.le⟩).1 ?_ ?_ (each b bm)
  · intro u hu'
    rw [eO u hu']
    exact (q.2.1 u hu').2.2
  · filter_upwards [h7.1.mem_nhds bm.2] with y hy
    have yW := h7.2.2.2.1 (subset_closure hy)
    have yΩ := h1.2.2.2.1 (subset_closure yW)
    obtain ⟨_,_,_,_,_,cmp,_⟩ := retained y (subset_closure hy)
    refine ⟨yΩ,?_,?_,(h5.2.2.1 y yW).1⟩
    · rw [eO y yΩ]
      exact cmp
    · rw [eO y yΩ]
      exact hcal y yΩ
  · obtain ⟨D',op',eD,cover,_⟩ := h8.2.2.2.2.1
    have dm : (b,(0 : MPt)) ∈ D' := by rw [eD]; exact ⟨bm.2,mem_ball_self h6.2.2.2.2.1⟩
    filter_upwards [op'.mem_nhds dm] with y hy
    have hs' := cover hy
    have yh := hy
    rw [eD] at yh
    have yW := h7.2.2.2.1 (subset_closure yh.1)
    have x : F y ∈ ball (0 : MPt) d := by
      have H' := hs'
      rw [h4.2.2.2.2.2.2.2.1] at H'
      exact H'.2
    have k := h4.2.2.2.2.2.2.2.2.1 y.1 yW (F y) x
    exact ⟨hs',k.1,k.2.1.2,k.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
