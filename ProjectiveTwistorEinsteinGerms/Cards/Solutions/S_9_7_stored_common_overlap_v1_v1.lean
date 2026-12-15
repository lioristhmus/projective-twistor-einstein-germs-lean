module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_common_overlap_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

private theorem storedCommon_actual_of_connected
    {U : K5Chart → Set P9Pt} {O : K5Chart → K5Chart → Set P9Pt} {φ : K5Chart → K5Chart → P9Pt → P9Pt}
    (hAtlas : IsHoloAtlas 5 U O φ) (i j : K5Chart) (D : Set P9Pt) (F : P9Pt → P9Pt)
    (hDo : IsOpen D) (hD : IsPreconnected D) (hSrc : D ⊆ U i) (hTgt : MapsTo F D (U j))
    (hCont : ∀ y ∈ D, ContinuousAt F y) (hEq : EqOn (φ i j) F (O i j))
    (hSome : (D ∩ O i j).Nonempty) : D ⊆ O i j := by
  have hAll : D ⊆ D ∩ O i j := by
    obtain ⟨o, ho⟩ := hSome
    refine hD.subset_of_closure_inter_subset (hDo.inter (hAtlas.2.1 i j).1) ⟨o, ho.1, ho⟩ ?_
    rintro y ⟨hcl, hy⟩
    obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hcl
    have hg : Tendsto (fun m => φ i j (s m)) atTop (𝓝 (F y)) := by
      rw [show (fun m => φ i j (s m)) = (fun m => F (s m)) from funext fun m => hEq (hs m).2]
      exact (hCont y hy).tendsto.comp ht
    exact ⟨hy, (hAtlas.2.2.2.2.2.2.2 i j y (hSrc hy) (F y) (hTgt hy)
      ⟨s, fun m => (hs m).2, ht, hg⟩).1⟩
  exact fun _ hy => (hAll hy).2

set_option maxHeartbeats 600000 in
theorem S_9_7_stored_common_overlap_v1_v1 : T_9_7_stored_common_overlap_v1 := by
  intro k P a W B ℓ ℓMax K Cc hUniform p₀ hp₀ R hR hRT i j z hz w ΩR X M
  obtain ⟨hLaunch, _, _, _, _, _, _, _, hCoc⟩ := hUniform
  obtain ⟨hNear, hBuffer, _, _, _, hStored, _, _, hNormalize⟩ := hLaunch
  obtain ⟨_, _, _, hChartOpen, _, _, _, _, hCore⟩ := hBuffer
  obtain ⟨margin, _, hCore⟩ := hCore
  let parent : K5Chart → K5Chart → Set P9Pt := fun u v =>
    B.D.chart u ∩ ((⋂ d : Fin 5, B.D.parent (.contact u v d)) ∩
      ⋂ inv : Bool, B.D.parent (.multiplier u v inv))
  have hParen (u v : K5Chart) : IsOpen (parent u v) :=
    (hChartOpen u).inter ((isOpen_iInter_of_finite fun d => (hCore (.contact u v d)).1).inter
      (isOpen_iInter_of_finite fun b => (hCore (.multiplier u v b)).1))
  have hBoth (p : GenerationParam k) (hp : p ∈ B.nearby) (ε : ℂ) (hε : ε ∈ closedBall 0 B.Tc) :
      ∀ u v, ∀ y ∈ (B.ray p ε).2.1 u v, y ∈ parent u v := by
    intro u v y hy
    have g := (hNormalize p hp ε hε).2.2.2.2.1
    have hc : y ∈ B.D.chart u := by
      rw [← g.1]
      exact (g.2.2.2.2.2.2.2.1.2.1 u v).2 hy
    exact ⟨hc,
      mem_iInter.mpr fun d => (hCore (.contact u v d)).2.2.1 ((g.2.1 u v d hy).1),
      mem_iInter.mpr fun b => (hCore (.multiplier u v b)).2.2.1 (g.2.2.2.1 u v b hy)⟩
  have hReshuffle (x : (GenerationParam k × ℂ) × P9Pt) :
      AnalyticAt ℂ (fun q : (GenerationParam k × ℂ) × P9Pt => (q.1.1, q.1.2, q.2)) x :=
    ((ContinuousLinearMap.fst ℂ (GenerationParam k) ℂ).comp
      (ContinuousLinearMap.fst ℂ (GenerationParam k × ℂ) P9Pt)).analyticAt x |>.prod
      ((((ContinuousLinearMap.snd ℂ (GenerationParam k) ℂ).comp
        (ContinuousLinearMap.fst ℂ (GenerationParam k × ℂ) P9Pt)).analyticAt x).prod
        ((ContinuousLinearMap.snd ℂ (GenerationParam k × ℂ) P9Pt).analyticAt x))
  let A := B.nearby ×ˢ ball (0 : ℂ) B.Tc
  have hAo : IsOpen A := hNear.1.prod isOpen_ball
  have hX (u v : K5Chart) : AnalyticOnNhd ℂ (X u v) (A ×ˢ parent u v) := by
    intro x hx
    refine AnalyticAt.pi fun d => ?_
    have h := hStored (.contact u v d)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.contact u v d))
      (fun p ε => B.Y p ε (.contact u v d)) at h
    exact (h (x.1.1, x.1.2, x.2) ⟨hx.1.1, ball_subset_closedBall hx.1.2,
      mem_iInter.mp hx.2.2.1 d⟩).comp
      (f := fun q : (GenerationParam k × ℂ) × P9Pt => (q.1.1, q.1.2, q.2)) (hReshuffle x)
  have hM (u v : K5Chart) (b : Bool) : AnalyticOnNhd ℂ (M u v b) (A ×ˢ parent u v) := by
    intro x hx
    have h := hStored (.multiplier u v b)
    change componentAnalyticOn (E := P9Pt) B.nearby B.Tc (B.D.parent (.multiplier u v b))
      (fun p ε => B.Y p ε (.multiplier u v b)) at h
    exact (h (x.1.1, x.1.2, x.2) ⟨hx.1.1, ball_subset_closedBall hx.1.2,
      mem_iInter.mp hx.2.2.2 b⟩).comp
      (f := fun q : (GenerationParam k × ℂ) × P9Pt => (q.1.1, q.1.2, q.2)) (hReshuffle x)
  have hCenter (p : GenerationParam k) (hp : p ∈ B.nearby) (ε : ℂ) (hε : ε ∈ closedBall 0 B.Tc) :
      z ∈ (B.ray p ε).2.1 i j ∧ w ∈ (B.ray p ε).2.1 j i ∧
      X i j ((p, ε), z) = w ∧ X j i ((p, ε), w) = z := by
    have h := (hNormalize p hp ε hε).2.2.2.2.2.2.1
    have hAt : z ∈ (B.ray p ε).2.1 i j ∧ (B.ray p ε).2.2.1 i j z = w := h.2.2.2.2.2.2 i j z hz
    have g := (hNormalize p hp ε hε).2.2.2.2.1
    have hForward : X i j ((p, ε), z) = w := ((g.2.2.2.2.2.2.2.2.2 i j z hAt.1).1).symm.trans hAt.2
    have hBack := (hCoc.2.2.2.2.1 p hp ε hε).2.1 i j z hAt.1
    exact ⟨hAt.1, hForward ▸ hBack.1, hForward, hForward ▸ hBack.2.1⟩
  let good : K5Chart → K5Chart → Set ((GenerationParam k × ℂ) × P9Pt) := fun u v =>
    (A ×ˢ parent u v) ∩ X u v ⁻¹' parent v u
  have hGoodOpen (u v : K5Chart) : IsOpen (good u v) :=
    (hX u v).continuousOn.isOpen_inter_preimage (hAo.prod (hParen u v)) (hParen v u)
  let C : Set (GenerationParam k × ℂ) := {p₀} ×ˢ closedBall (0 : ℂ) R
  have hC : IsCompact C := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hSeed (u v : K5Chart) (ξ η : P9Pt)
      (hCent : ∀ p ∈ B.nearby, ∀ ε ∈ closedBall (0 : ℂ) B.Tc,
        ξ ∈ (B.ray p ε).2.1 u v ∧ η ∈ (B.ray p ε).2.1 v u ∧ X u v ((p, ε), ξ) = η) :
      C ×ˢ {ξ} ⊆ good u v := by
    rintro ⟨⟨p, ε⟩, x⟩ ⟨⟨hp, hε⟩, hx⟩
    change p = p₀ at hp
    change x = ξ at hx
    subst p
    subst x
    have hp := closedBall_subset_ball hRT hε
    obtain ⟨hξ, hη, heq⟩ := hCent p₀ hp₀ ε (ball_subset_closedBall hp)
    refine ⟨⟨⟨hp₀, hp⟩, hBoth p₀ hp₀ ε (ball_subset_closedBall hp) u v ξ hξ⟩, ?_⟩
    change X u v ((p₀, ε), ξ) ∈ parent v u
    rw [heq]
    exact hBoth p₀ hp₀ ε (ball_subset_closedBall hp) v u η hη
  have hc₁ := hSeed i j z w fun p hp ε hε =>
    ⟨(hCenter p hp ε hε).1, (hCenter p hp ε hε).2.1, (hCenter p hp ε hε).2.2.1⟩
  have hc₂ := hSeed j i w z fun p hp ε hε =>
    ⟨(hCenter p hp ε hε).2.1, (hCenter p hp ε hε).1, (hCenter p hp ε hε).2.2.2⟩
  obtain ⟨D₁, V₁, hD₁, hV₁, hCD₁, hZ, hG₁⟩ :=
    generalized_tube_lemma hC isCompact_singleton (hGoodOpen i j) hc₁
  obtain ⟨D₂, V₂, hD₂, hV₂, hCD₂, hW, hG₂⟩ :=
    generalized_tube_lemma hC isCompact_singleton (hGoodOpen j i) hc₂
  obtain ⟨Ω₀, Dε, hΩ₀, _, hP₀, hRε, hProj⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_closedBall (0 : ℂ) R) (hD₁.inter hD₂)
    (show C ⊆ D₁ ∩ D₂ from fun _ h => ⟨hCD₁ h, hCD₂ h⟩)
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV₁ z (hZ (mem_singleton z))
  obtain ⟨r', hr', hrV'⟩ := Metric.isOpen_iff.mp hV₂ w (hW (mem_singleton w))
  let Ω := Ω₀ ∩ B.nearby
  have h1 : ΩR Ω ×ˢ ball z r ⊆ good i j := fun _ hv =>
    hG₁ ⟨(hProj ⟨hv.1.1.1, hRε hv.1.2⟩).1, hrV hv.2⟩
  have h2 : ΩR Ω ×ˢ ball w r' ⊆ good j i := fun _ hv =>
    hG₂ ⟨(hProj ⟨hv.1.1.1, hRε hv.1.2⟩).2, hrV' hv.2⟩
  refine ⟨Ω, r, r', hΩ₀.inter hNear.1, ⟨hP₀ (mem_singleton p₀), hp₀⟩, inter_subset_right,
    hr, hr', (hX i j).mono (h1.trans inter_subset_left), (hX j i).mono (h2.trans inter_subset_left),
    fun b => ⟨(hM i j b).mono (h1.trans inter_subset_left), (hM j i b).mono (h2.trans inter_subset_left)⟩, ?_⟩
  intro p hp ε hε S
  have hε' : ε ∈ closedBall (0 : ℂ) B.Tc := ball_subset_closedBall (closedBall_subset_ball hRT hε)
  have geom := (hNormalize p hp.2 ε hε').2.2.2.2.1
  have hc := hCenter p hp.2 ε hε'
  have hAtlas : IsHoloAtlas 5 S.1 S.2.1 S.2.2.1 := geom.2.2.2.2.2.2.2.1
  refine ⟨(hNormalize p hp.2 ε hε').2.2.2.2.2.2.2.2.1, hc.2.2.1, hc.2.2.2, ?_⟩
  have hActive (u v : K5Chart) (o : P9Pt) (ρ : ℝ) (hρ : 0 < ρ)
      (ho : o ∈ S.2.1 u v) (hGood : ΩR Ω ×ˢ ball o ρ ⊆ good u v) :
      ball o ρ ⊆ S.2.1 u v := by
    refine storedCommon_actual_of_connected hAtlas u v (ball o ρ) (fun y => X u v ((p, ε), y))
      isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ ?_ (fun y hy => (geom.2.2.2.2.2.2.2.2.2 u v y hy).1)
      ⟨o, mem_ball_self hρ, ho⟩
    · intro y hy
      have hGy : ((p, ε), y) ∈ good u v := @hGood ((p, ε), y) ⟨⟨hp, hε⟩, hy⟩
      have hm : y ∈ B.D.chart u := hGy.1.2.1
      exact geom.1.symm ▸ hm
    · intro y hy
      have hGy : ((p, ε), y) ∈ good u v := @hGood ((p, ε), y) ⟨⟨hp, hε⟩, hy⟩
      have hxy : X u v ((p, ε), y) ∈ parent v u := hGy.2
      have hm : X u v ((p, ε), y) ∈ B.D.chart v := hxy.1
      exact geom.1.symm ▸ hm
    · intro y hy
      have hGy : ((p, ε), y) ∈ good u v := @hGood ((p, ε), y) ⟨⟨hp, hε⟩, hy⟩
      have han := hX u v ((p, ε), y) hGy.1
      exact (han.comp (f := fun x : P9Pt => ((p, ε), x))
        (analyticAt_const.prod analyticAt_id)).continuousAt
  have hRead (u v : K5Chart) (y : P9Pt) (hy : y ∈ S.2.1 u v) :
      S.2.2.1 u v y = X u v ((p, ε), y) ∧ S.2.2.2.2.1 u v y = M u v false ((p, ε), y) ∧
      X u v ((p, ε), y) ∈ S.2.1 v u ∧ X v u ((p, ε), X u v ((p, ε), y)) = y ∧
      M u v false ((p, ε), y) * M u v true ((p, ε), y) = 1 ∧
      M v u false ((p, ε), X u v ((p, ε), y)) * M u v false ((p, ε), y) = 1 := by
    have g := geom.2.2.2.2.2.2.2.2.2 u v y hy
    have hInv := (hCoc.2.2.2.2.1 p hp.2 ε hε').2.1 u v y hy
    exact ⟨g.1, g.2.1, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1⟩
  exact ⟨fun y hy =>
      let hy' := hActive i j z r hr hc.1 h1 hy
      ⟨hy', hRead i j y hy'⟩,
    fun y hy =>
      let hy' := hActive j i w r' hr' hc.2.1 h2 hy
      ⟨hy', hRead j i y hy'⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
