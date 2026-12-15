module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_clock_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_clock_native_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_stored_affine_shift_v1
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology

/-- The signed unit in the target chart occurs in the denominator.
The Moser factors on the right are those of the normalized transition. -/
private lemma signedSpeed {s t d v m n j' : ℂ} (i j : K5Chart)
    (hd : s * d = t * v) (hm : m ≠ 0) (hn : n * j' = 1) :
    v⁻¹ * (t * an20Unit j n)⁻¹ =
      generationHilbertFrameSign j / generationHilbertFrameSign i *
        d⁻¹ * m * j' * (s * an20Unit i m)⁻¹ := by
  have hj : (generationHilbertFrameSign j)⁻¹ = generationHilbertFrameSign j := by
    unfold generationHilbertFrameSign
    split <;> norm_num
  have hi : (generationHilbertFrameSign i)⁻¹ ^ 2 = 1 := by
    unfold generationHilbertFrameSign
    split <;> norm_num
  have hv : v⁻¹ * t⁻¹ = s⁻¹ * d⁻¹ := by
    rw [← mul_inv, ← mul_inv, mul_comm v, hd]
  unfold an20Unit
  rw [mul_inv, ← mul_assoc, hv, mul_inv, hj, eq_inv_of_mul_eq_one_right hn,
    mul_inv s, mul_inv (generationHilbertFrameSign i), div_eq_mul_inv]
  calc
    _ = (s⁻¹ * d⁻¹ * (generationHilbertFrameSign j * n⁻¹)) * (m * m⁻¹) *
        (generationHilbertFrameSign i)⁻¹ ^ 2 := by
      rw [hi,mul_one,mul_inv_cancel₀ hm,mul_one]
    _ = _ := by ring

/-- Projecting the physical speed identity to the target distinguished
component gives s₀ d = s₁ v. The two actual Moser images then transfer
both the overlap and this scalar equality to the normalized charts. -/
private lemma physicalOverlap (hGlue : T_4_2_sky_glue_speed)
    {P : GenerationPresentation} {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} {Λ : ℂ} {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {H : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ}
    {ρ R K T : ℝ} {X : MPt} {a : Bool} {u v : ℂ}
    (hf : IsHitFlowData g F γ ρ R K T)
    (hφ : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (hN : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ H R T) S)
    (hO : IsConjugateNormalizedOverlaps D Y (generationRayTupleWithFrame P Λ g F γ H R T) S)
    (hM : ∀ i z, z ∈ D.chart i →
      storedMoser Y i true (storedMoser Y i false z) = z ∧
      Y (.moserMultiplier i false) z * Y (.moserMultiplier i true) z = 1)
    (hX : ‖X‖ < R / 5) (hu : ‖u‖ < 5/4)
    (hv : v ≠ 0) (hv₀ : ‖v‖ < 5/4) (hv₁ : ‖v⁻¹‖ < 5/4) :
    let e := P.physicalChart
    let i := e.symm (a,false)
    let j := e.symm (a,true)
    let r := skyBranch F γ T R X (a,false) (u,v)
    let s := skyBranch F γ T R X (a,true) (u,v⁻¹)
    ∀ z ∈ D.chart i, ∀ y ∈ D.chart j,
      r.1 = storedMoser Y i false z → s.1 = storedMoser Y j false y →
      AtlasSame S.2.1 S.2.2.1 (i,z) (j,y) ∧
      v⁻¹ * (s.2.1 * an20ChartUnit Y j y)⁻¹ =
        S.2.2.2.2.1 i j z * (r.2.1 * an20ChartUnit Y i z)⁻¹ := by
  intro e i j r s z hz y hy hr hs
  let φ := hitTransition F γ T R e
  have h := hGlue g F γ ρ R K T R T K5Chart e φ hf hf.1 le_rfl hf.2.1 le_rfl hφ X
    (a,false) (a,true) (u,v) (u,v⁻¹) hX hu hv₀ hu hv₁
    ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨show false ≠ true by decide,hv,rfl⟩⟩
  have hO₀ : r.1 ∈ hitOverlap F γ T R (e i) (e j) := h.1.1
  have hφ₀ : φ i j r.1 = s.1 := h.1.2
  have hd : r.2.1 * hitSpeed F γ T e φ i j r.1 = s.2.1 * v := by
    have he := congrFun h.2 (p1Hat a, p1Hat true)
    simpa [nullDir, p1Spinor, p1Hat] using he
  rw [hr] at hO₀ hd
  rw [hr, hs] at hφ₀
  rcases S with ⟨U,O,ψ,α,c,Q,G,A,I,N,L⟩
  have hzO : z ∈ O i j := by
    rw [hO i j]
    exact ⟨hz,hO₀,y,hy,hφ₀.symm⟩
  have hread := hN.2.1 i j z hzO
  have hzy : ψ i j z = y := by
    refine hread.2.2.1.trans ?_
    change storedMoser Y j true (φ i j (storedMoser Y i false z)) = y
    rw [hφ₀, (hM j y hy).1]
  refine ⟨⟨hzO,hzy⟩,?_⟩
  change _ = c i j z * _
  have hc : c i j z = generationHilbertFrameSign j / generationHilbertFrameSign i *
      (hitSpeed F γ T e φ i j (storedMoser Y i false z))⁻¹ *
      Y (.moserMultiplier i false) z * Y (.moserMultiplier j true) (ψ i j z) := hread.2.2.2
  rw [hc,hzy]
  exact signedSpeed i j hd (left_ne_zero_of_mul_eq_one (hM i z hz).2) (hM j y hy).2

/-- Compactness is needed for the complete unit disc, including its boundary. -/
private lemma clockTube {E : Type} [TopologicalSpace E] (t : E) (D : Bool → Set (E × ℂ))
    (ho : ∀ b, IsOpen (D b)) (hc : ∀ b, ∀ v : ℂ, ‖v‖ ≤ 1 → (t,v) ∈ D b) :
    ∃ (V : Set E) (R : ℝ), IsOpen V ∧ t ∈ V ∧ 1 < R ∧
      ∀ b, V ×ˢ {v : ℂ | ‖v‖ < R} ⊆ D b := by
  have hs : ({t} : Set E) ×ˢ closedBall (0 : ℂ) 1 ⊆ ⋂ b, D b := by
    rintro ⟨t',v⟩ ⟨ht,hv⟩
    rcases mem_singleton_iff.mp ht with rfl
    exact mem_iInter.mpr fun b => hc b v (mem_closedBall_zero_iff.mp hv)
  obtain ⟨V,Q,hV,hQ,ht,h₁,hVQ⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall (0 : ℂ) 1) (isOpen_iInter_of_finite ho) hs
  obtain ⟨ε,hε,hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hQ h₁
  rw [thickening_closedBall hε zero_le_one] at hsub
  refine ⟨V,ε + 1,hV,ht (mem_singleton _),by linarith,?_⟩
  intro b w hw
  exact mem_iInter.mp (hVQ ⟨hw.1,hsub (mem_ball_zero_iff.mpr hw.2)⟩) b

set_option maxHeartbeats 900000 in
/-- Take the same parameter tube for both native discs. Read the contact
multiplier from the two units, and the translation directly from the
zero-height stored affine map. -/
theorem S_9_12_mixed_clock_geometry_v1_v1
    (hNative : T_9_12_generated_clock_native_v1)
    (hGlue : T_4_2_sky_glue_speed)
    (hShift : T_h_1_stored_affine_shift_v1) :
    T_9_12_mixed_clock_geometry_v1 := by
  intro k P a W B Tb Tin ha hP h61 hB p₀ hp₀ a₀ u₀ hu₀ I Y S X β z μ a₀₁ c₀₁
  have hW := h61.2.2.2.2.1
  have hOne : (1 : ℂ) ∈ ball 0 B.Tc := mem_ball_zero_iff.mpr (by simpa using hB.2.2.1)
  let L := fun w : (GenerationParam k × MPt × ℂ) × ℂ =>
    ((w.1.1,(1 : ℂ)),w.1.2.1,(-w.1.2.2,-w.2))
  have hL (w) : AnalyticAt ℂ L w :=
    ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const).prod
      ((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).prod
        ((analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)).neg.prod analyticAt_snd.neg))
  let D := fun b => Classical.choose (hNative ha hP h61 hB (I b))
  have hD (b) := Classical.choose_spec (hNative ha hP h61 hB (I b))
  have hE (b) : P.physicalChart (I b) = (a₀,b) := P.physicalChart.apply_symm_apply _
  have hi (b) : (I b).2 = !a₀ ∧ (I b).1 = !b := by
    have he := (hP.2.2.2.1 (I b)).symm.trans (hE b)
    exact ⟨by simpa using congrArg (fun c : Bool × Bool => !c.1) he,
      by simpa using congrArg (fun c : Bool × Bool => !c.2) he⟩
  have hβ (b w) : h5AN49PhysicalPositionHit P W B (I b) (L w) = β b w := by
    simp only [h5AN49PhysicalPositionHit,L,hE,neg_neg]
    rfl
  have hz (b) : z b = fun w => h5AN49PositionPoint P W B (I b) (L w) := by
    funext w
    unfold h5AN49PositionPoint
    rw [hβ b w]
  have hμ (b) : μ b = fun w => ((h5AN49PhysicalPositionHit P W B (I b) (L w)).2.1 *
      an20ChartUnit (Y w.1) (I b) (h5AN49PositionPoint P W B (I b) (L w)))⁻¹ := by
    funext w
    unfold μ
    rw [hz b,hβ b w]
  have ho (b) : IsOpen (L ⁻¹' D b) :=
    (hD b).1.preimage (continuous_iff_continuousAt.mpr fun w => (hL w).continuousAt)
  have hc (b) (v : ℂ) (hv : ‖v‖ ≤ 1) : ((p₀,(0 : MPt),u₀),v) ∈ L ⁻¹' D b := by
    apply (hD b).2.1
    refine ⟨⟨hp₀,hOne⟩,mem_singleton _,mem_closedBall_zero_iff.mpr ?_⟩
    change ‖(-u₀,-v)‖ ≤ 1
    rw [Prod.norm_def,norm_neg,norm_neg]
    exact max_le hu₀ hv
  obtain ⟨V,R,hV,ht₀,hR,hsub⟩ :=
    clockTube (p₀,0,u₀) (fun b => L ⁻¹' D b) ho hc
  let U := {v : ℂ | ‖v‖ < R}
  let A := {v : ℂ | v ≠ 0 ∧ v ∈ U ∧ v⁻¹ ∈ U}
  have hzA (b) : AnalyticOnNhd ℂ (z b) (V ×ˢ U) := by
    rw [hz b]
    intro w hw
    exact ((hD b).2.2.1 (L w) (hsub b hw)).comp (hL w)
  have hμA (b) : AnalyticOnNhd ℂ (μ b) (V ×ˢ U) := by
    rw [hμ b]
    intro w hw
    exact ((hD b).2.2.2.1 (L w) (hsub b hw)).comp (hL w)
  have raw (b) (w : (GenerationParam k × MPt × ℂ) × ℂ) (hw : w ∈ V ×ˢ U) :=
    (hD b).2.2.2.2 (L w) (hsub b hw)
  have hn (b : Bool) (w : (GenerationParam k × MPt × ℂ) × ℂ) (hw : w ∈ V ×ˢ U) :
      ‖w.1.2.2‖ < 5/4 ∧ ‖w.2‖ < 5/4 := by
    have h : ‖(-w.1.2.2,-w.2)‖ < 5/4 := (raw b w hw).2.2.2.2.1
    rw [Prod.norm_def,norm_neg,norm_neg] at h
    exact max_lt_iff.mp h
  have hVread (t) (ht : t ∈ V) : t.1 ∈ B.nearby ∧ t.2.1 ∈ ball 0 B.D.pointRadius ∧
      ‖X t‖ < W.chartRadius / 5 ∧ ‖t.2.2‖ < 5/4 := by
    have h0 : (t,(0 : ℂ)) ∈ V ×ˢ U := ⟨ht, by change ‖(0 : ℂ)‖ < R; rw [norm_zero]; linarith⟩
    have h := raw false _ h0
    exact ⟨h.1,h.2.2.1,h.2.2.2.1,(hn false _ h0).1⟩
  have readChart (b) (w : (GenerationParam k × MPt × ℂ) × ℂ) (hw : w ∈ V ×ˢ U) :
      z b w ∈ B.D.chart (I b) ∧
      AtlasSame (S w.1).2.1 (S w.1).2.2.1
        ((S w.1).2.2.2.2.2.1 w.1.2.1 (!a₀) (!b) (-w.1.2.2,-w.2)) (I b,z b w) ∧
      (β b w).1 = storedMoser (Y w.1) (I b) false (z b w) ∧
      (β b w).2.1 ≠ 0 ∧ an20ChartUnit (Y w.1) (I b) (z b w) ≠ 0 ∧ μ b w ≠ 0 := by
    rw [hμ b, hz b, ← hβ b w, ← (hi b).1, ← (hi b).2]
    exact (raw b w hw).2.2.2.2.2
  have overlap (t) (ht : t ∈ V) (v) (hv : v ∈ A) :
      AtlasSame (S t).2.1 (S t).2.2.1 (I false,z false (t,v)) (I true,z true (t,v⁻¹)) ∧
      c₀₁ (t,v) ≠ 0 ∧ v⁻¹ * μ true (t,v⁻¹) = c₀₁ (t,v) * μ false (t,v) := by
    have hi₀ : (t,v) ∈ V ×ˢ U := ⟨ht,hv.2.1⟩
    have hi₁ : (t,v⁻¹) ∈ V ×ˢ U := ⟨ht,hv.2.2⟩
    have h0 := readChart false _ hi₀
    have h1 := readChart true _ hi₁
    obtain ⟨hp,_,hX,hu⟩ := hVread t ht
    have hw := hW.2.2.2.2.2 t.1 (hB.1.2.2 hp) 1
      (ball_subset_closedBall (ball_subset_ball hB.2.2.2.1.le hOne))
    obtain ⟨_,_,_,hf,_,hφ,hr,_⟩ := hw
    have hAt := hB.2.2.2.2.2.2.2.2 t.1 hp 1 (ball_subset_closedBall hOne)
    have hN := hAt.2.2.1
    have hO := hAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hr] at hN hO
    obtain ⟨_,_,hM⟩ := hAt.2.1
    have h := physicalOverlap hGlue (a := a₀) hf hφ hN hO
      (fun i y hy => ⟨(hM i y hy).2.2.1,(hM i y hy).2.2.2.2.1⟩)
      hX hu hv.1 (hn false _ hi₀).2 (hn true _ hi₁).2
      _ h0.1 _ h1.1 h0.2.2.1 h1.2.2.1
    refine ⟨h.1,?_,h.2⟩
    have he : v⁻¹ * μ true (t,v⁻¹) = c₀₁ (t,v) * μ false (t,v) := h.2
    intro hc0
    rw [hc0,zero_mul] at he
    exact mul_ne_zero (inv_ne_zero hv.1) h1.2.2.2.2.2 he
  have hS := hShift P a W B ha hB
  have haA : AnalyticOnNhd ℂ a₀₁ (V ×ˢ A) := by
    intro w hw
    have hp := (hVread w.1 hw.1).1
    have hlo := (overlap w.1 hw.1 w.2 hw.2).1.1
    have hmem := ((hS.2 w.1.1 hp 1 (ball_subset_closedBall hOne)).2
      (I false) (I true) (z false w) hlo).1 hOne
    exact ((hS.1 (I false) (I true)).2 _ hmem).comp
      (f := fun r : (GenerationParam k × MPt × ℂ) × ℂ => (r.1.1,(1 : ℂ),z false r))
      ((analyticAt_fst.comp analyticAt_fst).prod
        (analyticAt_const.prod (hzA false w ⟨hw.1,hw.2.2.1⟩)))
  have hFactor : AnalyticOnNhd ℂ
      (fun w : (GenerationParam k × MPt × ℂ) × ℂ => w.2⁻¹ * μ true (w.1,w.2⁻¹)) (V ×ˢ A) := by
    intro w hw
    have hInv : AnalyticAt ℂ (fun r : (GenerationParam k × MPt × ℂ) × ℂ => r.2⁻¹) w :=
      analyticAt_snd.inv hw.2.1
    exact hInv.mul ((hμA true (w.1,w.2⁻¹) ⟨hw.1,hw.2.2.2⟩).comp
      (f := fun r : (GenerationParam k × MPt × ℂ) × ℂ => (r.1,r.2⁻¹)) (analyticAt_fst.prod hInv))
  refine ⟨V,R,hV,ht₀,hR,hVread,fun b => ⟨hzA b,hμA b,readChart b⟩,overlap,haA,?_,
    fun w hw => (hFactor w hw).mul (haA w hw)⟩
  intro w hw
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun v hv => by
    filter_upwards [eventually_ne_nhds hv.1,hU.mem_nhds hv.2.1,
      (continuousAt_inv₀ hv.1).eventually_mem (hU.mem_nhds hv.2.2)] with y hy hyU hyI
    exact ⟨hy,hyU,hyI⟩
  have hm := (hμA false w ⟨hw.1,hw.2.2.1⟩).inv
    (readChart false w ⟨hw.1,hw.2.2.1⟩).2.2.2.2.2
  apply ((hFactor w hw).mul hm).congr
  filter_upwards [(hV.prod hA).mem_nhds hw] with r hr
  change r.2⁻¹ * μ true (r.1,r.2⁻¹) * (μ false r)⁻¹ = c₀₁ r
  rw [(overlap r.1 hr.1 r.2 hr.2).2.2, mul_assoc, mul_inv_cancel₀
    (readChart false r ⟨hr.1,hr.2.2.1⟩).2.2.2.2.2, mul_one]

end ProjectiveTwistorEinsteinGerms.Cards
end
