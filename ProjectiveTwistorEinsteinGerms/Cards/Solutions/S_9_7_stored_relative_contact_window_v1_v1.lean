module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_relative_contact_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_common_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_uniform_zero_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

private theorem storedWindow_shrink {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace Y] {K P : Set E} {U : Set X} {V : Set Y} {z : X} {F : E × X → Y}
    (hK : IsCompact K) (hKP : K ⊆ P) (hP : IsOpen P) (hU : IsOpen U) (hV : IsOpen V)
    (hz : z ∈ U) (hCont : ContinuousOn F (P ×ˢ U)) (hSeed : ∀ e ∈ K, F (e, z) ∈ V) :
    ∃ P' U', IsOpen P' ∧ IsOpen U' ∧ K ⊆ P' ∧ z ∈ U' ∧ P' ⊆ P ∧ U' ⊆ U ∧
      ∀ e ∈ P', MapsTo (fun x => F (e, x)) U' V := by
  let G := (P ×ˢ U) ∩ F ⁻¹' V
  have hG : IsOpen G := hCont.isOpen_inter_preimage (hP.prod hU) hV
  have hKG : K ×ˢ {z} ⊆ G := by
    rintro ⟨e, x⟩ ⟨he, hx⟩
    change x = z at hx
    subst x
    exact ⟨⟨hKP he, hz⟩, hSeed e he⟩
  obtain ⟨P', U', hP', hU', hKP', hz', hprod⟩ :=
    generalized_tube_lemma hK isCompact_singleton hG hKG
  refine ⟨P' ∩ P, U' ∩ U, hP'.inter hP, hU'.inter hU,
    fun _ he => ⟨hKP' he, hKP he⟩, ⟨hz' rfl, hz⟩, inter_subset_right, inter_subset_right, ?_⟩
  intro e he x hx
  exact (hprod ⟨he.1, hx.1⟩).2

theorem S_9_7_stored_relative_contact_window_v1_v1
    (hCommon : T_9_7_stored_common_overlap_v1) (hZero : T_9_7_stored_uniform_zero_phase_v1)
    (hFlat : T_5_flat_charts_cocycle) : T_9_7_stored_relative_contact_window_v1 := by
  intro k P a W B ℓ ℓMax K Cc hP hW hB p₀ hp₀ R hR hRT i j z hz w A c
  let R' := (R + B.Tc) / 2
  have hRR' : R < R' := by dsimp [R']; linarith
  have hR' : 1 < R' := hR.trans hRR'
  have hR'T : R' < B.Tc := by dsimp [R']; linarith
  have hBDir : 1 < B.D.directionRadius := hB.1.2.1.2.1
  have hModel (x : P9Pt) (hx : CompactModelSky x) : ModelSkyIn B.D x :=
    ⟨hx.1, hx.2.1.trans_lt hBDir, hx.2.2.trans_lt hBDir⟩
  have hzModel : ModelSkyOverlap B.D i j z := ⟨hModel z hz.1, hz.2.1, hModel w hz.2.2⟩
  have hinv := hFlat.2.1 i j z hz.2.1
  have hw : CompactModelSkyOverlap j i w := ⟨hz.2.2, hinv.1, hinv.2.symm ▸ hz.1⟩
  obtain ⟨Ω, r, r', hΩ, hpΩ, hΩB, hr, hr', hA, hA', hC, hActual⟩ :=
    hCommon P a W B ℓ ℓMax K Cc hB p₀ hp₀ R' hR' hR'T i j z hzModel
  obtain ⟨Ω₁, r₁, hΩ₁, hpΩ₁, _, hr₁, _, _, hZ⟩ :=
    hZero P a W B ℓ ℓMax K Cc hP hW hB p₀ hp₀ R' hR' hR'T i j z hz
  obtain ⟨Ω₂, r₂, hΩ₂, hpΩ₂, _, hr₂, _, _, hZ'⟩ :=
    hZero P a W B ℓ ℓMax K Cc hP hW hB p₀ hp₀ R' hR' hR'T j i w hw
  let Ω₀ := Ω ∩ (Ω₁ ∩ Ω₂)
  let D₀ := Ω₀ ×ˢ Metric.ball (0 : ℂ) R'
  let U₀ := Metric.ball z r ∩ Metric.ball z r₁
  let V₀ := Metric.ball w r' ∩ Metric.ball w r₂
  have hD₀ : IsOpen D₀ := (hΩ.inter (hΩ₁.inter hΩ₂)).prod isOpen_ball
  have hU₀ : IsOpen U₀ := isOpen_ball.inter isOpen_ball
  have hV₀ : IsOpen V₀ := isOpen_ball.inter isOpen_ball
  have hz₀ : z ∈ U₀ := ⟨mem_ball_self hr, mem_ball_self hr₁⟩
  have hw₀ : w ∈ V₀ := ⟨mem_ball_self hr', mem_ball_self hr₂⟩
  let Q := ({p₀} : Set (GenerationParam k)) ×ˢ closedBall (0 : ℂ) R
  have hQ : IsCompact Q := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hQD : Q ⊆ D₀ := by
    rintro ⟨p, t⟩ ⟨hp, ht⟩
    change p = p₀ at hp
    subst p
    exact ⟨⟨hpΩ, hpΩ₁, hpΩ₂⟩, closedBall_subset_ball hRR' ht⟩
  have hsub : D₀ ⊆ Ω ×ˢ closedBall (0 : ℂ) R' := fun _ h => ⟨h.1.1, ball_subset_closedBall h.2⟩
  have hanF : AnalyticOnNhd ℂ (A i j) (D₀ ×ˢ U₀) := hA.mono (prod_mono hsub inter_subset_left)
  have hanG : AnalyticOnNhd ℂ (A j i) (D₀ ×ˢ V₀) := hA'.mono (prod_mono hsub inter_subset_left)
  have hFseed (e : GenerationParam k × ℂ) (he : e ∈ Q) : A i j (e, z) = w :=
    (hActual e.1 (hsub (hQD he)).1 e.2 (hsub (hQD he)).2).2.1
  have hGseed (e : GenerationParam k × ℂ) (he : e ∈ Q) : A j i (e, w) = z :=
    (hActual e.1 (hsub (hQD he)).1 e.2 (hsub (hQD he)).2).2.2.1
  obtain ⟨D₁, U, hD₁, hU, hQD₁, hzU, hD₁sub, hUsub, hUV⟩ :=
    storedWindow_shrink hQ hQD hD₀ hU₀ hV₀ hz₀ hanF.continuousOn
      (fun e he => by rw [hFseed e he]; exact hw₀)
  obtain ⟨D₂, V', hD₂, hV', hQD₂, hwV', hD₂sub, hV'sub, hV'U⟩ :=
    storedWindow_shrink hQ hQD₁ hD₁ hV₀ hU hw₀ (hanG.continuousOn.mono (prod_mono hD₁sub Subset.rfl))
      (fun e he => by rw [hGseed e he]; exact hzU)
  obtain ⟨D₃, U', hD₃, hU', hQD₃, hzU', hD₃sub, hU'sub, hU'V'⟩ :=
    storedWindow_shrink hQ hQD₂ hD₂ hU hV' hzU
      (hanF.continuousOn.mono (prod_mono (hD₂sub.trans hD₁sub) hUsub))
      (fun e he => by rw [hFseed e he]; exact hwV')
  obtain ⟨Ω', E, hΩ', _, hpΩ', hRE, hOE⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_closedBall (0 : ℂ) R) hD₃ hQD₃
  have h0R : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self (zero_lt_one.trans hR).le
  have hD' : Ω' ×ˢ closedBall (0 : ℂ) R ⊆ D₃ := fun e he => hOE ⟨he.1, hRE he.2⟩
  have hDsub : D₃ ⊆ D₀ := hD₃sub.trans (hD₂sub.trans hD₁sub)
  have hΩ'sub : Ω' ⊆ Ω₀ := fun p hp => (hDsub (hD' (show (p, 0) ∈ Ω' ×ˢ closedBall 0 R from ⟨hp, h0R⟩))).1
  have hDopenSub : Ω' ×ˢ Metric.ball (0 : ℂ) R ⊆ D₀ :=
    (Set.prod_mono Subset.rfl ball_subset_closedBall).trans (hD'.trans hDsub)
  have hDopenSub' := hDopenSub.trans hsub
  refine ⟨Ω', U, U', V₀, V', hΩ', hpΩ' rfl, hΩ'sub.trans (inter_subset_left.trans hΩB),
    hU, hU', hV₀, hV', hzU', hwV', hU'sub, hV'sub,
    hanF.mono (prod_mono hDopenSub hUsub), hanG.mono (prod_mono hDopenSub Subset.rfl),
    (hC false).1.mono (prod_mono hDopenSub' (hUsub.trans inter_subset_left)),
    (hC false).2.mono (prod_mono hDopenSub' inter_subset_left), ?_, ?_⟩
  · intro p hp
    obtain ⟨h1, h2, _⟩ := hZ p (hΩ'sub hp).2.1
    obtain ⟨h3, h4, _⟩ := hZ' p (hΩ'sub hp).2.2
    exact ⟨h1.mono (hUsub.trans inter_subset_right), h2.mono (hUsub.trans inter_subset_right),
      h3.mono inter_subset_right, h4.mono inter_subset_right⟩
  intro p hp t ht
  have he : (p, t) ∈ D₃ := hD' ⟨hp, ht⟩
  obtain ⟨hRay, _, _, hF, hG⟩ := hActual p (hΩ'sub hp).1 t (closedBall_subset_closedBall hRR'.le ht)
  refine ⟨hRay, ?_, ?_, hUV (p, t) (hD₂sub (hD₃sub he)), hU'V' (p, t) he,
    hV'U (p, t) (hD₃sub he)⟩
  · intro y hy
    obtain ⟨h1, h2, h3, h4, h5, _, h6⟩ := hF y (hUsub hy).1
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro y hy
    obtain ⟨h1, h2, h3, h4, h5, _, h6⟩ := hG y hy.1
    exact ⟨h1, h2, h3, h4, h5, h6⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
