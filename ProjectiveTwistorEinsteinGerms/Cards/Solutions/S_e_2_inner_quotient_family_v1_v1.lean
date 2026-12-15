module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_inner_quotient_family_v1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem slb_norm_le_l2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i

private theorem slb_l2_le_two_norm (x : Point) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ≤ 2 * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i : Index, ‖x i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Index, ‖x‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2)
    _ = Real.sqrt ((2 * ‖x‖) ^ 2) := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hc : Fintype.card Index = 4 := by decide
          rw [hc]; push_cast; ring
    _ = 2 * ‖x‖ := Real.sqrt_sq (by positivity)

private theorem slb_alphaFree_norm_le (a : Bool) (x : Point) :
    ‖alphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  cases a <;> dsimp only [alphaFree, alphaU, alphaV] <;> exact norm_le_pi_norm x _

private theorem slb_alphaSection_cont (a : Bool) : Continuous (alphaSection a) := by
  have hproj : ∀ k : Fin 3, Continuous (fun w : Fin 3 → ℂ => w k) := fun k => continuous_apply k
  cases a
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1
    · exact continuous_const
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact continuous_const
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1

private theorem slb_alphaSection_zero_fst (a : Bool) (ζ : ℂ) :
    (alphaSection a ![0, 0, ζ]).1 = 0 := by
  cases a <;> ext ⟨i₁, i₂⟩ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [alphaSection, alphaMkPoint]

/-! ### Restriction of a single atlas at the prescribed incidence radius -/

private theorem restrict_to_sections
    (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (hFlat : HasFlatCommutingAlpha h E_q R₀)
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (ε : ℝ) (hε_pos : 0 < ε) (hε_lt : ε < r / 2)
    (hγ : ∀ a, ∀ x ∈ ball (0 : Point) ε, ∀ ζ ∈ closedBall (0 : ℂ) (4 / 3 : ℝ),
      ∀ y ∈ ball (0 : Fin 2 → ℂ) ε,
        ‖(WithLp.toLp 2 (Γ_q a y (H_q a (x, ζ))).1 : EuclideanSpace ℂ Index)‖ < r / 2) :
    let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
      {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
    let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
      {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
    IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q := by
  have hr_pos : 0 < r := hSLQ.1
  have h2r_lt : 2 * r < R₀ := hSLQ.2.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  obtain ⟨rH, hr_lt_rH, _, hHSpec⟩ := hSLQ.2.2.2.2.2.2.1
  have hΓSpec := hSLQ.2.2.2.2.2.2.2.1
  have hOvlSpec := hSLQ.2.2.2.2.2.2.2.2.1
  have hℓHit := hSLQ.2.2.2.2.2.2.2.2.2.2.1
  have hCentralH := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO_crit := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let r_e2 : ℝ := r / 2
  have hr_e2_eq : r_e2 = r / 2 := rfl
  have hr_e2_pos : 0 < r_e2 := half_pos hr_pos
  have h2r_e2_lt : 2 * r_e2 < R₀ := by linarith
  let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r_e2}
  let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
  have hU'_open_sub : ∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a := by
    intro a
    have hcont : Continuous (fun z : Fin 3 → ℂ =>
        ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖) :=
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).comp
        (continuous_fst.comp (slb_alphaSection_cont a))).norm
    exact ⟨(hAtlasQ.1 a).inter (isOpen_Iio.preimage hcont), fun _ hz => hz.1⟩
  have hO'_sub : ∀ a b, O' a b ⊆ O_q a b := fun _ _ _ hz => hz.1
  have hAtlas' : IsHoloAtlas 3 U' O' φ_q := by
    refine ⟨fun a => (hU'_open_sub a).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      refine ⟨?_, fun _ hz => hz.2.1⟩
      have hopen_pre : IsOpen {z ∈ O_q a b | φ_q a b z ∈ U' b} :=
        (hAtlasQ.2.2.2.1 a b).continuousOn.isOpen_inter_preimage (hAtlasQ.2.1 a b).1 (hU'_open_sub b).1
      have heq : O' a b = {z ∈ O_q a b | φ_q a b z ∈ U' b} ∩ U' a := by
        ext z; simp only [O', Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]; exact hopen_pre.inter (hU'_open_sub a).1
    · intro a
      refine ⟨?_, fun x hx => (hAtlasQ.2.2.1 a).2 x ((hU'_open_sub a).2 hx)⟩
      ext z; simp only [O', Set.mem_ofPred_eq]
      constructor
      · intro hz; exact hz.2.1
      · intro hz
        have hzU : z ∈ U_q a := (hU'_open_sub a).2 hz
        exact ⟨by rw [(hAtlasQ.2.2.1 a).1]; exact hzU, hz, by rw [(hAtlasQ.2.2.1 a).2 z hzU]; exact hz⟩
    · intro a b; exact (hAtlasQ.2.2.2.1 a b).mono (hO'_sub a b)
    · intro a b z hz
      exact ⟨hAtlasQ.2.2.2.2.1 a b hz.1, hz.2.2, by rw [hAtlasQ.2.2.2.2.2.1 a b z hz.1]; exact hz.2.1⟩
    · intro a b z hz; exact hAtlasQ.2.2.2.2.2.1 a b z hz.1
    · intro a b c z hab hbc
      have htr := hAtlasQ.2.2.2.2.2.2.1 a b c z hab.1 hbc.1
      exact ⟨⟨htr.1, hab.2.1, by rw [← htr.2]; exact hbc.2.2⟩, htr.2⟩
    · intro a b x hx y hy ⟨s, hs, hsx, hsy⟩
      have hH := hAtlasQ.2.2.2.2.2.2.2 a b x ((hU'_open_sub a).2 hx) y ((hU'_open_sub b).2 hy)
        ⟨s, fun m => (hs m).1, hsx, hsy⟩
      exact ⟨⟨hH.1, hx, by rw [hH.2]; exact hy⟩, hH.2⟩
  have hCentral_mem_U' : ∀ (a : Bool) (ζ : ℂ), ‖ζ‖ < 4 / 3 → ![0, 0, ζ] ∈ U' a := by
    intro a ζ hζ
    have hH0 := hℓHit 0 a ζ (by simpa using hr_pos) hζ
    rw [(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1] at hH0
    refine ⟨hH0.1, ?_⟩
    rw [slb_alphaSection_zero_fst]; simpa using hr_e2_pos
  have hε_lt_re2 : ε < r_e2 := hε_lt
  have hrad_seg : ∀ (a : Bool) (x : Point) (ζ : ℂ),
      x ∈ ball (0 : Point) ε → ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) →
      H_q a (x, ζ) ∈ U' a ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(WithLp.toLp 2 (Γ_q a ((s : ℂ) • alphaFree a x) (H_q a (x, ζ))).1 :
          EuclideanSpace ℂ Index)‖ < r ∧
        (Γ_q a ((s : ℂ) • alphaFree a x) (H_q a (x, ζ))).1 ∈ ball (0 : Point) r_e2 ∧
        (Γ_q a ((s : ℂ) • alphaFree a x) (H_q a (x, ζ))).2 ∈ ball (0 : ℂ) 2 := by
    intro a x ζ hx hζ
    have hx_norm : ‖x‖ < ε := mem_ball_zero_iff.mp hx
    have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x; linarith
    have hζ_norm : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
    have hzU : H_q a (x, ζ) ∈ U_q a := (hℓHit x a ζ hx_l2 hζ_norm).1
    have hγ0 := hγ a x hx ζ (ball_subset_closedBall hζ) 0 (mem_ball_self hε_pos)
    rw [((hΓSpec a).2.1 _ hzU).1] at hγ0
    refine ⟨⟨hzU, hγ0⟩, ?_⟩
    intro s hs
    have hv : (s : ℂ) • alphaFree a x ∈ ball (0 : Fin 2 → ℂ) ε := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hle := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg (alphaFree a x))
      linarith [slb_alphaFree_norm_le a x]
    have hbound := hγ a x hx ζ (ball_subset_closedBall hζ) _ hv
    exact ⟨by linarith, mem_ball_zero_iff.mpr ((slb_norm_le_l2 _).trans_lt hbound),
      ((hΓSpec a).2.2.1 _ hzU _ (ball_subset_ball (by linarith) hv)).2.1⟩
  refine ⟨hFlat, hε_pos, hε_lt_re2, h2r_e2_lt, hAtlas', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hΓSpec a).1.mono (Set.prod_mono (ball_subset_ball (by linarith)) (hU'_open_sub a).2)
    · exact (hHSpec a).1.mono (Set.prod_mono (ball_subset_ball (by linarith)) Subset.rfl)
    · intro z hz
      exact ⟨((hΓSpec a).2.1 z hz.1).1, mem_ball_zero_iff.mpr (lt_of_le_of_lt (slb_norm_le_l2 _) hz.2),
        ((hHSpec a).2.1 z hz.1).2, ((hΓSpec a).2.1 z hz.1).2⟩
    · intro z hz lam hlam
      exact (hΓSpec a).2.2.1 z hz.1 lam (ball_subset_ball (by linarith) hlam)
    · intro p hp A
      exact (hHSpec a).2.2.1 p ⟨ball_subset_ball (by linarith) hp.1, hp.2⟩ A
    · intro p hp _
      have hp1_norm : ‖p.1‖ < r / 2 := mem_ball_zero_iff.mp hp.1
      have hp1_l2 : ‖(WithLp.toLp 2 p.1 : EuclideanSpace ℂ Index)‖ < r := by
        have := slb_l2_le_two_norm p.1; linarith
      exact ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt (slb_alphaFree_norm_le a p.1) (by linarith)),
        (hHSpec a).2.2.2.1 p hp1_l2 hp.2⟩
  · intro a z hz
    have hlam0 := (hOvlSpec a z hz.1).1 0 (mem_ball_self (by linarith))
      (by rw [((hΓSpec a).2.1 z hz.2.1.1).1]; linarith [hz.2.1.2])
    rwa [((hΓSpec a).2.1 z hz.2.1.1).1] at hlam0
  · intro x hx ζ hζ_lo hζ_hi
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_lo; norm_num at hζ_lo
    have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv]
      have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
      rwa [inv_inv] at h1
    have hF := hrad_seg false x ζ hx (mem_ball_zero_iff.mpr hζ_hi)
    have hT := hrad_seg true x ζ⁻¹ hx (mem_ball_zero_iff.mpr hζinv_hi)
    have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x
      have h2 := mem_ball_zero_iff.mp hx; linarith
    have hcrit := hO_crit false (x, ζ) hx_l2 (by rw [mem_ball_zero_iff]; linarith) hζ0
      (by rw [mem_ball_zero_iff]; linarith) hF.1.1 hT.1.1
    simp only [Bool.not_false, alphaChartSwap] at hcrit
    refine ⟨⟨hcrit.1, hF.1, by rw [hcrit.2]; exact hT.1⟩, hcrit.2.symm, fun s hs => ?_⟩
    have hseg := hF.2 s hs
    have hlam_ball : (s : ℂ) • alphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have h1 : ‖alphaFree false x‖ < ε :=
        lt_of_le_of_lt (slb_alphaFree_norm_le false x) (mem_ball_zero_iff.mp hx)
      have h2 : s * ‖alphaFree false x‖ ≤ 1 * ‖alphaFree false x‖ :=
        mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      linarith
    have hH_inv := ((hHSpec false).2.2.2.2 _ hF.1.1 _ hlam_ball).2.2
    have hovl := (hOvlSpec false (H_q false (x, ζ)) hcrit.1).1 _ hlam_ball hseg.1
    exact ⟨hseg.2.1, hseg.2.2, hovl.1, hovl.2.1, hH_inv, hovl.2.2⟩
  · intro a x hx ζ hζ
    have h := hrad_seg a x ζ hx hζ
    exact ⟨h.1, fun s hs => ⟨(h.2 s hs).2.1, (h.2 s hs).2.2⟩⟩
  · intro a ζ hζ
    have hζ_norm : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
    exact ⟨(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1, hCentral_mem_U' a ζ hζ_norm⟩
  · intro ζ hζ_lo hζ_hi
    have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_lo; norm_num at hζ_lo
    have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv]
      have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
      rwa [inv_inv] at h1
    have hUF := hCentral_mem_U' false ζ hζ_hi
    have hUT := hCentral_mem_U' true ζ⁻¹ hζinv_hi
    have hcrit := hO_crit false (0, ζ) (by simpa using hr_pos)
      (by rw [mem_ball_zero_iff]; linarith) hζ0 (by rw [mem_ball_zero_iff]; linarith)
      (by rw [(hCentralH false ζ (by rw [mem_ball_zero_iff]; linarith)).1]; exact hUF.1)
      (by simp only [Bool.not_false, alphaChartSwap]
          rw [(hCentralH true ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1]; exact hUT.1)
    simp only [Bool.not_false, alphaChartSwap] at hcrit
    rw [(hCentralH false ζ (by rw [mem_ball_zero_iff]; linarith)).1,
      (hCentralH true ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1] at hcrit
    exact ⟨⟨hcrit.1, hUF, by rw [hcrit.2]; exact hUT⟩, hcrit.2⟩


/-! ### Compact tubes in the parameter and angular variables -/

private theorem open_common_domain {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
    {L : Set P} (hL : IsCompact L) {T : Set (P × X)} (hT : IsOpen T) :
    IsOpen {x : X | ∀ b ∈ L, (b, x) ∈ T} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hs : L ×ˢ ({x} : Set X) ⊆ T := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    change z = x at hz
    subst z
    exact hx b hb
  obtain ⟨A, B, -, hB, hLA, hxB, hAB⟩ := generalized_tube_lemma hL isCompact_singleton hT hs
  filter_upwards [hB.mem_nhds (hxB (mem_singleton x))] with z hz
  exact fun b hb => hAB (a := (b,z)) ⟨hLA hb,hz⟩

private theorem small_radius {P X : Type} [TopologicalSpace P] [NormedAddCommGroup X]
    {L : Set P} (hL : IsCompact L) {C : Set ℂ} (hC : IsCompact C)
    (D : P → X → ℂ → Prop)
    (hD : ∀ b ∈ L, ∀ ζ ∈ C, ∀ᶠ q : P × (X × ℂ) in 𝓝 (b, 0, ζ),
      D q.1 q.2.1 q.2.2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ L, ∀ x ∈ ball (0 : X) ε, ∀ ζ ∈ C, D b x ζ := by
  let A : Set (P × (X × ℂ)) := {q | D q.1 q.2.1 q.2.2}
  have hs : L ×ˢ ({(0 : X)} ×ˢ C) ⊆ interior A := by
    rintro ⟨b,x,ζ⟩ ⟨hb,hx,hζ⟩
    change x = 0 at hx
    subst x
    rw [mem_interior_iff_mem_nhds]
    exact hD b hb ζ hζ
  obtain ⟨U,B,-,hB,hLU,hCB,hUB⟩ := generalized_tube_lemma hL (isCompact_singleton.prod hC)
    isOpen_interior hs
  obtain ⟨V,Q,hV,-,h0,hCQ,hVQ⟩ := generalized_tube_lemma isCompact_singleton hC hB hCB
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV 0 (h0 (mem_singleton 0))
  refine ⟨ε,hε,fun b hb x hx ζ hζ => ?_⟩
  change (b,x,ζ) ∈ A
  exact interior_subset (hUB (a := (b,x,ζ)) ⟨hLU hb,hVQ ⟨hball hx,hCQ hζ⟩⟩)

set_option maxHeartbeats 600000 in
/-- First choose fixed inner domains by compactness of the parameter
neighborhood. Thicken the closed annulus and the larger angular core
separately, and use the smaller of the two incidence radii. -/
theorem S_e_2_inner_quotient_family_v1_v1 :
    T_e_2_inner_quotient_family_v1 := by
  intro P _ _ _ W K Λ g ρ E R r U O φ Ψ H Γ hW hK hne hKW hR hdata hg hE
    hU hO hφ hH hΓ hΓzero
  let : ProperSpace P := FiniteDimensional.proper ℂ P
  obtain ⟨L,hL,hKL,hLW⟩ := exists_compact_between hK hW hKW
  have hVW : interior L ⊆ W := interior_subset.trans hLW
  have hQ := fun b hb => (hdata b hb).2.2.2
  obtain ⟨b₀,hb₀⟩ := hne
  have hr : 0 < r := (hQ b₀ (hKW hb₀)).1
  have hH0 (b : P) (hb : b ∈ W) (a : Bool) (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 2) :
      H b a (0,ζ) = ![0,0,ζ] := ((hQ b hb).2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ hζ).1
  let U' : P → Bool → Set (Fin 3 → ℂ) := fun b a =>
    {z ∈ U b a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
  let O' : P → Bool → Bool → Set (Fin 3 → ℂ) := fun b a c =>
    {z ∈ O b a c | z ∈ U' b a ∧ φ b a c z ∈ U' b c}
  let D := fun a => {q : P × (Fin 3 → ℂ) | q.1 ∈ W ∧ q.2 ∈ U' q.1 a}
  let I := fun a => {z : Fin 3 → ℂ | ∀ b ∈ L, (b,z) ∈ D a}
  have hI (a : Bool) : IsOpen (I a) := by
    apply open_common_domain hL
    have hc : Continuous (fun q : P × (Fin 3 → ℂ) =>
        ‖(WithLp.toLp 2 (alphaSection a q.2).1 : EuclideanSpace ℂ Index)‖) :=
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).comp
        (continuous_fst.comp ((slb_alphaSection_cont a).comp continuous_snd))).norm
    have heq : D a = {q : P × (Fin 3 → ℂ) | q.1 ∈ W ∧ q.2 ∈ U q.1 a} ∩
        {q : P × (Fin 3 → ℂ) |
          ‖(WithLp.toLp 2 (alphaSection a q.2).1 : EuclideanSpace ℂ Index)‖ < r / 2} := by
      ext q
      simp only [D,U',mem_ofPred_eq,mem_inter_iff,and_assoc]
    rw [heq]
    exact (hU a).inter (isOpen_lt hc continuous_const)
  have hI0 (a : Bool) (ζ : ℂ) (hζ : ‖ζ‖ < 4 / 3) : ![0,0,ζ] ∈ I a := by
    intro b hb
    have hh := ((hQ b (hLW hb)).2.2.2.2.2.2.2.2.2.2.1 0 a ζ (by simpa using hr) hζ).1
    rw [hH0 b (hLW hb) a ζ (mem_ball_zero_iff.mpr (by linarith))] at hh
    refine ⟨hLW hb,hh,?_⟩
    change ‖(WithLp.toLp 2 (alphaSection a ![0,0,ζ]).1 : EuclideanSpace ℂ Index)‖ < r / 2
    rw [slb_alphaSection_zero_fst]
    simpa using half_pos hr
  let T := {q : P × (Fin 3 → ℂ) | q.1 ∈ W ∧ q.2 ∈ O q.1 false true}
  let J := T ∩ (fun q : P × (Fin 3 → ℂ) => φ q.1 false true q.2) ⁻¹' I true
  let A := I false ∩ {z : Fin 3 → ℂ | ∀ b ∈ L, (b,z) ∈ J}
  have hA : IsOpen A := (hI false).inter
    (open_common_domain hL (hφ.continuousOn.isOpen_inter_preimage hO (hI true)))
  have hA0 (ζ : ℂ) (hl : (5 / 4 : ℝ)⁻¹ ≤ ‖ζ‖) (hu : ‖ζ‖ ≤ 5 / 4) :
      ![0,0,ζ] ∈ A := by
    have hl' : 4 / 5 ≤ ‖ζ‖ := by norm_num at hl; exact hl
    have hn : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hi : ‖ζ⁻¹‖ < 4 / 3 := by
      rw [norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hn) (by norm_num)]
      norm_num
      linarith
    have h1 := hI0 false ζ (by linarith)
    have h2 := hI0 true ζ⁻¹ hi
    refine ⟨h1, fun b hb => ?_⟩
    have hs := hQ b (hLW hb)
    have ho := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 false (0,ζ)
      (by simpa using hr) (mem_ball_zero_iff.mpr (by dsimp; linarith)) hn
      (mem_ball_zero_iff.mpr (by dsimp; linarith))
    simp only [Bool.not_false,alphaChartSwap] at ho
    rw [hH0 b (hLW hb) false ζ (mem_ball_zero_iff.mpr (by linarith)),
      hH0 b (hLW hb) true ζ⁻¹ (mem_ball_zero_iff.mpr (by linarith))] at ho
    have h := ho (h1 b hb).2.1 (h2 b hb).2.1
    exact ⟨⟨hLW hb,h.1⟩,show φ b false true ![0,0,ζ] ∈ I true from h.2.symm ▸ h2⟩
  let C := {ζ : ℂ | (5 / 4 : ℝ)⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 5 / 4}
  have hC : IsCompact C := by
    have hc : IsClosed C := (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : ℂ) (5 / 4)).of_isClosed_subset hc
      (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)
  have hnear : ∀ b ∈ L, ∀ ζ ∈ C, ∀ᶠ q : P × (Point × ℂ) in 𝓝 (b, 0, ζ),
      H q.1 false q.2 ∈ A := by
    intro b hb ζ hζ
    have hz : ζ ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by linarith [hζ.2])
    have h0 : H b false (0,ζ) ∈ A := by
      rw [hH0 b (hLW hb) false ζ hz]
      exact hA0 ζ hζ.1 hζ.2
    exact (hH false (b,0,ζ) ⟨hLW hb,mem_ball_self hr,hz⟩).continuousAt (hA.mem_nhds h0)
  obtain ⟨d,hd,hdb⟩ := small_radius hL hC (fun b x ζ => H b false (x,ζ) ∈ A) hnear
  let G := fun (b : P) (v : (Point × (Fin 2 → ℂ))) (ζ : ℂ) (a : Bool) => Γ b a v.2 (H b a (v.1,ζ))
  let B := closedBall (0 : ℂ) (4 / 3 : ℝ)
  let Good := fun (b : P) (v : (Point × (Fin 2 → ℂ))) (ζ : ℂ) =>
    ∀ a, ‖(WithLp.toLp 2 (G b v ζ a).1 : EuclideanSpace ℂ Index)‖ < r / 2
  have hgood : ∀ b ∈ L, ∀ ζ ∈ B, ∀ᶠ q : P × ((Point × (Fin 2 → ℂ)) × ℂ) in 𝓝 (b, 0, ζ),
      Good q.1 q.2.1 q.2.2 := by
    intro b hb ζ hζ
    have hz : ζ ∈ ball (0 : ℂ) 2 := closedBall_subset_ball (by norm_num) hζ
    refine eventually_all.mpr (fun a => ?_)
    let q₀ : P × ((Point × (Fin 2 → ℂ)) × ℂ) := (b,0,ζ)
    let u := fun q : P × ((Point × (Fin 2 → ℂ)) × ℂ) => (q.1,q.2.1.1,q.2.2)
    let w := fun q : P × ((Point × (Fin 2 → ℂ)) × ℂ) => (q.1,q.2.1.2,H q.1 a (q.2.1.1,q.2.2))
    have hu : Continuous u := by unfold u; fun_prop
    have hcH : ContinuousAt (fun q : P × ((Point × (Fin 2 → ℂ)) × ℂ) => H q.1 a (q.2.1.1,q.2.2)) q₀ :=
      by
        have hq : ContinuousAt (fun q : P × (Point × ℂ) => H q.1 a q.2) (u q₀) :=
          (hH a (b,0,ζ) ⟨hLW hb,mem_ball_self hr,hz⟩).continuousAt
        exact hq.comp (f := u) (x := q₀) hu.continuousAt
    have hw : ContinuousAt w q₀ := continuous_fst.continuousAt.prodMk
      ((continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousAt.prodMk hcH)
    have hw0 : w q₀ = (b,0,![0,0,ζ]) := by
      change (b,(0 : Fin 2 → ℂ),H b a (0,ζ)) = _
      rw [hH0 b (hLW hb) a ζ hz]
    have hG : ContinuousAt (fun q : P × ((Point × (Fin 2 → ℂ)) × ℂ) => G q.1 q.2.1 q.2.2 a) q₀ := by
      have ht := (hΓzero b (hLW hb) a ζ hζ).2
      rw [← hw0] at ht
      exact ht.comp (f := w) hw
    have hnorm : ContinuousAt (fun q : P × ((Point × (Fin 2 → ℂ)) × ℂ) =>
        ‖(WithLp.toLp 2 (G q.1 q.2.1 q.2.2 a).1 : EuclideanSpace ℂ Index)‖) q₀ :=
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).continuousAt.comp
        (continuous_fst.continuousAt.comp hG)).norm
    have hzero : ‖(WithLp.toLp 2 (G b 0 ζ a).1 : EuclideanSpace ℂ Index)‖ < r / 2 := by
      change ‖(WithLp.toLp 2 (Γ b a 0 (H b a (0,ζ))).1 : EuclideanSpace ℂ Index)‖ < r / 2
      rw [hH0 b (hLW hb) a ζ hz,(hΓzero b (hLW hb) a ζ hζ).1]
      simpa using half_pos hr
    exact hnorm (isOpen_Iio.mem_nhds hzero)
  obtain ⟨e,he,heb⟩ := small_radius hL (isCompact_closedBall _ _) Good hgood
  let ε := min (r / 4) (min d e)
  have hε : 0 < ε := lt_min (by linarith) (lt_min hd he)
  have hεr : ε < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεd : ε ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hεe : ε ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨interior L,ε,I,A,hKL,hVW,hε,hεr,isOpen_interior,⟨b₀,hKL hb₀⟩,hR,hI,hA,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    have hbL := interior_subset hb
    have hbW := hVW hb
    obtain ⟨hm,hrd,hflat,hq⟩ := hdata b hbW
    refine ⟨hm,hrd,?_,fun a z hz => (hz b hbL).2,?_,
      fun z hz => (hz.2 b hbL).2,?_⟩
    · refine restrict_to_sections _ _ _ _ _ _ _ _ _ _ _ hflat hq ε hε hεr ?_
      intro a x hx ζ hζ y hy
      have hv : (x,y) ∈ ball (0 : (Point × (Fin 2 → ℂ))) e := by
        rw [mem_ball_zero_iff,Prod.norm_def]
        exact max_lt ((mem_ball_zero_iff.mp hx).trans_le hεe)
          ((mem_ball_zero_iff.mp hy).trans_le hεe)
      exact heb b hbL (x,y) hv ζ hζ a
    · intro z hz
      have hJ := hz.2 b hbL
      have hI' : φ b false true z ∈ I true := hJ.2
      exact ⟨hJ.1.2,(hz.1 b hbL).2,(hI' b hbL).2⟩
    · intro x hx ζ hl hu
      have hz := hdb b hbL x (ball_subset_ball hεd hx) ζ ⟨hl.le,hu.le⟩
      exact ⟨hz,hz.1⟩
  · exact fun a ζ hζ => hI0 a ζ (by linarith [mem_closedBall_zero_iff.mp hζ])
  · exact fun ζ hl hu => hA0 ζ hl.le hu.le
  · exact fun i j => (hg i j).mono (prod_mono hVW Subset.rfl)
  · exact fun i j => (hE i j).mono (prod_mono hVW Subset.rfl)
  · intro q hq
    exact hφ q (hq.2.2 q.1 (interior_subset hq.1)).1
  · exact fun a => (hH a).mono (prod_mono hVW
      (prod_mono (ball_subset_ball (by linarith)) Subset.rfl))
  · intro a q hq
    exact hΓ a q ⟨hVW hq.1,ball_subset_ball (by linarith) hq.2.1,
      (hq.2.2 q.1 (interior_subset hq.1)).2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
