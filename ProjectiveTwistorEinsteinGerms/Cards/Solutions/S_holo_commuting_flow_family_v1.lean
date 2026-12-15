module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_commuting_flow_family
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLocalFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Metric Set Filter
open scoped Topology

/-! ### Part 1: ODE uniqueness and variational vanishing via Gronwall -/

private theorem hasDerivAt_ofReal_mul (z : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) * z) z t := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h

private theorem ode_real_unique_on_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {V : E → E} (hV : AnalyticOnNhd ℂ V Ω)
    (f g : ℝ → E)
    (hfCont : ContinuousOn f (Icc (0 : ℝ) 1)) (hgCont : ContinuousOn g (Icc (0 : ℝ) 1))
    (hfMem : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Ω)
    (hfD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (V (f t)) t)
    (hgD : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (V (g t)) t)
    (h0 : f 0 = g 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = g t := by
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∀ u ∈ Icc (0 : ℝ) t, f u = g u}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun u hu => ?_⟩
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    rw [hu0, h0]
  have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  let t0 : ℝ := sSup S
  have ht0_ge : 0 ≤ t0 := le_csSup hS_bdd h0S
  have ht0_le : t0 ≤ 1 := csSup_le ⟨0, h0S⟩ (fun t ht => ht.1.2)
  have ht0_mem : t0 ∈ Icc (0 : ℝ) 1 := ⟨ht0_ge, ht0_le⟩
  have hle_eq : ∀ u ∈ Ico (0 : ℝ) t0, f u = g u := by
    intro u hu
    obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hu.2
    exact htS.2 u ⟨hu.1, hut.le⟩
  have ht0_eq : f t0 = g t0 := by
    by_cases h0eq : t0 = 0
    · rw [h0eq, h0]
    · have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0_ge (Ne.symm h0eq)
      have hseq_tend : Tendsto (fun n : ℕ => t0 * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 t0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 : Tendsto (fun n : ℕ => t0 * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (t0 * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
        simpa only [sub_zero, mul_one] using h2
      have hseq_mem (n : ℕ) : t0 * (1 - 1 / ((n : ℝ) + 2)) ∈ Ico (0 : ℝ) t0 := by
        have hd : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hinv_lt : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        refine ⟨by nlinarith, by nlinarith⟩
      have hf_lim : Tendsto (fun n : ℕ => f (t0 * (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (f t0)) :=
        (hfCont t0 ht0_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
            (Eventually.of_forall fun n => ⟨(hseq_mem n).1, (hseq_mem n).2.le.trans ht0_le⟩))
      have hg_lim : Tendsto (fun n : ℕ => g (t0 * (1 - 1 / ((n : ℝ) + 2)))) atTop (𝓝 (g t0)) :=
        (hgCont t0 ht0_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
            (Eventually.of_forall fun n => ⟨(hseq_mem n).1, (hseq_mem n).2.le.trans ht0_le⟩))
      exact tendsto_nhds_unique (hf_lim.congr (fun n => hle_eq _ (hseq_mem n))) hg_lim
  have ht0_all : ∀ u ∈ Icc (0 : ℝ) t0, f u = g u := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · exact ht0_eq
    · exact hle_eq u ⟨hu.1, hlt⟩
  suffices h1 : t0 = 1 by
    intro t ht; exact ht0_all t ⟨ht.1, h1 ▸ ht.2⟩
  by_contra hne
  have hlt1 : t0 < 1 := lt_of_le_of_ne ht0_le hne
  obtain ⟨K, U, hU, hLip⟩ := (hV (f t0) (hfMem t0 ht0_mem)).hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hΩ.mem_nhds (hfMem t0 ht0_mem)))
  have hLipB : LipschitzOnWith K V (ball (f t0) δ) :=
    hLip.mono (hball.trans inter_subset_left)
  have hf_near : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t0, f t ∈ ball (f t0) δ :=
    (hfCont t0 ht0_mem) (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hg_near : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] t0, g t ∈ ball (f t0) δ := by
    have hgt : g t0 ∈ ball (f t0) δ := by rw [← ht0_eq]; exact mem_ball_self hδ
    exact (hgCont t0 ht0_mem) (isOpen_ball.mem_nhds hgt)
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhdsWithin_iff.mp (hf_near.and hg_near)
  let t1 : ℝ := min 1 (t0 + ε / 2)
  have ht0_lt_t1 : t0 < t1 := lt_min hlt1 (by linarith)
  have ht1_le1 : t1 ≤ 1 := min_le_left _ _
  have hIcc_sub : Icc t0 t1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ht0_ge ht1_le1
  have hmem_both : ∀ t ∈ Icc t0 t1, f t ∈ ball (f t0) δ ∧ g t ∈ ball (f t0) δ := by
    intro t ht
    refine hεsub ⟨?_, hIcc_sub ht⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have : t ≤ t0 + ε / 2 := ht.2.trans (min_le_right _ _)
    linarith
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => V) (s := fun _ => ball (f t0) δ)
    (fun _ _ => hLipB)
    (hfCont.mono hIcc_sub)
    (fun t ht => (hfD t (hIcc_sub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht => (hmem_both t (Ico_subset_Icc_self ht)).1)
    (hgCont.mono hIcc_sub)
    (fun t ht => (hgD t (hIcc_sub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht => (hmem_both t (Ico_subset_Icc_self ht)).2)
    (δ := 0) (by rw [ht0_eq, dist_self])
  have ht1_S : t1 ∈ S := by
    refine ⟨⟨ht0_ge.trans ht0_lt_t1.le, ht1_le1⟩, fun u hu => ?_⟩
    by_cases hle : u ≤ t0
    · exact ht0_all u ⟨hu.1, hle⟩
    · apply dist_le_zero.mp
      simpa only [zero_mul] using hdist u ⟨le_of_not_ge hle, hu.2⟩
  have : t1 ≤ t0 := le_csSup hS_bdd ht1_S
  linarith

private theorem ode_complex_unique_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} (hΩ : IsOpen Ω) {V : E → E} (hV : AnalyticOnNhd ℂ V Ω)
    {s : ℝ} (f g : ℂ → E)
    (hfMem : ∀ z ∈ ball (0 : ℂ) s, f z ∈ Ω)
    (hfD : ∀ z ∈ ball (0 : ℂ) s, HasDerivAt f (V (f z)) z)
    (hgD : ∀ z ∈ ball (0 : ℂ) s, HasDerivAt g (V (g z)) z)
    (h0 : f 0 = g 0) :
    ∀ z ∈ ball (0 : ℂ) s, f z = g z := by
  intro z hz
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hz' : ‖z‖ < s := mem_ball_zero_iff.mp hz
    nlinarith [ht.2, norm_nonneg z]
  have hfR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => f ((u : ℂ) * z)) (z • V (f ((t : ℂ) * z))) t :=
    (hfD _ (hmem t ht)).scomp t (hasDerivAt_ofReal_mul z t)
  have hgR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => g ((u : ℂ) * z)) (z • V (g ((t : ℂ) * z))) t :=
    (hgD _ (hmem t ht)).scomp t (hasDerivAt_ofReal_mul z t)
  have hVz : AnalyticOnNhd ℂ (fun x => z • V x) Ω :=
    fun x hx => analyticAt_const.smul (hV x hx)
  have heq := ode_real_unique_on_open hΩ hVz
    (fun u : ℝ => f ((u : ℂ) * z)) (fun u : ℝ => g ((u : ℂ) * z))
    (fun t ht => (hfR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hgR t ht).continuousAt.continuousWithinAt)
    (fun t ht => hfMem _ (hmem t ht))
    hfR hgR
    (by simp only [Complex.ofReal_zero, zero_mul, h0])
    1 ⟨zero_le_one, le_rfl⟩
  simpa only [Complex.ofReal_one, one_mul] using heq

private theorem linear_variational_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    {Ω : Set E} {V : E → E} (hV : AnalyticOnNhd ℂ V Ω)
    {s : ℝ} (γ w : ℂ → E)
    (hγCont : ContinuousOn γ (ball (0 : ℂ) s))
    (hγMem : ∀ z ∈ ball (0 : ℂ) s, γ z ∈ Ω)
    (hwD : ∀ z ∈ ball (0 : ℂ) s, HasDerivAt w (fderiv ℂ V (γ z) (w z)) z)
    (hw0 : w 0 = 0) :
    ∀ z ∈ ball (0 : ℂ) s, w z = 0 := by
  intro z hz
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) * z ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hz' : ‖z‖ < s := mem_ball_zero_iff.mp hz
    nlinarith [ht.2, norm_nonneg z]
  have hrayCont : ContinuousOn (fun u : ℝ => (u : ℂ) * z) (Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.mul continuous_const).continuousOn
  have hγR : ContinuousOn (fun u : ℝ => γ ((u : ℂ) * z)) (Icc (0 : ℝ) 1) :=
    hγCont.comp hrayCont (fun t ht => hmem t ht)
  have hDfCont : ContinuousOn (fun u : ℝ => ‖fderiv ℂ V (γ ((u : ℂ) * z))‖) (Icc (0 : ℝ) 1) := by
    have hfV : ContinuousOn (fderiv ℂ V) Ω := hV.fderiv.continuousOn
    exact (hfV.comp hγR (fun t ht => hγMem _ (hmem t ht))).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDfCont
  let K : NNReal := ‖z‖₊ * Real.toNNReal (max C 0)
  have hLip (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      LipschitzOnWith K (fun u : E => z • fderiv ℂ V (γ ((t : ℂ) * z)) u) Set.univ := by
    refine LipschitzOnWith.of_dist_le_mul (fun x _ y _ => ?_)
    rw [dist_eq_norm, ← smul_sub, ← map_sub, norm_smul]
    have hnorm := (fderiv ℂ V (γ ((t : ℂ) * z))).le_opNorm (x - y)
    have hbd : ‖fderiv ℂ V (γ ((t : ℂ) * z))‖ ≤ max C 0 := by
      have h1 := hC t (Ico_subset_Icc_self ht)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left C 0)
    have hK : (K : ℝ) = ‖z‖ * max C 0 := by
      simp [K, Real.coe_toNNReal _ (le_max_right C 0)]
    rw [hK]
    calc
      ‖z‖ * ‖fderiv ℂ V (γ ((t : ℂ) * z)) (x - y)‖
        ≤ ‖z‖ * (‖fderiv ℂ V (γ ((t : ℂ) * z))‖ * dist x y) :=
          mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hnorm) (norm_nonneg z)
      _ ≤ ‖z‖ * (max C 0 * dist x y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd dist_nonneg) (norm_nonneg z)
      _ = ‖z‖ * max C 0 * dist x y := by ring
  have hwR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => w ((u : ℂ) * z))
        (z • fderiv ℂ V (γ ((t : ℂ) * z)) (w ((t : ℂ) * z))) t :=
    (hwD _ (hmem t ht)).scomp t (hasDerivAt_ofReal_mul z t)
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (v := fun t u => z • fderiv ℂ V (γ ((t : ℂ) * z)) u)
    (s := fun _ => Set.univ)
    (g := fun _ : ℝ => (0 : E))
    hLip
    (fun t ht => (hwR t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hwR t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => trivial)
    continuousOn_const
    (fun t _ => by
      rw [map_zero, smul_zero]
      exact (hasDerivAt_const t (0 : E)).hasDerivWithinAt)
    (fun _ _ => trivial)
    (δ := 0) (by rw [Complex.ofReal_zero, zero_mul, hw0, dist_self])
  have h1 := hdist 1 ⟨zero_le_one, le_rfl⟩
  rw [Complex.ofReal_one, one_mul, zero_mul] at h1
  exact dist_le_zero.mp h1

/-! ### Part 2: Uniform 1-parameter flow patched over `B_{r₁} × D_{R_Y''}` -/

private theorem exists_uniform_1d_flow
    (R_X R_Y R_Y'' : ℝ) (hRX : 0 < R_X) (hRY'' : 0 < R_Y'') (hRYlt : R_Y'' < R_Y)
    (V : Point × ℂ → Point × ℂ)
    (hV : AnalyticOnNhd ℂ V (ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y)) :
    ∃ (r₁ : ℝ) (Φ : (Point × ℂ) × ℂ → Point × ℂ),
      0 < r₁ ∧ r₁ ≤ R_X ∧
      AnalyticOnNhd ℂ Φ ((ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'') ×ˢ ball (0 : ℂ) r₁) ∧
      (∀ p ∈ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'', Φ (p, 0) = p) ∧
      (∀ p ∈ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'', ∀ t ∈ ball (0 : ℂ) r₁,
        Φ (p, t) ∈ ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y ∧
        HasDerivAt (fun u : ℂ => Φ (p, u)) (V (Φ (p, t))) t ∧
        ∀ v : Point × ℂ,
          HasDerivAt (fun u : ℂ => fderiv ℂ (fun q => Φ (q, u)) p v)
            (fderiv ℂ V (Φ (p, t)) (fderiv ℂ (fun q => Φ (q, t)) p v)) t) := by
  let Ω := ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y
  have hΩopen : IsOpen Ω := isOpen_ball.prod isOpen_ball
  have hLoc (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ closedBall (0 : ℂ) R_Y'') :
      ∃ (Φ₀ : (Point × ℂ) × ℂ → Point × ℂ) (r₀ : ℝ), 0 < r₀ ∧
        AnalyticOnNhd ℂ Φ₀ (ball (((0 : Point), ζ₀), (0 : ℂ)) r₀) ∧
        (∀ q ∈ ball ((0 : Point), ζ₀) r₀, Φ₀ (q, 0) = q) ∧
        ∀ y ∈ ball (((0 : Point), ζ₀), (0 : ℂ)) r₀,
          Φ₀ y ∈ Ω ∧ HasDerivAt (fun u : ℂ => Φ₀ (y.1, u)) (V (Φ₀ y)) y.2 := by
    have hmem : ((0 : Point), ζ₀) ∈ Ω := by
      refine ⟨mem_ball_self hRX, ?_⟩
      have h1 : ‖ζ₀‖ ≤ R_Y'' := mem_closedBall_zero_iff.mp hζ₀
      exact mem_ball_zero_iff.mpr (lt_of_le_of_lt h1 hRYlt)
    exact AnalyticLocalFlow.exists_joint_solution_in_open V ((0 : Point), ζ₀)
      (hV _ hmem) Ω hΩopen hmem
  classical
  let Φloc : ℂ → (Point × ℂ) × ℂ → Point × ℂ := fun ζ₀ =>
    if h : ζ₀ ∈ closedBall (0 : ℂ) R_Y'' then (hLoc ζ₀ h).choose else fun y => y.1
  let rloc : ℂ → ℝ := fun ζ₀ =>
    if h : ζ₀ ∈ closedBall (0 : ℂ) R_Y'' then (hLoc ζ₀ h).choose_spec.choose else 1
  have hrloc_pos (ζ₀ : ℂ) : 0 < rloc ζ₀ := by
    dsimp only [rloc]; split_ifs with h
    · exact (hLoc ζ₀ h).choose_spec.choose_spec.1
    · exact zero_lt_one
  have hΦloc_spec (ζ₀ : ℂ) (h : ζ₀ ∈ closedBall (0 : ℂ) R_Y'') :
      AnalyticOnNhd ℂ (Φloc ζ₀) (ball (((0 : Point), ζ₀), (0 : ℂ)) (rloc ζ₀)) ∧
      (∀ q ∈ ball ((0 : Point), ζ₀) (rloc ζ₀), Φloc ζ₀ (q, 0) = q) ∧
      ∀ y ∈ ball (((0 : Point), ζ₀), (0 : ℂ)) (rloc ζ₀),
        Φloc ζ₀ y ∈ Ω ∧ HasDerivAt (fun u : ℂ => Φloc ζ₀ (y.1, u)) (V (Φloc ζ₀ y)) y.2 := by
    dsimp only [Φloc, rloc]; split_ifs
    exact (hLoc ζ₀ h).choose_spec.choose_spec.2
  have hK : IsCompact (closedBall (0 : ℂ) R_Y'') := isCompact_closedBall (0 : ℂ) R_Y''
  obtain ⟨Sset, hSK, hSfin, hScov⟩ := hK.elim_finite_subcover_image
    (c := fun ζ₀ : ℂ => ball ζ₀ (rloc ζ₀ / 2))
    (fun _ _ => isOpen_ball)
    (fun ζ₀ hζ₀ => mem_biUnion hζ₀ (mem_ball_self (half_pos (hrloc_pos ζ₀))))
  let S : Finset ℂ := hSfin.toFinset
  have hSne : S.Nonempty := by
    have h0K : (0 : ℂ) ∈ closedBall (0 : ℂ) R_Y'' := mem_closedBall_self hRY''.le
    have h0U := hScov h0K
    rw [mem_iUnion₂] at h0U
    obtain ⟨ζ₀, hζ₀S, _⟩ := h0U
    exact ⟨ζ₀, hSfin.mem_toFinset.mpr hζ₀S⟩
  let rmin : ℝ := S.inf' hSne (fun ζ₀ => rloc ζ₀ / 2)
  have hrmin_pos : 0 < rmin := by
    dsimp only [rmin]
    rw [Finset.lt_inf'_iff]
    intro ζ₀ _
    exact half_pos (hrloc_pos ζ₀)
  let r₁ : ℝ := min R_X rmin
  have hr₁_pos : 0 < r₁ := lt_min hRX hrmin_pos
  have hr₁_le_r (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ Sset) : r₁ ≤ rloc ζ₀ / 2 :=
    (min_le_right R_X rmin).trans (Finset.inf'_le (fun ζ => rloc ζ / 2) (hSfin.mem_toFinset.mpr hζ₀))
  have hmem_loc (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ Sset) (p : Point × ℂ) (hp1 : p.1 ∈ ball (0 : Point) r₁)
      (hp2 : p.2 ∈ ball ζ₀ (rloc ζ₀ / 2)) (t : ℂ) (ht : t ∈ ball (0 : ℂ) r₁) :
      (p, t) ∈ ball (((0 : Point), ζ₀), (0 : ℂ)) (rloc ζ₀) := by
    have hrl : r₁ < rloc ζ₀ := lt_of_le_of_lt (hr₁_le_r ζ₀ hζ₀) (half_lt_self (hrloc_pos ζ₀))
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_trans ((mem_ball.mp hp1).trans_le (hr₁_le_r ζ₀ hζ₀)) (half_lt_self (hrloc_pos ζ₀)),
        (mem_ball.mp hp2).trans (half_lt_self (hrloc_pos ζ₀))⟩
    · exact (mem_ball.mp ht).trans hrl
  have hagree (ζ₀ ζ₁ : ℂ) (h₀ : ζ₀ ∈ Sset) (h₁ : ζ₁ ∈ Sset) (p : Point × ℂ)
      (hp1 : p.1 ∈ ball (0 : Point) r₁) (hp2₀ : p.2 ∈ ball ζ₀ (rloc ζ₀ / 2))
      (hp2₁ : p.2 ∈ ball ζ₁ (rloc ζ₁ / 2)) (t : ℂ) (ht : t ∈ ball (0 : ℂ) r₁) :
      Φloc ζ₀ (p, t) = Φloc ζ₁ (p, t) := by
    have hs₀ := hΦloc_spec ζ₀ (hSK h₀)
    have hs₁ := hΦloc_spec ζ₁ (hSK h₁)
    have hp₀ : p ∈ ball ((0 : Point), ζ₀) (rloc ζ₀) := by
      have h := hmem_loc ζ₀ h₀ p hp1 hp2₀ 0 (mem_ball_self hr₁_pos)
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at h
      exact mem_ball.mpr h.1
    have hp₁ : p ∈ ball ((0 : Point), ζ₁) (rloc ζ₁) := by
      have h := hmem_loc ζ₁ h₁ p hp1 hp2₁ 0 (mem_ball_self hr₁_pos)
      rw [mem_ball, Prod.dist_eq, max_lt_iff] at h
      exact mem_ball.mpr h.1
    exact ode_complex_unique_on_ball hΩopen hV
      (fun u => Φloc ζ₀ (p, u)) (fun u => Φloc ζ₁ (p, u))
      (fun u hu => (hs₀.2.2 (p, u) (hmem_loc ζ₀ h₀ p hp1 hp2₀ u hu)).1)
      (fun u hu => (hs₀.2.2 (p, u) (hmem_loc ζ₀ h₀ p hp1 hp2₀ u hu)).2)
      (fun u hu => (hs₁.2.2 (p, u) (hmem_loc ζ₁ h₁ p hp1 hp2₁ u hu)).2)
      ((hs₀.2.1 p hp₀).trans (hs₁.2.1 p hp₁).symm)
      t ht
  have hex_center (z : ℂ) (hz : z ∈ ball (0 : ℂ) R_Y'') :
      ∃ ζ₀ ∈ Sset, z ∈ ball ζ₀ (rloc ζ₀ / 2) := by
    have hU := hScov (ball_subset_closedBall hz)
    rw [mem_iUnion₂] at hU
    obtain ⟨ζ₀, hζ₀, hz'⟩ := hU
    exact ⟨ζ₀, hζ₀, hz'⟩
  let Φ : (Point × ℂ) × ℂ → Point × ℂ := fun y =>
    if h : y.1.2 ∈ ball (0 : ℂ) R_Y'' then Φloc (hex_center y.1.2 h).choose y else y.1
  have hΦ_eq_loc (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ Sset) (p : Point × ℂ) (hp1 : p.1 ∈ ball (0 : Point) r₁)
      (hp2Y : p.2 ∈ ball (0 : ℂ) R_Y'') (hp2 : p.2 ∈ ball ζ₀ (rloc ζ₀ / 2))
      (t : ℂ) (ht : t ∈ ball (0 : ℂ) r₁) :
      Φ (p, t) = Φloc ζ₀ (p, t) := by
    dsimp only [Φ]; split_ifs
    have hc := (hex_center p.2 hp2Y).choose_spec
    exact hagree _ ζ₀ hc.1 hζ₀ p hp1 hc.2 hp2 t ht
  refine ⟨r₁, Φ, hr₁_pos, min_le_left _ _, ?_, ?_, ?_⟩
  · intro y hy
    rcases y with ⟨p, t⟩
    obtain ⟨⟨hp1, hp2Y⟩, ht⟩ := hy
    obtain ⟨ζ₀, hζ₀S, hp2⟩ := hex_center p.2 hp2Y
    have hs₀ := hΦloc_spec ζ₀ (hSK hζ₀S)
    have hOpenSub : IsOpen ((ball (0 : Point) r₁ ×ˢ (ball (0 : ℂ) R_Y'' ∩ ball ζ₀ (rloc ζ₀ / 2))) ×ˢ
        ball (0 : ℂ) r₁) :=
      (isOpen_ball.prod (isOpen_ball.inter isOpen_ball)).prod isOpen_ball
    have hEqNear : Φ =ᶠ[𝓝 (p, t)] Φloc ζ₀ := by
      filter_upwards [hOpenSub.mem_nhds ⟨⟨hp1, ⟨hp2Y, hp2⟩⟩, ht⟩] with z hz
      exact hΦ_eq_loc ζ₀ hζ₀S z.1 hz.1.1 hz.1.2.1 hz.1.2.2 z.2 hz.2
    exact (hs₀.1 (p, t) (hmem_loc ζ₀ hζ₀S p hp1 hp2 t ht)).congr hEqNear.symm
  · intro p hp
    obtain ⟨ζ₀, hζ₀S, hp2⟩ := hex_center p.2 hp.2
    rw [hΦ_eq_loc ζ₀ hζ₀S p hp.1 hp.2 hp2 0 (mem_ball_self hr₁_pos)]
    have hmem0 := hmem_loc ζ₀ hζ₀S p hp.1 hp2 0 (mem_ball_self hr₁_pos)
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hmem0
    exact (hΦloc_spec ζ₀ (hSK hζ₀S)).2.1 p (mem_ball.mpr hmem0.1)
  · intro p hp t ht
    obtain ⟨ζ₀, hζ₀S, hp2⟩ := hex_center p.2 hp.2
    have hs₀ := hΦloc_spec ζ₀ (hSK hζ₀S)
    have hmem := hmem_loc ζ₀ hζ₀S p hp.1 hp2 t ht
    have hSpec := hs₀.2.2 (p, t) hmem
    have hTimeEq : (fun u : ℂ => Φ (p, u)) =ᶠ[𝓝 t] (fun u : ℂ => Φloc ζ₀ (p, u)) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with u hu
      exact hΦ_eq_loc ζ₀ hζ₀S p hp.1 hp.2 hp2 u hu
    refine ⟨?_, ?_, ?_⟩
    · rw [hΦ_eq_loc ζ₀ hζ₀S p hp.1 hp.2 hp2 t ht]; exact hSpec.1
    · rw [hΦ_eq_loc ζ₀ hζ₀S p hp.1 hp.2 hp2 t ht]
      exact hSpec.2.congr_of_eventuallyEq hTimeEq
    · intro v
      have hVdiff : DifferentiableAt ℂ V (Φloc ζ₀ (p, t)) := (hV _ hSpec.1).differentiableAt
      have hVar := AnalyticLocalFlow.variational_equation (Φloc ζ₀) V ((0 : Point), ζ₀) (rloc ζ₀)
        hs₀.1 (fun z hz => (hs₀.2.2 z hz).2) (p, t) hmem hVdiff v
      have hFderivEq : ∀ᶠ u in 𝓝 t,
          fderiv ℂ (fun q => Φ (q, u)) p v = fderiv ℂ (Φloc ζ₀) (p, u) (v, 0) := by
        filter_upwards [isOpen_ball.mem_nhds ht] with u hu
        have hSpaceEq : (fun q => Φ (q, u)) =ᶠ[𝓝 p] (fun q => Φloc ζ₀ (q, u)) := by
          filter_upwards [(isOpen_ball.prod (isOpen_ball.inter isOpen_ball)).mem_nhds
            ⟨hp.1, ⟨hp.2, hp2⟩⟩] with q hq
          exact hΦ_eq_loc ζ₀ hζ₀S q hq.1 hq.2.1 hq.2.2 u hu
        have hfd := (hSpaceEq.fderiv (𝕜 := ℂ)).self_of_nhds
        rw [hfd]
        exact AnalyticLocalFlow.spatial_fderiv_apply (Φloc ζ₀) (p, u)
          (hs₀.1 (p, u) (hmem_loc ζ₀ hζ₀S p hp.1 hp2 u hu)).differentiableAt v
      have hAt : fderiv ℂ (fun q => Φ (q, t)) p v = fderiv ℂ (Φloc ζ₀) (p, t) (v, 0) :=
        hFderivEq.self_of_nhds
      rw [hΦ_eq_loc ζ₀ hζ₀S p hp.1 hp.2 hp2 t ht, hAt]
      exact hVar.congr_of_eventuallyEq hFderivEq

/-! ### Part 3: Pushforward invariance, uniform stay radius, and group law -/

private theorem flow_pushforward_commuting
    (R_X R_Y R_Y'' r₁ : ℝ)
    (V W : Point × ℂ → Point × ℂ)
    (hV : AnalyticOnNhd ℂ V (ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y))
    (hW : AnalyticOnNhd ℂ W (ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y))
    (hComm : ∀ p ∈ ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y, VectorField.lieBracket ℂ V W p = 0)
    (Φ : (Point × ℂ) × ℂ → Point × ℂ)
    (hΦInit : ∀ p ∈ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'', Φ (p, 0) = p)
    (hΦODE : ∀ p ∈ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'', ∀ t ∈ ball (0 : ℂ) r₁,
      Φ (p, t) ∈ ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y ∧
      HasDerivAt (fun u : ℂ => Φ (p, u)) (V (Φ (p, t))) t ∧
      ∀ v : Point × ℂ,
        HasDerivAt (fun u : ℂ => fderiv ℂ (fun q => Φ (q, u)) p v)
          (fderiv ℂ V (Φ (p, t)) (fderiv ℂ (fun q => Φ (q, t)) p v)) t)
    (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'')
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) r₁) :
    fderiv ℂ (fun q => Φ (q, t)) p (W p) = W (Φ (p, t)) := by
  let w : ℂ → Point × ℂ := fun u => fderiv ℂ (fun q => Φ (q, u)) p (W p) - W (Φ (p, u))
  have hw0 : w 0 = 0 := by
    have hOpen : IsOpen (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'') :=
      isOpen_ball.prod isOpen_ball
    have heq : (fun q => Φ (q, 0)) =ᶠ[𝓝 p] id := by
      filter_upwards [hOpen.mem_nhds hp] with q hq
      exact hΦInit q hq
    have hfd : fderiv ℂ (fun q => Φ (q, 0)) p = ContinuousLinearMap.id ℂ (Point × ℂ) := by
      simpa only [fderiv_id] using (heq.fderiv (𝕜 := ℂ)).self_of_nhds
    dsimp only [w]
    rw [hfd, hΦInit p hp]
    exact sub_self _
  have hwD (u : ℂ) (hu : u ∈ ball (0 : ℂ) r₁) :
      HasDerivAt w (fderiv ℂ V (Φ (p, u)) (w u)) u := by
    obtain ⟨hmem, hODE, hVar⟩ := hΦODE p hp u hu
    have h1 := hVar (W p)
    have h2 : HasDerivAt (fun z : ℂ => W (Φ (p, z)))
        (fderiv ℂ W (Φ (p, u)) (V (Φ (p, u)))) u :=
      (hW _ hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt u hODE
    have hbr : fderiv ℂ W (Φ (p, u)) (V (Φ (p, u))) = fderiv ℂ V (Φ (p, u)) (W (Φ (p, u))) :=
      sub_eq_zero.mp (hComm _ hmem)
    have hsub := h1.sub h2
    rw [hbr, ← map_sub] at hsub
    exact hsub
  have hγCont : ContinuousOn (fun u : ℂ => Φ (p, u)) (ball (0 : ℂ) r₁) :=
    fun u hu => (hΦODE p hp u hu).2.1.continuousAt.continuousWithinAt
  have hzero := linear_variational_zero hV (fun u => Φ (p, u)) w hγCont
    (fun u hu => (hΦODE p hp u hu).1) hwD hw0 t ht
  exact sub_eq_zero.mp hzero

private theorem exists_stay_radius
    (rm R_Y' R_Y'' : ℝ) (hrm : 0 < rm) (hRY' : 0 < R_Y') (hRY'_lt : R_Y' < R_Y'')
    (Φ₀ Φ₁ : (Point × ℂ) × ℂ → Point × ℂ)
    (hΦ₀Cont : ContinuousOn Φ₀ ((ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y'') ×ˢ ball (0 : ℂ) rm))
    (hΦ₁Cont : ContinuousOn Φ₁ ((ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y'') ×ˢ ball (0 : ℂ) rm))
    (hΦ₀Init : ∀ p ∈ ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y'', Φ₀ (p, 0) = p)
    (hΦ₁Init : ∀ p ∈ ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y'', Φ₁ (p, 0) = p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ rm ∧
      ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y', ∀ s ∈ ball (0 : ℂ) r,
        Φ₀ (p, s) ∈ ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y'' ∧
        Φ₁ (p, s) ∈ ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y'' := by
  let U₁ := ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y''
  have hU₁open : IsOpen U₁ := isOpen_ball.prod isOpen_ball
  have hDomOpen : IsOpen (U₁ ×ˢ ball (0 : ℂ) rm) := hU₁open.prod isOpen_ball
  have hStayLoc (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ closedBall (0 : ℂ) R_Y') :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ rm ∧
        ∀ p ∈ ball ((0 : Point), ζ₀) δ, ∀ s ∈ ball (0 : ℂ) δ,
          Φ₀ (p, s) ∈ U₁ ∧ Φ₁ (p, s) ∈ U₁ := by
    have hp₀ : ((0 : Point), ζ₀) ∈ U₁ :=
      ⟨mem_ball_self hrm, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hζ₀).trans_lt hRY'_lt)⟩
    have hmem₀ : (((0 : Point), ζ₀), (0 : ℂ)) ∈ U₁ ×ˢ ball (0 : ℂ) rm := ⟨hp₀, mem_ball_self hrm⟩
    have hc0 : ContinuousAt Φ₀ (((0 : Point), ζ₀), (0 : ℂ)) :=
      hΦ₀Cont.continuousAt (hDomOpen.mem_nhds hmem₀)
    have hc1 : ContinuousAt Φ₁ (((0 : Point), ζ₀), (0 : ℂ)) :=
      hΦ₁Cont.continuousAt (hDomOpen.mem_nhds hmem₀)
    have h0v : Φ₀ (((0 : Point), ζ₀), 0) = ((0 : Point), ζ₀) := hΦ₀Init _ hp₀
    have h1v : Φ₁ (((0 : Point), ζ₀), 0) = ((0 : Point), ζ₀) := hΦ₁Init _ hp₀
    have hn0 : ∀ᶠ y in 𝓝 (((0 : Point), ζ₀), (0 : ℂ)), Φ₀ y ∈ U₁ :=
      hc0 (by rw [h0v]; exact hU₁open.mem_nhds hp₀)
    have hn1 : ∀ᶠ y in 𝓝 (((0 : Point), ζ₀), (0 : ℂ)), Φ₁ y ∈ U₁ :=
      hc1 (by rw [h1v]; exact hU₁open.mem_nhds hp₀)
    obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.eventually_nhds_iff.mp (hn0.and hn1)
    refine ⟨min δ₀ rm, lt_min hδ₀ hrm, min_le_right _ _, fun p hp s hs => ?_⟩
    apply hsub
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hp).trans_le (min_le_left _ _), (mem_ball.mp hs).trans_le (min_le_left _ _)⟩
  classical
  let δloc : ℂ → ℝ := fun ζ₀ =>
    if h : ζ₀ ∈ closedBall (0 : ℂ) R_Y' then (hStayLoc ζ₀ h).choose else 1
  have hδpos (ζ₀ : ℂ) : 0 < δloc ζ₀ := by
    dsimp only [δloc]; split_ifs with h
    · exact (hStayLoc ζ₀ h).choose_spec.1
    · exact zero_lt_one
  have hδspec (ζ₀ : ℂ) (h : ζ₀ ∈ closedBall (0 : ℂ) R_Y') :
      δloc ζ₀ ≤ rm ∧
      ∀ p ∈ ball ((0 : Point), ζ₀) (δloc ζ₀), ∀ s ∈ ball (0 : ℂ) (δloc ζ₀),
        Φ₀ (p, s) ∈ U₁ ∧ Φ₁ (p, s) ∈ U₁ := by
    dsimp only [δloc]; split_ifs
    exact (hStayLoc ζ₀ h).choose_spec.2
  obtain ⟨Tset, hTK, hTfin, hTcov⟩ := (isCompact_closedBall (0 : ℂ) R_Y').elim_finite_subcover_image
    (c := fun ζ₀ : ℂ => ball ζ₀ (δloc ζ₀ / 2))
    (fun _ _ => isOpen_ball)
    (fun ζ₀ hζ₀ => mem_biUnion hζ₀ (mem_ball_self (half_pos (hδpos ζ₀))))
  let T : Finset ℂ := hTfin.toFinset
  have hTne : T.Nonempty := by
    have h0U := hTcov (mem_closedBall_self hRY'.le)
    rw [mem_iUnion₂] at h0U
    obtain ⟨ζ₀, hζ₀T, _⟩ := h0U
    exact ⟨ζ₀, hTfin.mem_toFinset.mpr hζ₀T⟩
  let r : ℝ := min rm (T.inf' hTne (fun ζ₀ => δloc ζ₀ / 2))
  have hr_pos : 0 < r := lt_min hrm ((Finset.lt_inf'_iff hTne).mpr (fun ζ₀ _ => half_pos (hδpos ζ₀)))
  refine ⟨r, hr_pos, min_le_left _ _, fun p hp s hs => ?_⟩
  have hU := hTcov (ball_subset_closedBall hp.2)
  rw [mem_iUnion₂] at hU
  obtain ⟨ζ₀, hζ₀T, hp2⟩ := hU
  have hrle : r ≤ δloc ζ₀ / 2 :=
    (min_le_right _ _).trans (Finset.inf'_le (fun ζ => δloc ζ / 2) (hTfin.mem_toFinset.mpr hζ₀T))
  have hlt : r < δloc ζ₀ := lt_of_le_of_lt hrle (half_lt_self (hδpos ζ₀))
  have hpB : p ∈ ball ((0 : Point), ζ₀) (δloc ζ₀) := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hp.1).trans hlt, (mem_ball.mp hp2).trans (half_lt_self (hδpos ζ₀))⟩
  exact (hδspec ζ₀ (hTK hζ₀T)).2 p hpB s (ball_subset_ball hlt.le hs)

private theorem flow_group_law
    (R_X R_Y R_Y' r : ℝ)
    (E₀ E₁ : Point × ℂ → Point × ℂ)
    (hE₀ : AnalyticOnNhd ℂ E₀ (ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y))
    (hE₁ : AnalyticOnNhd ℂ E₁ (ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y))
    (Ψ : (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (hΨInit : ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y', Ψ 0 p = p)
    (hΨMem : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r, ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y',
      Ψ lam p ∈ ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y)
    (hDerivLam : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r, ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y',
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ lam p)))
        lam)
    (lam mu : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r) (hmu : mu ∈ ball (0 : Fin 2 → ℂ) r)
    (hsum : lam + mu ∈ ball (0 : Fin 2 → ℂ) r)
    (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y')
    (hΨp : Ψ lam p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y') :
    Ψ mu (Ψ lam p) = Ψ (lam + mu) p := by
  let Ω := ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y
  have hΩopen : IsOpen Ω := isOpen_ball.prod isOpen_ball
  let V : Point × ℂ → Point × ℂ := fun q => mu 0 • E₀ q + mu 1 • E₁ q
  have hV : AnalyticOnNhd ℂ V Ω := fun q hq =>
    ((analyticAt_const (v := mu 0)).smul (hE₀ q hq)).add
      ((analyticAt_const (v := mu 1)).smul (hE₁ q hq))
  have hseg1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ) • mu ∈ ball (0 : Fin 2 → ℂ) r := by
    rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hm' : ‖mu‖ < r := mem_ball_zero_iff.mp hmu
    nlinarith [ht.2, norm_nonneg mu]
  have hseg2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : lam + (t : ℂ) • mu ∈ ball (0 : Fin 2 → ℂ) r := by
    have hconv : Convex ℝ (ball (0 : Fin 2 → ℂ) r) := convex_ball 0 r
    have heq : lam + (t : ℂ) • mu = (1 - t) • lam + t • (lam + mu) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast; ring
    rw [heq]
    exact hconv hlam hsum (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hray1 (t : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ) • mu) mu t := by
    have h := (hasDerivAt_id t).smul_const mu
    convert h using 1
    · funext u; ext i; simp [Complex.real_smul]
    · ext i; simp
  have hray2 (t : ℝ) : HasDerivAt (fun u : ℝ => lam + (u : ℂ) • mu) mu t :=
    (hray1 t).const_add lam
  have hLinEval (q : Point × ℂ) :
      (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ q) +
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ q)).restrictScalars ℝ) mu =
        V q := rfl
  have hfD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => Ψ ((u : ℂ) • mu) (Ψ lam p))
        (V (Ψ ((t : ℂ) • mu) (Ψ lam p))) t := by
    have h := ((hDerivLam _ (hseg1 t ht) (Ψ lam p) hΨp).restrictScalars ℝ).comp_hasDerivAt t (hray1 t)
    rwa [hLinEval] at h
  have hgD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => Ψ (lam + (u : ℂ) • mu) p)
        (V (Ψ (lam + (t : ℂ) • mu) p)) t := by
    have h := ((hDerivLam _ (hseg2 t ht) p hp).restrictScalars ℝ).comp_hasDerivAt t (hray2 t)
    rwa [hLinEval] at h
  have h0 : Ψ (((0 : ℝ) : ℂ) • mu) (Ψ lam p) = Ψ (lam + ((0 : ℝ) : ℂ) • mu) p := by
    rw [Complex.ofReal_zero, zero_smul, add_zero, hΨInit (Ψ lam p) hΨp]
  have heq := ode_real_unique_on_open hΩopen hV
    (fun u : ℝ => Ψ ((u : ℂ) • mu) (Ψ lam p))
    (fun u : ℝ => Ψ (lam + (u : ℂ) • mu) p)
    (fun t ht => (hfD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hgD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hΨMem _ (hseg1 t ht) (Ψ lam p) hΨp)
    hfD hgD h0 1 ⟨zero_le_one, le_rfl⟩
  simpa only [Complex.ofReal_one, one_smul] using heq

/-! ### Part 4: Main theorem (`S_holo_commuting_flow_family_v1`) -/

/-- Complete proof of Block FL (`T_holo_commuting_flow_family`). -/
theorem S_holo_commuting_flow_family_v1 : T_holo_commuting_flow_family := by
  intro R_X R_Y R_Y' E₀ E₁ hRX hRY' hRYlt hE₀ hE₁ hComm
  let Ω := ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y
  let R_Y'' : ℝ := (R_Y' + R_Y) / 2
  have hRY'_lt : R_Y' < R_Y'' := by dsimp only [R_Y'']; linarith
  have hRY''_pos : 0 < R_Y'' := hRY'.trans hRY'_lt
  have hRY''_lt : R_Y'' < R_Y := by dsimp only [R_Y'']; linarith
  obtain ⟨r₀, Φ₀, hr₀, hr₀X, hΦ₀An, hΦ₀Init, hΦ₀ODE⟩ :=
    exists_uniform_1d_flow R_X R_Y R_Y'' hRX hRY''_pos hRY''_lt E₀ hE₀
  obtain ⟨r₁, Φ₁, hr₁, hr₁X, hΦ₁An, hΦ₁Init, hΦ₁ODE⟩ :=
    exists_uniform_1d_flow R_X R_Y R_Y'' hRX hRY''_pos hRY''_lt E₁ hE₁
  let rm : ℝ := min r₀ r₁
  have hrm : 0 < rm := lt_min hr₀ hr₁
  let U₁ := ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y''
  have hU₁_0 : U₁ ⊆ ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) R_Y'' :=
    prod_mono (ball_subset_ball (min_le_left _ _)) subset_rfl
  have hU₁_1 : U₁ ⊆ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'' :=
    prod_mono (ball_subset_ball (min_le_right _ _)) subset_rfl
  have hComm10 : ∀ p ∈ Ω, VectorField.lieBracket ℂ E₁ E₀ p = 0 := by
    intro p hp
    have h' : fderiv ℂ E₁ p (E₀ p) - fderiv ℂ E₀ p (E₁ p) = 0 := hComm p hp
    change fderiv ℂ E₀ p (E₁ p) - fderiv ℂ E₁ p (E₀ p) = 0
    rw [sub_eq_zero.mp h', sub_self]
  have hComm00 : ∀ p ∈ Ω, VectorField.lieBracket ℂ E₀ E₀ p = 0 := by
    intro p _; change fderiv ℂ E₀ p (E₀ p) - fderiv ℂ E₀ p (E₀ p) = 0; exact sub_self _
  have hComm11 : ∀ p ∈ Ω, VectorField.lieBracket ℂ E₁ E₁ p = 0 := by
    intro p _; change fderiv ℂ E₁ p (E₁ p) - fderiv ℂ E₁ p (E₁ p) = 0; exact sub_self _
  have hPush00 (p : Point × ℂ) (hp : p ∈ U₁) (t : ℂ) (ht : t ∈ ball (0 : ℂ) rm) :
      fderiv ℂ (fun q => Φ₀ (q, t)) p (E₀ p) = E₀ (Φ₀ (p, t)) :=
    flow_pushforward_commuting R_X R_Y R_Y'' r₀ E₀ E₀ hE₀ hE₀ hComm00 Φ₀ hΦ₀Init hΦ₀ODE
      p (hU₁_0 hp) t (ball_subset_ball (min_le_left _ _) ht)
  have hPush01 (p : Point × ℂ) (hp : p ∈ U₁) (t : ℂ) (ht : t ∈ ball (0 : ℂ) rm) :
      fderiv ℂ (fun q => Φ₀ (q, t)) p (E₁ p) = E₁ (Φ₀ (p, t)) :=
    flow_pushforward_commuting R_X R_Y R_Y'' r₀ E₀ E₁ hE₀ hE₁ hComm Φ₀ hΦ₀Init hΦ₀ODE
      p (hU₁_0 hp) t (ball_subset_ball (min_le_left _ _) ht)
  have hPush10 (p : Point × ℂ) (hp : p ∈ U₁) (t : ℂ) (ht : t ∈ ball (0 : ℂ) rm) :
      fderiv ℂ (fun q => Φ₁ (q, t)) p (E₀ p) = E₀ (Φ₁ (p, t)) :=
    flow_pushforward_commuting R_X R_Y R_Y'' r₁ E₁ E₀ hE₁ hE₀ hComm10 Φ₁ hΦ₁Init hΦ₁ODE
      p (hU₁_1 hp) t (ball_subset_ball (min_le_right _ _) ht)
  have hPush11 (p : Point × ℂ) (hp : p ∈ U₁) (t : ℂ) (ht : t ∈ ball (0 : ℂ) rm) :
      fderiv ℂ (fun q => Φ₁ (q, t)) p (E₁ p) = E₁ (Φ₁ (p, t)) :=
    flow_pushforward_commuting R_X R_Y R_Y'' r₁ E₁ E₁ hE₁ hE₁ hComm11 Φ₁ hΦ₁Init hΦ₁ODE
      p (hU₁_1 hp) t (ball_subset_ball (min_le_right _ _) ht)
  have hDomSub0 : U₁ ×ˢ ball (0 : ℂ) rm ⊆
      (ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) R_Y'') ×ˢ ball (0 : ℂ) r₀ :=
    prod_mono hU₁_0 (ball_subset_ball (min_le_left _ _))
  have hDomSub1 : U₁ ×ˢ ball (0 : ℂ) rm ⊆
      (ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'') ×ˢ ball (0 : ℂ) r₁ :=
    prod_mono hU₁_1 (ball_subset_ball (min_le_right _ _))
  obtain ⟨r, hr_pos, hr_le_rm, hStay⟩ := exists_stay_radius rm R_Y' R_Y'' hrm hRY' hRY'_lt Φ₀ Φ₁
    (hΦ₀An.continuousOn.mono hDomSub0)
    (hΦ₁An.continuousOn.mono hDomSub1)
    (fun p hp => hΦ₀Init p (hU₁_0 hp))
    (fun p hp => hΦ₁Init p (hU₁_1 hp))
  have hr_le_RX : r ≤ R_X := hr_le_rm.trans ((min_le_left _ _).trans hr₀X)
  have hpU₁ (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y') : p ∈ U₁ :=
    ⟨ball_subset_ball hr_le_rm hp.1, ball_subset_ball hRY'_lt.le hp.2⟩
  let Ψ : (Fin 2 → ℂ) → Point × ℂ → Point × ℂ := fun lam p => Φ₁ (Φ₀ (p, lam 0), lam 1)
  have hlam0 (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r) :
      lam 0 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hlam ⊢
    exact (norm_le_pi_norm lam 0).trans_lt hlam
  have hlam1 (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r) :
      lam 1 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hlam ⊢
    exact (norm_le_pi_norm lam 1).trans_lt hlam
  have hΨInit : ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y', Ψ 0 p = p := by
    intro p hp
    have h0 : Φ₀ (p, 0) = p := hΦ₀Init p (hU₁_0 (hpU₁ p hp))
    have h1 : Φ₁ (p, 0) = p := hΦ₁Init p (hU₁_1 (hpU₁ p hp))
    change Φ₁ (Φ₀ (p, 0), 0) = p
    rw [h0, h1]
  have hΨMem : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r, ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y',
      Ψ lam p ∈ Ω := by
    intro lam hlam p hp
    have hΦ0U : Φ₀ (p, lam 0) ∈ U₁ := (hStay p hp (lam 0) (hlam0 lam hlam)).1
    exact (hΦ₁ODE _ (hU₁_1 hΦ0U) (lam 1)
      (ball_subset_ball (hr_le_rm.trans (min_le_right _ _)) (hlam1 lam hlam))).1
  have hDerivLam (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r)
      (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y') :
      HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ lam p)))
        lam := by
    have h0r := hlam0 lam hlam
    have h1r := hlam1 lam hlam
    have h0m : lam 0 ∈ ball (0 : ℂ) rm := ball_subset_ball hr_le_rm h0r
    have h1m : lam 1 ∈ ball (0 : ℂ) rm := ball_subset_ball hr_le_rm h1r
    have hΦ0U : Φ₀ (p, lam 0) ∈ U₁ := (hStay p hp (lam 0) h0r).1
    have hΦ1_diff : DifferentiableAt ℂ Φ₁ (Φ₀ (p, lam 0), lam 1) :=
      (hΦ₁An _ ⟨hU₁_1 hΦ0U, ball_subset_ball (min_le_right _ _) h1m⟩).differentiableAt
    have hF1 : HasFDerivAt (fun mu : Fin 2 → ℂ => Φ₀ (p, mu 0))
        ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
          (E₀ (Φ₀ (p, lam 0)))) lam := by
      have hd := (hΦ₀ODE p (hU₁_0 (hpU₁ p hp)) (lam 0) (ball_subset_ball (min_le_left _ _) h0m)).2.1
      have hcomp := hd.hasFDerivAt.comp lam
        (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt
      have heqL : ((ContinuousLinearMap.toSpanSingleton ℂ (E₀ (Φ₀ (p, lam 0)))).comp
            (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ)) =
          (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (E₀ (Φ₀ (p, lam 0))) := by
        apply ContinuousLinearMap.ext; intro v; rfl
      change HasFDerivAt (fun mu : Fin 2 → ℂ => Φ₀ (p, mu 0)) _ lam at hcomp
      rwa [heqL] at hcomp
    have hF2 : HasFDerivAt (fun mu : Fin 2 → ℂ => mu 1)
        (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ) lam :=
      (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt
    have hComp : HasFDerivAt (fun mu : Fin 2 → ℂ => Ψ mu p)
        ((fderiv ℂ Φ₁ (Φ₀ (p, lam 0), lam 1)).comp
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (E₀ (Φ₀ (p, lam 0)))).prod (ContinuousLinearMap.proj (1 : Fin 2)))) lam :=
      hΦ1_diff.hasFDerivAt.comp lam (hF1.prodMk hF2)
    have heqR : (fderiv ℂ Φ₁ (Φ₀ (p, lam 0), lam 1)).comp
          (((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight
            (E₀ (Φ₀ (p, lam 0)))).prod (ContinuousLinearMap.proj (1 : Fin 2))) =
        (ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ lam p)) := by
      apply ContinuousLinearMap.ext; intro v
      have hadd : ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₀ (Ψ lam p)) +
          (ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).smulRight (E₁ (Ψ lam p))) v =
          v 0 • E₀ (Ψ lam p) + v 1 • E₁ (Ψ lam p) := rfl
      rw [hadd]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
      have hsplit : (v 0 • E₀ (Φ₀ (p, lam 0)), v 1) =
          v 0 • (E₀ (Φ₀ (p, lam 0)), (0 : ℂ)) + v 1 • ((0 : Point × ℂ), (1 : ℂ)) := by
        apply Prod.ext <;> simp
      rw [hsplit, map_add, map_smul, map_smul]
      have hTime := AnalyticLocalFlow.time_fderiv_eq Φ₁ E₁ (Φ₀ (p, lam 0), lam 1) hΦ1_diff
        (hΦ₁ODE _ (hU₁_1 hΦ0U) (lam 1) (ball_subset_ball (min_le_right _ _) h1m)).2.1
      have hSpace := AnalyticLocalFlow.spatial_fderiv_apply Φ₁ (Φ₀ (p, lam 0), lam 1)
        hΦ1_diff (E₀ (Φ₀ (p, lam 0)))
      rw [hTime, ← hSpace, hPush10 (Φ₀ (p, lam 0)) hΦ0U (lam 1) h1m]
    rwa [heqR] at hComp
  refine ⟨r, Ψ, hr_pos, hr_le_RX, ?_, hΨInit, ?_, ?_⟩
  · intro q hq
    rcases q with ⟨lam, p⟩
    obtain ⟨hlam, hp⟩ := hq
    have h0r := hlam0 lam hlam
    have h1r := hlam1 lam hlam
    have hΦ0U : Φ₀ (p, lam 0) ∈ U₁ := (hStay p hp (lam 0) h0r).1
    have hP0 : AnalyticAt ℂ (fun z : (Fin 2 → ℂ) × (Point × ℂ) => z.1 0) (lam, p) :=
      ((ContinuousLinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Point × ℂ))).analyticAt (lam, p)
    have hP1 : AnalyticAt ℂ (fun z : (Fin 2 → ℂ) × (Point × ℂ) => z.1 1) (lam, p) :=
      ((ContinuousLinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Point × ℂ))).analyticAt (lam, p)
    have hIn0 : AnalyticAt ℂ (fun z : (Fin 2 → ℂ) × (Point × ℂ) => (z.2, z.1 0)) (lam, p) :=
      analyticAt_snd.prod hP0
    have hΦ₀_at : AnalyticAt ℂ Φ₀ (p, lam 0) :=
      hΦ₀An (p, lam 0) ⟨hU₁_0 (hpU₁ p hp), ball_subset_ball (hr_le_rm.trans (min_le_left _ _)) h0r⟩
    have hAn0 : AnalyticAt ℂ (fun z : (Fin 2 → ℂ) × (Point × ℂ) => Φ₀ (z.2, z.1 0)) (lam, p) :=
      hΦ₀_at.comp (f := fun z : (Fin 2 → ℂ) × (Point × ℂ) => (z.2, z.1 0)) (x := (lam, p)) hIn0
    have hIn1 : AnalyticAt ℂ (fun z : (Fin 2 → ℂ) × (Point × ℂ) => (Φ₀ (z.2, z.1 0), z.1 1)) (lam, p) :=
      hAn0.prod hP1
    have hΦ₁_at : AnalyticAt ℂ Φ₁ (Φ₀ (p, lam 0), lam 1) :=
      hΦ₁An (Φ₀ (p, lam 0), lam 1)
        ⟨hU₁_1 hΦ0U, ball_subset_ball (hr_le_rm.trans (min_le_right _ _)) h1r⟩
    exact hΦ₁_at.comp (f := fun z : (Fin 2 → ℂ) × (Point × ℂ) => (Φ₀ (z.2, z.1 0), z.1 1))
      (x := (lam, p)) hIn1
  · intro lam hlam p hp
    have h0r := hlam0 lam hlam
    have h1r := hlam1 lam hlam
    have h0m : lam 0 ∈ ball (0 : ℂ) rm := ball_subset_ball hr_le_rm h0r
    have h1m : lam 1 ∈ ball (0 : ℂ) rm := ball_subset_ball hr_le_rm h1r
    have hΦ0U : Φ₀ (p, lam 0) ∈ U₁ := (hStay p hp (lam 0) h0r).1
    have hDspace (v : Point × ℂ) :
        fderiv ℂ (fun q => Ψ lam q) p v =
          fderiv ℂ (fun q => Φ₁ (q, lam 1)) (Φ₀ (p, lam 0))
            (fderiv ℂ (fun q => Φ₀ (q, lam 0)) p v) := by
      have hd0 : DifferentiableAt ℂ (fun q => Φ₀ (q, lam 0)) p :=
        (hΦ₀An (p, lam 0) ⟨hU₁_0 (hpU₁ p hp), ball_subset_ball (min_le_left _ _) h0m⟩).differentiableAt.comp
          p ((hasFDerivAt_id p).prodMk (hasFDerivAt_const (lam 0) p)).differentiableAt
      have hd1 : DifferentiableAt ℂ (fun q => Φ₁ (q, lam 1)) (Φ₀ (p, lam 0)) :=
        (hΦ₁An (Φ₀ (p, lam 0), lam 1) ⟨hU₁_1 hΦ0U, ball_subset_ball (min_le_right _ _) h1m⟩).differentiableAt.comp
          (Φ₀ (p, lam 0)) ((hasFDerivAt_id _).prodMk (hasFDerivAt_const (lam 1) _)).differentiableAt
      have hc := (hd1.hasFDerivAt.comp p hd0.hasFDerivAt).fderiv
      exact congrArg (fun L : (Point × ℂ) →L[ℂ] (Point × ℂ) => L v) hc
    refine ⟨hΨMem lam hlam p hp, hDerivLam lam hlam p hp, ?_, ?_⟩
    · rw [hDspace, hPush00 p (hpU₁ p hp) (lam 0) h0m, hPush10 _ hΦ0U (lam 1) h1m]
    · rw [hDspace, hPush01 p (hpU₁ p hp) (lam 0) h0m, hPush11 _ hΦ0U (lam 1) h1m]
  · exact flow_group_law R_X R_Y R_Y' r E₀ E₁ hE₀ hE₁ Ψ hΨInit hΨMem hDerivLam

end ProjectiveTwistorEinsteinGerms.Cards
