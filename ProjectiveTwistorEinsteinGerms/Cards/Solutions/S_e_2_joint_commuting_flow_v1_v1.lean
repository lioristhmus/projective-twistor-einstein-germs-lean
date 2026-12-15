module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_joint_commuting_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_uniform_complex_flow_v1
import Mathlib.Topology.Compactness.LocallyCompact
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticLocalFlow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Metric Set Filter
open scoped Topology

/-!
The uniqueness, variational and composition arguments below are fiberwise versions
of the proof of the single-background commuting-flow lemma. To choose the time radius
before fixing the parameter, apply the uniform complex ODE to the displacement relative
to the initial point, including that point among the parameters.
-/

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

private theorem joint_slice {P A B : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {U : Set P} {D : Set A} {F : P → A → B}
    (hF : AnalyticOnNhd ℂ (fun q : P × A => F q.1 q.2) (U ×ˢ D))
    (b : P) (hb : b ∈ U) : AnalyticOnNhd ℂ (F b) D := by
  intro x hx
  exact (hF (b, x) ⟨hb, hx⟩).comp (f := fun y : A => (b, y))
    (x := x) (analyticAt_const.prod analyticAt_id)

private theorem joint_single_flow (hFlow : T_6_1_uniform_complex_flow_v1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {W L : Set P} {R : ℝ} (hL : IsCompact L) (hLW : L ⊆ W) (hR : 0 < R)
    (X : P → Point × ℂ → Point × ℂ)
    (hX : AnalyticOnNhd ℂ (fun q : P × (Point × ℂ) => X q.1 q.2)
      (W ×ˢ (ball (0 : Point) R ×ˢ ball (0 : ℂ) 4))) :
    ∃ (s M : ℝ) (Φ : P → (Point × ℂ) × ℂ → Point × ℂ), 0 < s ∧ s ≤ R ∧ 0 ≤ M ∧
      AnalyticOnNhd ℂ (fun q : P × ((Point × ℂ) × ℂ) => Φ q.1 q.2)
        (interior L ×ˢ ((ball (0 : Point) s ×ˢ ball (0 : ℂ) (29 / 8)) ×ˢ ball (0 : ℂ) s)) ∧
      ∀ b ∈ interior L,
        (∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (29 / 8), Φ b (p, 0) = p) ∧
        (∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (29 / 8), ∀ t ∈ ball (0 : ℂ) s,
          ‖Φ b (p, t) - p‖ ≤ M * ‖t‖) ∧
        (∀ p ∈ ball (0 : Point) s ×ˢ ball (0 : ℂ) (29 / 8), ∀ t ∈ ball (0 : ℂ) s,
          Φ b (p, t) ∈ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4 ∧
          HasDerivAt (fun u : ℂ => Φ b (p, u)) (X b (Φ b (p, t))) t ∧
          ∀ v : Point × ℂ,
            HasDerivAt (fun u : ℂ => fderiv ℂ (fun q => Φ b (q, u)) p v)
              (fderiv ℂ (X b) (Φ b (p, t)) (fderiv ℂ (fun q => Φ b (q, t)) p v)) t) := by
  let : ProperSpace P := FiniteDimensional.proper ℂ P
  let δ := min (R / 4) (1 / 8 : ℝ)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδR : δ ≤ R / 4 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  let D := ball (0 : Point) (R / 2) ×ˢ ball (0 : ℂ) (15 / 4)
  let A := interior L ×ˢ D
  let C := closedBall (0 : Point) (3 * R / 4) ×ˢ closedBall (0 : ℂ) (31 / 8)
  have hC : IsCompact C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsub : C ⊆ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4 :=
    prod_mono (closedBall_subset_ball (by linarith)) (closedBall_subset_ball (by norm_num))
  obtain ⟨m, hm⟩ := (hL.prod hC).exists_bound_of_continuousOn
    (hX.continuousOn.mono (prod_mono hLW hsub))
  let M := max m 0
  have hM : 0 ≤ M := le_max_right _ _
  have hmove (p : Point × ℂ) (hp : p ∈ D) (u : Point × ℂ) (hu : ‖u‖ ≤ δ) :
      p + u ∈ C := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · exact (norm_add_le p.1 u.1).trans (by
        linarith [mem_ball_zero_iff.mp hp.1, (norm_fst_le u).trans hu])
    · exact (norm_add_le p.2 u.2).trans (by
        linarith [mem_ball_zero_iff.mp hp.2, (norm_snd_le u).trans hu])
  let F : (P × (Point × ℂ)) × (Point × ℂ) → Point × ℂ := fun q => X q.1.1 (q.1.2 + q.2)
  have hF : AnalyticOnNhd ℂ F (A ×ˢ ball (0 : Point × ℂ) δ) := by
    intro q hq
    have ha : AnalyticAt ℂ (fun z : (P × (Point × ℂ)) × (Point × ℂ) =>
        (z.1.1, z.1.2 + z.2)) q :=
      (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd)
    exact (hX (q.1.1, q.1.2 + q.2) ⟨hLW (interior_subset hq.1.1),
      hsub (hmove _ hq.1.2 _ (mem_ball_zero_iff.mp hq.2).le)⟩).comp
      (f := fun z : (P × (Point × ℂ)) × (Point × ℂ) => (z.1.1, z.1.2 + z.2)) (x := q) ha
  obtain ⟨τ, hτ, hτδ, hsolve⟩ := hFlow δ M hδ hM
  obtain ⟨f, hf, hfSpec⟩ := hsolve (P × (Point × ℂ)) (Point × ℂ) A F
    (isOpen_interior.prod (isOpen_ball.prod isOpen_ball)) hF (fun q hq =>
      (hm (q.1.1, q.1.2 + q.2) ⟨interior_subset hq.1.1,
        hmove _ hq.1.2 _ (mem_ball_zero_iff.mp hq.2).le⟩).trans (le_max_left _ _))
  let Φ : P → (Point × ℂ) × ℂ → Point × ℂ :=
    fun b y => y.1 + f ((b, y.1), (0, y.2))
  let T := D ×ˢ ball (0 : ℂ) τ
  have htime {t : ℂ} (ht : t ∈ ball (0 : ℂ) τ) :
      ((0 : Point × ℂ), t) ∈ ball ((0 : Point × ℂ), (0 : ℂ)) τ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
    exact ⟨hτ, mem_ball.mp ht⟩
  have hΦ : AnalyticOnNhd ℂ (fun q : P × ((Point × ℂ) × ℂ) => Φ q.1 q.2)
      (interior L ×ˢ T) := by
    intro q hq
    have ha : AnalyticAt ℂ (fun z : P × ((Point × ℂ) × ℂ) => z.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have ht : AnalyticAt ℂ (fun z : P × ((Point × ℂ) × ℂ) => z.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    exact ha.add ((hf ((q.1, q.2.1), (0, q.2.2)) ⟨⟨hq.1, hq.2.1⟩, htime hq.2.2⟩).comp
      (f := fun z : P × ((Point × ℂ) × ℂ) => ((z.1, z.2.1), (0, z.2.2))) (x := q)
      ((analyticAt_fst.prod ha).prod (analyticAt_const.prod ht)))
  let s := τ
  have hsR : s ≤ R := by dsimp [s]; linarith
  have hD : ball (0 : Point) s ×ˢ ball (0 : ℂ) (29 / 8) ⊆ D :=
    prod_mono (ball_subset_ball (by dsimp [s]; linarith)) (ball_subset_ball (by norm_num))
  refine ⟨s, M, Φ, hτ, hsR, hM, hΦ.mono (prod_mono subset_rfl (prod_mono hD subset_rfl)), ?_⟩
  intro b hb
  have hΦb := joint_slice (F := Φ) hΦ b hb
  have hode (y : (Point × ℂ) × ℂ) (hy : y ∈ T) :
      Φ b y ∈ ball (0 : Point) R ×ˢ ball (0 : ℂ) 4 ∧
        HasDerivAt (fun u : ℂ => Φ b (y.1, u)) (X b (Φ b y)) y.2 := by
    have h1 := (hfSpec (b, y.1) ⟨hb, hy.1⟩).2 (0, y.2) (htime hy.2)
    exact ⟨hsub (hmove y.1 hy.1 _ (h1.1.trans (by linarith))), h1.2.2.const_add y.1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have h0 := (hfSpec (b, p) ⟨hb, hD hp⟩).1 0 (mem_ball_self hτ)
    change p + f ((b, p), (0, 0)) = p
    rw [h0, add_zero]
  · intro p hp t ht
    have hd := ((hfSpec (b, p) ⟨hb, hD hp⟩).2 (0, t) (htime ht)).2.1
    simpa only [Φ, add_sub_cancel_left, sub_zero] using hd
  · intro p hp t ht
    have h1 := hode (p, t) ⟨hD hp, ht⟩
    refine ⟨h1.1, h1.2, ?_⟩
    intro v
    have hball : ball (p, (0 : ℂ)) s ⊆ T := by
      intro q hq
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at hq
      refine ⟨⟨mem_ball.mpr ?_, mem_ball.mpr ?_⟩, mem_ball.mpr hq.2⟩
      · exact (dist_triangle q.1.1 p.1 0).trans_lt (by
          dsimp only [s] at *
          linarith [hq.1.1, mem_ball.mp hp.1])
      · exact (dist_triangle q.1.2 p.2 0).trans_lt (by
          dsimp only [s] at *
          linarith [hq.1.2, mem_ball.mp hp.2])
    have hmem : (p, t) ∈ ball (p, (0 : ℂ)) s := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_self]
      exact ⟨hτ, mem_ball.mp ht⟩
    have hVar := AnalyticLocalFlow.variational_equation (Φ b) (X b) p s
      (hΦb.mono hball) (fun z hz => (hode z (hball hz)).2)
      (p, t) hmem ((joint_slice (F := X) hX b (hLW (interior_subset hb)) _ h1.1).differentiableAt) v
    have heq : (fun u : ℂ => fderiv ℂ (fun q => Φ b (q, u)) p v) =ᶠ[𝓝 t]
        (fun u => fderiv ℂ (Φ b) (p, u) (v, 0)) := by
      filter_upwards [isOpen_ball.mem_nhds ht] with u hu
      exact AnalyticLocalFlow.spatial_fderiv_apply (Φ b) (p, u)
        (hΦb _ ⟨hD hp, hu⟩).differentiableAt v
    have he : fderiv ℂ (fun q => Φ b (q, t)) p v = fderiv ℂ (Φ b) (p, t) (v, 0) := heq.self_of_nhds
    rw [he]
    exact hVar.congr_of_eventuallyEq heq

/-- Use the displacement bound for the intermediate point and the variational
equation to transport the first velocity through the second flow. -/
theorem S_e_2_joint_commuting_flow_v1_v1 (hFlow : T_6_1_uniform_complex_flow_v1) :
    T_e_2_joint_commuting_flow_v1 := by
  intro P _ _ _ W K R_X X Y hW hK hKW hRX hX hY hXY
  let : ProperSpace P := FiniteDimensional.proper ℂ P
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK hW hKW
  let U := interior L
  have hUW : U ⊆ W := interior_subset.trans hLW
  let R_Y := (4 : ℝ)
  let R_Y' := (7 / 2 : ℝ)
  let R_Y'' := (29 / 8 : ℝ)
  let Ω := ball (0 : Point) R_X ×ˢ ball (0 : ℂ) R_Y
  have hRY'_lt : R_Y' < R_Y'' := by norm_num [R_Y', R_Y'']
  obtain ⟨r₀, M, F, hr₀, hr₀X, hM, hF, hFspec⟩ :=
    joint_single_flow hFlow hL hLW hRX X hX
  obtain ⟨r₁, _N, G, hr₁, -, -, hG, hGspec⟩ :=
    joint_single_flow hFlow hL hLW hRX Y hY
  let rm : ℝ := min r₀ r₁
  have hrm : 0 < rm := lt_min hr₀ hr₁
  let U₁ := ball (0 : Point) rm ×ˢ ball (0 : ℂ) R_Y''
  have hU₁_0 : U₁ ⊆ ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) R_Y'' :=
    prod_mono (ball_subset_ball (min_le_left _ _)) subset_rfl
  have hU₁_1 : U₁ ⊆ ball (0 : Point) r₁ ×ˢ ball (0 : ℂ) R_Y'' :=
    prod_mono (ball_subset_ball (min_le_right _ _)) subset_rfl
  let d := min (rm / 2) (1 / 8 : ℝ)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d ≤ rm / 2 := min_le_left _ _
  have hd2 : d ≤ 1 / 8 := min_le_right _ _
  let r := d / (M + 1)
  have hpos : 0 < M + 1 := by linarith
  have hr_pos : 0 < r := div_pos hd hpos
  have hr_eq : r * (M + 1) = d := div_mul_cancel₀ d hpos.ne'
  have hr_le_rm : r ≤ rm := by nlinarith
  have hr_le_RX : r ≤ R_X := hr_le_rm.trans ((min_le_left _ _).trans hr₀X)
  have hpU₁ (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y') : p ∈ U₁ :=
    ⟨ball_subset_ball hr_le_rm hp.1, ball_subset_ball hRY'_lt.le hp.2⟩
  have hStayAll (b : P) (hb : b ∈ U)
      (p : Point × ℂ) (hp : p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y')
      (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) : F b (p, t) ∈ U₁ := by
    have hdis := (hFspec b hb).2.1 p (hU₁_0 (hpU₁ p hp)) t
      (ball_subset_ball (hr_le_rm.trans (min_le_left _ _)) ht)
    have hMt := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp ht).le hM
    have ha := (norm_fst_le (F b (p, t) - p)).trans (hdis.trans hMt)
    have hz := (norm_snd_le (F b (p, t) - p)).trans (hdis.trans hMt)
    change ‖(F b (p, t)).1 - p.1‖ ≤ M * r at ha
    change ‖(F b (p, t)).2 - p.2‖ ≤ M * r at hz
    refine ⟨mem_ball_zero_iff.mpr ?_, mem_ball_zero_iff.mpr ?_⟩
    · linarith [norm_sub_norm_le (F b (p, t)).1 p.1, mem_ball_zero_iff.mp hp.1]
    · have hp2 : ‖p.2‖ < 7 / 2 := mem_ball_zero_iff.mp hp.2
      change ‖(F b (p, t)).2‖ < 29 / 8
      linarith [norm_sub_norm_le (F b (p, t)).2 p.2]
  have hlam0 (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r) :
      lam 0 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hlam ⊢
    exact (norm_le_pi_norm lam 0).trans_lt hlam
  have hlam1 (lam : Fin 2 → ℂ) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) r) :
      lam 1 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hlam ⊢
    exact (norm_le_pi_norm lam 1).trans_lt hlam
  let action := fun (b : P) (lam : Fin 2 → ℂ) (p : Point × ℂ) => G b (F b (p, lam 0), lam 1)
  refine ⟨U, r, action, isOpen_interior, hKL, hUW, hr_pos, hr_le_RX, ?_, ?_⟩
  · rintro ⟨b, lam, p⟩ ⟨hb, hlam, hp⟩
    have hP (i : Fin 2) : AnalyticAt ℂ (fun z : P × ((Fin 2 → ℂ) × (Point × ℂ)) => z.2.1 i) (b, lam, p) :=
      ((ContinuousLinearMap.proj i : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt lam).comp
        (f := fun z : P × ((Fin 2 → ℂ) × (Point × ℂ)) => z.2.1) (x := (b, lam, p)) (analyticAt_fst.comp analyticAt_snd)
    have hIn : AnalyticAt ℂ (fun z : P × ((Fin 2 → ℂ) × (Point × ℂ)) => (z.1, z.2.2, z.2.1 0)) (b, lam, p) :=
      analyticAt_fst.prod ((analyticAt_snd.comp analyticAt_snd).prod (hP 0))
    have hF0 : AnalyticAt ℂ (fun z : P × ((Fin 2 → ℂ) × (Point × ℂ)) => F z.1 (z.2.2, z.2.1 0)) (b, lam, p) :=
      (hF (b, p, lam 0) ⟨hb, hU₁_0 (hpU₁ p hp),
        ball_subset_ball (hr_le_rm.trans (min_le_left _ _)) (hlam0 lam hlam)⟩).comp
        (f := fun z : P × ((Fin 2 → ℂ) × (Point × ℂ)) => (z.1, z.2.2, z.2.1 0)) (x := (b, lam, p)) hIn
    exact (hG (b, F b (p, lam 0), lam 1) ⟨hb, hU₁_1 (hStayAll b hb p hp _ (hlam0 lam hlam)),
      ball_subset_ball (hr_le_rm.trans (min_le_right _ _)) (hlam1 lam hlam)⟩).comp
      (f := fun z : P × ((Fin 2 → ℂ) × (Point × ℂ)) => (z.1, F z.1 (z.2.2, z.2.1 0), z.2.1 1)) (x := (b, lam, p))
      (analyticAt_fst.prod (hF0.prod (hP 1)))
  intro b hb
  let Φ₀ := F b
  let Φ₁ := G b
  let Ψ := action b
  let E₀ := X b
  let E₁ := Y b
  have hΦ₀An := joint_slice (F := F) hF b hb
  have hΦ₁An := joint_slice (F := G) hG b hb
  obtain ⟨hΦ₀Init, -, hΦ₀ODE⟩ := hFspec b hb
  obtain ⟨hΦ₁Init, -, hΦ₁ODE⟩ := hGspec b hb
  have hE₀ := joint_slice (F := X) hX b (hUW hb)
  have hE₁ := joint_slice (F := Y) hY b (hUW hb)
  have hComm := hXY b (hUW hb)
  have hStay := hStayAll b hb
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
  have hΨInit : ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y', Ψ 0 p = p := by
    intro p hp
    have h0 : Φ₀ (p, 0) = p := hΦ₀Init p (hU₁_0 (hpU₁ p hp))
    have h1 : Φ₁ (p, 0) = p := hΦ₁Init p (hU₁_1 (hpU₁ p hp))
    change Φ₁ (Φ₀ (p, 0), 0) = p
    rw [h0, h1]
  have hΨMem : ∀ lam ∈ ball (0 : Fin 2 → ℂ) r, ∀ p ∈ ball (0 : Point) r ×ˢ ball (0 : ℂ) R_Y',
      Ψ lam p ∈ Ω := by
    intro lam hlam p hp
    have hΦ0U : Φ₀ (p, lam 0) ∈ U₁ := hStay p hp (lam 0) (hlam0 lam hlam)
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
    have hΦ0U : Φ₀ (p, lam 0) ∈ U₁ := hStay p hp (lam 0) h0r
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
  refine ⟨hΨInit, ?_, ?_⟩
  · intro lam hlam p hp
    have h0r := hlam0 lam hlam
    have h1r := hlam1 lam hlam
    have h0m : lam 0 ∈ ball (0 : ℂ) rm := ball_subset_ball hr_le_rm h0r
    have h1m : lam 1 ∈ ball (0 : ℂ) rm := ball_subset_ball hr_le_rm h1r
    have hΦ0U : Φ₀ (p, lam 0) ∈ U₁ := hStay p hp (lam 0) h0r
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
