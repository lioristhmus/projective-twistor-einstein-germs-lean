module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_flow_uniqueness
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearODE
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric Filter
open scoped Topology

/-- Continuation on `[0, T]` from a forward local step. -/
theorem S_4_1_flow_analytic_v1.sup_arg (T : ℝ) (A : Set ℝ) (h0 : (0 : ℝ) ∈ A) (hT : 0 ≤ T)
    (hstep : ∀ t₁ ∈ Icc (0 : ℝ) T, ∃ δ > 0, ∀ t₂ ∈ Icc (0 : ℝ) T, t₂ ∈ A → |t₂ - t₁| < δ →
      ∀ t ∈ Icc (0 : ℝ) T, t₂ ≤ t → t < t₂ + δ → t ∈ A) :
    Icc (0 : ℝ) T ⊆ A := by
  let B : Set ℝ := {t | t ∈ Icc (0 : ℝ) T ∧ Icc (0 : ℝ) t ⊆ A}
  have hBmem : ∀ t, t ∈ B ↔ t ∈ Icc (0 : ℝ) T ∧ Icc (0 : ℝ) t ⊆ A := fun _ => Iff.rfl
  have hB0 : (0 : ℝ) ∈ B := (hBmem 0).mpr ⟨⟨le_rfl, hT⟩, fun s hs => by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0]
    exact h0⟩
  have hBne : B.Nonempty := ⟨0, hB0⟩
  have hBbdd : BddAbove B := ⟨T, fun t ht => ((hBmem t).mp ht).1.2⟩
  have hc0 : 0 ≤ sSup B := le_csSup hBbdd hB0
  have hcT : sSup B ≤ T := csSup_le hBne fun t ht => ((hBmem t).mp ht).1.2
  obtain ⟨δ, hδ, hst⟩ := hstep (sSup B) ⟨hc0, hcT⟩
  obtain ⟨b, hb, hbc⟩ := exists_lt_of_lt_csSup hBne (show sSup B - δ / 2 < sSup B by linarith)
  have hbc' : b ≤ sSup B := le_csSup hBbdd hb
  have hb' := (hBmem b).mp hb
  have hbA : b ∈ A := hb'.2 ⟨hb'.1.1, le_rfl⟩
  have hbd : |b - sSup B| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have claim : ∀ t ∈ Icc (0 : ℝ) T, t < b + δ → t ∈ A := by
    intro t ht htb
    by_cases h : t ≤ b
    · exact hb'.2 ⟨ht.1, h⟩
    · exact hst b hb'.1 hbA hbd t ht (le_of_lt (not_le.mp h)) htb
  have hTlt : T < b + δ / 2 := by
    by_contra hcon
    have hle : b + δ / 2 ≤ T := not_lt.mp hcon
    have hmem : b + δ / 2 ∈ B := (hBmem _).mpr ⟨⟨by linarith [hb'.1.1], hle⟩, fun s hs =>
      claim s ⟨hs.1, hs.2.trans hle⟩ (by linarith [hs.2])⟩
    have := le_csSup hBbdd hmem
    linarith
  intro t ht
  exact claim t ht (by linarith [ht.2])

/-- Membership in a product ball around `((q₀, z₁), 0)`. -/
theorem S_4_1_flow_analytic_v1.mem_ball3 {Q S : Type} [NormedAddCommGroup Q]
    [NormedAddCommGroup S] (q q₀ : Q) (a z₁ : S) (ζ : ℂ) (ρ : ℝ)
    (hq : dist q q₀ < ρ) (ha : dist a z₁ < ρ) (hζ : ‖ζ‖ < ρ) :
    ((q, a), ζ) ∈ ball ((q₀, z₁), (0 : ℂ)) ρ := by
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq]
  refine max_lt (max_lt hq ha) ?_
  show dist ζ 0 < ρ
  rwa [dist_zero_right]

/-- The real restriction of the complex time derivative of the local flow. -/
theorem S_4_1_flow_analytic_v1.real_deriv {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    (g : ℂ → S) (g' : S) (s : ℝ) (hg : HasDerivAt g g' (s : ℂ)) :
    HasDerivAt (fun x : ℝ => g (x : ℂ)) g' s := by
  have hh : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := by
    simpa using (hasDerivAt_id s).ofReal_comp
  exact (hg.scomp s hh).congr_deriv (one_smul ℂ _)

theorem S_4_1_flow_analytic_v1.step (h₁ : T_4_1_flow_uniqueness) {Q S : Type}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (U : Set Q) (F : Q × S → S) (R M T : ℝ) (Φ : (Q × S) × ℝ → S)
    (hU : IsOpen U) (hR : 0 < R)
    (hFa : AnalyticOnNhd ℂ F (U ×ˢ ball (0 : S) R))
    (hFb : ∀ p ∈ U ×ˢ ball (0 : S) R, ‖F p‖ ≤ M)
    (hΦ : ∀ q ∈ U, ∀ y ∈ ball (0 : S) (R / 2),
      Φ ((q, y), 0) = y ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s => Φ ((q, y), s)) (F (q, Φ ((q, y), t))) (Icc (0 : ℝ) T) t ∧
        ‖Φ ((q, y), t)‖ ≤ 3 * R / 4)
    (p₀ : Q × S) (hp₀ : p₀ ∈ U ×ˢ ball (0 : S) (R / 2)) (t₁ : ℝ) (ht₁ : t₁ ∈ Icc (0 : ℝ) T) :
    ∃ δ > 0, ∀ t₂ ∈ Icc (0 : ℝ) T, AnalyticAt ℂ (fun p => Φ (p, t₂)) p₀ → |t₂ - t₁| < δ →
      ∀ t ∈ Icc (0 : ℝ) T, t₂ ≤ t → t < t₂ + δ → AnalyticAt ℂ (fun p => Φ (p, t)) p₀ := by
  have huniq := h₁
  unfold T_4_1_flow_uniqueness at huniq
  have hD : IsOpen (U ×ˢ ball (0 : S) (R / 2)) := hU.prod isOpen_ball
  have hsol : ∀ p ∈ U ×ˢ ball (0 : S) (R / 2), ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s => Φ (p, s)) (F (p.1, Φ (p, t))) (Icc (0 : ℝ) T) t ∧
        ‖Φ (p, t)‖ ≤ 3 * R / 4 := fun p hp => (hΦ p.1 hp.1 p.2 hp.2).2
  set z₁ : S := Φ (p₀, t₁)
  have hz₁ : ‖z₁‖ ≤ 3 * R / 4 := (hsol p₀ hp₀ t₁ ht₁).2
  -- the local analytic flow at `(p₀.1, z₁)`
  let A : (Q × S) × S → S := fun w => F (w.1.1, w.1.2 + w.2)
  have hA : AnalyticAt ℂ A ((p₀.1, z₁), 0) := by
    have hin : AnalyticAt ℂ (fun w : (Q × S) × S => (w.1.1, w.1.2 + w.2)) ((p₀.1, z₁), 0) :=
      (analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).fun_add analyticAt_snd)
    have hz : (p₀.1, z₁) ∈ U ×ˢ ball (0 : S) R :=
      ⟨hp₀.1, mem_ball_zero_iff.mpr (by linarith)⟩
    exact (hFa (p₀.1, z₁) hz).comp_of_eq hin (by simp)
  obtain ⟨_, Ul, r, _, hr, _, _, hUl, hprop⟩ :=
    AnalyticNonlinearODE.exists_analytic_initialized_solution A (p₀.1, z₁) 0 hA
  have hw₀ : ((p₀.1, z₁), (0 : ℂ)) ∈ ball ((p₀.1, z₁), (0 : ℂ)) r := mem_ball_self hr
  have hUw₀ : Ul ((p₀.1, z₁), (0 : ℂ)) = 0 := (hprop _ hw₀).2.2.2.1
  obtain ⟨r₂, hr₂, hUsmall⟩ := Metric.eventually_nhds_iff.mp
    ((hUl _ hw₀).continuousAt.tendsto.eventually
      (ball_mem_nhds (Ul ((p₀.1, z₁), (0 : ℂ))) (show 0 < R / 16 by positivity)))
  set ρ : ℝ := min r (min r₂ (R / 16))
  have hρ : 0 < ρ := lt_min hr (lt_min hr₂ (by positivity))
  have hρr : ρ ≤ r := min_le_left _ _
  have hρr₂ : ρ ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hρR : ρ ≤ R / 16 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r₃, hr₃, hcont⟩ := Metric.continuousWithinAt_iff.mp
    (hsol p₀ hp₀ t₁ ht₁).1.continuousWithinAt (ρ / 2) (by positivity)
  refine ⟨min (ρ / 2) r₃, lt_min (by positivity) hr₃, ?_⟩
  intro t₂ ht₂ hA₂ ht₂₁ t ht ht₂t htt₂
  have hδ1 : min (ρ / 2) r₃ ≤ ρ / 2 := min_le_left _ _
  have hδ2 : min (ρ / 2) r₃ ≤ r₃ := min_le_right _ _
  have ha₀ : dist (Φ (p₀, t₂)) z₁ < ρ / 2 := by
    have h := hcont ht₂ (by rw [Real.dist_eq]; linarith)
    exact h
  -- the neighbourhood of `p₀`
  have hN : ∀ᶠ p in 𝓝 p₀, p ∈ U ×ˢ ball (0 : S) (R / 2) ∧ dist p p₀ < ρ / 2 ∧
      dist (Φ (p, t₂)) (Φ (p₀, t₂)) < ρ / 2 := by
    filter_upwards [hD.mem_nhds hp₀, ball_mem_nhds p₀ (show 0 < ρ / 2 by positivity),
      hA₂.continuousAt.tendsto.eventually (ball_mem_nhds (Φ (p₀, t₂))
        (show 0 < ρ / 2 by positivity))] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  have hts : 0 ≤ t - t₂ := sub_nonneg.mpr ht₂t
  have htsl : t - t₂ < ρ / 2 := by linarith
  -- membership of the local time-flow arguments
  have hmem : ∀ p : Q × S, dist p p₀ < ρ / 2 → dist (Φ (p, t₂)) (Φ (p₀, t₂)) < ρ / 2 →
      ∀ s : ℝ, |s| < ρ → ((p.1, Φ (p, t₂)), (s : ℂ)) ∈ ball ((p₀.1, z₁), (0 : ℂ)) ρ := by
    intro p hp hΦp s hs
    refine S_4_1_flow_analytic_v1.mem_ball3 _ _ _ _ _ ρ ?_ ?_ ?_
    · have h1 : dist p.1 p₀.1 < ρ / 2 :=
        (le_max_left (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt hp
      linarith
    · have := dist_triangle (Φ (p, t₂)) (Φ (p₀, t₂)) z₁
      linarith
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact hs
  have hball : ball ((p₀.1, z₁), (0 : ℂ)) ρ ⊆ ball ((p₀.1, z₁), (0 : ℂ)) r :=
    ball_subset_ball hρr
  -- identification by uniqueness
  have hident : ∀ p : Q × S, p ∈ U ×ˢ ball (0 : S) (R / 2) → dist p p₀ < ρ / 2 →
      dist (Φ (p, t₂)) (Φ (p₀, t₂)) < ρ / 2 →
      Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), ((t - t₂ : ℝ) : ℂ)) = Φ (p, t) := by
    intro p hpD hp hΦp
    have hγ1 : ∀ s ∈ Icc (0 : ℝ) (t - t₂),
        HasDerivWithinAt (fun s => Φ (p, t₂ + s)) (F (p.1, Φ (p, t₂ + s)))
          (Icc (0 : ℝ) (t - t₂)) s ∧ ‖Φ (p, t₂ + s)‖ ≤ 7 * R / 8 := by
      intro s hs
      have hmaps : MapsTo (fun s : ℝ => t₂ + s) (Icc (0 : ℝ) (t - t₂)) (Icc (0 : ℝ) T) :=
        fun x hx => ⟨by linarith [ht₂.1, hx.1], by linarith [hx.2, ht.2]⟩
      have hd := hsol p hpD (t₂ + s) (hmaps hs)
      have hh : HasDerivWithinAt (fun s : ℝ => t₂ + s) 1 (Icc (0 : ℝ) (t - t₂)) s := by
        simpa using (hasDerivWithinAt_id s (Icc (0 : ℝ) (t - t₂))).const_add t₂
      refine ⟨(hd.1.scomp s hh hmaps).congr_deriv (one_smul ℝ _), ?_⟩
      linarith [hd.2]
    have hγ2 : ∀ s ∈ Icc (0 : ℝ) (t - t₂),
        HasDerivWithinAt (fun s : ℝ => Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), (s : ℂ)))
          (F (p.1, Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), (s : ℂ)))) (Icc (0 : ℝ) (t - t₂)) s ∧
        ‖Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), (s : ℂ))‖ ≤ 7 * R / 8 := by
      intro s hs
      have hs' : |s| < ρ := by
        rw [abs_of_nonneg hs.1]
        linarith [hs.2]
      have hwm := hmem p hp hΦp s hs'
      have hd := (hprop _ (hball hwm)).2.2.2.2.1
      refine ⟨((S_4_1_flow_analytic_v1.real_deriv (fun ζ : ℂ => Ul ((p.1, Φ (p, t₂)), ζ)) _ s
        hd).const_add (Φ (p, t₂))).hasDerivWithinAt, ?_⟩
      have hUs : ‖Ul ((p.1, Φ (p, t₂)), (s : ℂ))‖ < R / 16 := by
        have h : Ul ((p.1, Φ (p, t₂)), (s : ℂ)) ∈ ball (Ul ((p₀.1, z₁), (0 : ℂ))) (R / 16) :=
          hUsmall (lt_of_lt_of_le (mem_ball.mp hwm) hρr₂)
        rw [hUw₀, mem_ball_zero_iff] at h
        exact h
      have ha : ‖Φ (p, t₂)‖ ≤ 3 * R / 4 + ρ := by
        have h1 := dist_triangle (Φ (p, t₂)) (Φ (p₀, t₂)) z₁
        have h2 : ‖Φ (p, t₂) - z₁‖ ≤ ρ := by rw [← dist_eq_norm]; linarith
        have h3 : ‖Φ (p, t₂)‖ ≤ ‖Φ (p, t₂) - z₁‖ + ‖z₁‖ := by
          calc ‖Φ (p, t₂)‖ = ‖(Φ (p, t₂) - z₁) + z₁‖ := by rw [sub_add_cancel]
            _ ≤ ‖Φ (p, t₂) - z₁‖ + ‖z₁‖ := norm_add_le _ _
        linarith
      calc ‖Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), (s : ℂ))‖
          ≤ ‖Φ (p, t₂)‖ + ‖Ul ((p.1, Φ (p, t₂)), (s : ℂ))‖ := norm_add_le _ _
        _ ≤ 7 * R / 8 := by linarith
    have h0 : Φ (p, t₂ + 0) = Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), ((0 : ℝ) : ℂ)) := by
      have hw0 := hmem p hp hΦp 0 (by rw [abs_zero]; exact hρ)
      have hU0 : Ul ((p.1, Φ (p, t₂)), ((0 : ℝ) : ℂ)) = 0 := by
        rw [Complex.ofReal_zero]
        exact (hprop _ (hball (by rwa [Complex.ofReal_zero] at hw0))).2.2.2.1
      rw [add_zero, hU0, add_zero]
    have hρ78 : 7 * R / 8 < R := by linarith
    have he : Φ (p, t₂ + (t - t₂)) =
        Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), ((t - t₂ : ℝ) : ℂ)) :=
      huniq Q S U F R M (7 * R / 8) (t - t₂) hρ78 hFa hFb p.1 hpD.1
        (fun s => Φ (p, t₂ + s)) (fun s : ℝ => Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), (s : ℂ)))
        h0 hγ1 hγ2
        (t - t₂) ⟨hts, le_rfl⟩
    have ht' : t₂ + (t - t₂) = t := by ring
    rw [ht'] at he
    exact he.symm
  -- analyticity of the composite at `p₀`
  have hinner : AnalyticAt ℂ (fun p : Q × S => ((p.1, Φ (p, t₂)), ((t - t₂ : ℝ) : ℂ))) p₀ :=
    (analyticAt_fst.prod hA₂).prod analyticAt_const
  have hw : ((p₀.1, Φ (p₀, t₂)), ((t - t₂ : ℝ) : ℂ)) ∈ ball ((p₀.1, z₁), (0 : ℂ)) r :=
    hball (hmem p₀ (by rw [dist_self]; positivity) (by rw [dist_self]; positivity) _
      (by rw [abs_of_nonneg hts]; linarith))
  have hG : AnalyticAt ℂ (fun p : Q × S =>
      Φ (p, t₂) + Ul ((p.1, Φ (p, t₂)), ((t - t₂ : ℝ) : ℂ))) p₀ :=
    hA₂.fun_add ((hUl _ hw).comp_of_eq hinner rfl)
  refine hG.congr ?_
  filter_upwards [hN] with p hp
  exact hident p hp.1 hp.2.1 hp.2.2

theorem S_4_1_flow_analytic_v1 (h₁ : T_4_1_flow_uniqueness) : T_4_1_flow_analytic := by
  unfold T_4_1_flow_analytic
  intro Q S _ _ _ _ _ _ U F R M T Φ hU hR hFa hFb hΦ t ht p₀ hp₀
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h0 : AnalyticAt ℂ (fun p => Φ (p, 0)) p₀ := by
    have hD : IsOpen (U ×ˢ ball (0 : S) (R / 2)) := hU.prod isOpen_ball
    refine (analyticAt_snd (p := p₀)).congr ?_
    filter_upwards [hD.mem_nhds hp₀] with p hp
    exact ((hΦ p.1 hp.1 p.2 hp.2).1).symm
  have hsub := S_4_1_flow_analytic_v1.sup_arg T {s | AnalyticAt ℂ (fun p => Φ (p, s)) p₀} h0 hT
    fun t₁ ht₁ => by
      obtain ⟨δ, hδ, h⟩ := S_4_1_flow_analytic_v1.step h₁ U F R M T Φ hU hR hFa hFb hΦ p₀ hp₀
        t₁ ht₁
      exact ⟨δ, hδ, fun t₂ ht₂ hA ht₂₁ t ht htt hlt => h t₂ ht₂ hA ht₂₁ t ht htt hlt⟩
  exact hsub ht

end ProjectiveTwistorEinsteinGerms.Cards
