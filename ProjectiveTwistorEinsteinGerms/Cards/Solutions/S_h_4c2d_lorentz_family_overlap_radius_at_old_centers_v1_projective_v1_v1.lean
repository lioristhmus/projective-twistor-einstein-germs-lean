module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma s34b1_an_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : E → Fin m → ℂ} {s : Set E}
    (hf : ∀ l : Fin m, AnalyticOnNhd ℂ (fun x => f x l) s) :
    AnalyticOnNhd ℂ f s := by
  have hEq : f = fun x => ∑ l : Fin m, f x l • Pi.single l (1 : ℂ) := funext fun x => funext fun j => by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  exact fun x hx => Finset.analyticAt_fun_sum Finset.univ fun l _ => (hf l x hx).smul analyticAt_const

private lemma s34b1_contactToPhase_cont :
    Continuous (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 0) from (continuous_apply 0).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 1) from (continuous_apply 1).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 4) from (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.2) from continuous_snd
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 2) from continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 3) from continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma s34b1_p1p1Same_coord {σ τ : P1P1Chart} {q₁ q₂ : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q₁ τ.1 τ.2 q₂) : p1p1Coord σ τ q₁ = q₂ := by
  have h1 : p1FactorCoord σ.1 τ.1 q₁.1 = q₂.1 := by
    rcases h.1 with ⟨he, hq⟩ | ⟨hne, _, hinv⟩
    · simp [p1FactorCoord, he, hq]
    · simp only [p1FactorCoord, hne, ↓reduceIte, hinv]
  have h2 : p1FactorCoord σ.2 τ.2 q₁.2 = q₂.2 := by
    rcases h.2 with ⟨he, hq⟩ | ⟨hne, _, hinv⟩
    · simp [p1FactorCoord, he, hq]
    · simp only [p1FactorCoord, hne, ↓reduceIte, hinv]
  exact Prod.ext h1 h2

set_option maxHeartbeats 800000 in
theorem S_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1_v1 (hReadout : T_h_1_relative_sky_contact_readout_v1_projective_v1) : T_h_4c2d_lorentz_family_overlap_radius_at_old_centers_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_c Ω₀ hΩ₀o hΩ₀sub hKc hKcSub hHaus
  -- Helper: continuity of `(p, v) ↦ atlasCoord (O p).phiY ((O p).Q 0 _ _ (v 0, v 1)) i` at any `labelledCore i` point.
  have hCenterCont : ∀ (i : ι) (p₀ : H1PassiveParameterV1 k) (v₀ : H3ModQ),
      ((p₀, (0 : MPt)), v₀) ∈ F.base.labelledCore i →
      ContinuousAt (fun x : H1PassiveParameterV1 k × H3ModQ =>
        atlasCoord (O x.1.1 x.1.2).phiY
          ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch i).1 ((O x.1.1 x.1.2).modPatch i).2 (x.2 0, x.2 1)) i)
        (p₀, v₀) := by
    intro i p₀ v₀ hv₀
    obtain ⟨c₀, hc₀_idx, hc₀_mem⟩ := F.base.rootCore_covers i ((p₀, 0), v₀) hv₀
    have hc₀_in := F.base.rootCore_actual c₀ hc₀_mem
    have hRO := (hReadout a Tin Rrad D L O sites F.base).2 c₀
    have hOld_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ =>
        atlasCoord (O x.1.1 x.1.2).phiY
          ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch i).1 ((O x.1.1 x.1.2).modPatch i).2 (x.2 0, x.2 1)) i)
        (((fun p : H1PassiveParameterV1 k => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c₀) ×ˢ F.base.rootAtlas.V c₀) := by
      refine s34b1_an_pi fun l x hx => ?_
      have hg : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2)) x :=
        (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
      have hNum : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
          h1CoordSymbolActionReadV2 F.base c₀ l ((y.1, (0 : MPt)), y.2)) x :=
        AnalyticAt.comp (g := h1CoordSymbolActionReadV2 F.base c₀ l)
          (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
          (F.coord_action_an c₀ l ((x.1, 0), x.2) ⟨hx.1, hx.2⟩) hg
      have hDen : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
          opModPrincipal 0 (F.base.rootAtlas.standard c₀ (y.1, 0) (F.base.localGenerator c₀ (y.1, 0))) (y.2 0, y.2 1) 1) x :=
        AnalyticAt.comp (g := fun z : H1PassivePointV1 k × H3ModQ =>
          opModPrincipal 0 (F.base.rootAtlas.standard c₀ z.1 (F.base.localGenerator c₀ z.1)) (z.2 0, z.2 1) 1)
          (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
          (hRO.2.1.1 ((x.1, 0), x.2) ⟨hx.1, hx.2⟩) hg
      have hDiv := hNum.div hDen (hRO.2.1.2 ((x.1, 0), x.2) ⟨hx.1, hx.2⟩).1
      have hOpenX : IsOpen (((fun p : H1PassiveParameterV1 k => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c₀) ×ˢ
          F.base.rootAtlas.V c₀) :=
        ((F.base.rootAtlas.open_base c₀).preimage (continuous_id.prodMk continuous_const)).prod
          (F.base.rootAtlas.open_angle c₀)
      refine hDiv.congr (Filter.eventuallyEq_of_mem (hOpenX.mem_nhds hx) fun y hy => ?_)
      have hr := (hRO.2.1.2 ((y.1, 0), y.2) ⟨hy.1, hy.2⟩).2 l
      dsimp only [h1CoordSymbolActionReadV2]
      simpa only [hc₀_idx, Pi.div_apply] using hr
    exact (hOld_an (p₀, v₀) ⟨hc₀_in.2.1, hc₀_in.2.2⟩).continuousAt
  -- Prove existence of `ε_pair > 0` for each fixed `(a₁, a₂) : ι × ι`, then take the finite minimum!
  have hPair : ∀ a₁ a₂ : ι, ∃ ε : ℝ, 0 < ε ∧
      ∀ (p p₁ p₂ : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ) (y₁ y₂ : P9Pt),
        p ∈ Ω₀ → p₁ ∈ K_c → p₂ ∈ K_c →
        ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore a₁ →
        ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore a₂ →
        dist p p₁ < ε → dist p p₂ < ε →
        y₁ ∈ (O p.1 p.2).OY a₁ a₂ → (O p.1 p.2).phiY a₁ a₂ y₁ = y₂ →
        dist y₁ (atlasCoord (O p₁.1 p₁.2).phiY
          ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch a₁).1 ((O p₁.1 p₁.2).modPatch a₁).2 (v₁ 0, v₁ 1)) a₁) < ε →
        dist y₂ (atlasCoord (O p₂.1 p₂.2).phiY
          ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch a₂).1 ((O p₂.1 p₂.2).modPatch a₂).2 (v₂ 0, v₂ 1)) a₂) < ε →
        ∃ b : β, (F.base.opParent b).i = a₁ ∧ (F.base.opParent b).j = a₂ ∧
          p ∈ (F.base.opParent b).param ∧
          f1ContactToPhase y₁ 1 ∈ (F.base.opParent b).U_i ∧
          f1ContactToPhase y₂ 1 ∈ (F.base.opParent b).U_j := by
    intro a₁ a₂
    by_contra hNo
    push Not at hNo
    have hSeq : ∀ n : ℕ, ∃ (p p₁ p₂ : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ) (y₁ y₂ : P9Pt),
        p ∈ Ω₀ ∧ p₁ ∈ K_c ∧ p₂ ∈ K_c ∧
        ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore a₁ ∧
        ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore a₂ ∧
        dist p p₁ < (1 : ℝ) / ((n : ℝ) + 1) ∧ dist p p₂ < (1 : ℝ) / ((n : ℝ) + 1) ∧
        y₁ ∈ (O p.1 p.2).OY a₁ a₂ ∧ (O p.1 p.2).phiY a₁ a₂ y₁ = y₂ ∧
        dist y₁ (atlasCoord (O p₁.1 p₁.2).phiY
          ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch a₁).1 ((O p₁.1 p₁.2).modPatch a₁).2 (v₁ 0, v₁ 1)) a₁) <
          (1 : ℝ) / ((n : ℝ) + 1) ∧
        dist y₂ (atlasCoord (O p₂.1 p₂.2).phiY
          ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch a₂).1 ((O p₂.1 p₂.2).modPatch a₂).2 (v₂ 0, v₂ 1)) a₂) <
          (1 : ℝ) / ((n : ℝ) + 1) ∧
        ∀ b : β, (F.base.opParent b).i = a₁ → (F.base.opParent b).j = a₂ →
          p ∈ (F.base.opParent b).param →
          f1ContactToPhase y₁ 1 ∈ (F.base.opParent b).U_i →
          f1ContactToPhase y₂ 1 ∉ (F.base.opParent b).U_j := fun n =>
      hNo ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    choose ps p1s p2s v1s v2s y1s y2s hS using hSeq
    -- Extract a common convergent subsequence on the compact product `labelledCore a₁ × labelledCore a₂`.
    have hComp : IsCompact (F.base.labelledCore a₁ ×ˢ F.base.labelledCore a₂) :=
      (F.base.labelledCore_compact a₁).prod (F.base.labelledCore_compact a₂)
    obtain ⟨⟨⟨⟨p₁_inf, x₁_inf⟩, v₁_inf⟩, ⟨⟨p₂_inf, x₂_inf⟩, v₂_inf⟩⟩, ⟨hL1_inf, hL2_inf⟩, φ, hφ_mono, hφ_lim⟩ :=
      hComp.tendsto_subseq (x := fun n => (((p1s n, (0 : MPt)), v1s n), ((p2s n, (0 : MPt)), v2s n)))
        (fun n => ⟨(hS n).2.2.2.1, (hS n).2.2.2.2.1⟩)
    have hLim1 : Tendsto (fun m => ((p1s (φ m), (0 : MPt)), v1s (φ m))) atTop (𝓝 ((p₁_inf, x₁_inf), v₁_inf)) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hLim2 : Tendsto (fun m => ((p2s (φ m), (0 : MPt)), v2s (φ m))) atTop (𝓝 ((p₂_inf, x₂_inf), v₂_inf)) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hx1_eq : x₁_inf = 0 := tendsto_nhds_unique (continuous_snd.comp continuous_fst |>.continuousAt.tendsto.comp hLim1) tendsto_const_nhds
    have hx2_eq : x₂_inf = 0 := tendsto_nhds_unique (continuous_snd.comp continuous_fst |>.continuousAt.tendsto.comp hLim2) tendsto_const_nhds
    subst hx1_eq; subst hx2_eq
    have hp1_lim : Tendsto (fun m => p1s (φ m)) atTop (𝓝 p₁_inf) :=
      (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hLim1
    have hp2_lim : Tendsto (fun m => p2s (φ m)) atTop (𝓝 p₂_inf) :=
      (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hLim2
    have hv1_lim : Tendsto (fun m => v1s (φ m)) atTop (𝓝 v₁_inf) :=
      continuous_snd.continuousAt.tendsto.comp hLim1
    have hv2_lim : Tendsto (fun m => v2s (φ m)) atTop (𝓝 v₂_inf) :=
      continuous_snd.continuousAt.tendsto.comp hLim2
    have hInv_zero : Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hp_lim : Tendsto (fun m => ps (φ m)) atTop (𝓝 p₁_inf) := by
      rw [Metric.tendsto_nhds] at hp1_lim hInv_zero ⊢
      intro ε hε
      filter_upwards [hp1_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
      have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
        have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
      calc dist (ps (φ m)) p₁_inf ≤ dist (ps (φ m)) (p1s (φ m)) + dist (p1s (φ m)) p₁_inf := dist_triangle _ _ _
        _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.1 hm1
        _ < ε := by linarith
    have hp2_eq : p₂_inf = p₁_inf := by
      have hp_lim2 : Tendsto (fun m => ps (φ m)) atTop (𝓝 p₂_inf) := by
        rw [Metric.tendsto_nhds] at hp2_lim hInv_zero ⊢
        intro ε hε
        filter_upwards [hp2_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
        have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
          have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
        calc dist (ps (φ m)) p₂_inf ≤ dist (ps (φ m)) (p2s (φ m)) + dist (p2s (φ m)) p₂_inf := dist_triangle _ _ _
          _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.2.1 hm1
          _ < ε := by linarith
      exact tendsto_nhds_unique hp_lim2 hp_lim
    rw [hp2_eq] at hp2_lim hL2_inf
    have hp_Kc : p₁_inf ∈ K_c := hKc.isClosed.mem_of_tendsto hp1_lim (Eventually.of_forall fun m => (hS (φ m)).2.1)
    have hp_Ω₀ : p₁_inf ∈ Ω₀ := hKcSub hp_Kc
    -- Convergence of `y1s (φ m) → y₁_inf` and `y2s (φ m) → y₂_inf`.
    set y₁_inf : P9Pt := atlasCoord (O p₁_inf.1 p₁_inf.2).phiY
      ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1)) a₁
    set y₂_inf : P9Pt := atlasCoord (O p₁_inf.1 p₁_inf.2).phiY
      ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) a₂
    have hc1_lim : Tendsto (fun m => atlasCoord (O (p1s (φ m)).1 (p1s (φ m)).2).phiY
        ((O (p1s (φ m)).1 (p1s (φ m)).2).Q 0 ((O (p1s (φ m)).1 (p1s (φ m)).2).modPatch a₁).1
          ((O (p1s (φ m)).1 (p1s (φ m)).2).modPatch a₁).2 (v1s (φ m) 0, v1s (φ m) 1)) a₁) atTop (𝓝 y₁_inf) :=
      (hCenterCont a₁ p₁_inf v₁_inf hL1_inf).tendsto.comp (hp1_lim.prodMk_nhds hv1_lim)
    have hc2_lim : Tendsto (fun m => atlasCoord (O (p2s (φ m)).1 (p2s (φ m)).2).phiY
        ((O (p2s (φ m)).1 (p2s (φ m)).2).Q 0 ((O (p2s (φ m)).1 (p2s (φ m)).2).modPatch a₂).1
          ((O (p2s (φ m)).1 (p2s (φ m)).2).modPatch a₂).2 (v2s (φ m) 0, v2s (φ m) 1)) a₂) atTop (𝓝 y₂_inf) :=
      (hCenterCont a₂ p₁_inf v₂_inf hL2_inf).tendsto.comp (hp2_lim.prodMk_nhds hv2_lim)
    have hy1_lim : Tendsto (fun m => y1s (φ m)) atTop (𝓝 y₁_inf) := by
      rw [Metric.tendsto_nhds] at hc1_lim hInv_zero ⊢
      intro ε hε
      filter_upwards [hc1_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
      have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
        have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
      calc dist (y1s (φ m)) y₁_inf ≤ dist (y1s (φ m)) _ + dist _ y₁_inf := dist_triangle _ _ _
        _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.2.2.2.2.1 hm1
        _ < ε := by linarith
    have hy2_lim : Tendsto (fun m => y2s (φ m)) atTop (𝓝 y₂_inf) := by
      rw [Metric.tendsto_nhds] at hc2_lim hInv_zero ⊢
      intro ε hε
      filter_upwards [hc2_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
      have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
        have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
      calc dist (y2s (φ m)) y₂_inf ≤ dist (y2s (φ m)) _ + dist _ y₂_inf := dist_triangle _ _ _
        _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.2.2.2.2.2.1 hm1
        _ < ε := by linarith
    -- Apply relative Hausdorffness at `p₁_inf` to show `y₁_inf ∈ (O p₁_inf).OY a₁ a₂` and `phiY a₁ a₂ y₁_inf = y₂_inf`!
    have hOp_inf := F.base.fibre p₁_inf (F.param_subset (hΩ₀sub hp_Ω₀))
    have hAO_inf : IsHoloAtlas 5 (O p₁_inf.1 p₁_inf.2).UY (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY :=
      hOp_inf.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hMod_inf := F.base.locally_standard (p₁_inf, 0) (F.base.pointCore_subset (F.base.labelledCore_actual a₁ _ hL1_inf).1)
    have hIn1_inf : AtlasInChart (O p₁_inf.1 p₁_inf.2).OY
        ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1)) a₁ :=
      ((hMod_inf.2.1 a₁ (v₁_inf 0, v₁_inf 1) 1).mp (F.base.labelledCore_actual a₁ _ hL1_inf).2).2
    have hIn2_inf : AtlasInChart (O p₁_inf.1 p₁_inf.2).OY
        ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) a₂ :=
      ((hMod_inf.2.1 a₂ (v₂_inf 0, v₂_inf 1) 1).mp (F.base.labelledCore_actual a₂ _ hL2_inf).2).2
    have hOv_inf := hHaus a₁ a₂ p₁_inf v₁_inf v₂_inf hp_Ω₀ hL1_inf hL2_inf
      ⟨fun m => ps (φ m), fun m => y1s (φ m),
       fun m => ⟨(hS (φ m)).1, (hS (φ m)).2.2.2.2.2.2.2.1⟩,
       hp_lim, hy1_lim,
       by simpa only [show ∀ m, (O (ps (φ m)).1 (ps (φ m)).2).phiY a₁ a₂ (y1s (φ m)) = y2s (φ m) from
         fun m => (hS (φ m)).2.2.2.2.2.2.2.2.1] using hy2_lim⟩
    -- By `IsSkyEmbedding`, `v₁_inf` and `v₂_inf` represent the SAME sky point (`p1p1Coord = (v₂_inf 0, v₂_inf 1)`)!
    have hSame_Q : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY
        ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1))
        ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) := by
      have h1 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY
          ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1))
          (a₁, y₁_inf) := ⟨hIn1_inf, rfl⟩
      have h2 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY (a₁, y₁_inf) (a₂, y₂_inf) := hOv_inf
      have h3 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY (a₂, y₂_inf)
          ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) :=
        ⟨hAO_inf.2.2.2.2.1 _ a₂ hIn2_inf, hAO_inf.2.2.2.2.2.1 _ a₂ _ hIn2_inf⟩
      have h12 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY
          ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1))
          (a₂, y₂_inf) :=
        let ht := hAO_inf.2.2.2.2.2.2.1 _ a₁ a₂ _ h1.1 h2.1
        ⟨ht.1, ht.2.symm.trans h2.2⟩
      have h123 := hAO_inf.2.2.2.2.2.2.1 _ a₂ _ _ h12.1 (h12.2.symm ▸ h3.1)
      exact ⟨h123.1, h123.2.symm.trans (by rw [h12.2]; exact h3.2)⟩
    have hP1P1 : P1P1Same ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1)
        ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1) :=
      hOp_inf.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hSame_Q
    have hCoordEq : (![(p1p1Coord ((O p₁_inf.1 p₁_inf.2).modPatch a₁) ((O p₁_inf.1 p₁_inf.2).modPatch a₂) (v₁_inf 0, v₁_inf 1)).1,
        (p1p1Coord ((O p₁_inf.1 p₁_inf.2).modPatch a₁) ((O p₁_inf.1 p₁_inf.2).modPatch a₂) (v₁_inf 0, v₁_inf 1)).2] : H3ModQ) = v₂_inf := by
      rw [s34b1_p1p1Same_coord hP1P1]; funext l; fin_cases l <;> rfl
    -- Apply `F.base.overlap_cover` at `(p₁_inf, 0)` and contradict for large `m`!
    obtain ⟨b, hb_i, hb_j, hb_p, hb_ci, hb_cj⟩ :=
      F.base.overlap_cover a₁ a₂ (p₁_inf, 0) v₁_inf hL1_inf (hCoordEq.symm ▸ hL2_inf) (fun h => (hP1P1.1.resolve_left (fun e => h e.1)).2.1) (fun h => (hP1P1.2.resolve_left (fun e => h e.1)).2.1)
    obtain ⟨r_b, hr_b, hBuf_i, hBuf_j⟩ := (F.base.opParent b).buffers
    have hUi_inf : f1ContactToPhase y₁_inf 1 ∈ (F.base.opParent b).U_i := hBuf_i _ hb_ci (Metric.mem_ball_self hr_b)
    have hUj_inf : f1ContactToPhase y₂_inf 1 ∈ (F.base.opParent b).U_j := by
      have hEq2 : h1SymbolSkyLift (O p₁_inf.1 p₁_inf.2) 0 a₂
          (p1p1Coord ((O p₁_inf.1 p₁_inf.2).modPatch a₁) ((O p₁_inf.1 p₁_inf.2).modPatch a₂) (v₁_inf 0, v₁_inf 1), 1) =
          f1ContactToPhase y₂_inf 1 := by
        dsimp only [h1SymbolSkyLift, y₂_inf]; rw [s34b1_p1p1Same_coord hP1P1]
      exact hBuf_j _ (hEq2 ▸ hb_cj) (Metric.mem_ball_self hr_b)
    have hEv_p : ∀ᶠ m in atTop, ps (φ m) ∈ (F.base.opParent b).param :=
      hp_lim.eventually ((F.base.opParent b).param_open.mem_nhds hb_p)
    have hEv_i : ∀ᶠ m in atTop, f1ContactToPhase (y1s (φ m)) 1 ∈ (F.base.opParent b).U_i :=
      ((s34b1_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hy1_lim).eventually
        ((F.base.opParent b).U_i_open.mem_nhds hUi_inf)
    have hEv_j : ∀ᶠ m in atTop, f1ContactToPhase (y2s (φ m)) 1 ∈ (F.base.opParent b).U_j :=
      ((s34b1_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hy2_lim).eventually
        ((F.base.opParent b).U_j_open.mem_nhds hUj_inf)
    obtain ⟨m, hm_p, hm_i, hm_j⟩ := (hEv_p.and (hEv_i.and hEv_j)).exists
    exact (hS (φ m)).2.2.2.2.2.2.2.2.2.2.2 b hb_i hb_j hm_p hm_i hm_j
  choose εp hεp_pos hεp_spec using hPair
  by_cases hI : Nonempty ι
  · rcases hI with ⟨i0⟩
    let S : Finset (ι × ι) := Finset.univ
    have hSne : S.Nonempty := ⟨(i0, i0), Finset.mem_univ _⟩
    let ε_ov : ℝ := S.inf' hSne fun ab => εp ab.1 ab.2
    have hε_pos : 0 < ε_ov := (Finset.lt_inf'_iff hSne).mpr fun ab _ => hεp_pos ab.1 ab.2
    refine ⟨ε_ov, hε_pos, fun a₁ a₂ p p₁ p₂ v₁ v₂ y₁ y₂ hp hp1 hp2 hv1 hv2 hd1 hd2 hoy hphi hdy1 hdy2 => ?_⟩
    have hle : ε_ov ≤ εp a₁ a₂ := Finset.inf'_le (f := fun ab : ι × ι => εp ab.1 ab.2) (Finset.mem_univ (a₁, a₂))
    exact hεp_spec a₁ a₂ p p₁ p₂ v₁ v₂ y₁ y₂ hp hp1 hp2 hv1 hv2
      (lt_of_lt_of_le hd1 hle) (lt_of_lt_of_le hd2 hle) hoy hphi
      (lt_of_lt_of_le hdy1 hle) (lt_of_lt_of_le hdy2 hle)
  · refine ⟨1, zero_lt_one, fun a₁ => (hI ⟨a₁⟩).elim⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
