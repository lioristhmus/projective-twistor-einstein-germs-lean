module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_canonical_section_preservation_v1
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Proof solution for `T_6_2_canonical_section_preservation_v1` (Section 6.2, Track 6.2-N3)

Unconditional proof (`uses: []`) of `HasCanonicalSectionPreservation a W B`:
1. Density branch `‖σ - 1‖ ≤ 1/2` and `‖σ⁻¹‖ ≤ 2` via connectedness of `Metric.ball 0 r` and
   `‖σ² - 1‖ < 3/4` with `σ 0 = 1`.
2. Canonical tractor section identities `I = I_ε`, `Y = X₀` and scale-plane Gram determinant `-1`
   by explicit evaluation of `bundleForm (trFormMatAt metric)`.
3. Preservation of `H, I, Y` under `B.comparison` directly from `IsRayComparisonT` and
   `W.ray p ε = generationRayTupleWithFrame ...`.
4. `IsStoredCauchySection` directly from `IsLaunchAnalyticNormalization`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

private theorem csp_norm_sub_one_ne_half {z : ℂ} (h : ‖z ^ 2 - 1‖ < (3 / 4 : ℝ)) :
    ‖z - 1‖ ≠ (1 / 2 : ℝ) := by
  intro heq
  have htwo : ‖(2 : ℂ)‖ ≤ ‖z + 1‖ + ‖z - 1‖ := by
    have e : (2 : ℂ) = (z + 1) - (z - 1) := by ring
    rw [e]
    exact norm_sub_le (z + 1) (z - 1)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hplus : (3 / 2 : ℝ) ≤ ‖z + 1‖ := by linarith
  have hprod : (3 / 4 : ℝ) ≤ ‖z ^ 2 - 1‖ := by
    have e : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
    rw [e, norm_mul, heq]
    linarith
  linarith

private theorem csp_density_branch {r : ℝ} (hr : 0 < r) {σ σinv : MPt → ℂ}
    (hcont : ContinuousOn σ (Metric.ball (0 : MPt) r))
    (h0 : σ 0 = 1)
    (hinv : ∀ x ∈ Metric.ball (0 : MPt) r, σ x * σinv x = 1)
    (hsq : ∀ x ∈ Metric.ball (0 : MPt) r, ‖σ x ^ 2 - 1‖ < (3 / 4 : ℝ)) :
    ∀ x ∈ Metric.ball (0 : MPt) r, ‖σ x - 1‖ ≤ (1 / 2 : ℝ) ∧ ‖σinv x‖ ≤ 2 := by
  let A : Set MPt := {x | x ∈ Metric.ball (0 : MPt) r ∧ ‖σ x - 1‖ < (1 / 2 : ℝ)}
  let Bset : Set MPt := {x | x ∈ Metric.ball (0 : MPt) r ∧ (1 / 2 : ℝ) < ‖σ x - 1‖}
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hca : ContinuousAt (fun y => ‖σ y - 1‖) x :=
      ((hcont.continuousAt (Metric.isOpen_ball.mem_nhds hx.1)).sub continuousAt_const).norm
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.1,
      hca.preimage_mem_nhds (isOpen_Iio.mem_nhds hx.2)] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hBo : IsOpen Bset := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hca : ContinuousAt (fun y => ‖σ y - 1‖) x :=
      ((hcont.continuousAt (Metric.isOpen_ball.mem_nhds hx.1)).sub continuousAt_const).norm
    filter_upwards [Metric.isOpen_ball.mem_nhds hx.1,
      hca.preimage_mem_nhds (isOpen_Ioi.mem_nhds hx.2)] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hcov : Metric.ball (0 : MPt) r ⊆ A ∪ Bset := by
    intro x hx
    rcases lt_or_gt_of_ne (csp_norm_sub_one_ne_half (hsq x hx)) with hlt | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, hgt⟩
  have h0A : (0 : MPt) ∈ A := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    rw [h0, sub_self, norm_zero]
    norm_num
  have hlt_all : ∀ x ∈ Metric.ball (0 : MPt) r, ‖σ x - 1‖ < (1 / 2 : ℝ) := by
    intro x hx
    by_contra hnot
    have hxB : x ∈ Bset := (hcov hx).resolve_left (fun hA => hnot hA.2)
    obtain ⟨y, _, hyA, hyB⟩ := (convex_ball (0 : MPt) r).isPreconnected A Bset hAo hBo hcov
      ⟨0, Metric.mem_ball_self hr, h0A⟩ ⟨x, hx, hxB⟩
    linarith [hyA.2, hyB.2]
  intro x hx
  have hhalf : ‖σ x - 1‖ ≤ (1 / 2 : ℝ) := (hlt_all x hx).le
  refine ⟨hhalf, ?_⟩
  have hlow : (1 / 2 : ℝ) ≤ ‖σ x‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖σ x‖ ≤ ‖(1 : ℂ) - σ x‖ := norm_sub_norm_le 1 (σ x)
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hmul : ‖σ x‖ * ‖σinv x‖ = 1 := by
    rw [← norm_mul, hinv x hx, norm_one]
  nlinarith [norm_nonneg (σinv x)]

private theorem csp_trMu_single_zero : trMu (Pi.single (0 : Fin 6) (1 : ℂ)) = 0 := by
  funext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [trMu, trIdx]

private theorem csp_trMu_single_five : trMu (Pi.single (5 : Fin 6) (1 : ℂ)) = 0 := by
  funext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [trMu, trIdx]

private theorem csp_bundleForm_trVec (σ₁ ρ₁ σ₂ ρ₂ : ℂ) :
    bundleForm (trFormMatAt FixedTangent.metric) (trVec σ₁ 0 ρ₁) (trVec σ₂ 0 ρ₂) =
      σ₁ * ρ₂ + ρ₁ * σ₂ := by
  have h00 : trFormAt FixedTangent.metric (Pi.single 0 1) (Pi.single 0 1) = 0 := by
    simp [trFormAt, csp_trMu_single_zero, metricPair]
  have h05 : trFormAt FixedTangent.metric (Pi.single 0 1) (Pi.single 5 1) = 1 := by
    simp [trFormAt, csp_trMu_single_zero, csp_trMu_single_five, metricPair]
  have h50 : trFormAt FixedTangent.metric (Pi.single 5 1) (Pi.single 0 1) = 1 := by
    simp [trFormAt, csp_trMu_single_zero, csp_trMu_single_five, metricPair]
  have h55 : trFormAt FixedTangent.metric (Pi.single 5 1) (Pi.single 5 1) = 0 := by
    simp [trFormAt, csp_trMu_single_five, metricPair]
  simp only [bundleForm, dotProduct, Matrix.mulVec, Fin.sum_univ_six, trFormMatAt,
    Matrix.of_apply, trVec]
  norm_num [h00, h05, h50, h55]

/-- Unconditional proof of `T_6_2_canonical_section_preservation_v1`. -/
theorem S_6_2_canonical_section_preservation_v1_v1 : T_6_2_canonical_section_preservation_v1 := by
  intro k P a W B hW hLaunch hsq hslots p hp ε hε
  obtain ⟨⟨-, -, hNbase⟩, hbuf, -, hTcTb, -, hAnal, -, -, hpt⟩ := hLaunch
  obtain ⟨hrpos, -, -, -, -, -, -, hballC, _, -, hpar⟩ := hbuf
  have hpa : p ∈ a.base := hNbase hp
  have hεW : ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    Metric.closedBall_subset_closedBall hTcTb.le hε
  have hWray : W.ray p ε = generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε)
      (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) W.chartRadius W.timeRadius :=
    (hW.2.2.2.2.2 p hpa ε hεW).2.2.2.2.2.2.1
  obtain ⟨-, -, hchart, -, -, hsect, -, -, -, hcmp, -⟩ := hpt p hp ε hε
  have hdens_cont : ContinuousOn (fun x => B.Y p ε (.density false) x)
      (Metric.ball (0 : MPt) B.D.pointRadius) := by
    intro x hx
    have hxcore : x ∈ B.D.core (.density false) := (hballC x hx).2.1 false
    have hxpar : x ∈ B.D.parent (.density false) := (hpar (.density false)).2.2.1 hxcore
    have hA : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × MPt => B.Y v.1 v.2.1 (.density false) v.2.2)
        (p, ε, x) := hAnal (.density false) (p, ε, x) ⟨hp, hε, hxpar⟩
    exact (AnalyticAt.comp
      (g := fun v : GenerationParam k × ℂ × MPt => B.Y v.1 v.2.1 (.density false) v.2.2)
      (f := fun y : MPt => ((p, ε, y) : GenerationParam k × ℂ × MPt))
      hA (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
  have hdens_inv : ∀ x ∈ Metric.ball (0 : MPt) B.D.pointRadius,
      B.Y p ε (.density false) x * B.Y p ε (.density true) x = 1 := by
    rcases hWray_eq : W.ray p ε with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
    rcases hBray_eq : B.ray p ε with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
    rw [hWray_eq, hBray_eq] at hchart
    intro x hx
    exact (hchart.2.2 x hx).2.2.1
  have hdens_zero : B.Y p ε (.density false) 0 = 1 := by
    rcases hWray_eq : W.ray p ε with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
    rcases hBray_eq : B.ray p ε with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
    rw [hWray_eq, hBray_eq] at hchart
    exact (hchart.2.2 0 (Metric.mem_ball_self hrpos)).2.2.2.1 rfl
  refine ⟨csp_density_branch hrpos hdens_cont hdens_zero hdens_inv (hsq p hp ε hε), ?_, hsect⟩
  have hslots_p := hslots p hp ε hε
  rcases hBray_eq : B.ray p ε with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
  rcases hWray_eq : W.ray p ε with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
  rcases hCmp_eq : B.comparison p ε with ⟨ψ, V, V', f, f', Bmat⟩
  rw [hBray_eq] at hslots_p
  rw [hBray_eq, hWray_eq, hCmp_eq] at hcmp
  have hI'_eq : ∀ j z', I' j z' = trVec 1 0 (-(ε * a.label p) / 6) := by
    intro j z'
    have hEq := hWray_eq.symm.trans hWray
    exact congrArg (fun S : RayTuple K5Chart => S.2.2.2.2.2.2.2.2.1 j z') hEq
  refine ⟨?_, ?_⟩
  · intro i z hz
    obtain ⟨hH, hI, hY⟩ := hslots_p i z hz
    have hI' : I i z = trVec 1 0 (-(ε * a.label p) / 6) := hI
    have hY' : Y i z = trVec 0 0 1 := hY
    have hH' : H i z = trFormMatAt FixedTangent.metric := hH
    have gII : bundleForm (H i z) (trVec 1 0 (-(ε * a.label p) / 6))
        (trVec 1 0 (-(ε * a.label p) / 6)) = -(ε * a.label p) / 3 := by
      rw [hH', csp_bundleForm_trVec]
      ring
    have gIX : bundleForm (H i z) (trVec 1 0 (-(ε * a.label p) / 6)) (trVec 0 0 1) = 1 := by
      rw [hH', csp_bundleForm_trVec]
      ring
    have gXI : bundleForm (H i z) (trVec 0 0 1) (trVec 1 0 (-(ε * a.label p) / 6)) = 1 := by
      rw [hH', csp_bundleForm_trVec]
      ring
    have gXX : bundleForm (H i z) (trVec 0 0 1) (trVec 0 0 1) = 0 := by
      rw [hH', csp_bundleForm_trVec]
      ring
    refine ⟨hI', hY', gII, gIX, gXX, ?_⟩
    rw [gII, gXX, gIX, gXI]
    ring
  · intro i j z hz hIn
    obtain ⟨hHcmp, hdet, hIcmp, -, hYcmp⟩ :=
      hcmp.2.2.2.2.2.2.2.2.2.2.2.2.2 i j z hz hIn
    exact ⟨hHcmp, hdet, hIcmp, hI'_eq j (atlasCoord φ' (f (i, z)) j), hYcmp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
