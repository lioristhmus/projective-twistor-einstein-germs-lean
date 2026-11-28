module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an48_optics_bundle_base
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an18_clock_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an20_clock1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases

/-!
# Proof solution for `T_6_2_an48_optics_bundle_base` (Section 6.2)

Self-contained proof of `an48_optics_storedAnalytic_reduced` inlining `AN27RootAnalytic`,
`AN29FamilyOptics`, `AN29HypHitFamily`, `AN29RayFamily`, `AN29StoredOptical`, `AN31FundFamily`,
`AN31OpticsDet`, `AN31AffineStored`, and `AN48OpticsBundleBase` as `private` helpers, receiving
`T_6_2_an18_clock_family` and `T_6_2_an20_clock1` via `uses`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

private theorem ob_root_analytic (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (G : E × ℂ → ℂ) (g : E → ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G (Ω ×ˢ ball (0 : ℂ) ρ))
    (hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => G (q, s)) (g q t) t)
    (hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖g q t - 1‖ ≤ 1 / 2)
    (h0 : ∀ q ∈ Ω, ‖G (q, 0)‖ < ρ / 2)
    (τ₀ : E → ℂ) (hτ : ∀ q ∈ Ω, τ₀ q ∈ ball (0 : ℂ) ρ ∧ G (q, τ₀ q) = 0) :
    AnalyticOnNhd ℂ τ₀ Ω := by
  have hz : ∀ q ∈ Ω, (q, (0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ := fun q hq => ⟨hq, mem_ball_self hρ⟩
  have hG0 : AnalyticOnNhd ℂ (fun q => G (q, 0)) Ω := by
    intro q hq
    have hin : AnalyticAt ℂ (fun q : E => (q, (0 : ℂ))) q :=
      analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (g := G) (f := fun q : E => (q, (0 : ℂ))) (hG _ (hz q hq)) hin
  have hu : AnalyticOnNhd ℂ (fun x : E × ℂ => G x - G (x.1, 0)) (Ω ×ˢ ball (0 : ℂ) ρ) := by
    intro x hx
    have h1 : AnalyticAt ℂ (fun x : E × ℂ => G (x.1, 0)) x :=
      AnalyticAt.comp (g := fun q => G (q, 0)) (f := fun x : E × ℂ => x.1) (hG0 _ hx.1)
        analyticAt_fst
    exact (hG x hx).sub h1
  obtain ⟨T, hTa, _, hTu, _, _⟩ := hClockFam.1 hΩ hρ (fun x : E × ℂ => G x - G (x.1, 0)) g
    hu (fun q _ => sub_self _)
    (fun q hq t ht => (hd q hq t ht).sub_const (G (q, 0))) hb
  have heq : ∀ q ∈ Ω, τ₀ q = T (q, -G (q, 0)) := by
    intro q hq
    have hw : -G (q, 0) ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball_zero_iff, norm_neg]
      exact h0 q hq
    refine hTu q hq _ hw (τ₀ q) (hτ q hq).1 ?_
    show G (q, τ₀ q) - G (q, 0) = -G (q, 0)
    rw [(hτ q hq).2, zero_sub]
  intro q hq
  have hpair : AnalyticAt ℂ (fun q : E => (q, -G (q, 0))) q :=
    analyticAt_id.prod (hG0 q hq).neg
  have hmem : (q, -G (q, 0)) ∈ Ω ×ˢ ball (0 : ℂ) (ρ / 2) := by
    refine ⟨hq, ?_⟩
    rw [mem_ball_zero_iff, norm_neg]
    exact h0 q hq
  have hcomp : AnalyticAt ℂ (fun q : E => T (q, -G (q, 0))) q :=
    AnalyticAt.comp (g := T) (f := fun q : E => (q, -G (q, 0))) (hTa _ hmem) hpair
  refine hcomp.congr ?_
  filter_upwards [hΩ.mem_nhds hq] with q' hq'
  exact (heq q' hq').symm

private theorem ob_root_unique (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (G : E × ℂ → ℂ) (g : E → ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G (Ω ×ˢ ball (0 : ℂ) ρ))
    (hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => G (q, s)) (g q t) t)
    (hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖g q t - 1‖ ≤ 1 / 2)
    (h0 : ∀ q ∈ Ω, ‖G (q, 0)‖ < ρ / 2)
    (τ₀ : E → ℂ) (hτ : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, G (q, t) = 0 → τ₀ q = t) :
    AnalyticOnNhd ℂ τ₀ Ω ∧ ∀ q ∈ Ω, τ₀ q ∈ ball (0 : ℂ) ρ ∧ G (q, τ₀ q) = 0 := by
  have hz : ∀ q ∈ Ω, (q, (0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ := fun q hq => ⟨hq, mem_ball_self hρ⟩
  have hG0 : AnalyticOnNhd ℂ (fun q => G (q, 0)) Ω := by
    intro q hq
    have hin : AnalyticAt ℂ (fun q : E => (q, (0 : ℂ))) q :=
      analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (g := G) (f := fun q : E => (q, (0 : ℂ))) (hG _ (hz q hq)) hin
  have hu : AnalyticOnNhd ℂ (fun x : E × ℂ => G x - G (x.1, 0)) (Ω ×ˢ ball (0 : ℂ) ρ) := by
    intro x hx
    have h1 : AnalyticAt ℂ (fun x : E × ℂ => G (x.1, 0)) x :=
      AnalyticAt.comp (g := fun q => G (q, 0)) (f := fun x : E × ℂ => x.1) (hG0 _ hx.1)
        analyticAt_fst
    exact (hG x hx).sub h1
  obtain ⟨T, _, hT1, _, _, _⟩ := hClockFam.1 hΩ hρ (fun x : E × ℂ => G x - G (x.1, 0)) g
    hu (fun q _ => sub_self _)
    (fun q hq t ht => (hd q hq t ht).sub_const (G (q, 0))) hb
  have hroot : ∀ q ∈ Ω, τ₀ q ∈ ball (0 : ℂ) ρ ∧ G (q, τ₀ q) = 0 := by
    intro q hq
    have hw : -G (q, 0) ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball_zero_iff, norm_neg]
      exact h0 q hq
    obtain ⟨hTb, hTe⟩ := hT1 q hq _ hw
    have hTe' : G (q, T (q, -G (q, 0))) - G (q, 0) = -G (q, 0) := hTe
    have hG0' : G (q, T (q, -G (q, 0))) = 0 := by
      simpa using congrArg (· + G (q, 0)) hTe'
    rw [hτ q hq _ hTb hG0']
    exact ⟨hTb, hG0'⟩
  exact ⟨ob_root_analytic hClockFam hΩ hρ G g hG hd hb h0 τ₀ hroot, hroot⟩

private theorem ob_hitTime_family (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ ρc : ℝ} (hρ : 0 < ρ) (hρc : ρ ≤ ρc)
    (G : E × ℂ → ℂ) (g : E → ℂ → ℂ)
    (hG : AnalyticOnNhd ℂ G (Ω ×ˢ ball (0 : ℂ) ρ))
    (hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => G (q, s)) (g q t) t)
    (hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖g q t - 1‖ ≤ 1 / 2)
    (h0 : ∀ q ∈ Ω, ‖G (q, 0)‖ < ρ / 2)
    (τ₀ : E → ℂ) (hτ : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, G (q, t) = 0 → τ₀ q = t)
    (h : E × ℂ → ℂ) (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρc))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρc, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (u : E → ℂ) (hu : AnalyticOnNhd ℂ u Ω) :
    AnalyticOnNhd ℂ (fun q => u q * an20Clock1 (fun t => h (q, t)) (τ₀ q)) Ω := by
  obtain ⟨hτa, hτb⟩ := ob_root_unique hClockFam hΩ hρ G g hG hd hb h0 τ₀ hτ
  have hc := (hClockFam.2 hΩ (lt_of_lt_of_le hρ hρc) h hh hhb).1
  intro q hq
  have hpair : AnalyticAt ℂ (fun q : E => (q, τ₀ q)) q := analyticAt_id.prod (hτa q hq)
  have hmem : (q, τ₀ q) ∈ Ω ×ˢ ball (0 : ℂ) ρc :=
    ⟨hq, ball_subset_ball hρc (hτb q hq).1⟩
  have hcomp : AnalyticAt ℂ (fun q : E => an18Clock h (q, τ₀ q)) q :=
    AnalyticAt.comp (g := an18Clock h) (f := fun q : E => (q, τ₀ q)) (hc _ hmem) hpair
  exact (hu q hq).mul hcomp

private theorem ob_mul_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (A B : E → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ b c, AnalyticOnNhd ℂ (fun q => A q b c) Ω)
    (hB : ∀ b c, AnalyticOnNhd ℂ (fun q => B q b c) Ω) (b c : Fin 2) :
    AnalyticOnNhd ℂ (fun q => (A q * B q) b c) Ω := by
  intro q hq
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA b 0 q hq).mul (hB 0 c q hq)).add ((hA b 1 q hq).mul (hB 1 c q hq))

private theorem ob_diag_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (c : E → ℂ) (hc : AnalyticOnNhd ℂ c Ω) (b d : Fin 2) :
    AnalyticOnNhd ℂ (fun q => (!![(1 : ℂ), 0; 0, c q] : Matrix (Fin 2) (Fin 2) ℂ) b d) Ω := by
  revert b d
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · intro q _
    show AnalyticAt ℂ (fun _ : E => (1 : ℂ)) q
    exact analyticAt_const
  · intro q _
    show AnalyticAt ℂ (fun _ : E => (0 : ℂ)) q
    exact analyticAt_const
  · intro q _
    show AnalyticAt ℂ (fun _ : E => (0 : ℂ)) q
    exact analyticAt_const
  · intro q hq
    show AnalyticAt ℂ (fun q : E => c q) q
    exact hc q hq

private theorem ob_inv_entry {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    (A : E → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ b c, AnalyticOnNhd ℂ (fun q => A q b c) Ω)
    (hdet : ∀ q ∈ Ω, (A q).det ≠ 0) (b c : Fin 2) :
    AnalyticOnNhd ℂ (fun q => (A q)⁻¹ b c) Ω := by
  intro q hq
  have hdA : AnalyticAt ℂ (fun q => (A q).det) q := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0 q hq).mul (hA 1 1 q hq)).sub ((hA 0 1 q hq).mul (hA 1 0 q hq))
  have hinv : AnalyticAt ℂ (fun q => ((A q).det)⁻¹) q := hdA.inv (hdet q hq)
  have hadj : ∀ b c : Fin 2, AnalyticAt ℂ (fun q => (A q).adjugate b c) q := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have e : (fun q' => (A q').adjugate 0 0) = fun q' => A q' 1 1 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]
      exact hA 1 1 q hq
    · have e : (fun q' => (A q').adjugate 0 1) = fun q' => -A q' 0 1 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]
      exact (hA 0 1 q hq).neg
    · have e : (fun q' => (A q').adjugate 1 0) = fun q' => -A q' 1 0 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]
      exact (hA 1 0 q hq).neg
    · have e : (fun q' => (A q').adjugate 1 1) = fun q' => A q' 0 0 :=
        funext fun q' => by simp [Matrix.adjugate_fin_two]
      rw [e]
      exact hA 0 0 q hq
  have heq : (fun q => (A q)⁻¹ b c) = fun q => ((A q).det)⁻¹ * (A q).adjugate b c := by
    funext q'
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hinv.mul (hadj b c)

private theorem ob_root_exists_unique (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (G : E × ℂ → ℂ)
    (g : E → ℂ → ℂ) (hG : AnalyticOnNhd ℂ G (Ω ×ˢ ball (0 : ℂ) ρ))
    (hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, HasDerivAt (fun s => G (q, s)) (g q t) t)
    (hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖g q t - 1‖ ≤ 1 / 2)
    (h0 : ∀ q ∈ Ω, ‖G (q, 0)‖ < ρ / 2) (q : E) (hq : q ∈ Ω) :
    (∃ s ∈ ball (0 : ℂ) ρ, G (q, s) = 0) ∧
      ∀ e ∈ ball (0 : ℂ) ρ, ∀ t ∈ ball (0 : ℂ) ρ, G (q, e) = 0 → G (q, t) = 0 → e = t := by
  have hz : ∀ q ∈ Ω, (q, (0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ := fun q hq => ⟨hq, mem_ball_self hρ⟩
  have hG0 : AnalyticOnNhd ℂ (fun q => G (q, 0)) Ω := by
    intro q hq
    have hin : AnalyticAt ℂ (fun q : E => (q, (0 : ℂ))) q :=
      analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (g := G) (f := fun q : E => (q, (0 : ℂ))) (hG _ (hz q hq)) hin
  have hu : AnalyticOnNhd ℂ (fun x : E × ℂ => G x - G (x.1, 0)) (Ω ×ˢ ball (0 : ℂ) ρ) := by
    intro x hx
    have h1 : AnalyticAt ℂ (fun x : E × ℂ => G (x.1, 0)) x :=
      AnalyticAt.comp (g := fun q => G (q, 0)) (f := fun x : E × ℂ => x.1) (hG0 _ hx.1)
        analyticAt_fst
    exact (hG x hx).sub h1
  obtain ⟨T, _, hT1, _, _, low⟩ := hClockFam.1 hΩ hρ
    (fun x : E × ℂ => G x - G (x.1, 0)) g hu (fun q _ => sub_self _)
    (fun q hq t ht => (hd q hq t ht).sub_const (G (q, 0))) hb
  refine ⟨?_, ?_⟩
  · have hw : -G (q, 0) ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball_zero_iff, norm_neg]
      exact h0 q hq
    obtain ⟨hTb, hTe⟩ := hT1 q hq _ hw
    have hTe' : G (q, T (q, -G (q, 0))) - G (q, 0) = -G (q, 0) := hTe
    have hG0' : G (q, T (q, -G (q, 0))) = 0 := by
      simpa using congrArg (· + G (q, 0)) hTe'
    exact ⟨_, hTb, hG0'⟩
  · intro e he t ht hGe hGt
    have hl : ‖e - t‖ ≤ 2 * ‖(G (q, e) - G (q, 0)) - (G (q, t) - G (q, 0))‖ :=
      low q hq e he t ht
    rw [hGe, hGt] at hl
    have hle : ‖e - t‖ ≤ 0 := by simpa using hl
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

private theorem ob_hypHitTime_family (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ ρc : ℝ} (hρ : 0 < ρ) (hρc : ρ ≤ ρc)
    (γ : E → Point → Point → ℂ → Point) (x k : E → Point) (ν : Index)
    (hγ : AnalyticOnNhd ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν)
      (Ω ×ˢ ball (0 : ℂ) ρ))
    (hk : AnalyticOnNhd ℂ (fun q => k q ν) Ω)
    (hkb : ∀ q ∈ Ω, 1 / 50 < ‖k q ν‖)
    (hder : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => γ q (x q) (k q) s ν) t - k q ν‖ ≤ 1 / 100)
    (hx0 : ∀ q ∈ Ω, ‖γ q (x q) (k q) 0 ν‖ < ρ / 100)
    (h : E × ℂ → ℂ) (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρc))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρc, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (u : E → ℂ) (hu : AnalyticOnNhd ℂ u Ω) :
    AnalyticOnNhd ℂ (fun q => u q * an20Clock1 (fun t => h (q, t))
      (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0)) Ω := by
  have hkne : ∀ q ∈ Ω, k q ν ≠ 0 := by
    intro q hq h0
    have h1 := hkb q hq
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hG : AnalyticOnNhd ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν / k v.1 ν)
      (Ω ×ˢ ball (0 : ℂ) ρ) := by
    intro v hv
    have hkv : AnalyticAt ℂ (fun v : E × ℂ => k v.1 ν) v :=
      AnalyticAt.comp (g := fun q => k q ν) (f := fun v : E × ℂ => v.1) (hk _ hv.1) analyticAt_fst
    exact (hγ v hv).div hkv (hkne _ hv.1)
  have hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      HasDerivAt (fun s => γ q (x q) (k q) s ν / k q ν)
        (deriv (fun s => γ q (x q) (k q) s ν) t / k q ν) t := by
    intro q hq t ht
    have ha : AnalyticAt ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν) (q, t) :=
      hγ _ ⟨hq, ht⟩
    have hin : AnalyticAt ℂ (fun s : ℂ => (q, s)) t := analyticAt_const.prod analyticAt_id
    have hdiff : DifferentiableAt ℂ (fun s => γ q (x q) (k q) s ν) t :=
      (AnalyticAt.comp (g := fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν)
        (f := fun s : ℂ => (q, s)) ha hin).differentiableAt
    exact hdiff.hasDerivAt.div_const (k q ν)
  have hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => γ q (x q) (k q) s ν) t / k q ν - 1‖ ≤ 1 / 2 := by
    intro q hq t ht
    have hk0 := hkne q hq
    have hpos : 0 < ‖k q ν‖ := norm_pos_iff.mpr hk0
    rw [div_sub_one hk0, norm_div, div_le_iff₀ hpos]
    linarith [hder q hq t ht, hkb q hq]
  have h0 : ∀ q ∈ Ω, ‖γ q (x q) (k q) 0 ν / k q ν‖ < ρ / 2 := by
    intro q hq
    have hk0 := hkne q hq
    have hpos : 0 < ‖k q ν‖ := norm_pos_iff.mpr hk0
    rw [norm_div, div_lt_iff₀ hpos]
    nlinarith [hx0 q hq, hkb q hq, mul_pos hρ (sub_pos.mpr (hkb q hq))]
  refine ob_hitTime_family hClockFam hΩ hρ hρc
    (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν / k v.1 ν)
    (fun q t => deriv (fun s => γ q (x q) (k q) s ν) t / k q ν) hG hd hb h0
    (fun q => Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0)
    ?_ h hh hhb u hu
  intro q hq t ht hGt
  obtain ⟨⟨s, hs, hGs⟩, uniq⟩ := ob_root_exists_unique hClockFam hΩ hρ
    (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν / k v.1 ν)
    (fun q t => deriv (fun s => γ q (x q) (k q) s ν) t / k q ν) hG hd hb h0 q hq
  have hs0 : γ q (x q) (k q) s ν = 0 := (div_eq_zero_iff.mp hGs).resolve_right (hkne q hq)
  have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0 := ⟨s, hs, hs0⟩
  obtain ⟨he1, he2⟩ := Classical.epsilon_spec hex
  refine uniq _ he1 t ht ?_ hGt
  show γ q (x q) (k q) (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      γ q (x q) (k q) s ν = 0) ν / k q ν = 0
  rw [he2, zero_div]

private theorem ob_clockInv_family (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (q, t) - 1‖ ≤ 1 / 2) :
    ∃ T : E × ℂ → ℂ, AnalyticOnNhd ℂ T (Ω ×ˢ ball (0 : ℂ) (ρ / 2)) ∧
      ∀ q ∈ Ω, ∀ w ∈ ball (0 : ℂ) (ρ / 2),
        an20ClockInv1 (fun t => h (q, t)) ρ w = T (q, w) ∧ T (q, w) ∈ ball (0 : ℂ) ρ := by
  obtain ⟨_, _, _, _, T, hTan, hT1, hTuniq, _, _⟩ := hClockFam.2 hΩ hρ h hh hhb
  refine ⟨T, hTan, fun q hq w hw => ⟨?_, (hT1 q hq w hw).1⟩⟩
  have hex : ∃ t ∈ ball (0 : ℂ) ρ, an20Clock1 (fun t => h (q, t)) t = w :=
    ⟨T (q, w), (hT1 q hq w hw).1, (hT1 q hq w hw).2⟩
  unfold an20ClockInv1
  split
  · rename_i h'
    exact hTuniq q hq w hw _ h'.choose_spec.1 h'.choose_spec.2
  · rename_i h'
    exact absurd hex h'

private theorem ob_optical_storedAnalytic {k : ℕ} {N : Set (GenerationParam k)}
    {D : GenerationDomains}
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt)
    (τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (inv : Bool)
    (a b : Fin 2) (Ω : Set (GenerationParam k × ℂ × P9Pt))
    (hsub : N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.optical i j inv a b)) ⊆ Ω)
    (hF : ∀ a' b', AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      Fm q.1 q.2.1 i j q.2.2 (τ q.1 q.2.1 i j q.2.2) a' b') Ω)
    (hc : AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      ((cu q.1 q.2.1 i j q.2.2 : ℂˣ) : ℂ)) Ω)
    (hdet : ∀ q ∈ Ω,
      (an17OpticalMatrix (τ q.1 q.2.1) (Fm q.1 q.2.1) (cu q.1 q.2.1) i j q.2.2).det ≠ 0) :
    StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε))
      (.optical i j inv a b) := by
  have hM : ∀ a' b', AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      an17OpticalMatrix (τ q.1 q.2.1) (Fm q.1 q.2.1) (cu q.1 q.2.1) i j q.2.2 a' b') Ω :=
    ob_mul_entry
      (fun q : GenerationParam k × ℂ × P9Pt =>
        !![(1 : ℂ), 0; 0, ((cu q.1 q.2.1 i j q.2.2 : ℂˣ) : ℂ)])
      (fun q => Fm q.1 q.2.1 i j q.2.2 (τ q.1 q.2.1 i j q.2.2))
      (ob_diag_entry _ hc) hF
  cases inv
  · exact (hM a b).mono hsub
  · exact (ob_inv_entry _ hM hdet a b).mono hsub

private def obRaySet {E : Type} (Ω : Set E) (a : E → ℂ) (ρ : ℝ) : Set (E × ℂ) :=
  {v | v.1 ∈ Ω ∧ v.2 / a v.1 ∈ ball (0 : ℂ) (ρ / 2)}

private theorem ob_mem_raySet {E : Type} {Ω : Set E} {a : E → ℂ} {ρ : ℝ} {v : E × ℂ} :
    v ∈ obRaySet Ω a ρ ↔ v.1 ∈ Ω ∧ v.2 / a v.1 ∈ ball (0 : ℂ) (ρ / 2) :=
  Iff.rfl

private theorem ob_mem_raySet_zero {E : Type} {Ω : Set E} {a : E → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {q : E} (hq : q ∈ Ω) : (q, (0 : ℂ)) ∈ obRaySet Ω a ρ := by
  refine ob_mem_raySet.mpr ⟨hq, ?_⟩
  show (0 : ℂ) / a q ∈ ball (0 : ℂ) (ρ / 2)
  rw [zero_div]
  exact mem_ball_self (by linarith)

private theorem ob_raySet_isOpen {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (ρ : ℝ) (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω)
    (hane : ∀ q ∈ Ω, a q ≠ 0) : IsOpen (obRaySet Ω a ρ) := by
  have hcont : ContinuousOn (fun v : E × ℂ => v.2 / a v.1) (Ω ×ˢ (Set.univ : Set ℂ)) :=
    ContinuousOn.div continuousOn_snd
      (ha.continuousOn.comp continuousOn_fst (fun v hv => hv.1)) (fun v hv => hane _ hv.1)
  have e : obRaySet Ω a ρ =
      Ω ×ˢ (Set.univ : Set ℂ) ∩ (fun v : E × ℂ => v.2 / a v.1) ⁻¹' ball (0 : ℂ) (ρ / 2) :=
    Set.ext fun v => ⟨fun h => ⟨⟨(ob_mem_raySet.mp h).1, Set.mem_univ _⟩,
      (ob_mem_raySet.mp h).2⟩, fun h => ob_mem_raySet.mpr ⟨h.1.1, h.2⟩⟩
  rw [e]
  exact hcont.isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_ball

private theorem ob_ray_family_ne (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (Φ : E × ℂ → ℂ)
    (hΦ : AnalyticOnNhd ℂ Φ (Ω ×ˢ ball (0 : ℂ) ρ)) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω) (hane : ∀ q ∈ Ω, a q ≠ 0) :
    AnalyticOnNhd ℂ (fun v : E × ℂ => an20ClockInv1 (fun t => h (v.1, t)) ρ (v.2 / a v.1))
      (obRaySet Ω a ρ) ∧
    AnalyticOnNhd ℂ
      (fun v : E × ℂ => Φ (v.1, an20ClockInv1 (fun t => h (v.1, t)) ρ (v.2 / a v.1)))
      (obRaySet Ω a ρ) ∧
    ∀ v ∈ obRaySet Ω a ρ,
      an20ClockInv1 (fun t => h (v.1, t)) ρ (v.2 / a v.1) ∈ ball (0 : ℂ) ρ := by
  obtain ⟨T, hTan, hT⟩ := ob_clockInv_family hClockFam hΩ hρ h hh hhb
  have hS := ob_raySet_isOpen hΩ ρ a ha hane
  have hTv : ∀ v ∈ obRaySet Ω a ρ, AnalyticAt ℂ (fun v : E × ℂ => T (v.1, v.2 / a v.1)) v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := ob_mem_raySet.mp hv
    have hwA : AnalyticAt ℂ (fun v : E × ℂ => v.2 / a v.1) v :=
      analyticAt_snd.div
        (AnalyticAt.comp (g := a) (f := fun v : E × ℂ => v.1) (ha _ hv1) analyticAt_fst)
        (hane _ hv1)
    exact AnalyticAt.comp (g := T) (f := fun v : E × ℂ => (v.1, v.2 / a v.1))
      (hTan _ ⟨hv1, hv2⟩) (analyticAt_fst.prod hwA)
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · refine (hTv v hv).congr ?_
    filter_upwards [hS.mem_nhds hv] with v' hv'
    obtain ⟨hv1, hv2⟩ := ob_mem_raySet.mp hv'
    exact (hT v'.1 hv1 (v'.2 / a v'.1) hv2).1.symm
  · obtain ⟨hv1, hv2⟩ := ob_mem_raySet.mp hv
    have hTb : T (v.1, v.2 / a v.1) ∈ ball (0 : ℂ) ρ := (hT v.1 hv1 (v.2 / a v.1) hv2).2
    have hΦv : AnalyticAt ℂ (fun v : E × ℂ => Φ (v.1, T (v.1, v.2 / a v.1))) v :=
      AnalyticAt.comp (g := Φ) (f := fun v : E × ℂ => (v.1, T (v.1, v.2 / a v.1)))
        (hΦ _ ⟨hv1, hTb⟩) (analyticAt_fst.prod (hTv v hv))
    refine hΦv.congr ?_
    filter_upwards [hS.mem_nhds hv] with v' hv'
    obtain ⟨hw1, hw2⟩ := ob_mem_raySet.mp hv'
    rw [(hT v'.1 hw1 (v'.2 / a v'.1) hw2).1]
  · obtain ⟨hv1, hv2⟩ := ob_mem_raySet.mp hv
    rw [(hT v.1 hv1 (v.2 / a v.1) hv2).1]
    exact (hT v.1 hv1 (v.2 / a v.1) hv2).2

private theorem ob_graph_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {S : Set (E × ℂ)} (F : E × ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F S) (τ : E → ℂ) (hτ : AnalyticOnNhd ℂ τ Ω)
    (hτS : ∀ q ∈ Ω, (q, τ q) ∈ S) :
    AnalyticOnNhd ℂ (fun q => F (q, τ q)) Ω ∧
      AnalyticOnNhd ℂ (fun q => deriv (fun s => F (q, s)) (τ q)) Ω := by
  have hpair : ∀ q ∈ Ω, AnalyticAt ℂ (fun q : E => (q, τ q)) q :=
    fun q hq => analyticAt_id.prod (hτ q hq)
  have hder : ∀ q ∈ Ω, deriv (fun s => F (q, s)) (τ q) =
      fderiv ℂ F (q, τ q) ((0 : E), (1 : ℂ)) := by
    intro q hq
    have hFd : HasFDerivAt F (fderiv ℂ F (q, τ q)) (q, τ q) :=
      (hF _ (hτS q hq)).differentiableAt.hasFDerivAt
    have hi : HasFDerivAt (fun s : ℂ => (q, s)) (ContinuousLinearMap.inr ℂ E ℂ) (τ q) :=
      hasFDerivAt_prodMk_right q (τ q)
    have hc : HasDerivAt (fun s => F (q, s))
        (((fderiv ℂ F (q, τ q)).comp (ContinuousLinearMap.inr ℂ E ℂ)) 1) (τ q) :=
      (HasFDerivAt.comp (f := fun s : ℂ => (q, s)) (τ q) hFd hi).hasDerivAt
    rw [hc.deriv]
    simp
  refine ⟨fun q hq => AnalyticAt.comp (g := F) (f := fun q : E => (q, τ q)) (hF _ (hτS q hq))
    (hpair q hq), ?_⟩
  intro q hq
  have hfd : AnalyticAt ℂ (fderiv ℂ F) (q, τ q) := hF.fderiv _ (hτS q hq)
  have h2 : AnalyticAt ℂ (fun q : E => fderiv ℂ F (q, τ q)) q :=
    AnalyticAt.comp (g := fderiv ℂ F) (f := fun q : E => (q, τ q)) hfd (hpair q hq)
  have h3 : AnalyticAt ℂ
      (fun q : E => (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))) (fderiv ℂ F (q, τ q))) q :=
    AnalyticAt.comp
      (g := ⇑(ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))))
      (f := fun q : E => fderiv ℂ F (q, τ q))
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _) h2
  have h4 : AnalyticAt ℂ (fun q : E => fderiv ℂ F (q, τ q) ((0 : E), (1 : ℂ))) q := by
    simpa using h3
  refine h4.congr ?_
  filter_upwards [hΩ.mem_nhds hq] with q' hq'
  exact (hder q' hq').symm

private theorem ob_rayJet_family_ne (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (Φ : E × ℂ → ℂ)
    (hΦ : AnalyticOnNhd ℂ Φ (Ω ×ˢ ball (0 : ℂ) ρ)) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω) (hane : ∀ q ∈ Ω, a q ≠ 0) (b : Fin 2) :
    AnalyticOnNhd ℂ (fun q => opticalCauchyJet
      (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (s / a q))) 0 b) Ω := by
  obtain ⟨-, hΦI, -⟩ := ob_ray_family_ne hClockFam hΩ hρ Φ hΦ h hh hhb a ha hane
  obtain ⟨hv, hd⟩ := ob_graph_family hΩ _ hΦI (fun _ => (0 : ℂ))
    (fun _ _ => analyticAt_const) (fun q hq => ob_mem_raySet_zero hρ hq)
  revert b
  exact Fin.forall_fin_two.mpr ⟨hv, hd⟩

private theorem ob_fund_family (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (Φ : E × ℂ → ℂ)
    (hΦ : AnalyticOnNhd ℂ Φ (Ω ×ˢ ball (0 : ℂ) ρ)) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (hΦh : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, h (q, t) = Φ (q, t) ^ 2)
    (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω) (hane : ∀ q ∈ Ω, a q ≠ 0)
    (τ : E → ℂ) (hτ : AnalyticOnNhd ℂ τ Ω)
    (hτb : ∀ q ∈ Ω, τ q / a q ∈ ball (0 : ℂ) (ρ / 2)) (r c : Fin 2) :
    AnalyticOnNhd ℂ (fun q => an21Fund
      (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (s / a q)))
      (fun s => an20ClockInv1 (fun t => h (q, t)) ρ (s / a q)) (a q) (τ q) r c) Ω := by
  obtain ⟨hI, hΦI, hIb⟩ := ob_ray_family_ne hClockFam hΩ hρ Φ hΦ h hh hhb a ha hane
  have hS0 : ∀ q ∈ Ω, (q, (0 : ℂ)) ∈ obRaySet Ω a ρ := fun q hq => ob_mem_raySet_zero hρ hq
  have hSτ : ∀ q ∈ Ω, (q, τ q) ∈ obRaySet Ω a ρ :=
    fun q hq => ob_mem_raySet.mpr ⟨hq, hτb q hq⟩
  have hv0 : AnalyticOnNhd ℂ
      (fun q => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (0 / a q))) Ω :=
    (ob_graph_family hΩ _ hΦI (fun _ => (0 : ℂ)) (fun _ _ => analyticAt_const) hS0).1
  have hd0 : AnalyticOnNhd ℂ
      (fun q => deriv (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (s / a q))) 0) Ω :=
    (ob_graph_family hΩ _ hΦI (fun _ => (0 : ℂ)) (fun _ _ => analyticAt_const) hS0).2
  have hne0 : ∀ q ∈ Ω, Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (0 / a q)) ≠ 0 := by
    intro q hq h0
    have hb' : an20ClockInv1 (fun t => h (q, t)) ρ (0 / a q) ∈ ball (0 : ℂ) ρ :=
      hIb (q, 0) (hS0 q hq)
    have e := hΦh q hq _ hb'
    rw [h0] at e
    have hb2 := hhb q hq _ hb'
    rw [e] at hb2
    norm_num at hb2
  have key : ∀ A B : E → ℂ, AnalyticOnNhd ℂ A Ω → AnalyticOnNhd ℂ B Ω →
      AnalyticOnNhd ℂ (fun q => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (τ q / a q)) *
        (A q + B q * an20ClockInv1 (fun t => h (q, t)) ρ (τ q / a q))) Ω ∧
      AnalyticOnNhd ℂ (fun q => deriv (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ
        (s / a q)) * (A q + B q * an20ClockInv1 (fun t => h (q, t)) ρ (s / a q))) (τ q)) Ω := by
    intro A B hA hB
    have hG : AnalyticOnNhd ℂ (fun v : E × ℂ =>
        Φ (v.1, an20ClockInv1 (fun t => h (v.1, t)) ρ (v.2 / a v.1)) *
          (A v.1 + B v.1 * an20ClockInv1 (fun t => h (v.1, t)) ρ (v.2 / a v.1)))
        (obRaySet Ω a ρ) := by
      intro v hv
      have hv1 : v.1 ∈ Ω := (ob_mem_raySet.mp hv).1
      have hAv : AnalyticAt ℂ (fun v : E × ℂ => A v.1) v :=
        AnalyticAt.comp (g := A) (f := fun v : E × ℂ => v.1) (hA _ hv1) analyticAt_fst
      have hBv : AnalyticAt ℂ (fun v : E × ℂ => B v.1) v :=
        AnalyticAt.comp (g := B) (f := fun v : E × ℂ => v.1) (hB _ hv1) analyticAt_fst
      exact (hΦI v hv).mul (hAv.add (hBv.mul (hI v hv)))
    exact ob_graph_family hΩ _ hG τ hτ hSτ
  have hA0 : AnalyticOnNhd ℂ
      (fun q => (Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (0 / a q)))⁻¹) Ω :=
    fun q hq => (hv0 q hq).inv (hne0 q hq)
  have hB0 : AnalyticOnNhd ℂ (fun q => -(a q *
      deriv (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (s / a q))) 0)) Ω :=
    fun q hq => ((ha q hq).mul (hd0 q hq)).neg
  have hA1 : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) Ω := fun _ _ => analyticAt_const
  have hB1 : AnalyticOnNhd ℂ
      (fun q => a q * Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ (0 / a q))) Ω :=
    fun q hq => (ha q hq).mul (hv0 q hq)
  obtain ⟨k0v, k0d⟩ := key _ _ hA0 hB0
  obtain ⟨k1v, k1d⟩ := key _ _ hA1 hB1
  revert r c
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · exact k0v
  · exact k1v
  · exact k0d
  · exact k1d

private theorem ob_hypRoot_mem (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (γ : E → Point → Point → ℂ → Point) (x k : E → Point) (ν : Index)
    (hγ : AnalyticOnNhd ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν)
      (Ω ×ˢ ball (0 : ℂ) ρ))
    (hk : AnalyticOnNhd ℂ (fun q => k q ν) Ω)
    (hkb : ∀ q ∈ Ω, 1 / 50 < ‖k q ν‖)
    (hder : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => γ q (x q) (k q) s ν) t - k q ν‖ ≤ 1 / 100)
    (hx0 : ∀ q ∈ Ω, ‖γ q (x q) (k q) 0 ν‖ < ρ / 100) (q : E) (hq : q ∈ Ω) :
    Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0) ∈
      ball (0 : ℂ) ρ := by
  have hkne : ∀ q ∈ Ω, k q ν ≠ 0 := by
    intro q hq h0
    have h1 := hkb q hq
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hG : AnalyticOnNhd ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν / k v.1 ν)
      (Ω ×ˢ ball (0 : ℂ) ρ) := by
    intro v hv
    have hkv : AnalyticAt ℂ (fun v : E × ℂ => k v.1 ν) v :=
      AnalyticAt.comp (g := fun q => k q ν) (f := fun v : E × ℂ => v.1) (hk _ hv.1) analyticAt_fst
    exact (hγ v hv).div hkv (hkne _ hv.1)
  have hd : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      HasDerivAt (fun s => γ q (x q) (k q) s ν / k q ν)
        (deriv (fun s => γ q (x q) (k q) s ν) t / k q ν) t := by
    intro q hq t ht
    have ha : AnalyticAt ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν) (q, t) :=
      hγ _ ⟨hq, ht⟩
    have hin : AnalyticAt ℂ (fun s : ℂ => (q, s)) t := analyticAt_const.prod analyticAt_id
    have hdiff : DifferentiableAt ℂ (fun s => γ q (x q) (k q) s ν) t :=
      (AnalyticAt.comp (g := fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν)
        (f := fun s : ℂ => (q, s)) ha hin).differentiableAt
    exact hdiff.hasDerivAt.div_const (k q ν)
  have hb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => γ q (x q) (k q) s ν) t / k q ν - 1‖ ≤ 1 / 2 := by
    intro q hq t ht
    have hk0 := hkne q hq
    have hpos : 0 < ‖k q ν‖ := norm_pos_iff.mpr hk0
    rw [div_sub_one hk0, norm_div, div_le_iff₀ hpos]
    linarith [hder q hq t ht, hkb q hq]
  have h0 : ∀ q ∈ Ω, ‖γ q (x q) (k q) 0 ν / k q ν‖ < ρ / 2 := by
    intro q hq
    have hk0 := hkne q hq
    have hpos : 0 < ‖k q ν‖ := norm_pos_iff.mpr hk0
    rw [norm_div, div_lt_iff₀ hpos]
    nlinarith [hx0 q hq, hkb q hq, mul_pos hρ (sub_pos.mpr (hkb q hq))]
  obtain ⟨⟨s, hs, hGs⟩, -⟩ := ob_root_exists_unique hClockFam hΩ hρ
    (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν / k v.1 ν)
    (fun q t => deriv (fun s => γ q (x q) (k q) s ν) t / k q ν) hG hd hb h0 q hq
  have hs0 : γ q (x q) (k q) s ν = 0 := (div_eq_zero_iff.mp hGs).resolve_right (hkne q hq)
  have hex : ∃ s : ℂ, s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0 := ⟨s, hs, hs0⟩
  exact (Classical.epsilon_spec hex).1

private theorem ob_hypFund_family (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ ρX : ℝ} (hρ : 0 < ρ) (hρX : 3 * ρ ≤ ρX)
    (γ : E → Point → Point → ℂ → Point) (x k : E → Point) (ν : Index)
    (hγ : AnalyticOnNhd ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν)
      (Ω ×ˢ ball (0 : ℂ) ρ))
    (hk : AnalyticOnNhd ℂ (fun q => k q ν) Ω)
    (hkb : ∀ q ∈ Ω, 1 / 50 < ‖k q ν‖)
    (hder : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => γ q (x q) (k q) s ν) t - k q ν‖ ≤ 1 / 100)
    (hx0 : ∀ q ∈ Ω, ‖γ q (x q) (k q) 0 ν‖ < ρ / 100)
    (Φ : E × ℂ → ℂ) (hΦ : AnalyticOnNhd ℂ Φ (Ω ×ˢ ball (0 : ℂ) ρX)) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρX))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρX, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (hΦh : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρX, h (q, t) = Φ (q, t) ^ 2)
    (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω) (hane : ∀ q ∈ Ω, a q ≠ 0) (r c : Fin 2) :
    AnalyticOnNhd ℂ (fun q => an21Fund
      (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρX (s / a q)))
      (fun s => an20ClockInv1 (fun t => h (q, t)) ρX (s / a q)) (a q)
      (a q * an20Clock1 (fun t => h (q, t))
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0)) r c) Ω := by
  have hρX0 : 0 < ρX := by linarith
  have hτ := ob_hypHitTime_family hClockFam hΩ hρ (by linarith : ρ ≤ ρX) γ x k ν hγ hk hkb
    hder hx0 h hh hhb a ha
  refine ob_fund_family hClockFam hΩ hρX0 Φ hΦ h hh hhb hΦh a ha hane _ hτ ?_ r c
  intro q hq
  have hm := ob_hypRoot_mem hClockFam hΩ hρ γ x k ν hγ hk hkb hder hx0 q hq
  have hmX : Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0) ∈
      ball (0 : ℂ) ρX := ball_subset_ball (by linarith) hm
  obtain ⟨-, -, -, hc32, -⟩ := hClockFam.2 hΩ hρX0 h hh hhb
  have hbound : ‖an20Clock1 (fun t => h (q, t))
      (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0)‖ ≤
      3 / 2 * ‖Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
        γ q (x q) (k q) s ν = 0)‖ := hc32 q hq _ hmX
  have hlt : ‖Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧
      γ q (x q) (k q) s ν = 0)‖ < ρ := mem_ball_zero_iff.mp hm
  show a q * an20Clock1 (fun t => h (q, t))
      (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0) / a q ∈
    ball (0 : ℂ) (ρX / 2)
  rw [mul_div_cancel_left₀ _ (hane q hq), mem_ball_zero_iff]
  linarith

private theorem ob_fund_det (σX time : ℂ → ℂ) {m s : ℂ} (hσd : DifferentiableAt ℂ σX s)
    (ht : HasDerivAt time ((m * σX s ^ 2)⁻¹) s) (hm : m ≠ 0) (hσ0 : σX 0 ≠ 0)
    (hσs : σX s ≠ 0) : (an21Fund σX time m s).det = 1 := by
  have hy : ∀ a b : ℂ, HasDerivAt (an21FundY σX time a b)
      (deriv σX s * (a + b * time s) + σX s * (0 + b * (m * σX s ^ 2)⁻¹)) s :=
    fun a b => hσd.hasDerivAt.mul ((hasDerivAt_const s a).add (ht.const_mul b))
  have e : (an21Fund σX time m s).det =
      an21FundY σX time (σX 0)⁻¹ (-(m * deriv σX 0)) s *
        deriv (an21FundY σX time 0 (m * σX 0)) s -
      an21FundY σX time 0 (m * σX 0) s *
        deriv (an21FundY σX time (σX 0)⁻¹ (-(m * deriv σX 0))) s := by
    rw [Matrix.det_fin_two]
    rfl
  rw [e, (hy _ _).deriv, (hy _ _).deriv]
  simp only [an21FundY]
  have hK : (m * σX s ^ 2)⁻¹ * (m * σX s ^ 2) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero hm (pow_ne_zero 2 hσs))
  have hA : (σX 0)⁻¹ * σX 0 = 1 := inv_mul_cancel₀ hσ0
  linear_combination (σX s ^ 2 * m * (m * σX s ^ 2)⁻¹) * hA + hK

private theorem ob_time_hasDeriv (hClock1 : T_6_2_an20_clock1) {f : ℂ → ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) ρ))
    (hb : ∀ t ∈ ball (0 : ℂ) ρ, ‖f t - 1‖ ≤ 1 / 2) {a s : ℂ}
    (hs : s / a ∈ ball (0 : ℂ) (ρ / 2)) :
    HasDerivAt (fun s => an20ClockInv1 f ρ (s / a))
      ((a * f (an20ClockInv1 f ρ (s / a)))⁻¹) s := by
  obtain ⟨-, hd, -, hInvA, hInv, -⟩ := hClock1 hρ hf hb
  have hI : HasDerivAt (an20ClockInv1 f ρ) (deriv (an20ClockInv1 f ρ) (s / a)) (s / a) :=
    (hInvA _ hs).differentiableAt.hasDerivAt
  have hC : HasDerivAt (an20Clock1 f) (f (an20ClockInv1 f ρ (s / a)))
      (an20ClockInv1 f ρ (s / a)) := hd _ (hInv _ hs).1
  have hcomp : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w))
      (f (an20ClockInv1 f ρ (s / a)) * deriv (an20ClockInv1 f ρ) (s / a)) (s / a) :=
    hC.comp (s / a) hI
  have hid : HasDerivAt (fun w => an20Clock1 f (an20ClockInv1 f ρ w)) 1 (s / a) := by
    refine (hasDerivAt_id (s / a)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hs] with w hw
    exact (hInv w hw).2
  have huniq := hcomp.unique hid
  have hdiv : HasDerivAt (fun s : ℂ => s / a) a⁻¹ s := by
    simpa using (hasDerivAt_id s).div_const a
  have hall : HasDerivAt (fun s => an20ClockInv1 f ρ (s / a))
      (deriv (an20ClockInv1 f ρ) (s / a) * a⁻¹) s :=
    HasDerivAt.comp (h₂ := an20ClockInv1 f ρ) (h := fun s : ℂ => s / a) s hI hdiv
  rw [eq_inv_of_mul_eq_one_right huniq] at hall
  rw [mul_inv, mul_comm a⁻¹]
  exact hall

private theorem ob_rayDensity_ne (hClockFam : T_6_2_an18_clock_family)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ : ℝ} (hρ : 0 < ρ) (Φ : E × ℂ → ℂ) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρ))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (hΦh : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ, h (q, t) = Φ (q, t) ^ 2) (q : E) (hq : q ∈ Ω)
    (w : ℂ) (hw : w ∈ ball (0 : ℂ) (ρ / 2)) :
    Φ (q, an20ClockInv1 (fun t => h (q, t)) ρ w) ≠ 0 ∧
      an20ClockInv1 (fun t => h (q, t)) ρ w ∈ ball (0 : ℂ) ρ := by
  obtain ⟨T, -, hT⟩ := ob_clockInv_family hClockFam hΩ hρ h hh hhb
  have hmem : an20ClockInv1 (fun t => h (q, t)) ρ w ∈ ball (0 : ℂ) ρ := by
    rw [(hT q hq w hw).1]
    exact (hT q hq w hw).2
  refine ⟨fun h0 => ?_, hmem⟩
  have e := hΦh q hq _ hmem
  rw [h0] at e
  have hb2 := hhb q hq _ hmem
  rw [e] at hb2
  norm_num at hb2

private theorem ob_hypFund_det (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {ρ ρX : ℝ} (hρ : 0 < ρ) (hρX : 3 * ρ ≤ ρX)
    (γ : E → Point → Point → ℂ → Point) (x k : E → Point) (ν : Index)
    (hγ : AnalyticOnNhd ℂ (fun v : E × ℂ => γ v.1 (x v.1) (k v.1) v.2 ν)
      (Ω ×ˢ ball (0 : ℂ) ρ))
    (hk : AnalyticOnNhd ℂ (fun q => k q ν) Ω)
    (hkb : ∀ q ∈ Ω, 1 / 50 < ‖k q ν‖)
    (hder : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => γ q (x q) (k q) s ν) t - k q ν‖ ≤ 1 / 100)
    (hx0 : ∀ q ∈ Ω, ‖γ q (x q) (k q) 0 ν‖ < ρ / 100)
    (Φ : E × ℂ → ℂ) (hΦ : AnalyticOnNhd ℂ Φ (Ω ×ˢ ball (0 : ℂ) ρX)) (h : E × ℂ → ℂ)
    (hh : DifferentiableOn ℂ h (Ω ×ˢ ball (0 : ℂ) ρX))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρX, ‖h (q, t) - 1‖ ≤ 1 / 2)
    (hΦh : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρX, h (q, t) = Φ (q, t) ^ 2)
    (a : E → ℂ) (ha : AnalyticOnNhd ℂ a Ω) (hane : ∀ q ∈ Ω, a q ≠ 0) (q : E) (hq : q ∈ Ω) :
    (an21Fund (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρX (s / a q)))
      (fun s => an20ClockInv1 (fun t => h (q, t)) ρX (s / a q)) (a q)
      (a q * an20Clock1 (fun t => h (q, t))
        (Classical.epsilon fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0))).det =
      1 := by
  have hρX0 : 0 < ρX := by linarith
  have hm := ob_hypRoot_mem hClockFam hΩ hρ γ x k ν hγ hk hkb hder hx0 q hq
  generalize Classical.epsilon (fun s : ℂ => s ∈ ball (0 : ℂ) ρ ∧ γ q (x q) (k q) s ν = 0) = t0
    at hm ⊢
  have hmX : t0 ∈ ball (0 : ℂ) ρX := ball_subset_ball (by linarith) hm
  obtain ⟨-, -, -, hc32, -⟩ := hClockFam.2 hΩ hρX0 h hh hhb
  have hbound : ‖an20Clock1 (fun t => h (q, t)) t0‖ ≤ 3 / 2 * ‖t0‖ := hc32 q hq t0 hmX
  have hlt : ‖t0‖ < ρ := mem_ball_zero_iff.mp hm
  have hs : a q * an20Clock1 (fun t => h (q, t)) t0 / a q ∈ ball (0 : ℂ) (ρX / 2) := by
    rw [mul_div_cancel_left₀ _ (hane q hq), mem_ball_zero_iff]
    linarith
  have hfq : DifferentiableOn ℂ (fun t => h (q, t)) (ball (0 : ℂ) ρX) := by
    intro t ht
    have hd : DifferentiableAt ℂ h (q, t) :=
      (hh (q, t) ⟨hq, ht⟩).differentiableAt ((hΩ.prod isOpen_ball).mem_nhds ⟨hq, ht⟩)
    exact (DifferentiableAt.comp (f := fun s : ℂ => (q, s)) t hd
      (hasFDerivAt_prodMk_right q t).differentiableAt).differentiableWithinAt
  have hT : HasDerivAt (fun s => an20ClockInv1 (fun t => h (q, t)) ρX (s / a q))
      ((a q * h (q, an20ClockInv1 (fun t => h (q, t)) ρX
        (a q * an20Clock1 (fun t => h (q, t)) t0 / a q)))⁻¹)
      (a q * an20Clock1 (fun t => h (q, t)) t0) :=
    ob_time_hasDeriv hClock1 hρX0 hfq (hhb q hq) hs
  obtain ⟨hne, hmem⟩ := ob_rayDensity_ne hClockFam hΩ hρX0 Φ h hh hhb hΦh q hq _ hs
  rw [hΦh q hq _ hmem] at hT
  have h0 : (0 : ℂ) / a q ∈ ball (0 : ℂ) (ρX / 2) := by
    rw [zero_div]
    exact mem_ball_self (by linarith)
  have hσ0 := (ob_rayDensity_ne hClockFam hΩ hρX0 Φ h hh hhb hΦh q hq _ h0).1
  obtain ⟨-, hΦI, -⟩ := ob_ray_family_ne hClockFam hΩ hρX0 Φ hΦ h hh hhb a ha hane
  have hS : (q, a q * an20Clock1 (fun t => h (q, t)) t0) ∈ obRaySet Ω a ρX :=
    ob_mem_raySet.mpr ⟨hq, hs⟩
  have hσd : DifferentiableAt ℂ
      (fun s => Φ (q, an20ClockInv1 (fun t => h (q, t)) ρX (s / a q)))
      (a q * an20Clock1 (fun t => h (q, t)) t0) :=
    DifferentiableAt.comp (f := fun s : ℂ => (q, s)) _ (hΦI _ hS).differentiableAt
      (hasFDerivAt_prodMk_right q _).differentiableAt
  exact ob_fund_det _ _ hσd hT (hane q hq) hσ0 hne

private theorem ob_frame_inv (s : P57State ℂ) :
    (p57Frame s)⁻¹ = !![(↑s.1⁻¹ : ℂ), 0; -s.2, (s.1 : ℂ)] := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;> simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem ob_adapt01 (s t : P57State ℂ) (c : ℂˣ) (F : P57Matrix ℂ) :
    ((p57Frame t)⁻¹ * (!![1, 0; 0, (c : ℂ)] * F) * p57Frame s) 0 1 =
      generationAffineDisplacement F s.1 t.1 := by
  rw [ob_frame_inv]
  have key : ((!![(↑t.1⁻¹ : ℂ), 0; -t.2, (t.1 : ℂ)] * (!![1, 0; 0, (c : ℂ)] * F) *
      p57Frame s) 0 1) = (t.1 : ℂ)⁻¹ * F 0 1 * (s.1 : ℂ)⁻¹ := by
    simp [p57Frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  rw [key, generationAffineDisplacement]
  ring

private theorem ob_affine_point (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (q : Fin 6) (hq : (q : ℕ) < 5)
    (p : P9Pt × ℂ) :
    an17AffineValue Y X τ Fm cu i j q p = Y (.contact i j ⟨q, hq⟩) p.1 := by
  dsimp only [an17AffineValue]
  split
  · rfl
  · contradiction

private theorem ob_affine_last (Y : StoredRayTuple ℂ) (X : K5Chart → P9Pt → ℂ → MPt)
    (τ : K5Chart → K5Chart → P9Pt → ℂ) (Fm : K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (q : Fin 6) (hq : ¬ (q : ℕ) < 5)
    (p : P9Pt × ℂ) (hi : an17Jet Y X i p.1 0 ≠ 0)
    (hj : an17Jet Y X j (storedPoint Y i j p.1) 0 ≠ 0) :
    an17AffineValue Y X τ Fm cu i j q p =
      (cu i j p.1 : ℂ)⁻¹ * p.2 + -((cu i j p.1 : ℂ)⁻¹ *
        (an17OpticalMatrix τ Fm cu i j p.1 0 1 /
          (an17Jet Y X i p.1 0 * an17Jet Y X j (storedPoint Y i j p.1) 0))) := by
  have hs : ((an17State (an17Jet Y X i p.1)).1 : ℂ) = an17Jet Y X i p.1 0 := by
    simp [an17State, hi]
  have ht : ((an17State (an17Jet Y X j (storedPoint Y i j p.1))).1 : ℂ) =
      an17Jet Y X j (storedPoint Y i j p.1) 0 := by
    simp [an17State, hj]
  have hB : an17OpticalMatrix τ Fm cu i j p.1 0 1 = Fm i j p.1 (τ i j p.1) 0 1 := by
    simp [an17OpticalMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hM : (p57Adapt (storedPoint Y i j) (fun z => an17State (an17Jet Y X j z))
      (fun z => an17State (an17Jet Y X i z)) (an17OpticalMatrix τ Fm cu i j) p.1) 0 1 =
      an17OpticalMatrix τ Fm cu i j p.1 0 1 /
        (an17Jet Y X i p.1 0 * an17Jet Y X j (storedPoint Y i j p.1) 0) := by
    have e := ob_adapt01 (an17State (an17Jet Y X i p.1))
      (an17State (an17Jet Y X j (storedPoint Y i j p.1))) (cu i j p.1) (Fm i j p.1 (τ i j p.1))
    rw [generationAffineDisplacement, hs, ht] at e
    rw [hB]
    exact e
  dsimp only [an17AffineValue]
  split
  · contradiction
  · show (↑(cu i j p.1)⁻¹ : ℂ) * p.2 + p57Translation ((p57Adapt (storedPoint Y i j)
        (fun z => an17State (an17Jet Y X j z)) (fun z => an17State (an17Jet Y X i z))
        (an17OpticalMatrix τ Fm cu i j) p.1) 0 1) (cu i j p.1) = _
    rw [hM, p57Translation, Units.val_inv_eq_inv_val]
    ring

private theorem ob_hitTime_storedAnalytic (hClockFam : T_6_2_an18_clock_family)
    {k : ℕ} {N : Set (GenerationParam k)} {D : GenerationDomains}
    (e : K5Chart ≃ Bool × Bool) (Fr : GenerationParam k → ℂ → Point → Matrix Index Index ℂ)
    (γ : GenerationParam k → ℂ → Point → Point → ℂ → Point) {ρ ρc : ℝ} (hρ : 0 < ρ)
    (hρc : ρ ≤ ρc) (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt)
    (Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart)
    (Ω : Set (GenerationParam k × ℂ × P9Pt)) (hΩ : IsOpen Ω)
    (hsub : N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.hitTime i j)) ⊆ Ω)
    (hγ : AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2
          (p1Hat (e j).1, p1Hat (e j).2)) (Ω ×ˢ ball (0 : ℂ) ρ))
    (hk : AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)) Ω)
    (hkb : ∀ q ∈ Ω, 1 / 50 <
        ‖canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)‖)
    (hder : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρ,
      ‖deriv (fun s => an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2 s
          (p1Hat (e j).1, p1Hat (e j).2)) t -
        canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2)
          (p1Hat (e j).1, p1Hat (e j).2)‖ ≤ 1 / 100)
    (hx0 : ∀ q ∈ Ω, ‖an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2 0
        (p1Hat (e j).1, p1Hat (e j).2)‖ < ρ / 100)
    (hh : DifferentiableOn ℂ (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        an20Rate (Yd v.1.1 v.1.2.1)
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
        (Ω ×ˢ ball (0 : ℂ) ρc))
    (hhb : ∀ q ∈ Ω, ∀ t ∈ ball (0 : ℂ) ρc,
      ‖an20Rate (Yd q.1 q.2.1)
          (an20PhysRay e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) i q.2.2) t - 1‖ ≤ 1 / 2)
    (hu : AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        an20ChartUnit (Yd q.1 q.2.1) i q.2.2) Ω) :
    StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε) (X p ε)
        (fun i' j' z => an49HypHitTime e (Fr p ε) (γ p ε) ρ (Yd p ε) i' j' z) (Fm p ε) (cu p ε))
      (.hitTime i j) := by
  have hfam := ob_hypHitTime_family hClockFam hΩ hρ hρc
    (fun q : GenerationParam k × ℂ × P9Pt => γ q.1 q.2.1)
    (fun q => hitBase (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2))
    (fun q => canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2))
    (p1Hat (e j).1, p1Hat (e j).2) hγ hk hkb hder hx0
    (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => an20Rate (Yd v.1.1 v.1.2.1)
      (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
    hh hhb (fun q => an20ChartUnit (Yd q.1 q.2.1) i q.2.2) hu
  exact hfam.mono hsub

private theorem ob_affine_storedAnalytic_on {k : ℕ} {N : Set (GenerationParam k)}
    {D : GenerationDomains}
    (Yd : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (X : GenerationParam k → ℂ → K5Chart → P9Pt → ℂ → MPt)
    (τ : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ)
    (Fm : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂ → P57Matrix ℂ)
    (cu : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → ℂˣ) (i j : K5Chart) (q : Fin 6)
    (hproj : ∀ x : P9Pt × ℂ, x ∈ D.parent (.affine i j q) →
      (∀ r, x.1 ∈ D.parent (.contact i j r)) ∧ x.1 ∈ D.parent (.cauchy i 0) ∧
        x.1 ∈ D.parent (.optical i j false 0 1))
    (hcon : ∀ r, StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.contact i j r))
    (hcau : StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.cauchy i 0))
    (hopt : StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.optical i j false 0 1))
    (hc : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
      ((cu v.1 v.2.1 i j v.2.2 : ℂˣ) : ℂ))
      (N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.optical i j false 0 1))))
    (hJi : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → an17Jet (Yd p ε) (X p ε) i x.1 0 ≠ 0)
    (W : Set (GenerationParam k × ℂ × P9Pt))
    (hmA : ∀ p ∈ N, ∀ ε ∈ closedBall (0 : ℂ) (3 / 2), ∀ x : P9Pt × ℂ,
      x ∈ D.parent (.affine i j q) → (p, ε, storedPoint (Yd p ε) i j x.1) ∈ W)
    (hmB : AnalyticOnNhd ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
      an17Jet (Yd u.1 u.2.1) (X u.1 u.2.1) j u.2.2 0) W)
    (hmC : ∀ u ∈ W, an17Jet (Yd u.1 u.2.1) (X u.1 u.2.1) j u.2.2 0 ≠ 0) :
    StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε) (X p ε) (τ p ε) (Fm p ε) (cu p ε)) (.affine i j q) := by
  intro v hv
  obtain ⟨hp, hε, hx⟩ := hv
  obtain ⟨hxc, hxa, hxo⟩ := hproj v.2.2 hx
  have h21 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.1) v :=
    analyticAt_fst.comp (f := Prod.snd) analyticAt_snd
  have h22 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2) v :=
    analyticAt_snd.comp (f := Prod.snd) analyticAt_snd
  have h221 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2.1) v :=
    analyticAt_fst.comp (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2) h22
  have h222 : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2.2) v :=
    analyticAt_snd.comp (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => w.2.2) h22
  have hπ : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1)) v :=
    analyticAt_fst.prod (h21.prod h221)
  have hconA : ∀ r : Fin 5, AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      Yd w.1 w.2.1 (.contact i j r) w.2.2.1) v := by
    intro r
    have hC : AnalyticOnNhd ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        Yd u.1 u.2.1 (.contact i j r) u.2.2)
        (N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.contact i j r))) := hcon r
    exact AnalyticAt.comp (g := fun u : GenerationParam k × ℂ × P9Pt =>
        Yd u.1 u.2.1 (.contact i j r) u.2.2)
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1))
      (hC _ ⟨hp, hε, hxc r⟩) hπ
  by_cases hq : (q : ℕ) < 5
  · refine (hconA ⟨q, hq⟩).congr (Filter.Eventually.of_forall fun w => ?_)
    exact (ob_affine_point _ _ _ _ _ i j q hq w.2.2).symm
  have hsp : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      storedPoint (Yd w.1 w.2.1) i j w.2.2.1) v :=
    AnalyticAt.pi (f := fun (r : Fin 5) (w : GenerationParam k × ℂ × (P9Pt × ℂ)) =>
      Yd w.1 w.2.1 (.contact i j r) w.2.2.1) hconA
  have hσ : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      (w.1, w.2.1, storedPoint (Yd w.1 w.2.1) i j w.2.2.1)) v :=
    analyticAt_fst.prod (h21.prod hsp)
  have hmv := hmA v.1 hp v.2.1 hε v.2.2 hx
  have hJjA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) j (storedPoint (Yd w.1 w.2.1) i j w.2.2.1) 0) v :=
    AnalyticAt.comp (g := fun u : GenerationParam k × ℂ × P9Pt =>
        an17Jet (Yd u.1 u.2.1) (X u.1 u.2.1) j u.2.2 0)
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
        (w.1, w.2.1, storedPoint (Yd w.1 w.2.1) i j w.2.2.1))
      (hmB _ hmv) hσ
  have hJiA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) i w.2.2.1 0) v := by
    have hC : AnalyticOnNhd ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        an17Jet (Yd u.1 u.2.1) (X u.1 u.2.1) i u.2.2 0)
        (N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.cauchy i 0))) := hcau
    exact AnalyticAt.comp (g := fun u : GenerationParam k × ℂ × P9Pt =>
        an17Jet (Yd u.1 u.2.1) (X u.1 u.2.1) i u.2.2 0)
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1))
      (hC _ ⟨hp, hε, hxa⟩) hπ
  have hOA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      an17OpticalMatrix (τ w.1 w.2.1) (Fm w.1 w.2.1) (cu w.1 w.2.1) i j w.2.2.1 0 1) v := by
    have hC : AnalyticOnNhd ℂ (fun u : GenerationParam k × ℂ × P9Pt =>
        an17OpticalMatrix (τ u.1 u.2.1) (Fm u.1 u.2.1) (cu u.1 u.2.1) i j u.2.2 0 1)
        (N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.optical i j false 0 1))) := hopt
    exact AnalyticAt.comp (g := fun u : GenerationParam k × ℂ × P9Pt =>
        an17OpticalMatrix (τ u.1 u.2.1) (Fm u.1 u.2.1) (cu u.1 u.2.1) i j u.2.2 0 1)
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1))
      (hC _ ⟨hp, hε, hxo⟩) hπ
  have hcA : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      ((cu w.1 w.2.1 i j w.2.2.1 : ℂˣ) : ℂ)) v :=
    AnalyticAt.comp (g := fun u : GenerationParam k × ℂ × P9Pt =>
        ((cu u.1 u.2.1 i j u.2.2 : ℂˣ) : ℂ))
      (f := fun w : GenerationParam k × ℂ × (P9Pt × ℂ) => (w.1, w.2.1, w.2.2.1))
      (hc _ ⟨hp, hε, hxo⟩) hπ
  have hi0 : an17Jet (Yd v.1 v.2.1) (X v.1 v.2.1) i v.2.2.1 0 ≠ 0 :=
    hJi v.1 hp v.2.1 hε v.2.2 hx
  have hj0 : an17Jet (Yd v.1 v.2.1) (X v.1 v.2.1) j
      (storedPoint (Yd v.1 v.2.1) i j v.2.2.1) 0 ≠ 0 := hmC _ hmv
  have hcinv : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      ((cu w.1 w.2.1 i j w.2.2.1 : ℂˣ) : ℂ)⁻¹) v := hcA.inv (Units.ne_zero _)
  have hG : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × (P9Pt × ℂ) =>
      ((cu w.1 w.2.1 i j w.2.2.1 : ℂˣ) : ℂ)⁻¹ * w.2.2.2 +
        -(((cu w.1 w.2.1 i j w.2.2.1 : ℂˣ) : ℂ)⁻¹ *
          (an17OpticalMatrix (τ w.1 w.2.1) (Fm w.1 w.2.1) (cu w.1 w.2.1) i j w.2.2.1 0 1 /
            (an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) i w.2.2.1 0 *
              an17Jet (Yd w.1 w.2.1) (X w.1 w.2.1) j
                (storedPoint (Yd w.1 w.2.1) i j w.2.2.1) 0)))) v :=
    (hcinv.mul h222).add ((hcinv.mul (hOA.div (hJiA.mul hJjA) (mul_ne_zero hi0 hj0))).neg)
  refine hG.congr ?_
  filter_upwards [hJiA.continuousAt.eventually_ne hi0, hJjA.continuousAt.eventually_ne hj0]
    with w hw1 hw2
  exact (ob_affine_last _ _ _ _ _ i j q hq w.2.2 hw1 hw2).symm

/-- Proof of `T_6_2_an48_optics_bundle_base` (`an48_optics_storedAnalytic_reduced`). -/
theorem S_6_2_an48_optics_bundle_base_v1
    (hClockFam : T_6_2_an18_clock_family)
    (hClock1 : T_6_2_an20_clock1) :
    T_6_2_an48_optics_bundle_base := by
  intro k N D e Fr γ ρ ρX hρ hρX Yd cu hmo hmm hcon hmul hgr hgb hgd hev hde hhitP
    Ωc Ω hΩc hΩ hΩsub hsubC hsubT hsubO hΦ hh hhb hu hune hγ hk hkb hder hx0 hc hproj hmA
  have hρX0 : 0 < ρX := by linarith
  have hρρX : ρ ≤ ρX := by linarith
  have h0 : ∀ (q : GenerationParam k × ℂ × P9Pt) (i : K5Chart),
      (0 : ℂ) / an20ChartUnit (Yd q.1 q.2.1) i q.2.2 ∈ ball (0 : ℂ) (ρX / 2) := by
    intro q i
    rw [zero_div]
    exact mem_ball_self (by linarith)
  have hjetNe : ∀ i, ∀ q ∈ Ωc i, an17Jet (Yd q.1 q.2.1)
      (fun i' z s => an20Ray e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) ρX i' z s) i q.2.2 0 ≠
        0 := by
    intro i q hq
    exact (ob_rayDensity_ne hClockFam (hΩc i) hρX0
      (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        Yd v.1.1 v.1.2.1 (.density false) (storedEval (Yd v.1.1 v.1.2.1) false
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2)))
      (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => an20Rate (Yd v.1.1 v.1.2.1)
        (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
      (hh i) (hhb i) (fun _ _ _ _ => rfl) q hq _ (h0 q i)).1
  have hjetAn : ∀ i b, AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
      an17Jet (Yd q.1 q.2.1)
        (fun i' z s => an20Ray e (Fr q.1 q.2.1) (γ q.1 q.2.1) (Yd q.1 q.2.1) ρX i' z s) i q.2.2 b)
      (Ωc i) := by
    intro i b
    exact ob_rayJet_family_ne hClockFam (hΩc i) hρX0
      (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
        Yd v.1.1 v.1.2.1 (.density false) (storedEval (Yd v.1.1 v.1.2.1) false
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2 v.2)))
      (hΦ i)
      (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => an20Rate (Yd v.1.1 v.1.2.1)
        (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
      (hh i) (hhb i) (fun q => an20ChartUnit (Yd q.1 q.2.1) i q.2.2) (hu i) (hune i) b
  have hcau : ∀ i b, StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε)
        (fun i' z s => an20Ray e (Fr p ε) (γ p ε) (Yd p ε) ρX i' z s)
        (fun i' j' z => an49HypHitTime e (Fr p ε) (γ p ε) ρ (Yd p ε) i' j' z)
        (fun i' _ z => an49Fu e (Fr p ε) (γ p ε) ρX (Yd p ε) i' z) (cu p ε)) (.cauchy i b) :=
    fun i b => (hjetAn i b).mono (hsubC i b)
  have hopt : ∀ i j inv a b, StoredRayAnalyticOn N (3 / 2) D
      (fun p ε => an17Optics (Yd p ε)
        (fun i' z s => an20Ray e (Fr p ε) (γ p ε) (Yd p ε) ρX i' z s)
        (fun i' j' z => an49HypHitTime e (Fr p ε) (γ p ε) ρ (Yd p ε) i' j' z)
        (fun i' _ z => an49Fu e (Fr p ε) (γ p ε) ρX (Yd p ε) i' z) (cu p ε))
      (.optical i j inv a b) := by
    intro i j inv a b
    have hsubX : Ω i j ×ˢ ball (0 : ℂ) ρX ⊆ Ωc i ×ˢ ball (0 : ℂ) ρX :=
      Set.prod_mono (hΩsub i j) subset_rfl
    have hF : ∀ a' b', AnalyticOnNhd ℂ (fun q : GenerationParam k × ℂ × P9Pt =>
        an49Fu e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρX (Yd q.1 q.2.1) i q.2.2
          (an49HypHitTime e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρ (Yd q.1 q.2.1) i j q.2.2) a' b')
        (Ω i j) := by
      intro a' b'
      exact ob_hypFund_family hClockFam (hΩ i j) hρ hρX
        (fun q : GenerationParam k × ℂ × P9Pt => γ q.1 q.2.1)
        (fun q => hitBase (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2))
        (fun q => canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2))
        (p1Hat (e j).1, p1Hat (e j).2) (hγ i j) (hk i j) (hkb i j) (hder i j) (hx0 i j)
        (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
          Yd v.1.1 v.1.2.1 (.density false) (storedEval (Yd v.1.1 v.1.2.1) false
            (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2
              v.2)))
        ((hΦ i).mono hsubX)
        (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => an20Rate (Yd v.1.1 v.1.2.1)
          (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
        ((hh i).mono hsubX) (fun q hq => hhb i q (hΩsub i j hq)) (fun _ _ _ _ => rfl)
        (fun q => an20ChartUnit (Yd q.1 q.2.1) i q.2.2) ((hu i).mono (hΩsub i j))
        (fun q hq => hune i q (hΩsub i j hq)) a' b'
    have hdet : ∀ q ∈ Ω i j,
        (an17OpticalMatrix
          (fun i' j' z => an49HypHitTime e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρ (Yd q.1 q.2.1) i' j' z)
          (fun i' _ z => an49Fu e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρX (Yd q.1 q.2.1) i' z)
          (cu q.1 q.2.1) i j q.2.2).det ≠ 0 := by
      intro q hq
      have h1 : (an49Fu e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρX (Yd q.1 q.2.1) i q.2.2
          (an49HypHitTime e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρ (Yd q.1 q.2.1) i j q.2.2)).det = 1 :=
        ob_hypFund_det hClockFam hClock1 (hΩ i j) hρ hρX
          (fun q : GenerationParam k × ℂ × P9Pt => γ q.1 q.2.1)
          (fun q => hitBase (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2))
          (fun q => canonDir (Fr q.1 q.2.1) (e i) (storedMoser (Yd q.1 q.2.1) i false q.2.2))
          (p1Hat (e j).1, p1Hat (e j).2) (hγ i j) (hk i j) (hkb i j) (hder i j) (hx0 i j)
          (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ =>
            Yd v.1.1 v.1.2.1 (.density false) (storedEval (Yd v.1.1 v.1.2.1) false
              (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2
                v.2)))
          ((hΦ i).mono hsubX)
          (fun v : (GenerationParam k × ℂ × P9Pt) × ℂ => an20Rate (Yd v.1.1 v.1.2.1)
            (an20PhysRay e (Fr v.1.1 v.1.2.1) (γ v.1.1 v.1.2.1) (Yd v.1.1 v.1.2.1) i v.1.2.2) v.2)
          ((hh i).mono hsubX) (fun q hq => hhb i q (hΩsub i j hq)) (fun _ _ _ _ => rfl)
          (fun q => an20ChartUnit (Yd q.1 q.2.1) i q.2.2) ((hu i).mono (hΩsub i j))
          (fun q hq => hune i q (hΩsub i j hq)) q hq
      show (!![(1 : ℂ), 0; 0, ((cu q.1 q.2.1 i j q.2.2 : ℂˣ) : ℂ)] *
        an49Fu e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρX (Yd q.1 q.2.1) i q.2.2
          (an49HypHitTime e (Fr q.1 q.2.1) (γ q.1 q.2.1) ρ (Yd q.1 q.2.1) i j q.2.2)).det ≠ 0
      rw [Matrix.det_mul, h1, Matrix.det_fin_two_of]
      simp
    exact ob_optical_storedAnalytic Yd
      (fun p ε i' z s => an20Ray e (Fr p ε) (γ p ε) (Yd p ε) ρX i' z s)
      (fun p ε i' j' z => an49HypHitTime e (Fr p ε) (γ p ε) ρ (Yd p ε) i' j' z)
      (fun p ε i' _ z => an49Fu e (Fr p ε) (γ p ε) ρX (Yd p ε) i' z) cu i j inv a b (Ω i j)
      (hsubO i j inv a b) hF (hc i j) hdet
  intro s
  cases s with
  | moser i inv s => exact hmo i inv s
  | moserMultiplier i inv => exact hmm i inv
  | contact i j s => exact hcon i j s
  | multiplier i j inv => exact hmul i j inv
  | graph i => exact hgr i
  | graphBeforeEvaluation i => exact hgb i
  | graphDirectionInverse i s => exact hgd i s
  | evaluation inv s => exact hev inv s
  | density inv => exact hde inv
  | cauchy i b => exact hcau i b
  | hit i j s =>
    have h1 : AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        Yd v.1 v.2.1 (.contact i j s) v.2.2)
        (N ×ˢ (closedBall (0 : ℂ) (3 / 2) ×ˢ D.parent (.contact i j s))) := hcon i j s
    exact h1.mono (Set.prod_mono subset_rfl (Set.prod_mono subset_rfl (hhitP i j s)))
  | hitTime i j =>
    exact ob_hitTime_storedAnalytic hClockFam e Fr γ hρ hρρX Yd
      (fun p ε i' z s => an20Ray e (Fr p ε) (γ p ε) (Yd p ε) ρX i' z s)
      (fun p ε i' _ z => an49Fu e (Fr p ε) (γ p ε) ρX (Yd p ε) i' z) cu i j (Ω i j) (hΩ i j)
      (hsubT i j) (hγ i j) (hk i j) (hkb i j) (hder i j) (hx0 i j)
      ((hh i).mono (Set.prod_mono (hΩsub i j) subset_rfl)) (fun q hq => hhb i q (hΩsub i j hq))
      ((hu i).mono (hΩsub i j))
  | optical i j inv a b => exact hopt i j inv a b
  | affine i j q =>
    exact ob_affine_storedAnalytic_on Yd
      (fun p ε i' z s => an20Ray e (Fr p ε) (γ p ε) (Yd p ε) ρX i' z s)
      (fun p ε i' j' z => an49HypHitTime e (Fr p ε) (γ p ε) ρ (Yd p ε) i' j' z)
      (fun p ε i' _ z => an49Fu e (Fr p ε) (γ p ε) ρX (Yd p ε) i' z) cu i j q (hproj i j q)
      (fun r => hcon i j r) (hcau i 0) (hopt i j false 0 1)
      ((hc i j).mono (hsubO i j false 0 1))
      (fun p hp ε hε x hx => hjetNe i (p, ε, x.1) (hsubC i 0 ⟨hp, hε, (hproj i j q x hx).2.1⟩))
      (Ωc j) (hmA i j q) (hjetAn j 0) (hjetNe j)

end ProjectiveTwistorEinsteinGerms.Cards
