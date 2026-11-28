module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_physical_jacobi_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_optical_fundamental
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_joint_metric_jacobi_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_marked_initial_screen_basis_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_marked_initial_screen_basis_gram
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_screen_ricci
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_at_invertible
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_projective_covariance
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an18_clock_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an26_physical_tsg_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases

/-!
# Proof of `T_5_9_offshell_physical_jacobi_v1` (Block I-B Card B5a)

General-metric, `W`-free, cap-independent physical ray optics package on
`Ω_phys = (U₀ ×ˢ ball 0 η_5a) ×ˢ launchPhysicalTube δ_phys (5/4)`:
1. Physical Jacobi pairs `(Y_j, Z_j)` and jointly analytic Jacobi graphs `M_jac = Y_j⁻¹ Z_j`
   with exact nullity and exact Ricci potential identity off-shell.
2. Jointly analytic nonzero-potential unscaled optical fundamental matrices `F_0` glued via
   `T_5_3_clocked_optical_fundamental` + `T_5_3_optical_fundamental_eq_on_same_potential`,
   clock-inverse radius independence, and exact `a_u`-rescaling via `T_5_3_projective_covariance`.
3. Pointwise physical `IsTangentSkyGraph` via `T_6_2_an26_physical_tsg_ray`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

private theorem b5a_dite_pos {α : Sort*} {p : Prop} [d : Decidable p] {a : p → α} {b : ¬p → α}
    (h : p) : (if hp : p then a hp else b hp) = a h := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-! ### Part 1: Compact physical sky set and physical tube geometry -/

private def b5a_physSkySet (R : ℝ) : Set P9Pt :=
  {w | w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧ ‖w 3‖ ≤ R ∧ ‖w 4‖ ≤ R}

private theorem b5a_physSkySet_compact {R : ℝ} (hR : 0 ≤ R) : IsCompact (b5a_physSkySet R) := by
  have hcl : IsClosed (b5a_physSkySet R) := by
    have h0 : IsClosed {w : P9Pt | w 0 = 0} := isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {w : P9Pt | w 1 = 0} := isClosed_eq (continuous_apply 1) continuous_const
    have h2 : IsClosed {w : P9Pt | w 2 = 0} := isClosed_eq (continuous_apply 2) continuous_const
    have h3 : IsClosed {w : P9Pt | ‖w 3‖ ≤ R} :=
      isClosed_le (continuous_norm.comp (continuous_apply 3)) continuous_const
    have h4 : IsClosed {w : P9Pt | ‖w 4‖ ≤ R} :=
      isClosed_le (continuous_norm.comp (continuous_apply 4)) continuous_const
    exact h0.inter (h1.inter (h2.inter (h3.inter h4)))
  refine (isCompact_closedBall (0 : P9Pt) R).of_isClosed_subset hcl fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg hR).mpr fun j => ?_
  fin_cases j
  · simp [hw.1, hR]
  · simp [hw.2.1, hR]
  · simp [hw.2.2.1, hR]
  · exact hw.2.2.2.1
  · exact hw.2.2.2.2

private theorem b5a_hitBase_norm_lt {δ : ℝ} (hδ : 0 < δ) (c : Bool × Bool) {w : P9Pt}
    (h0 : ‖w 0‖ < δ) (h1 : ‖w 1‖ < δ) (h2 : ‖w 2‖ < δ) :
    ‖hitBase c w‖ < δ := by
  refine (pi_norm_lt_iff hδ).mpr fun p => ?_
  show ‖if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2‖ < δ
  split_ifs
  · simpa using hδ
  · exact h0
  · exact h1
  · exact h2

private theorem b5a_physSkySet_sub_canonChart {R R_hit : ℝ} (hR : 0 < R_hit) (hR2 : R < 2)
    (c : Bool × Bool) :
    b5a_physSkySet R ⊆ canonChart R_hit c := by
  intro w hw
  have hb : ‖hitBase c w‖ < R_hit := b5a_hitBase_norm_lt hR c
    (by simp [hw.1, hR]) (by simp [hw.2.1, hR]) (by simp [hw.2.2.1, hR])
  exact ⟨hb, by linarith [hw.2.2.2.1], by linarith [hw.2.2.2.2]⟩

private theorem b5a_launchTube_sub_canonChart {δ R R_hit : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R_hit)
    (hR2 : R ≤ 2) (c : Bool × Bool) :
    launchPhysicalTube δ R ⊆ canonChart R_hit c := by
  intro w hw
  exact ⟨(b5a_hitBase_norm_lt hδ c hw.1 hw.2.1 hw.2.2.1).trans_le hδR,
    by linarith [hw.2.2.2.1], by linarith [hw.2.2.2.2]⟩

private theorem b5a_launchTube_sub_thickening {δ R : ℝ} (hδ : 0 < δ) :
    launchPhysicalTube δ R ⊆ thickening δ (b5a_physSkySet R) := by
  intro w hw
  rw [mem_thickening_iff]
  let w₀ : P9Pt := fun j => if j = 3 ∨ j = 4 then w j else 0
  refine ⟨w₀, ⟨by simp [w₀], by simp [w₀], by simp [w₀], by simpa [w₀] using hw.2.2.2.1.le,
    by simpa [w₀] using hw.2.2.2.2.le⟩, ?_⟩
  rw [dist_eq_norm]
  refine (pi_norm_lt_iff hδ).mpr fun j => ?_
  fin_cases j
  · simpa [w₀] using hw.1
  · simpa [w₀] using hw.2.1
  · simpa [w₀] using hw.2.2.1
  · simpa [w₀] using hδ
  · simpa [w₀] using hδ

private theorem b5a_launchTube_isOpen (δ R : ℝ) : IsOpen (launchPhysicalTube δ R) := by
  exact (isOpen_lt (continuous_norm.comp (continuous_apply 0)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply 1)) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply 2)) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))))

private theorem b5a_shrink_open {k : ℕ} {U₀ : Set (GenerationParam k)} (hKcl : IsCompact (closure U₀))
    {W : Set ((GenerationParam k × ℂ) × P9Pt)} (hW : IsOpen W)
    (hKW : (closure U₀ ×ˢ {(0 : ℂ)}) ×ˢ b5a_physSkySet (5 / 4) ⊆ W) :
    ∃ (η δ : ℝ), 0 < η ∧ 0 < δ ∧
      (U₀ ×ˢ ball (0 : ℂ) η) ×ˢ launchPhysicalTube δ (5 / 4) ⊆ W := by
  have hK1 : IsCompact (closure U₀ ×ˢ {(0 : ℂ)}) := hKcl.prod isCompact_singleton
  have hK2 : IsCompact (b5a_physSkySet (5 / 4)) := b5a_physSkySet_compact (by norm_num)
  obtain ⟨U, V, hUo, hVo, hK1U, hK2V, hUV⟩ := generalized_tube_lemma hK1 hK2 hW hKW
  obtain ⟨u, v, _, hvo, hclU, h0v, huv⟩ :=
    generalized_tube_lemma hKcl isCompact_singleton hUo hK1U
  obtain ⟨η, hη, hηv⟩ := Metric.isOpen_iff.mp hvo 0 (h0v (mem_singleton 0))
  obtain ⟨δ, hδ, hδV⟩ := hK2.exists_thickening_subset_open hVo hK2V
  refine ⟨η, δ, hη, hδ, fun ⟨⟨p, ε⟩, w⟩ ⟨⟨hp, hε⟩, hw⟩ => ?_⟩
  exact hUV ⟨huv ⟨hclU (subset_closure hp), hηv hε⟩,
    hδV (b5a_launchTube_sub_thickening hδ hw)⟩

/-! ### Part 2: Canonical physical Jacobi graph (W-free port from AN26) -/

private theorem b5a_pair_congr {T : ℝ} {R R' Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsNormalizedScreenJacobiPair T R Y V Z W) (hR : ∀ t : ℂ, ‖t‖ < T → R t = R' t) :
    IsNormalizedScreenJacobiPair T R' Y V Z W := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun t ht i j => ?_⟩
  rw [← hR t ht]
  exact h5 t ht i j

private theorem b5a_jointPhysicalGraph (real : T_5_3_joint_metric_jacobi_realization)
    (inv : T_5_3_normalized_jacobi_at_invertible) (sym : T_5_3_screen_tidal_symmetric)
    (ric : T_5_3_metric_screen_ricci)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q] {Ω : Set Q}
    (hΩ : IsOpen Ω) {G F : Q × Point → Matrix Index Index ℂ}
    {γ : Q × (Point × Point × ℂ) → Point} {ρ R K T : ℝ} (hT : 0 < T)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (Ω ×ˢ ball (0 : Point) ρ))
    (hγ : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T))
    (hflow : ∀ q ∈ Ω, IsHitFlowData (fun x => G (q, x)) (fun x => F (q, x))
      (fun x k t => γ (q, x, k, t)) ρ R K T)
    (x : Q → Point) (B : Q → Matrix Index Index ℂ) (hx : AnalyticOnNhd ℂ x Ω)
    (hB : ∀ i j, AnalyticOnNhd ℂ (fun q => B q i j) Ω)
    (hinit : ∀ q ∈ Ω, ‖x q‖ < R ∧ ‖(B q).col (0, 0)‖ < K ∧ (B q).det ≠ 0 ∧
      (B q).transpose * G (q, x q) * B q = Matrix.of
        (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0))
    {K₀ : Set Q} (hK : IsCompact K₀) (hKΩ : K₀ ⊆ Ω) :
    ∃ (H : Q × ℂ → Matrix Index Index ℂ) (Y V Z W : Q × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (B' : Set Q) (δ : ℝ),
      IsOpen B' ∧ K₀ ⊆ B' ∧ B' ⊆ Ω ∧ 0 < δ ∧ δ ≤ T ∧
      (∀ q ∈ Ω, H (q, 0) = B q ∧
        (∀ t : ℂ, ‖t‖ < T →
          (H (q, t)).col (0, 0) = deriv (fun s : ℂ => γ (q, x q, (B q).col (0, 0), s)) t ∧
          (H (q, t)).det ≠ 0 ∧
          (H (q, t)).transpose * G (q, γ (q, x q, (B q).col (0, 0), t)) * H (q, t) =
            Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
          ∀ i : Index, HasDerivAt (fun s => (H (q, s)).col i)
            (-christoffelAction (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), t))
              (deriv (fun s : ℂ => γ (q, x q, (B q).col (0, 0), s)) t) ((H (q, t)).col i)) t) ∧
        IsNormalizedScreenJacobiPair T
          (fun t => opticalScreenCurvature (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), t))
            (deriv (fun s : ℂ => γ (q, x q, (B q).col (0, 0), s)) t)
            (fun l => (H (q, t)).col (1, l)))
          (fun t => Y (q, t)) (fun t => V (q, t)) (fun t => Z (q, t)) (fun t => W (q, t))) ∧
      ∀ q ∈ B', ∀ t : ℂ, ‖t‖ < δ →
        H (q, 0) = B q ∧
        (H (q, t)).col (0, 0) = deriv (fun s : ℂ => γ (q, x q, (B q).col (0, 0), s)) t ∧
        (Y (q, t)).det ≠ 0 ∧
        (∀ i j, AnalyticAt ℂ (fun u => ((Y u)⁻¹ * Z u) i j) (q, t)) ∧
        (matDeriv 1 (fun s => (Y (q, s))⁻¹ * Z (q, s)) t).det ≠ 0 ∧
        opticalPotential (fun s => (Y (q, s))⁻¹ * Z (q, s)) t =
          (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (fun y => G (q, y))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => G (q, y)))
            (γ (q, x q, (B q).col (0, 0), t))))
            ((H (q, t)).col (0, 0)) ((H (q, t)).col (0, 0)) := by
  obtain ⟨H, -, hH, Y, V, Z, W, hpair, -, hunif⟩ := real hΩ hT hG hγ hflow x B hx hB hinit
  obtain ⟨B', δ, hB'o, hKB', hB'Ω, hδ, hδT, hdet⟩ := hunif K₀ hK hKΩ
  refine ⟨H, Y, V, Z, W, B', δ, hB'o, hKB', hB'Ω, hδ, hδT, ?_, ?_⟩
  · intro q hq
    obtain ⟨hH0, hHt⟩ := hH q hq
    have hgram := (hinit q hq).2.2.2
    refine ⟨hH0, fun t ht => ?_, ?_⟩
    · obtain ⟨hcol, hHdet, hHgram, hpar⟩ := hHt t ht
      exact ⟨hcol, hHdet, hHgram.trans hgram, hpar⟩
    · refine b5a_pair_congr (hpair q hq) (fun t ht => ?_)
      have hcol : (H (q, t)).col (0, 0) =
          deriv (fun s : ℂ => γ (q, x q, (B q).col (0, 0), s)) t := (hHt t ht).1
      exact congrArg (fun v => opticalScreenCurvature (fun y => G (q, y))
        (γ (q, x q, (B q).col (0, 0), t)) v (fun l => (H (q, t)).col (1, l))) hcol
  intro q hq t ht
  have hqΩ : q ∈ Ω := hB'Ω hq
  have htT : ‖t‖ < T := lt_of_lt_of_le ht hδT
  obtain ⟨hxR, hkK, -, hgram⟩ := hinit q hqΩ
  have hfl := hflow q hqΩ
  have hgood : ∀ s : ℂ, ‖s‖ < T →
      (∀ a b, AnalyticAt ℂ (fun y => G (q, y) a b) (γ (q, x q, (B q).col (0, 0), s))) ∧
      (G (q, γ (q, x q, (B q).col (0, 0), s))).det ≠ 0 ∧
      ∀ᶠ y in 𝓝 (γ (q, x q, (B q).col (0, 0), s)), ∀ a b, G (q, y) a b = G (q, y) b a := by
    intro s hs
    have hin : ‖γ (q, x q, (B q).col (0, 0), s)‖ < ρ :=
      hfl.2.2.2.2.2.2.2.2.1 (x q) ((B q).col (0, 0)) s hxR hkK hs
    have hm := hfl.2.2.2.2.1 _ hin
    refine ⟨hm.1, hm.2.2, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hin)] with y hy
    exact (hfl.2.2.2.2.1 y (mem_ball_zero_iff.mp hy)).2.1
  have hRsym : ∀ s : ℂ, ‖s‖ < T →
      (opticalScreenCurvature (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), s))
        ((H (q, s)).col (0, 0)) (fun j => (H (q, s)).col (1, j))).transpose =
      opticalScreenCurvature (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), s))
        ((H (q, s)).col (0, 0)) (fun j => (H (q, s)).col (1, j)) :=
    fun s hs => sym _ _ _ _ (hgood s hs).1 (hgood s hs).2.1 (hgood s hs).2.2
  have hmem : (q, t) ∈ B' ×ˢ ball (0 : ℂ) δ := ⟨hq, mem_ball_zero_iff.mpr ht⟩
  have hYdet : (Y (q, t)).det ≠ 0 := (hdet (q, t) hmem).1
  obtain ⟨-, hSdet, -, -, hSpot⟩ := inv T
    (fun s => opticalScreenCurvature (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), s))
      ((H (q, s)).col (0, 0)) (fun j => (H (q, s)).col (1, j)))
    (fun s => Y (q, s)) (fun s => V (q, s)) (fun s => Z (q, s)) (fun s => W (q, s))
    hT hRsym (hpair q hqΩ) t htT hYdet
  obtain ⟨hH0, hHt⟩ := hH q hqΩ
  obtain ⟨hcol, hHdet, hHgram, -⟩ := hHt t htT
  have htr := ric (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), t)) (H (q, t))
    (hgood t htT).1 (hgood t htT).2.1 (hgood t htT).2.2 hHdet (hHgram.trans hgram)
  dsimp only at htr
  exact ⟨hH0, hcol, hYdet, (hdet (q, t) hmem).2, hSdet,
    hSpot.trans (congrArg (fun z => (1 / 2 : ℂ) * z) htr)⟩

private theorem b5a_hitBase_analytic (c : Bool × Bool) (w : Fin 5 → ℂ) :
    AnalyticAt ℂ (hitBase c) w := by
  rw [analyticAt_pi_iff]
  intro p
  have hl : ∀ i : Fin 5, AnalyticAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => analyticAt_pi_iff.mp analyticAt_id i
  show AnalyticAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact analyticAt_const
  · exact hl 0
  · exact hl 1
  · exact hl 2

private theorem b5a_canonChart_isOpen (R : ℝ) (c : Bool × Bool) : IsOpen (canonChart R c) := by
  have hb : Continuous (hitBase c) :=
    continuous_iff_continuousAt.2 fun w => (b5a_hitBase_analytic c w).continuousAt
  exact (isOpen_lt (continuous_norm.comp hb) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))

private theorem b5a_canonicalPhysicalGraph (real : T_5_3_joint_metric_jacobi_realization)
    (inv : T_5_3_normalized_jacobi_at_invertible) (sym : T_5_3_screen_tidal_symmetric)
    (ric : T_5_3_metric_screen_ricci) (gram : T_5_3_marked_initial_screen_basis_gram)
    (anB : T_5_3_marked_initial_screen_basis_analytic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {G F : E × Point → Matrix Index Index ℂ}
    {γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ} (hT : 0 < T)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (Ω ×ˢ ball (0 : Point) ρ))
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z => F z i j) (Ω ×ˢ ball (0 : Point) R))
    (hγ : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T))
    (hflow : ∀ p ∈ Ω, IsHitFlowData (fun x => G (p, x)) (fun x => F (p, x))
      (fun x k t => γ (p, x, k, t)) ρ R K T)
    (c : Bool × Bool) {K₀ : Set (E × (Fin 5 → ℂ))} (hK : IsCompact K₀)
    (hKΩ : K₀ ⊆ Ω ×ˢ canonChart R c) :
    ∃ (B : E × (Fin 5 → ℂ) → Matrix Index Index ℂ)
      (H : (E × (Fin 5 → ℂ)) × ℂ → Matrix Index Index ℂ)
      (Y V Z W : (E × (Fin 5 → ℂ)) × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (B' : Set (E × (Fin 5 → ℂ))) (δ : ℝ),
      IsOpen B' ∧ K₀ ⊆ B' ∧ B' ⊆ Ω ×ˢ canonChart R c ∧ 0 < δ ∧ δ ≤ T ∧
      (∀ q ∈ Ω ×ˢ canonChart R c,
        (B q).col (0, 0) = canonDir (fun y => F (q.1, y)) c q.2) ∧
      (∀ q ∈ Ω ×ˢ canonChart R c, H (q, 0) = B q ∧
        (∀ t : ℂ, ‖t‖ < T →
          (H (q, t)).col (0, 0) =
            deriv (fun s : ℂ => γ (q.1, hitBase c q.2, (B q).col (0, 0), s)) t ∧
          (H (q, t)).det ≠ 0 ∧
          (H (q, t)).transpose * G (q.1, γ (q.1, hitBase c q.2, (B q).col (0, 0), t)) *
              H (q, t) =
            Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
          ∀ i : Index, HasDerivAt (fun s => (H (q, s)).col i)
            (-christoffelAction (fun y => G (q.1, y))
              (γ (q.1, hitBase c q.2, (B q).col (0, 0), t))
              (deriv (fun s : ℂ => γ (q.1, hitBase c q.2, (B q).col (0, 0), s)) t)
              ((H (q, t)).col i)) t) ∧
        IsNormalizedScreenJacobiPair T
          (fun t => opticalScreenCurvature (fun y => G (q.1, y))
            (γ (q.1, hitBase c q.2, (B q).col (0, 0), t))
            (deriv (fun s : ℂ => γ (q.1, hitBase c q.2, (B q).col (0, 0), s)) t)
            (fun l => (H (q, t)).col (1, l)))
          (fun t => Y (q, t)) (fun t => V (q, t)) (fun t => Z (q, t)) (fun t => W (q, t))) ∧
      ∀ q ∈ B', ∀ t : ℂ, ‖t‖ < δ →
        H (q, 0) = B q ∧
        (H (q, t)).col (0, 0) =
          deriv (fun s : ℂ => γ (q.1, hitBase c q.2, (B q).col (0, 0), s)) t ∧
        (Y (q, t)).det ≠ 0 ∧
        (∀ i j, AnalyticAt ℂ (fun u => ((Y u)⁻¹ * Z u) i j) (q, t)) ∧
        (matDeriv 1 (fun s => (Y (q, s))⁻¹ * Z (q, s)) t).det ≠ 0 ∧
        opticalPotential (fun s => (Y (q, s))⁻¹ * Z (q, s)) t =
          (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (fun y => G (q.1, y))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => G (q.1, y)))
            (γ (q.1, hitBase c q.2, (B q).col (0, 0), t))))
            ((H (q, t)).col (0, 0)) ((H (q, t)).col (0, 0)) := by
  have hΩ' : IsOpen (Ω ×ˢ canonChart R c) := hΩ.prod (b5a_canonChart_isOpen R c)
  have hsnd : ∀ q : E × (Fin 5 → ℂ), AnalyticAt ℂ (fun u : E × (Fin 5 → ℂ) => hitBase c u.2) q :=
    fun q => AnalyticAt.comp (g := hitBase c) (f := Prod.snd) (b5a_hitBase_analytic c q.2)
      analyticAt_snd
  have hG' : ∀ i j, AnalyticOnNhd ℂ
      (fun z : (E × (Fin 5 → ℂ)) × Point => G (z.1.1, z.2) i j)
      ((Ω ×ˢ canonChart R c) ×ˢ ball (0 : Point) ρ) := by
    intro i j z hz
    have h11 : AnalyticAt ℂ (fun z : (E × (Fin 5 → ℂ)) × Point => z.1.1) z :=
      AnalyticAt.comp (g := fun u : E × (Fin 5 → ℂ) => u.1)
        (f := fun z : (E × (Fin 5 → ℂ)) × Point => z.1) analyticAt_fst analyticAt_fst
    exact AnalyticAt.comp (g := fun z => G z i j)
      (f := fun z : (E × (Fin 5 → ℂ)) × Point => (z.1.1, z.2))
      (hG i j (z.1.1, z.2) ⟨hz.1.1, hz.2⟩) (h11.prod analyticAt_snd)
  have hγ' : AnalyticOnNhd ℂ
      (fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => γ (z.1.1, z.2))
      ((Ω ×ˢ canonChart R c) ×ˢ flowDom R K T) := by
    intro z hz
    have h11 : AnalyticAt ℂ (fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => z.1.1) z :=
      AnalyticAt.comp (g := fun u : E × (Fin 5 → ℂ) => u.1)
        (f := fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => z.1) analyticAt_fst analyticAt_fst
    exact AnalyticAt.comp (g := γ)
      (f := fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => (z.1.1, z.2))
      (hγ (z.1.1, z.2) ⟨hz.1.1, hz.2⟩) (h11.prod analyticAt_snd)
  let B : E × (Fin 5 → ℂ) → Matrix Index Index ℂ := fun q =>
    markedInitialScreenBasis (F (q.1, hitBase c q.2)) c (hitDir q.2)
  have hB : ∀ i j, AnalyticOnNhd ℂ (fun q => B q i j) (Ω ×ˢ canonChart R c) := by
    intro i j q hq
    have hA : ∀ a b, AnalyticAt ℂ
        (fun u : E × (Fin 5 → ℂ) => F (u.1, hitBase c u.2) a b) q := fun a b =>
      AnalyticAt.comp (g := fun z => F z a b)
        (f := fun u : E × (Fin 5 → ℂ) => (u.1, hitBase c u.2))
        (hF a b (q.1, hitBase c q.2) ⟨hq.1, mem_ball_zero_iff.mpr hq.2.1⟩)
        (analyticAt_fst.prod (hsnd q))
    have hz : AnalyticAt ℂ (fun u : E × (Fin 5 → ℂ) => hitDir u.2) q :=
      (analyticAt_pi_iff.mp analyticAt_snd 3).prod (analyticAt_pi_iff.mp analyticAt_snd 4)
    exact anB (fun u => F (u.1, hitBase c u.2)) (fun u => hitDir u.2) q hA hz c i j
  have hgramq : ∀ q ∈ Ω ×ˢ canonChart R c,
      (B q).col (0, 0) = (F (q.1, hitBase c q.2)).mulVec (nullDir c (hitDir q.2)) ∧
      (B q).det ≠ 0 ∧
      (B q).transpose * G (q.1, hitBase c q.2) * B q = Matrix.of
        (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) := by
    intro q hq
    have hrad := ((hflow q.1 hq.1).2.2.2.2.2.1).2 (hitBase c q.2) (mem_ball_zero_iff.mpr hq.2.1)
    exact gram (G (q.1, hitBase c q.2)) (F (q.1, hitBase c q.2)) hrad.2.1 c (hitDir q.2)
  have hinit : ∀ q ∈ Ω ×ˢ canonChart R c, ‖hitBase c q.2‖ < R ∧ ‖(B q).col (0, 0)‖ < K ∧
      (B q).det ≠ 0 ∧
      (B q).transpose * G (q.1, hitBase c q.2) * B q = Matrix.of
        (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) := by
    intro q hq
    obtain ⟨hcol, hdet, hg⟩ := hgramq q hq
    refine ⟨hq.2.1, ?_, hdet, hg⟩
    rw [hcol]
    exact (hflow q.1 hq.1).2.2.2.2.2.2.2.1 c (hitBase c q.2) (hitDir q.2) hq.2.1 hq.2.2.1 hq.2.2.2
  obtain ⟨H, Y, V, Z, W, B', δ, hB'o, hKB', hB'Ω, hδ, hδT, hfull, hmain⟩ :=
    b5a_jointPhysicalGraph (G := fun z : (E × (Fin 5 → ℂ)) × Point => G (z.1.1, z.2))
      (F := fun z : (E × (Fin 5 → ℂ)) × Point => F (z.1.1, z.2))
      (γ := fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => γ (z.1.1, z.2))
      real inv sym ric hΩ' hT hG' hγ'
      (fun q hq => hflow q.1 hq.1) (fun q => hitBase c q.2) B (fun q _ => hsnd q) hB hinit
      hK hKΩ
  exact ⟨B, H, Y, V, Z, W, B', δ, hB'o, hKB', hB'Ω, hδ, hδT, fun q hq => (hgramq q hq).1,
    hfull, hmain⟩

private theorem b5a_metricPair_col (M B : Matrix Index Index ℂ) (i j : Index) :
    metricPair M (B.col i) (B.col j) = (B.transpose * M * B) i j := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-! ### Part 3: Pointwise physical ray conditions (W-free port from AN28/AN49) -/

private theorem b5a_mulVec_near (M : Matrix Index Index ℂ) (x : Point) {ε : ℝ}
    (hM : ∀ i j, ‖M i j - (1 : Matrix Index Index ℂ) i j‖ ≤ ε) :
    ‖M.mulVec x - x‖ ≤ 4 * ε * ‖x‖ := by
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (hM (0, 0) (0, 0))
  have hsub : M.mulVec x - x = (M - 1).mulVec x := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hsub]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hrow : (M - 1).mulVec x i = ∑ j, (M i j - (1 : Matrix Index Index ℂ) i j) * x j := rfl
  rw [hrow]
  calc ‖∑ j, (M i j - (1 : Matrix Index Index ℂ) i j) * x j‖
      ≤ ∑ j : Index, ‖(M i j - (1 : Matrix Index Index ℂ) i j) * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Index, ε * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hε
    _ = 4 * ε * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h4 : (Fintype.card Index : ℝ) = 4 := by
          simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
        rw [h4]; ring

private theorem b5a_spinor_norm (a : Bool) {ζ : ℂ} {r : ℝ} (h1 : 1 ≤ r) (hζ : ‖ζ‖ ≤ r)
    (s : SpinIndex) : ‖p1Spinor a ζ s‖ ≤ r := by
  unfold p1Spinor; split_ifs
  · simpa using h1
  · exact hζ

private theorem b5a_nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) {r : ℝ} (h1 : 1 ≤ r)
    (hz1 : ‖z.1‖ ≤ r) (hz2 : ‖z.2‖ ≤ r) : ‖nullDir c z‖ ≤ r * r := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  show ‖p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2‖ ≤ r * r
  rw [norm_mul]
  exact mul_le_mul (b5a_spinor_norm _ h1 hz1 _) (b5a_spinor_norm _ h1 hz2 _) (norm_nonneg _)
    (by linarith)

private theorem b5a_nullDir_hh (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  rcases c with ⟨i, j⟩; cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat]

private theorem b5a_nullDir_oh (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Other c.1, p1Hat c.2) = z.1 := by
  rcases c with ⟨i, j⟩; cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat, p1Other]

private theorem b5a_nullDir_ho (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  rcases c with ⟨i, j⟩; cases i <;> cases j <;> simp [nullDir, p1Spinor, p1Hat, p1Other]

private theorem b5a_vel_near {g : MetricField} {F : Point → Matrix Index Index ℂ}
    {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) {t : ℂ}
    (ht : ‖t‖ < T) (hη : ‖γ (hitBase c w) (canonDir F c w) t‖ < R) :
    ‖an28Vel F γ c w t - nullDir c (hitDir w)‖ ≤ 1 / 10 := by
  obtain ⟨_, _, _, _, _, _, _, speed, _, _, near, flowNear, _⟩ := hflow
  have hb : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K := speed c (hitBase c w) (hitDir w) hb hw.2.1 hw.2.2
  set n := nullDir c (hitDir w)
  set k := canonDir F c w
  set u := deriv (γ (hitBase c w) k) t
  have hN : ‖n‖ ≤ 65 / 64 * (65 / 64) := b5a_nullDir_norm c (hitDir w) (by norm_num) hd1 hd2
  have hkn : ‖k - n‖ ≤ 4 * (1 / 100) * ‖n‖ :=
    b5a_mulVec_near (F (hitBase c w)) n fun i j => (near _ hb i j).1
  have hdk : ‖u - k‖ ≤ 1 / 100 := (flowNear _ _ t hb hk ht).1
  have hun : ‖u - n‖ ≤ 1 / 100 + 4 * (1 / 100) * ‖n‖ := by
    have e : u - n = (u - k) + (k - n) := by abel
    rw [e]; exact (norm_add_le _ _).trans (add_le_add hdk hkn)
  have hu' : ‖u‖ ≤ ‖n‖ + ‖u - n‖ := by
    have e : u = n + (u - n) := by abel
    calc ‖u‖ = ‖n + (u - n)‖ := congrArg norm e
      _ ≤ ‖n‖ + ‖u - n‖ := norm_add_le _ _
  have hAu : ‖(F (γ (hitBase c w) k t))⁻¹.mulVec u - u‖ ≤ 4 * (1 / 100) * ‖u‖ :=
    b5a_mulVec_near _ u fun i j => (near _ hη i j).2
  have hv : an28Vel F γ c w t = (F (γ (hitBase c w) k t))⁻¹.mulVec u := rfl
  have e : an28Vel F γ c w t - n =
      ((F (γ (hitBase c w) k t))⁻¹.mulVec u - u) + (u - n) := by rw [hv]; abel
  rw [e]
  have hn0 : 0 ≤ ‖n‖ := norm_nonneg _
  calc ‖((F (γ (hitBase c w) k t))⁻¹.mulVec u - u) + (u - n)‖
      ≤ ‖(F (γ (hitBase c w) k t))⁻¹.mulVec u - u‖ + ‖u - n‖ := norm_add_le _ _
    _ ≤ 1 / 10 := by linarith

private theorem b5a_ray_conditions (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ : ℝ} (hb : ‖hitBase c w‖ < δ₁) (h18 : 18 * δ₁ < R / 5)
    (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) :
    ∀ u ∈ ball (0 : ℂ) (4 * δ₁), AnalyticAt ℂ (an49Lab F γ c w) u ∧
      ‖γ (hitBase c w) (canonDir F c w) u‖ < R / 5 ∧ an28Amp F γ c w u ≠ 0 ∧
      ‖(an49Lab F γ c w u).1‖ < 5 / 4 ∧ ‖(an49Lab F γ c w u).2‖ < 5 / 4 ∧
      ‖-an28Amp F γ c w u * u‖ < T := by
  intro t htb
  have ht4 : ‖t‖ < 4 * δ₁ := mem_ball_zero_iff.mp htb
  have hest := est g F γ ρ₀ R K T hflow
  have hflow' := hflow
  obtain ⟨pos, budget, _, _, _, radial, _, speed, _, regular, _, _, _⟩ := hflow'
  have hbR : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K := speed c (hitBase c w) (hitDir w) hbR hw.2.1 hw.2.2
  have hk' : ‖canonDir F c w‖ ≤ 104 / 25 := (hest.1 c w hbR hw.2.1 hw.2.2).1
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have htT : ‖t‖ < T := by linarith [pos, budget]
  set b := hitBase c w
  set k := canonDir F c w
  set η := γ b k
  have hpos : ‖η t - b - t • k‖ ≤ ‖t‖ / 100 := hest.2.1 b k t hbR hk htT
  have hηt : ‖η t‖ < R / 5 := by
    have e : η t = b + t • k + (η t - b - t • k) := by abel
    have h1 : ‖η t‖ ≤ ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by
      calc ‖η t‖ = ‖b + t • k + (η t - b - t • k)‖ := congrArg norm e
        _ ≤ ‖b + t • k‖ + ‖η t - b - t • k‖ := norm_add_le _ _
        _ ≤ ‖b‖ + ‖t • k‖ + ‖t‖ / 100 := add_le_add (norm_add_le _ _) hpos
        _ = ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by rw [norm_smul]
    have h2 : ‖t‖ * ‖k‖ ≤ 4 * δ₁ * (104 / 25) :=
      mul_le_mul ht4.le hk' (norm_nonneg _) (by linarith)
    linarith
  have hηR : ‖η t‖ < R := by linarith [pos]
  have hvn := b5a_vel_near hflow c hw hd1 hd2 htT hηR
  set n := nullDir c (hitDir w) with hn
  have hcomp (p : Index) : ‖an28Vel F γ c w t p - n p‖ ≤ 1 / 10 := by
    have h := norm_le_pi_norm (an28Vel F γ c w t - n) p
    rw [Pi.sub_apply] at h; exact h.trans hvn
  have ha1 : ‖an28Amp F γ c w t - 1‖ ≤ 1 / 10 := by
    have h := hcomp (p1Hat c.1, p1Hat c.2); rw [hn, b5a_nullDir_hh] at h; exact h
  have halow : 9 / 10 ≤ ‖an28Amp F γ c w t‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (an28Amp F γ c w t); rw [norm_sub_rev, norm_one] at h; linarith
  have hahigh : ‖an28Amp F γ c w t‖ ≤ 11 / 10 := by
    have h := norm_sub_norm_le (an28Amp F γ c w t) 1; rw [norm_one] at h; linarith
  have ha0 : an28Amp F γ c w t ≠ 0 := by intro h; rw [h, norm_zero] at halow; linarith
  have hapos : 0 < ‖an28Amp F γ c w t‖ := by linarith
  have hq1 : ‖(an49Lab F γ c w t).1‖ < 5 / 4 := by
    have h := hcomp (p1Other c.1, p1Hat c.2); rw [hn, b5a_nullDir_oh] at h
    have h' : ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2)‖ ≤ ‖w 3‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (an28Vel F γ c w t (p1Other c.1, p1Hat c.2)) (hitDir w).1
      change ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2)‖ - ‖w 3‖ ≤ _ at h3; linarith
    change ‖an28Vel F γ c w t (p1Other c.1, p1Hat c.2) / an28Amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]; linarith
  have hq2 : ‖(an49Lab F γ c w t).2‖ < 5 / 4 := by
    have h := hcomp (p1Hat c.1, p1Other c.2); rw [hn, b5a_nullDir_ho] at h
    have h' : ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2)‖ ≤ ‖w 4‖ + 1 / 10 := by
      have h3 := norm_sub_norm_le (an28Vel F γ c w t (p1Hat c.1, p1Other c.2)) (hitDir w).2
      change ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2)‖ - ‖w 4‖ ≤ _ at h3; linarith
    change ‖an28Vel F γ c w t (p1Hat c.1, p1Other c.2) / an28Amp F γ c w t‖ < 5 / 4
    rw [norm_div, div_lt_iff₀ hapos]; linarith
  have hback : ‖-an28Amp F γ c w t * t‖ < T := by
    rw [norm_mul, norm_neg]
    have h1 : ‖an28Amp F γ c w t‖ * ‖t‖ ≤ 11 / 10 * (4 * δ₁) :=
      mul_le_mul hahigh ht4.le (norm_nonneg _) (by norm_num)
    linarith [pos, budget]
  have symplectic : metric.det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  have detF : (F (η t)).det ≠ 0 := by
    have gram := (radial.2 (η t) (mem_ball_zero_iff.mpr hηR)).2.1
    have dets := congrArg Matrix.det gram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at dets
    intro h; rw [h, zero_mul, zero_mul] at dets; exact symplectic dets.symm
  have ηA : AnalyticAt ℂ η t :=
    AnalyticAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => (b, k, s)) (regular (b, k, t) ⟨hbR, hk, htT⟩)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have current (j : Index) : AnalyticAt ℂ (fun s => deriv η s j) t :=
    ((ContinuousLinearMap.proj j : Point →L[ℂ] ℂ).analyticAt _).comp ηA.deriv
  have regularF (i j : Index) : AnalyticAt ℂ (fun s => F (η s) i j) t :=
    AnalyticAt.comp (g := fun y => F y i j) (f := η)
      ((radial.2 (η t) (mem_ball_zero_iff.mpr hηR)).1 i j) ηA
  have vA (i : Index) : AnalyticAt ℂ (fun s => an28Vel F γ c w s i) t := by
    change AnalyticAt ℂ (fun s => ∑ j, (F (η s))⁻¹ i j * deriv η s j) t
    exact Finset.analyticAt_fun_sum _ fun j _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component (fun s => F (η s)) regularF detF
        i j).fun_mul (current j)
  have aA : AnalyticAt ℂ (an28Amp F γ c w) t := vA (p1Hat c.1, p1Hat c.2)
  exact ⟨((vA (p1Other c.1, p1Hat c.2)).div aA ha0).prod
    ((vA (p1Hat c.1, p1Other c.2)).div aA ha0), hηt, ha0, hq1, hq2, hback⟩

/-! ### Part 4: Joint analyticity of opticalPotential and gluing of nonzero-potential F_0 -/

private def b5a_tDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E × ℂ → F) : E × ℂ → F :=
  fun v => fderiv ℂ f v (0, 1)

private theorem b5a_tDeriv_analyticOnNhd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set (E × ℂ)} {f : E × ℂ → F}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (b5a_tDeriv f) U :=
  (ContinuousLinearMap.apply ℂ F ((0 : E), (1 : ℂ))).comp_analyticOnNhd hf.fderiv

private theorem b5a_iteratedDeriv_eq_tDeriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {U : Set (E × ℂ)} (hU : IsOpen U)
    {f : E × ℂ → F} (hf : AnalyticOnNhd ℂ f U) :
    ∀ n : ℕ, AnalyticOnNhd ℂ (b5a_tDeriv^[n] f) U ∧
      ∀ q v, (q, v) ∈ U → iteratedDeriv n (fun s => f (q, s)) v = (b5a_tDeriv^[n] f) (q, v) := by
  intro n
  induction n with
  | zero => exact ⟨hf, fun _ _ _ => rfl⟩
  | succ n ih =>
    have hAn : AnalyticOnNhd ℂ (b5a_tDeriv^[n + 1] f) U := by
      rw [Function.iterate_succ']
      exact b5a_tDeriv_analyticOnNhd ih.1
    refine ⟨hAn, fun q v hqv => ?_⟩
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hnhds : ∀ᶠ s in 𝓝 v, (q, s) ∈ U :=
      (hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hqv
    have heq : iteratedDeriv n (fun s => f (q, s)) =ᶠ[𝓝 v] fun s => (b5a_tDeriv^[n] f) (q, s) := by
      filter_upwards [hnhds] with s hs using ih.2 q s hs
    rw [heq.deriv_eq]
    have hFd := (ih.1 (q, v) hqv).differentiableAt.hasFDerivAt
    have hi : HasFDerivAt (fun s : ℂ => (q, s)) (ContinuousLinearMap.inr ℂ E ℂ) v :=
      hasFDerivAt_prodMk_right q v
    have hc := (HasFDerivAt.comp (f := fun s : ℂ => (q, s)) v hFd hi).hasDerivAt
    have hc' : HasDerivAt (fun s => (b5a_tDeriv^[n] f) (q, s))
        ((fderiv ℂ (b5a_tDeriv^[n] f) (q, v)) (0, 1)) v :=
      hc.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simpa [b5a_tDeriv] using hc'.deriv

private theorem b5a_mat2_mul_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix (Fin 2) (Fin 2) ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) (i j : Fin 2) :
    AnalyticAt ℂ (fun y => (A y * B y) i j) x := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

private theorem b5a_opticalPotential_analyticOnNhd {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set (E × ℂ)} (hU : IsOpen U)
    (S : E × ℂ → Fin 2 → Fin 2 → ℂ)
    (hS : ∀ a b, AnalyticOnNhd ℂ (fun v => S v a b) U)
    (hdet : ∀ q v, (q, v) ∈ U → (matDeriv 1 (fun s => S (q, s)) v).det ≠ 0) :
    AnalyticOnNhd ℂ (fun w : E × ℂ => opticalPotential (fun s => S (w.1, s)) w.2) U := by
  have hSall : AnalyticOnNhd ℂ S U := fun w hw =>
    analyticAt_pi_iff.mpr fun a => analyticAt_pi_iff.mpr fun b => hS a b w hw
  obtain ⟨hS1, hE1⟩ := b5a_iteratedDeriv_eq_tDeriv hU hSall 1
  obtain ⟨hS2, hE2⟩ := b5a_iteratedDeriv_eq_tDeriv hU hSall 2
  obtain ⟨hS3, hE3⟩ := b5a_iteratedDeriv_eq_tDeriv hU hSall 3
  let M1 : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w => Matrix.of (b5a_tDeriv^[1] S w)
  let M2 : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w => Matrix.of (b5a_tDeriv^[2] S w)
  let M3 : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w => Matrix.of (b5a_tDeriv^[3] S w)
  let κ_aux : E × ℂ → ℂ := fun w =>
    (1 / 2 : ℂ) * (((1 / 2 : ℂ) • ((M1 w)⁻¹ * M3 w) -
      (3 / 4 : ℂ) • (((M1 w)⁻¹ * M2 w) * ((M1 w)⁻¹ * M2 w))).trace)
  intro w hw
  have h1e : ∀ a b, AnalyticAt ℂ (fun u => M1 u a b) w := fun a b =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hS1 w hw) a) b
  have h2e : ∀ a b, AnalyticAt ℂ (fun u => M2 u a b) w := fun a b =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hS2 w hw) a) b
  have h3e : ∀ a b, AnalyticAt ℂ (fun u => M3 u a b) w := fun a b =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hS3 w hw) a) b
  have hd1 : (M1 w).det ≠ 0 := by
    have he : M1 w = matDeriv 1 (fun s => S (w.1, s)) w.2 := by
      simp only [M1, matDeriv, hE1 w.1 w.2 hw]
    rw [he]; exact hdet w.1 w.2 hw
  have h1i : ∀ a b, AnalyticAt ℂ (fun u => (M1 u)⁻¹ a b) w := fun a b =>
    AnalyticMatrixInverse.analyticAt_inverse_component M1 h1e hd1 a b
  have h13 : ∀ a b, AnalyticAt ℂ (fun u => ((M1 u)⁻¹ * M3 u) a b) w :=
    b5a_mat2_mul_analytic h1i h3e
  have h12 : ∀ a b, AnalyticAt ℂ (fun u => ((M1 u)⁻¹ * M2 u) a b) w :=
    b5a_mat2_mul_analytic h1i h2e
  have h12sq : ∀ a b, AnalyticAt ℂ (fun u => (((M1 u)⁻¹ * M2 u) * ((M1 u)⁻¹ * M2 u)) a b) w :=
    b5a_mat2_mul_analytic h12 h12
  have hκA : AnalyticAt ℂ κ_aux w := by
    have htr : ∀ i : Fin 2, AnalyticAt ℂ (fun u =>
        ((1 / 2 : ℂ) • ((M1 u)⁻¹ * M3 u) -
          (3 / 4 : ℂ) • (((M1 u)⁻¹ * M2 u) * ((M1 u)⁻¹ * M2 u))) i i) w := fun i =>
      (analyticAt_const.mul (h13 i i)).sub (analyticAt_const.mul (h12sq i i))
    have hsum : AnalyticAt ℂ (fun u =>
        (((1 / 2 : ℂ) • ((M1 u)⁻¹ * M3 u) -
          (3 / 4 : ℂ) • (((M1 u)⁻¹ * M2 u) * ((M1 u)⁻¹ * M2 u))).trace)) w := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact (htr 0).add (htr 1)
    exact analyticAt_const.mul hsum
  refine hκA.congr ?_
  filter_upwards [hU.mem_nhds hw] with u hu
  simp only [κ_aux, opticalPotential, matrixSchwarzian, matDeriv, M1, M2, M3,
    hE1 u.1 u.2 hu, hE2 u.1 u.2 hu, hE3 u.1 u.2 hu]

private theorem b5a_glue_fundamental
    (clockFund : T_5_3_clocked_optical_fundamental)
    (eqPot : T_5_3_optical_fundamental_eq_on_same_potential)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {Ω_1 K₀ : Set E} (hΩ : IsOpen Ω_1) (hK : IsCompact K₀) (hKne : K₀.Nonempty) (hKΩ : K₀ ⊆ Ω_1)
    {r_max : ℝ} (hr_max : 0 < r_max) (κ : E × ℂ → ℂ)
    (hκ : AnalyticOnNhd ℂ κ (Ω_1 ×ˢ ball (0 : ℂ) r_max)) :
    ∃ (W : Set E) (r_ode : ℝ) (F_0 : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsOpen W ∧ K₀ ⊆ W ∧ W ⊆ Ω_1 ∧ 0 < r_ode ∧ r_ode ≤ r_max ∧
      (∀ a b, AnalyticOnNhd ℂ (fun w => F_0 w a b) (W ×ˢ ball (0 : ℂ) r_ode)) ∧
      ∀ q ∈ W, IsOpticalFundamentalOn (ball (0 : ℂ) r_ode) (fun t => κ (q, t))
        (fun t => F_0 (q, t)) := by
  have hloc : ∀ p : E, p ∈ K₀ → ∃ (F_p : E × ℂ → Fin 2 → Fin 2 → ℂ) (r_p : ℝ),
      0 < r_p ∧ AnalyticOnNhd ℂ F_p (ball p r_p ×ˢ ball (0 : ℂ) r_p) ∧
      ∀ q ∈ ball p r_p, IsOpticalFundamentalOn (ball (0 : ℂ) r_p) (fun t => κ (q, t))
        (fun t => F_p (q, t)) :=
    fun p hp => clockFund κ p (hκ (p, 0) ⟨hKΩ hp, mem_ball_self hr_max⟩)
  choose F_loc r_loc hr_pos hF_an hF_ode using hloc
  have hcov : K₀ ⊆ ⋃ p : K₀, ball p.1 (r_loc p.1 p.2) := fun p hp =>
    mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (hr_pos p hp)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun p : K₀ => ball p.1 (r_loc p.1 p.2))
    (fun _ => isOpen_ball) hcov
  have hsne : s.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hKne
    have hm := hs hp₀
    simp only [mem_iUnion] at hm
    obtain ⟨q, hqs, _⟩ := hm
    exact ⟨q, hqs⟩
  let r_ode : ℝ := min r_max (s.inf' hsne fun p => r_loc p.1 p.2)
  have hr_ode : 0 < r_ode := lt_min hr_max ((Finset.lt_inf'_iff hsne).mpr fun p _ => hr_pos p.1 p.2)
  have hr_le : ∀ p ∈ s, r_ode ≤ r_loc p.1 p.2 := fun p hp =>
    (min_le_right _ _).trans (Finset.inf'_le _ hp)
  let W : Set E := Ω_1 ∩ ⋃ p ∈ s, ball p.1 (r_loc p.1 p.2)
  have hWo : IsOpen W := hΩ.inter (isOpen_biUnion fun _ _ => isOpen_ball)
  classical
  let F_0 : E × ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w =>
    if h : ∃ p ∈ s, w.1 ∈ ball p.1 (r_loc p.1 p.2) then Matrix.of (F_loc h.choose.1 h.choose.2 w)
    else 0
  have hAgree : ∀ p ∈ s, ∀ q ∈ ball p.1 (r_loc p.1 p.2), ∀ v ∈ ball (0 : ℂ) r_ode,
      F_0 (q, v) = Matrix.of (F_loc p.1 p.2 (q, v)) := by
    intro p hp q hq v hv
    have hex : ∃ p' ∈ s, q ∈ ball p'.1 (r_loc p'.1 p'.2) := ⟨p, hp, hq⟩
    have hval : F_0 (q, v) = Matrix.of (F_loc hex.choose.1 hex.choose.2 (q, v)) :=
      b5a_dite_pos hex
    rw [hval]
    obtain ⟨hp', hq'⟩ := hex.choose_spec
    have hsub : ∀ p'' ∈ s, ∀ q'' ∈ ball p''.1 (r_loc p''.1 p''.2),
        IsOpticalFundamentalOn (ball (0 : ℂ) r_ode) (fun t => κ (q'', t))
          (fun t => Matrix.of (F_loc p''.1 p''.2 (q'', t))) := by
      intro p'' hp'' q'' hq''
      obtain ⟨_, _, h0, hder⟩ := hF_ode p''.1 p''.2 q'' hq''
      exact ⟨isOpen_ball, mem_ball_self hr_ode, h0, fun t ht j =>
        hder t (ball_subset_ball (hr_le p'' hp'') ht) j⟩
    exact eqPot (ball (0 : ℂ) r_ode) (fun t => κ (q, t)) _ _
      (convex_ball (0 : ℂ) r_ode).isPreconnected
      (hsub _ hp' q hq') (hsub p hp q hq) hv
  refine ⟨W, r_ode, F_0, hWo, subset_inter hKΩ hs, inter_subset_left, hr_ode, min_le_left _ _,
    ?_, ?_⟩
  · intro a b w hw
    have hwU : w.1 ∈ ⋃ p ∈ s, ball p.1 (r_loc p.1 p.2) := hw.1.2
    simp only [mem_iUnion] at hwU
    obtain ⟨p, hp, hqp⟩ := hwU
    have hV : IsOpen (ball p.1 (r_loc p.1 p.2) ×ˢ ball (0 : ℂ) r_ode) :=
      isOpen_ball.prod isOpen_ball
    have hA : AnalyticAt ℂ (fun u : E × ℂ => F_loc p.1 p.2 u a b) w :=
      analyticAt_pi_iff.mp (analyticAt_pi_iff.mp
        (hF_an p.1 p.2 w ⟨hqp, ball_subset_ball (hr_le p hp) hw.2⟩) a) b
    refine hA.congr ?_
    filter_upwards [hV.mem_nhds ⟨hqp, hw.2⟩] with u hu
    exact congrFun (congrFun (hAgree p hp u.1 hu.1 u.2 hu.2).symm a) b
  · intro q hq
    have hqU : q ∈ ⋃ p ∈ s, ball p.1 (r_loc p.1 p.2) := hq.2
    simp only [mem_iUnion] at hqU
    obtain ⟨p, hp, hqp⟩ := hqU
    obtain ⟨_, _, h0, hder⟩ := hF_ode p.1 p.2 q hqp
    refine ⟨isOpen_ball, mem_ball_self hr_ode, ?_, fun t ht j => ?_⟩
    · show F_0 (q, 0) = 1
      rw [hAgree p hp q hqp 0 (mem_ball_self hr_ode)]; exact h0
    · obtain ⟨hd0, hd1⟩ := hder t (ball_subset_ball (hr_le p hp) ht) j
      have hev : ∀ᶠ s' in 𝓝 t, F_0 (q, s') = Matrix.of (F_loc p.1 p.2 (q, s')) := by
        filter_upwards [isOpen_ball.mem_nhds ht] with s' hs' using hAgree p hp q hqp s' hs'
      have hat : F_0 (q, t) = Matrix.of (F_loc p.1 p.2 (q, t)) := hAgree p hp q hqp t ht
      refine ⟨?_, ?_⟩
      · show HasDerivAt (fun s' => F_0 (q, s') 0 j) (F_0 (q, t) 1 j) t
        rw [hat]
        exact hd0.congr_of_eventuallyEq (hev.mono fun s' hs' => congrFun (congrFun hs' 0) j)
      · show HasDerivAt (fun s' => F_0 (q, s') 1 j) (-(κ (q, t) * F_0 (q, t) 0 j)) t
        rw [hat]
        exact hd1.congr_of_eventuallyEq (hev.mono fun s' hs' => congrFun (congrFun hs' 1) j)

/-! ### Part 5: Rescaling optical fundamental matrix by linear clock scale `a_u` -/

private theorem b5a_rescale_fundamental
    (projCov : T_5_3_projective_covariance)
    {S_0 : ℂ → Fin 2 → Fin 2 → ℂ} {S_u : ℂ → Fin 2 → Fin 2 → ℂ}
    {F_0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {r_ode r_u : ℝ} {a_u : ℂ}
    (ha_u : a_u ≠ 0) (hr_u : 0 < r_u) (hru_ode : r_u ≤ ‖a_u‖ * r_ode)
    (hS0_an : ∀ v ∈ ball (0 : ℂ) r_ode, AnalyticAt ℂ S_0 v ∧ (matDeriv 1 S_0 v).det ≠ 0)
    (hEq : ∀ u ∈ ball (0 : ℂ) r_u, S_u u = S_0 (u / a_u))
    (hF0 : IsOpticalFundamentalOn (ball (0 : ℂ) r_ode) (opticalPotential S_0) F_0) :
    IsOpticalFundamentalOn (ball (0 : ℂ) r_u) (opticalPotential S_u)
      (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (u / a_u) * !![(1 : ℂ), 0; 0, a_u]) := by
  have ha_pos : 0 < ‖a_u‖ := norm_pos_iff.mpr ha_u
  have hdiv_mem : ∀ u ∈ ball (0 : ℂ) r_u, u / a_u ∈ ball (0 : ℂ) r_ode := by
    intro u hu
    rw [mem_ball_zero_iff, norm_div]
    rw [mem_ball_zero_iff] at hu
    exact (div_lt_iff₀ ha_pos).mpr (lt_of_lt_of_le hu (by linarith))
  refine ⟨isOpen_ball, mem_ball_self hr_u, ?_, fun u hu j => ?_⟩
  · simp only [zero_div, hF0.2.2.1, Matrix.mul_one]
    ext a b; fin_cases a <;> fin_cases b <;> simp [ha_u]
  · have hv : u / a_u ∈ ball (0 : ℂ) r_ode := hdiv_mem u hu
    have hpot : opticalPotential S_u u = (a_u⁻¹) ^ 2 * opticalPotential S_0 (u / a_u) := by
      have hev : S_u =ᶠ[𝓝 u] (S_0 ∘ fun s => s / a_u) := by
        filter_upwards [isOpen_ball.mem_nhds hu] with s hs using hEq s hs
      have hpeq : opticalPotential S_u u = opticalPotential (S_0 ∘ fun s => s / a_u) u := by
        simp only [opticalPotential, matrixSchwarzian, matDeriv,
          hev.iteratedDeriv_eq 1, hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3]
      rw [hpeq]
      have hf_an : AnalyticAt ℂ (fun s : ℂ => s / a_u) u := analyticAt_id.div analyticAt_const ha_u
      have hfd : ∀ s : ℂ, deriv (fun t : ℂ => t / a_u) s = a_u⁻¹ := fun s => by
        have h := ((hasDerivAt_id s).div_const a_u).deriv
        simp only [one_div] at h; exact h
      have hfd1 : deriv (fun t : ℂ => t / a_u) u = a_u⁻¹ := hfd u
      have hfd2 : iteratedDeriv 2 (fun t : ℂ => t / a_u) u = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have : deriv (fun t : ℂ => t / a_u) = fun _ => a_u⁻¹ := funext hfd
        rw [this, deriv_const]
      have hfd3 : iteratedDeriv 3 (fun t : ℂ => t / a_u) u = 0 := by
        rw [iteratedDeriv_succ]
        have h2 : iteratedDeriv 2 (fun t : ℂ => t / a_u) = fun _ => (0 : ℂ) := by
          funext s
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have : deriv (fun t : ℂ => t / a_u) = fun _ => a_u⁻¹ := funext hfd
          rw [this, deriv_const]
        rw [h2, deriv_const]
      have hcov := (projCov S_0 (fun s => s / a_u) u (hS0_an _ hv).1 hf_an
        (by rw [hfd1]; exact inv_ne_zero ha_u) (hS0_an _ hv).2).2
      rw [hfd1, hfd2, hfd3] at hcov
      simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero] at hcov
      have hsqne : (a_u⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero ha_u)
      have hmul := congrArg (fun z => (a_u⁻¹) ^ 2 * z) hcov
      simp only [mul_inv_cancel_left₀ hsqne] at hmul
      exact hmul.symm
    have hdivD : HasDerivAt (fun s : ℂ => s / a_u) a_u⁻¹ u := by
      simpa [one_div] using (hasDerivAt_id u).div_const a_u
    have hEntry : ∀ s : ℂ,
        (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 0 = F_0 (s / a_u) 0 0 ∧
        (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 1 = a_u * F_0 (s / a_u) 0 1 ∧
        (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 0 = a_u⁻¹ * F_0 (s / a_u) 1 0 ∧
        (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 1 = F_0 (s / a_u) 1 1 := by
      intro s
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ⟨by ring, by ring, by ring, ?_⟩
      field_simp [ha_u]; ring
    have h00 : (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 0) =
        fun s => F_0 (s / a_u) 0 0 := funext fun s => (hEntry s).1
    have h01 : (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 1) =
        fun s => a_u * F_0 (s / a_u) 0 1 := funext fun s => (hEntry s).2.1
    have h10 : (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 0) =
        fun s => a_u⁻¹ * F_0 (s / a_u) 1 0 := funext fun s => (hEntry s).2.2.1
    have h11 : (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 1) =
        fun s => F_0 (s / a_u) 1 1 := funext fun s => (hEntry s).2.2.2
    fin_cases j
    · obtain ⟨hd0, hd1⟩ := hF0.2.2.2 (u / a_u) hv 0
      have hc0 : HasDerivAt (fun s => F_0 (s / a_u) 0 0) (F_0 (u / a_u) 1 0 * a_u⁻¹) u :=
        HasDerivAt.comp (h₂ := fun s => F_0 s 0 0) (h := fun s => s / a_u) u hd0 hdivD
      have hc1 : HasDerivAt (fun s => F_0 (s / a_u) 1 0)
          (-(opticalPotential S_0 (u / a_u) * F_0 (u / a_u) 0 0) * a_u⁻¹) u :=
        HasDerivAt.comp (h₂ := fun s => F_0 s 1 0) (h := fun s => s / a_u) u hd1 hdivD
      show HasDerivAt (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 0)
          ((!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (u / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 0) u ∧
        HasDerivAt (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 0)
          (-(opticalPotential S_u u *
            (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (u / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 0)) u
      rw [h00, h10, (hEntry u).1, (hEntry u).2.2.1]
      refine ⟨by simpa [mul_comm] using hc0, ?_⟩
      have h' := hc1.const_mul a_u⁻¹
      convert h' using 1
      rw [hpot]; ring
    · obtain ⟨hd0, hd1⟩ := hF0.2.2.2 (u / a_u) hv 1
      have hc0 : HasDerivAt (fun s => F_0 (s / a_u) 0 1) (F_0 (u / a_u) 1 1 * a_u⁻¹) u :=
        HasDerivAt.comp (h₂ := fun s => F_0 s 0 1) (h := fun s => s / a_u) u hd0 hdivD
      have hc1 : HasDerivAt (fun s => F_0 (s / a_u) 1 1)
          (-(opticalPotential S_0 (u / a_u) * F_0 (u / a_u) 0 1) * a_u⁻¹) u :=
        HasDerivAt.comp (h₂ := fun s => F_0 s 1 1) (h := fun s => s / a_u) u hd1 hdivD
      show HasDerivAt (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 1)
          ((!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (u / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 1) u ∧
        HasDerivAt (fun s => (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (s / a_u) * !![(1 : ℂ), 0; 0, a_u]) 1 1)
          (-(opticalPotential S_u u *
            (!![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 (u / a_u) * !![(1 : ℂ), 0; 0, a_u]) 0 1)) u
      rw [h01, h11, (hEntry u).2.1, (hEntry u).2.2.2]
      refine ⟨?_, ?_⟩
      · have h' := hc0.const_mul a_u
        convert h' using 1
        field_simp [ha_u]
      · convert hc1 using 1
        rw [hpot]; field_simp [ha_u]

/-! ### Part 6: Per-chart packaging of clock, potential, and F_0 (modularized) -/

private theorem b5a_chart_clock_setup
    (clockFam : T_6_2_an18_clock_family)
    {k : ℕ} {P : GenerationPresentation}
    {η₁ ρ₀ R_hit T_hit η_e ρE η_1 δ_1 ρ_jac : ℝ}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    {U_mid U_1 : Set (GenerationParam k)}
    (hU_1o : IsOpen U_1) (hU_1mid : U_1 ⊆ U_mid)
    (_hη_1 : 0 < η_1) (hη_1e : η_1 ≤ η_e) (hη_e1 : η_e ≤ η₁)
    (hρ_jac : 0 < ρ_jac) (hρ_T : ρ_jac ≤ T_hit)
    (hFA : ∀ a b, AnalyticOnNhd ℂ (fun q => F_hit q a b) ((U_mid ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) R_hit))
    (hγA : AnalyticOnNhd ℂ γ_hit ((U_mid ×ˢ ball (0 : ℂ) η₁) ×ˢ flowDom R_hit 5 T_hit))
    (hE4A : AnalyticOnNhd ℂ E4 ((U_mid ×ˢ ball (0 : ℂ) η_e) ×ˢ ball (0 : MPt) ρE))
    (hdensA : AnalyticOnNhd ℂ dens ((U_mid ×ˢ ball (0 : ℂ) η_e) ×ˢ ball (0 : MPt) ρE))
    (i : K5Chart)
    (hChart : launchPhysicalTube δ_1 (3 / 2) ⊆ canonChart R_hit (P.physicalChart i))
    (hSpeed : ∀ q ∈ (U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2),
      ‖canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2‖ < 5)
    (hRayB : ∀ q ∈ (U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2),
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        let η_t := γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)
        ‖η_t‖ < ρ₀ ∧ ‖η_t‖ < ρE ∧ ‖E4 (q.1, η_t)‖ < ρE ∧
        ‖dens (q.1, E4 (q.1, η_t)) ^ 2 - 1‖ ≤ 1 / 2) :
    let Ω_1 : Set ((GenerationParam k × ℂ) × P9Pt) :=
      (U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2)
    let η_phys : ((GenerationParam k × ℂ) × P9Pt) → ℂ → Point :=
      fun q t => γ_hit (q.1, hitBase (P.physicalChart i) q.2,
        canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)
    let Φ_phys : ((GenerationParam k × ℂ) × P9Pt) → ℂ → ℂ :=
      fun q t => dens (q.1, E4 (q.1, η_phys q t))
    let rate_phys : ((GenerationParam k × ℂ) × P9Pt) → ℂ → ℂ := fun q t => (Φ_phys q t) ^ 2
    AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => Φ_phys v.1 v.2)
      (Ω_1 ×ˢ ball (0 : ℂ) ρ_jac) ∧
    ∃ T_0 : ((GenerationParam k × ℂ) × P9Pt) × ℂ → ℂ,
      AnalyticOnNhd ℂ T_0 (Ω_1 ×ˢ ball (0 : ℂ) (ρ_jac / 2)) ∧
      (∀ q ∈ Ω_1, ∀ v ∈ ball (0 : ℂ) (ρ_jac / 2),
        T_0 (q, v) ∈ ball (0 : ℂ) ρ_jac ∧ deriv (fun s => T_0 (q, s)) v ≠ 0) ∧
      (∀ q ∈ Ω_1, ∀ ρX : ℝ, 0 < ρX → ρX ≤ ρ_jac → ∀ v ∈ ball (0 : ℂ) (ρX / 2),
        an20ClockInv1 (rate_phys q) ρX v = T_0 (q, v)) := by
  intro Ω_1 η_phys Φ_phys rate_phys
  have hΩ_1o : IsOpen Ω_1 := (hU_1o.prod isOpen_ball).prod (b5a_launchTube_isOpen δ_1 (3 / 2))
  have hη_an : AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => η_phys v.1 v.2)
      (Ω_1 ×ˢ ball (0 : ℂ) ρ_jac) := by
    intro v hv
    have hq1 : v.1.1 ∈ U_mid ×ˢ ball (0 : ℂ) η₁ :=
      ⟨hU_1mid hv.1.1.1, ball_subset_ball (hη_1e.trans hη_e1) hv.1.1.2⟩
    have hwc : v.1.2 ∈ canonChart R_hit (P.physicalChart i) := hChart hv.1.2
    have h11 : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => w.1.1) v :=
      AnalyticAt.comp (g := Prod.fst) (f := Prod.fst) analyticAt_fst analyticAt_fst
    have h12 : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => w.1.2) v :=
      AnalyticAt.comp (g := Prod.snd) (f := Prod.fst) analyticAt_snd analyticAt_fst
    have hhb : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        hitBase (P.physicalChart i) w.1.2) v :=
      AnalyticAt.comp (g := hitBase (P.physicalChart i))
        (f := fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => w.1.2)
        (b5a_hitBase_analytic _ v.1.2) h12
    have hF_ev : ∀ a b, AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        F_hit (w.1.1, hitBase (P.physicalChart i) w.1.2) a b) v := fun a b =>
      AnalyticAt.comp (g := fun z => F_hit z a b)
        (f := fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => (w.1.1, hitBase (P.physicalChart i) w.1.2))
        (hFA a b _ ⟨hq1, mem_ball_zero_iff.mpr hwc.1⟩) (h11.prod hhb)
    have hnull : ∀ b : Index, AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        nullDir (P.physicalChart i) (hitDir w.1.2) b) v := by
      intro b
      have h3 : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => w.1.2 3) v :=
        analyticAt_pi_iff.mp h12 3
      have h4 : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => w.1.2 4) v :=
        analyticAt_pi_iff.mp h12 4
      show AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        p1Spinor (P.physicalChart i).1 (w.1.2 3) b.1 * p1Spinor (P.physicalChart i).2 (w.1.2 4) b.2) v
      have hs1 : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
          p1Spinor (P.physicalChart i).1 (w.1.2 3) b.1) v := by
        unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact h3
      have hs2 : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
          p1Spinor (P.physicalChart i).2 (w.1.2 4) b.2) v := by
        unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact h4
      exact hs1.mul hs2
    have hdir : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        canonDir (fun x => F_hit (w.1.1, x)) (P.physicalChart i) w.1.2) v := by
      rw [analyticAt_pi_iff]
      intro a
      show AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => ∑ b : Index,
        F_hit (w.1.1, hitBase (P.physicalChart i) w.1.2) a b *
          nullDir (P.physicalChart i) (hitDir w.1.2) b) v
      exact Finset.analyticAt_fun_sum _ fun b _ => (hF_ev a b).mul (hnull b)
    have harg : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        (w.1.1, (hitBase (P.physicalChart i) w.1.2,
          canonDir (fun x => F_hit (w.1.1, x)) (P.physicalChart i) w.1.2, w.2))) v :=
      h11.prod (hhb.prod (hdir.prod analyticAt_snd))
    exact AnalyticAt.comp (g := γ_hit)
      (f := fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => (w.1.1, (hitBase (P.physicalChart i) w.1.2,
        canonDir (fun x => F_hit (w.1.1, x)) (P.physicalChart i) w.1.2, w.2)))
      (hγA _ ⟨hq1, hwc.1, hSpeed v.1 hv.1, (mem_ball_zero_iff.mp hv.2).trans_le hρ_T⟩) harg
  have hΦ_an : AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => Φ_phys v.1 v.2)
      (Ω_1 ×ˢ ball (0 : ℂ) ρ_jac) := by
    intro v hv
    have hq1e : v.1.1 ∈ U_mid ×ˢ ball (0 : ℂ) η_e :=
      ⟨hU_1mid hv.1.1.1, ball_subset_ball hη_1e hv.1.1.2⟩
    have hb := hRayB v.1 hv.1 v.2 hv.2
    have h11 : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => w.1.1) v :=
      AnalyticAt.comp (g := Prod.fst) (f := Prod.fst) analyticAt_fst analyticAt_fst
    have hE : AnalyticAt ℂ (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
        E4 (w.1.1, η_phys w.1 w.2)) v :=
      AnalyticAt.comp (g := E4)
        (f := fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => (w.1.1, η_phys w.1 w.2))
        (hE4A _ ⟨hq1e, mem_ball_zero_iff.mpr hb.2.1⟩) (h11.prod (hη_an v hv))
    exact AnalyticAt.comp (g := dens)
      (f := fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => (w.1.1, E4 (w.1.1, η_phys w.1 w.2)))
      (hdensA _ ⟨hq1e, mem_ball_zero_iff.mpr hb.2.2.1⟩) (h11.prod hE)
  have hrate_an : AnalyticOnNhd ℂ (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => rate_phys v.1 v.2)
      (Ω_1 ×ˢ ball (0 : ℂ) ρ_jac) := fun v hv => (hΦ_an v hv).pow 2
  obtain ⟨_, hC0, hCd, _, T_0, hT0_an, hT0_inv, hT0_uniq, _, hT0_lip⟩ :=
    clockFam.2 hΩ_1o hρ_jac (fun v => rate_phys v.1 v.2)
      (fun v hv => (hrate_an v hv).differentiableAt.differentiableWithinAt)
      (fun q hq t ht => (hRayB q hq t ht).2.2.2)
  refine ⟨hΦ_an, T_0, hT0_an, ?_, ?_⟩
  · intro q hq v hv
    obtain ⟨hTb, _⟩ := hT0_inv q hq v hv
    refine ⟨hTb, ?_⟩
    have hT0_s : AnalyticAt ℂ (fun s => T_0 (q, s)) v :=
      AnalyticAt.comp (g := T_0) (f := fun s : ℂ => (q, s)) (hT0_an (q, v) ⟨hq, hv⟩)
        (analyticAt_const.prod analyticAt_id)
    have hc : HasDerivAt (fun s => an18Clock (fun w => rate_phys w.1 w.2) (q, T_0 (q, s)))
        (rate_phys q (T_0 (q, v)) * deriv (fun s => T_0 (q, s)) v) v :=
      HasDerivAt.comp (h₂ := fun s => an18Clock (fun w => rate_phys w.1 w.2) (q, s))
        (h := fun s => T_0 (q, s)) v (hCd q hq (T_0 (q, v)) hTb) hT0_s.differentiableAt.hasDerivAt
    have hev : (fun s => an18Clock (fun w => rate_phys w.1 w.2) (q, T_0 (q, s))) =ᶠ[𝓝 v] id := by
      filter_upwards [isOpen_ball.mem_nhds hv] with s hs using (hT0_inv q hq s hs).2
    have h1 : rate_phys q (T_0 (q, v)) * deriv (fun s => T_0 (q, s)) v = 1 := by
      have hd := hc.deriv
      rw [hev.deriv_eq, deriv_id] at hd
      exact hd.symm
    intro hz; rw [hz, mul_zero] at h1; exact zero_ne_one h1
  · intro q hq ρX hρX hρXle v hv
    have hv_jac : v ∈ ball (0 : ℂ) (ρ_jac / 2) :=
      ball_subset_ball (div_le_div_of_nonneg_right hρXle (by norm_num)) hv
    obtain ⟨hTb, hTe⟩ := hT0_inv q hq v hv_jac
    have hTnorm : T_0 (q, v) ∈ ball (0 : ℂ) ρX := by
      have hl := hT0_lip q hq (T_0 (q, v)) hTb 0 (mem_ball_self hρ_jac)
      rw [sub_zero, hTe, hC0 q hq, sub_zero] at hl
      rw [mem_ball_zero_iff] at hv ⊢
      linarith
    classical
    have hex : ∃ t ∈ ball (0 : ℂ) ρX, an20Clock1 (rate_phys q) t = v := ⟨T_0 (q, v), hTnorm, hTe⟩
    have hval : an20ClockInv1 (rate_phys q) ρX v = hex.choose := b5a_dite_pos hex
    rw [hval]
    exact hT0_uniq q hq v hv_jac hex.choose (ball_subset_ball hρXle hex.choose_spec.1)
      hex.choose_spec.2

private theorem b5a_chart_glue_package
    (clockFund : T_5_3_clocked_optical_fundamental)
    (eqPot : T_5_3_optical_fundamental_eq_on_same_potential)
    {k : ℕ} {U₀ U_1 : Set (GenerationParam k)}
    (hKcl : IsCompact (closure U₀)) (hU₀ne : U₀.Nonempty)
    (hU_1o : IsOpen U_1) (hclU_1 : closure U₀ ⊆ U_1)
    {η_1 δ_1 ρ_jac : ℝ} (hη_1 : 0 < η_1) (hδ_1 : 0 < δ_1) (hρ_jac : 0 < ρ_jac)
    (rate_phys : ((GenerationParam k × ℂ) × P9Pt) → ℂ → ℂ)
    (M_jac : ((GenerationParam k × ℂ) × P9Pt) → ℂ → Fin 2 → Fin 2 → ℂ)
    (T_0 : ((GenerationParam k × ℂ) × P9Pt) × ℂ → ℂ)
    (hM_an : ∀ a b, AnalyticOnNhd ℂ
      (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => M_jac v.1 v.2 a b)
      (((U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2)) ×ˢ ball (0 : ℂ) ρ_jac))
    (hM_det : ∀ q ∈ (U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2),
      ∀ t ∈ ball (0 : ℂ) ρ_jac, (matDeriv 1 (M_jac q) t).det ≠ 0)
    (hT0_an : AnalyticOnNhd ℂ T_0
      (((U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2)) ×ˢ ball (0 : ℂ) (ρ_jac / 2)))
    (hT0_prop : ∀ q ∈ (U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2),
      ∀ v ∈ ball (0 : ℂ) (ρ_jac / 2), T_0 (q, v) ∈ ball (0 : ℂ) ρ_jac ∧ deriv (fun s => T_0 (q, s)) v ≠ 0)
    (hClkEq : ∀ q ∈ (U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2),
      ∀ ρX : ℝ, 0 < ρX → ρX ≤ ρ_jac → ∀ v ∈ ball (0 : ℂ) (ρX / 2),
        an20ClockInv1 (rate_phys q) ρX v = T_0 (q, v)) :
    let Ω_1 : Set ((GenerationParam k × ℂ) × P9Pt) :=
      (U_1 ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2)
    ∃ (W : Set ((GenerationParam k × ℂ) × P9Pt)) (r_ode : ℝ)
      (F_0 : ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsOpen W ∧ (closure U₀ ×ˢ {(0 : ℂ)}) ×ˢ b5a_physSkySet (5 / 4) ⊆ W ∧ W ⊆ Ω_1 ∧
      0 < r_ode ∧ r_ode ≤ ρ_jac / 2 ∧
      (∀ a b, AnalyticOnNhd ℂ (fun v => F_0 v a b) (W ×ˢ ball (0 : ℂ) r_ode)) ∧
      ∀ q ∈ W,
        (∀ v ∈ ball (0 : ℂ) r_ode,
          (∀ a' b', AnalyticAt ℂ (fun s => M_jac q (an20ClockInv1 (rate_phys q) ρ_jac s) a' b') v) ∧
          (matDeriv 1 (fun s => M_jac q (an20ClockInv1 (rate_phys q) ρ_jac s)) v).det ≠ 0) ∧
        (∀ ρX : ℝ, 0 < ρX → ρX ≤ ρ_jac → ∀ v ∈ ball (0 : ℂ) (ρX / 2),
          an20ClockInv1 (rate_phys q) ρX v = an20ClockInv1 (rate_phys q) ρ_jac v) ∧
        IsOpticalFundamentalOn (ball (0 : ℂ) r_ode)
          (opticalPotential (fun v => M_jac q (an20ClockInv1 (rate_phys q) ρ_jac v)))
          (fun v => F_0 (q, v)) := by
  intro Ω_1
  have hΩ_1o : IsOpen Ω_1 := (hU_1o.prod isOpen_ball).prod (b5a_launchTube_isOpen δ_1 (3 / 2))
  let S : ((GenerationParam k × ℂ) × P9Pt) × ℂ → Fin 2 → Fin 2 → ℂ := fun w => M_jac w.1 (T_0 w)
  have hS_an : ∀ a b, AnalyticOnNhd ℂ (fun w => S w a b) (Ω_1 ×ˢ ball (0 : ℂ) (ρ_jac / 2)) := by
    intro a b w hw
    exact AnalyticAt.comp (g := fun u : ((GenerationParam k × ℂ) × P9Pt) × ℂ => M_jac u.1 u.2 a b)
      (f := fun u : ((GenerationParam k × ℂ) × P9Pt) × ℂ => (u.1, T_0 u))
      (hM_an a b _ ⟨hw.1, (hT0_prop w.1 hw.1 w.2 hw.2).1⟩) (analyticAt_fst.prod (hT0_an w hw))
  have hS_det : ∀ q v, (q, v) ∈ Ω_1 ×ˢ ball (0 : ℂ) (ρ_jac / 2) →
      (matDeriv 1 (fun s => S (q, s)) v).det ≠ 0 := by
    intro q v hqv
    have hq : q ∈ Ω_1 := hqv.1
    have hv : v ∈ ball (0 : ℂ) (ρ_jac / 2) := hqv.2
    obtain ⟨hTb, hT0_d⟩ := hT0_prop q hq v hv
    have hT0_s : DifferentiableAt ℂ (fun s => T_0 (q, s)) v :=
      (AnalyticAt.comp (g := T_0) (f := fun s : ℂ => (q, s)) (hT0_an (q, v) ⟨hq, hv⟩)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hMq : DifferentiableAt ℂ (M_jac q) (T_0 (q, v)) :=
      (analyticAt_pi_iff.mpr fun a => analyticAt_pi_iff.mpr fun b =>
        AnalyticAt.comp (g := fun u : ((GenerationParam k × ℂ) × P9Pt) × ℂ => M_jac u.1 u.2 a b)
          (f := fun s : ℂ => (q, s)) (hM_an a b (q, T_0 (q, v)) ⟨hq, hTb⟩)
          (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hch : deriv (fun s => S (q, s)) v =
        deriv (fun s => T_0 (q, s)) v • deriv (M_jac q) (T_0 (q, v)) := by
      show deriv (M_jac q ∘ fun s => T_0 (q, s)) v = _
      exact deriv.scomp v hMq hT0_s
    have hmat : matDeriv 1 (fun s => S (q, s)) v =
        deriv (fun s => T_0 (q, s)) v • matDeriv 1 (M_jac q) (T_0 (q, v)) := by
      simp only [matDeriv, iteratedDeriv_one, hch]; rfl
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero 2 hT0_d) (hM_det q hq (T_0 (q, v)) hTb)
  have hκ_an : AnalyticOnNhd ℂ
      (fun w : ((GenerationParam k × ℂ) × P9Pt) × ℂ => opticalPotential (fun s => S (w.1, s)) w.2)
      (Ω_1 ×ˢ ball (0 : ℂ) (ρ_jac / 2)) :=
    b5a_opticalPotential_analyticOnNhd (hΩ_1o.prod isOpen_ball) S hS_an hS_det
  let K₀ : Set ((GenerationParam k × ℂ) × P9Pt) :=
    (closure U₀ ×ˢ {(0 : ℂ)}) ×ˢ b5a_physSkySet (5 / 4)
  have hK₀ : IsCompact K₀ :=
    (hKcl.prod isCompact_singleton).prod (b5a_physSkySet_compact (by norm_num))
  have hK₀ne : K₀.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hU₀ne
    exact ⟨((p₀, 0), 0), ⟨⟨subset_closure hp₀, mem_singleton 0⟩,
      ⟨rfl, rfl, rfl, by simp; norm_num, by simp; norm_num⟩⟩⟩
  have hK₀sub : K₀ ⊆ Ω_1 := fun x hx => by
    rcases x with ⟨⟨p, ε⟩, w⟩
    obtain ⟨⟨hp, hε⟩, hw⟩ := hx
    change p ∈ closure U₀ at hp
    change ε ∈ ({(0 : ℂ)} : Set ℂ) at hε
    change w ∈ b5a_physSkySet (5 / 4) at hw
    rw [mem_singleton_iff] at hε; subst hε
    exact ⟨⟨hclU_1 hp, mem_ball_self hη_1⟩,
      ⟨show ‖w 0‖ < δ_1 by rw [hw.1, norm_zero]; exact hδ_1,
       show ‖w 1‖ < δ_1 by rw [hw.2.1, norm_zero]; exact hδ_1,
       show ‖w 2‖ < δ_1 by rw [hw.2.2.1, norm_zero]; exact hδ_1,
       show ‖w 3‖ < 3 / 2 by linarith [hw.2.2.2.1],
       show ‖w 4‖ < 3 / 2 by linarith [hw.2.2.2.2]⟩⟩
  obtain ⟨W, r_ode, F_0, hWo, hK₀W, hWΩ, hr_ode, hr_le, hF0_an, hF0_ode⟩ :=
    b5a_glue_fundamental clockFund eqPot hΩ_1o hK₀ hK₀ne hK₀sub (half_pos hρ_jac)
      (fun w => opticalPotential (fun s => S (w.1, s)) w.2) hκ_an
  refine ⟨W, r_ode, F_0, hWo, hK₀W, hWΩ, hr_ode, hr_le, hF0_an, fun q hq => ?_⟩
  have hq1 : q ∈ Ω_1 := hWΩ hq
  have hSeq : ∀ v ∈ ball (0 : ℂ) (ρ_jac / 2),
      M_jac q (an20ClockInv1 (rate_phys q) ρ_jac v) = S (q, v) := fun v hv => by
    rw [hClkEq q hq1 ρ_jac hρ_jac le_rfl v hv]
  refine ⟨fun v hv => ?_,
    fun ρX hρX hρXle v hv => by
      rw [hClkEq q hq1 ρX hρX hρXle v hv,
        hClkEq q hq1 ρ_jac hρ_jac le_rfl v
          (ball_subset_ball (div_le_div_of_nonneg_right hρXle (by norm_num)) hv)],
    ?_⟩
  · have hv2 : v ∈ ball (0 : ℂ) (ρ_jac / 2) := ball_subset_ball hr_le hv
    have hev : (fun s => M_jac q (an20ClockInv1 (rate_phys q) ρ_jac s)) =ᶠ[𝓝 v]
        fun s => S (q, s) := by
      filter_upwards [isOpen_ball.mem_nhds hv2] with s hs using hSeq s hs
    refine ⟨fun a' b' => (AnalyticAt.comp (g := fun w => S w a' b') (f := fun s : ℂ => (q, s))
      (hS_an a' b' (q, v) ⟨hq1, hv2⟩) (analyticAt_const.prod analyticAt_id)).congr
      (hev.symm.mono fun s hs => congrFun (congrFun hs a') b'), ?_⟩
    have hd : matDeriv 1 (fun s => M_jac q (an20ClockInv1 (rate_phys q) ρ_jac s)) v =
        matDeriv 1 (fun s => S (q, s)) v := by
      simp only [matDeriv, hev.iteratedDeriv_eq 1]
    rw [hd]; exact hS_det q v ⟨hq1, hv2⟩
  · obtain ⟨hD, h0, hF01, hF0d⟩ := hF0_ode q hq
    refine ⟨hD, h0, hF01, fun v hv j => ?_⟩
    have hv2 : v ∈ ball (0 : ℂ) (ρ_jac / 2) := ball_subset_ball hr_le hv
    have hev : (fun s => M_jac q (an20ClockInv1 (rate_phys q) ρ_jac s)) =ᶠ[𝓝 v]
        fun s => S (q, s) := by
      filter_upwards [isOpen_ball.mem_nhds hv2] with s hs using hSeq s hs
    have hpe : opticalPotential (fun s => M_jac q (an20ClockInv1 (rate_phys q) ρ_jac s)) v =
        opticalPotential (fun s => S (q, s)) v := by
      simp only [opticalPotential, matrixSchwarzian, matDeriv,
        hev.iteratedDeriv_eq 1, hev.iteratedDeriv_eq 2, hev.iteratedDeriv_eq 3]
    rw [hpe]; exact hF0d v hv j

/-! ### Part 7: Ray bounds and pointwise TSG wrappers -/

private theorem b5a_ray_bounds (est : T_4_2_hit_estimates)
    {k : ℕ} {P : GenerationPresentation} {U_mid : Set (GenerationParam k)}
    {η₁ ρ₀ R_hit T_hit η_e ρE δ_1 ρ_jac : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    (hδ_1 : 0 < δ_1) (hδR : δ_1 ≤ R_hit) (hδρ₀ : δ_1 ≤ ρ₀ / 4) (hδρE : δ_1 ≤ ρE / 4)
    (hρ_jac : 0 < ρ_jac) (hρ_T : ρ_jac ≤ T_hit) (hρρ₀ : ρ_jac ≤ ρ₀ / 20) (hρρE : ρ_jac ≤ ρE / 20)
    (hη_e1 : η_e ≤ η₁)
    (hFlowAt : ∀ q ∈ U_mid ×ˢ ball (0 : ℂ) η₁,
      IsHitFlowData (g_off q.1 q.2) (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        ρ₀ R_hit 5 T_hit)
    (hE4B : ∀ p ∈ U_mid, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
      ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2)
    (i : K5Chart) {q : (GenerationParam k × ℂ) × P9Pt}
    (hq1e : q.1 ∈ U_mid ×ˢ ball (0 : ℂ) η_e) (hw : q.2 ∈ launchPhysicalTube δ_1 (3 / 2))
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) ρ_jac) :
    let η_t := γ_hit (q.1, hitBase (P.physicalChart i) q.2,
      canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)
    ‖η_t‖ < ρ₀ ∧ ‖η_t‖ < ρE ∧ ‖E4 (q.1, η_t)‖ < ρE ∧
    ‖dens (q.1, E4 (q.1, η_t)) ^ 2 - 1‖ ≤ 1 / 2 := by
  have hq1 : q.1 ∈ U_mid ×ˢ ball (0 : ℂ) η₁ := ⟨hq1e.1, ball_subset_ball hη_e1 hq1e.2⟩
  have hfl := hFlowAt q.1 hq1
  have hest := est _ _ _ _ _ _ _ hfl
  have hwc : q.2 ∈ canonChart R_hit (P.physicalChart i) :=
    b5a_launchTube_sub_canonChart hδ_1 hδR (by norm_num) _ hw
  have hbδ : ‖hitBase (P.physicalChart i) q.2‖ < δ_1 :=
    b5a_hitBase_norm_lt hδ_1 _ hw.1 hw.2.1 hw.2.2.1
  have hk := hest.1 (P.physicalChart i) q.2 hwc.1 hwc.2.1 hwc.2.2
  have htρ : ‖t‖ < ρ_jac := mem_ball_zero_iff.mp ht
  have htT : ‖t‖ < T_hit := htρ.trans_le hρ_T
  have hpos := hest.2.1 _ _ t hwc.1 hk.2.2 htT
  set b := hitBase (P.physicalChart i) q.2
  set k := canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2
  set η_t := γ_hit (q.1, b, k, t)
  have hη_le : ‖η_t‖ ≤ ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by
    have e : η_t = b + t • k + (η_t - b - t • k) := by abel
    calc ‖η_t‖ = ‖b + t • k + (η_t - b - t • k)‖ := congrArg norm e
      _ ≤ ‖b + t • k‖ + ‖η_t - b - t • k‖ := norm_add_le _ _
      _ ≤ ‖b‖ + ‖t • k‖ + ‖t‖ / 100 := add_le_add (norm_add_le _ _) hpos
      _ = ‖b‖ + ‖t‖ * ‖k‖ + ‖t‖ / 100 := by rw [norm_smul]
  have htk : ‖t‖ * ‖k‖ ≤ ρ_jac * (104 / 25) :=
    mul_le_mul htρ.le hk.1 (norm_nonneg _) hρ_jac.le
  have hη_ρ₀ : ‖η_t‖ < ρ₀ := by linarith
  have hη_ρE2 : ‖η_t‖ < ρE / 2 := by linarith
  have hη_ρE : ‖η_t‖ < ρE := by linarith
  have hE4b := hE4B q.1.1 hq1e.1 q.1.2 hq1e.2 η_t (mem_ball_zero_iff.mpr hη_ρE)
  have hE4lt : ‖E4 (q.1, η_t)‖ < ρE := by linarith [hE4b.1]
  have hdb := (hE4B q.1.1 hq1e.1 q.1.2 hq1e.2 (E4 (q.1, η_t)) (mem_ball_zero_iff.mpr hE4lt)).2
  exact ⟨hη_ρ₀, hη_ρE, hE4lt, hdb.le⟩

private theorem b5a_pointwise_tsg
    (est : T_4_2_hit_estimates) (tsgRay : T_6_2_an26_physical_tsg_ray)
    {P : GenerationPresentation} {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ R_hit T_hit δ_c ρ_jac δ₁ : ℝ}
    (hT_hit : 0 < T_hit) (hρ_T : ρ_jac ≤ T_hit) (hρ_c : ρ_jac ≤ δ_c)
    (hfl : IsHitFlowData g F γ ρ₀ R_hit 5 T_hit)
    (htr : IsHitTransition F γ T_hit R_hit P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart))
    (i : K5Chart) {w : P9Pt} (hw : w ∈ canonChart R_hit (P.physicalChart i))
    {H : ℂ → Matrix Index Index ℂ} {Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hHt : ∀ t : ℂ, ‖t‖ < T_hit →
      (H t).col (0, 0) = deriv (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w)) t ∧
      (H t).det ≠ 0 ∧
      (H t).transpose * g (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w) t) * H t =
        Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) ∧
      ∀ l : Index, HasDerivAt (fun s => (H s).col l)
        (-christoffelAction g (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w) t)
          (deriv (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w)) t)
          ((H t).col l)) t)
    (hpair : IsNormalizedScreenJacobiPair T_hit
      (fun t => opticalScreenCurvature g (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w) t)
        (deriv (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w)) t)
        (fun l => (H t).col (1, l))) Y V Z W)
    (hmain : ∀ t : ℂ, ‖t‖ < δ_c →
      (Y t).det ≠ 0 ∧ (∀ a b, AnalyticAt ℂ (fun s => ((Y s)⁻¹ * Z s) a b) t) ∧
      (matDeriv 1 (fun s => (Y s)⁻¹ * Z s) t).det ≠ 0)
    (h4 : 4 * δ₁ ≤ ρ_jac) (h18 : 18 * δ₁ < R_hit / 5)
    (hb : ‖hitBase (P.physicalChart i) w‖ < δ₁) (hd1 : ‖w 3‖ ≤ 65 / 64) (hd2 : ‖w 4‖ ≤ 65 / 64) :
    ∃ ef fr : Fin 2 → P9Pt,
      IsTangentSkyGraph
        (fun l m => hitOverlap F γ T_hit R_hit (P.physicalChart l) (P.physicalChart m))
        (hitTransition F γ T_hit R_hit P.physicalChart)
        (hilbertForm g F P.physicalChart)
        (skyFamily F γ T_hit R_hit P.physicalChart)
        i w (P.physicalChart i).1 (P.physicalChart i).2
        (γ (hitBase (P.physicalChart i) w) (canonDir F (P.physicalChart i) w))
        (an49Lab F γ (P.physicalChart i) w) ef fr (ball (0 : ℂ) (4 * δ₁))
        (fun t => (Y t)⁻¹ * Z t) := by
  have hball := b5a_ray_conditions est hfl (P.physicalChart i) hw hb h18 hd1 hd2
  have hMdiff : DifferentiableOn ℂ (fun u => (Y u)⁻¹ * Z u) (ball (0 : ℂ) (4 * δ₁)) := by
    intro u hu
    have hu_c : ‖u‖ < δ_c := (mem_ball_zero_iff.mp hu).trans_le (h4.trans hρ_c)
    refine DifferentiableAt.differentiableWithinAt
      (differentiableAt_pi.mpr fun a => differentiableAt_pi.mpr fun b =>
        ((hmain u hu_c).2.1 a b).differentiableAt)
  exact tsgRay hfl P.physicalChart (hitTransition F γ T_hit R_hit P.physicalChart) htr i w hw H hHt
    T_hit hT_hit le_rfl Y V Z W hpair (ball (0 : ℂ) (4 * δ₁)) isOpen_ball
    (fun u hu => (mem_ball_zero_iff.mp hu).trans_le (h4.trans hρ_T))
    (fun u hu => (hball u hu).1.differentiableAt.differentiableWithinAt)
    (fun u hu => (hmain u ((mem_ball_zero_iff.mp hu).trans_le (h4.trans hρ_c))).1)
    hMdiff
    (fun u hu => (hmain u ((mem_ball_zero_iff.mp hu).trans_le (h4.trans hρ_c))).2.2)
    (fun u hu => (hball u hu).2)

private theorem b5a_pointwise_rescale (projCov : T_5_3_projective_covariance)
    {ρ_jac r_ode r_fi : ℝ} (_hr_ode : 0 < r_ode) (hr_ode_le : r_ode ≤ r_fi)
    (M_q : ℂ → Fin 2 → Fin 2 → ℂ) (Φ_q : ℂ → ℂ) (F0_q : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (hS0_an : ∀ v ∈ ball (0 : ℂ) r_fi,
      (∀ a' b', AnalyticAt ℂ (fun s => M_q (an20ClockInv1 (fun t => (Φ_q t) ^ 2) ρ_jac s) a' b') v) ∧
      (matDeriv 1 (fun s => M_q (an20ClockInv1 (fun t => (Φ_q t) ^ 2) ρ_jac s)) v).det ≠ 0)
    (hRad : ∀ ρX : ℝ, 0 < ρX → ρX ≤ ρ_jac → ∀ v ∈ ball (0 : ℂ) (ρX / 2),
      an20ClockInv1 (fun t => (Φ_q t) ^ 2) ρX v = an20ClockInv1 (fun t => (Φ_q t) ^ 2) ρ_jac v)
    (hF0_r : IsOpticalFundamentalOn (ball (0 : ℂ) r_ode)
      (opticalPotential (fun v => M_q (an20ClockInv1 (fun t => (Φ_q t) ^ 2) ρ_jac v))) F0_q)
    (a_u : ℂ) (ha_u : a_u ≠ 0) (ρX r_u : ℝ)
    (hρX : 0 < ρX) (hρXle : ρX ≤ ρ_jac) (hr_u : 0 < r_u)
    (hru1 : r_u ≤ ‖a_u‖ * ρX / 2) (hru2 : r_u ≤ ‖a_u‖ * r_ode) :
    IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
      (opticalPotential (fun u => M_q (an32Time Φ_q ρX a_u u)))
      (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F0_q (u / a_u) * !![(1 : ℂ), 0; 0, a_u]) := by
  have ha_pos : 0 < ‖a_u‖ := norm_pos_iff.mpr ha_u
  let S_0 : ℂ → Fin 2 → Fin 2 → ℂ :=
    fun v => M_q (an20ClockInv1 (fun t => (Φ_q t) ^ 2) ρ_jac v)
  let S_u : ℂ → Fin 2 → Fin 2 → ℂ :=
    fun u => M_q (an32Time Φ_q ρX a_u u)
  have hEq : ∀ u ∈ ball (0 : ℂ) r_u, S_u u = S_0 (u / a_u) := by
    intro u hu
    have hdiv : u / a_u ∈ ball (0 : ℂ) (ρX / 2) := by
      rw [mem_ball_zero_iff, norm_div]
      rw [mem_ball_zero_iff] at hu
      exact (div_lt_iff₀ ha_pos).mpr (lt_of_lt_of_le hu (by linarith))
    exact congrArg M_q (hRad ρX hρX hρXle (u / a_u) hdiv)
  exact b5a_rescale_fundamental projCov (S_0 := S_0) (S_u := S_u) ha_u hr_u hru2
    (fun v hv =>
      let h := hS0_an v (ball_subset_ball hr_ode_le hv)
      ⟨analyticAt_pi_iff.mpr fun a' => analyticAt_pi_iff.mpr fun b' => h.1 a' b', h.2⟩)
    hEq hF0_r

private theorem b5a_pointwise_assemble
    (est : T_4_2_hit_estimates)
    (projCov : T_5_3_projective_covariance)
    (tsgRay : T_6_2_an26_physical_tsg_ray)
    {k : ℕ} {P : GenerationPresentation} {U₀ U_mid U_1' : Set (GenerationParam k)}
    {η₁ ρ₀ R_hit T_hit ρE η_1 δ_1 ρ_jac η_5a δ_phys r_ode : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {B_c : K5Chart → (GenerationParam k × ℂ) × P9Pt → Matrix Index Index ℂ}
    {H_c : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix Index Index ℂ}
    {Y_j V_c Z_j W_c : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {F_0 : K5Chart → ((GenerationParam k × ℂ) × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (M_jac : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → Fin 2 → Fin 2 → ℂ)
    (Φ_phys : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → ℂ)
    {B'_c W_f : K5Chart → Set ((GenerationParam k × ℂ) × P9Pt)}
    {δ_c r_f : K5Chart → ℝ}
    (hT_hit : 0 < T_hit) (hρ_T : ρ_jac ≤ T_hit) (hr_ode : 0 < r_ode)
    (hρ_le_c : ∀ i, ρ_jac ≤ δ_c i) (hr_ode_le : ∀ i, r_ode ≤ r_f i)
    (hΩsubW : ∀ i, (U₀ ×ˢ ball (0 : ℂ) η_5a) ×ˢ launchPhysicalTube δ_phys (5 / 4) ⊆ W_f i)
    (hWfsub : ∀ i, W_f i ⊆ (U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2))
    (hΩ1_sub_B : ∀ i, (U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2) ⊆ B'_c i)
    (hB'sub : ∀ i, B'_c i ⊆ (U_mid ×ˢ ball (0 : ℂ) η₁) ×ˢ canonChart R_hit (P.physicalChart i))
    (hHitAt : ∀ q ∈ U_mid ×ˢ ball (0 : ℂ) η₁,
      IsHitFlowData (g_off q.1 q.2) (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit R_hit P.physicalChart
        (hitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
          T_hit R_hit P.physicalChart))
    (hBcol : ∀ i, ∀ q ∈ (U_mid ×ˢ ball (0 : ℂ) η₁) ×ˢ canonChart R_hit (P.physicalChart i),
      (B_c i q).col (0, 0) = canonDir (fun y => F_hit (q.1, y)) (P.physicalChart i) q.2)
    (hfull : ∀ i, ∀ q ∈ (U_mid ×ˢ ball (0 : ℂ) η₁) ×ˢ canonChart R_hit (P.physicalChart i),
      H_c i (q, 0) = B_c i q ∧
      (∀ t : ℂ, ‖t‖ < T_hit →
        (H_c i (q, t)).col (0, 0) =
          deriv (fun s => γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), s)) t ∧
        (H_c i (q, t)).det ≠ 0 ∧
        (H_c i (q, t)).transpose *
          g_off q.1.1 q.1.2 (γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), t)) *
          H_c i (q, t) =
          Matrix.of (fun a b : Index => if b = Equiv.swap (0, 0) (0, 1) a then 1 else 0) ∧
        ∀ l : Index, HasDerivAt (fun s => (H_c i (q, s)).col l)
          (-christoffelAction (g_off q.1.1 q.1.2)
            (γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), t))
            (deriv (fun s => γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), s)) t)
            ((H_c i (q, t)).col l)) t) ∧
      IsNormalizedScreenJacobiPair T_hit
        (fun t => opticalScreenCurvature (g_off q.1.1 q.1.2)
          (γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), t))
          (deriv (fun s => γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), s)) t)
          (fun l => (H_c i (q, t)).col (1, l)))
        (fun t => Y_j i (q, t)) (fun t => V_c i (q, t))
        (fun t => Z_j i (q, t)) (fun t => W_c i (q, t)))
    (hMeq : ∀ i q t, M_jac i q t = (Y_j i (q, t))⁻¹ * Z_j i (q, t))
    (hmain : ∀ i, ∀ q ∈ B'_c i, ∀ t : ℂ, ‖t‖ < δ_c i →
      H_c i (q, 0) = B_c i q ∧
      (H_c i (q, t)).col (0, 0) =
        deriv (fun s => γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), s)) t ∧
      (Y_j i (q, t)).det ≠ 0 ∧
      (∀ a' b', AnalyticAt ℂ (fun u => M_jac i u.1 u.2 a' b') (q, t)) ∧
      (matDeriv 1 (M_jac i q) t).det ≠ 0 ∧
      opticalPotential (M_jac i q) t =
        (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1.1 q.1.2)
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1.1 q.1.2))
          (γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), t))))
          ((H_c i (q, t)).col (0, 0)) ((H_c i (q, t)).col (0, 0)))
    (hRayB : ∀ i, ∀ q ∈ (U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2),
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        let η_t := γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)
        ‖η_t‖ < ρ₀ ∧ ‖η_t‖ < ρE ∧ ‖E4 (q.1, η_t)‖ < ρE ∧
        ‖(Φ_phys i q t) ^ 2 - 1‖ ≤ 1 / 2)
    (hΦ_an_all : ∀ i, AnalyticOnNhd ℂ
      (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => Φ_phys i v.1 v.2)
      (((U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2)) ×ˢ ball (0 : ℂ) ρ_jac))
    (hF0_prop : ∀ i, ∀ q ∈ W_f i,
      (∀ v ∈ ball (0 : ℂ) (r_f i),
        (∀ a' b', AnalyticAt ℂ (fun s => M_jac i q (an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρ_jac s) a' b') v) ∧
        (matDeriv 1 (fun s => M_jac i q (an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρ_jac s)) v).det ≠ 0) ∧
      (∀ ρX : ℝ, 0 < ρX → ρX ≤ ρ_jac → ∀ v ∈ ball (0 : ℂ) (ρX / 2),
        an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρX v =
        an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρ_jac v) ∧
      IsOpticalFundamentalOn (ball (0 : ℂ) (r_f i))
        (opticalPotential (fun v => M_jac i q (an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρ_jac v)))
        (fun v => F_0 i (q, v))) :
    let Ω_phys : Set ((GenerationParam k × ℂ) × P9Pt) :=
      (U₀ ×ˢ ball (0 : ℂ) η_5a) ×ˢ launchPhysicalTube δ_phys (5 / 4)
    let η_phys : K5Chart → ((GenerationParam k × ℂ) × P9Pt) → ℂ → Point := fun i q t =>
      γ_hit (q.1, hitBase (P.physicalChart i) q.2,
        canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t)
    ∀ i, ∀ q ∈ Ω_phys,
      (∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖η_phys i q t‖ < ρ₀ ∧ ‖η_phys i q t‖ < ρE ∧ ‖E4 (q.1, η_phys i q t)‖ < ρE ∧
        AnalyticAt ℂ (Φ_phys i q) t ∧ ‖(Φ_phys i q t) ^ 2 - 1‖ ≤ 1 / 2 ∧
        (Y_j i (q, t)).det ≠ 0 ∧ (matDeriv 1 (M_jac i q) t).det ≠ 0 ∧
        metricPair (g_off q.1.1 q.1.2 (η_phys i q t))
          (deriv (η_phys i q) t) (deriv (η_phys i q) t) = 0 ∧
        opticalPotential (M_jac i q) t =
          (1 / 2 : ℂ) * metricPair (Matrix.of (WaveMetricGeometry.ricci (g_off q.1.1 q.1.2)
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g_off q.1.1 q.1.2))
            (η_phys i q t))) (deriv (η_phys i q) t) (deriv (η_phys i q) t)) ∧
      (∀ ρX : ℝ, 0 < ρX → ρX ≤ ρ_jac → ∀ v ∈ ball (0 : ℂ) (ρX / 2),
        an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρX v =
          an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρ_jac v) ∧
      IsOpticalFundamentalOn (ball (0 : ℂ) r_ode)
        (opticalPotential (fun v => M_jac i q (an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρ_jac v)))
        (fun v => F_0 i (q, v)) ∧
      (∀ (a_u : ℂ), a_u ≠ 0 → ∀ (ρX r_u : ℝ),
        0 < ρX → ρX ≤ ρ_jac → 0 < r_u → r_u ≤ ‖a_u‖ * ρX / 2 → r_u ≤ ‖a_u‖ * r_ode →
        IsOpticalFundamentalOn (ball (0 : ℂ) r_u)
          (opticalPotential (fun u => M_jac i q (an32Time (Φ_phys i q) ρX a_u u)))
          (fun u => !![(1 : ℂ), 0; 0, a_u⁻¹] * F_0 i (q, u / a_u) * !![(1 : ℂ), 0; 0, a_u])) ∧
      (∀ δ₁ : ℝ, 0 < δ₁ → 4 * δ₁ ≤ ρ_jac → 18 * δ₁ < R_hit / 5 →
        ‖hitBase (P.physicalChart i) q.2‖ < δ₁ → ‖q.2 3‖ ≤ 65 / 64 → ‖q.2 4‖ ≤ 65 / 64 →
        ∃ ef fr : Fin 2 → P9Pt,
          IsTangentSkyGraph
            (fun l m => hitOverlap (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              T_hit R_hit (P.physicalChart l) (P.physicalChart m))
            (hitTransition (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              T_hit R_hit P.physicalChart)
            (hilbertForm (g_off q.1.1 q.1.2) (fun x => F_hit (q.1, x)) P.physicalChart)
            (skyFamily (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              T_hit R_hit P.physicalChart)
            i q.2 (P.physicalChart i).1 (P.physicalChart i).2
            (η_phys i q)
            (an49Lab (fun x => F_hit (q.1, x)) (fun x v t => γ_hit (q.1, x, v, t))
              (P.physicalChart i) q.2)
            ef fr (ball (0 : ℂ) (4 * δ₁)) (M_jac i q)) := by
  intro Ω_phys η_phys i q hq
  have hqW : q ∈ W_f i := hΩsubW i hq
  have hq1 : q ∈ (U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2) := hWfsub i hqW
  have hqB : q ∈ B'_c i := hΩ1_sub_B i hq1
  have hqOm : q ∈ (U_mid ×ˢ ball (0 : ℂ) η₁) ×ˢ canonChart R_hit (P.physicalChart i) :=
    hB'sub i hqB
  have hBc : (B_c i q).col (0, 0) = canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2 :=
    hBcol i q hqOm
  obtain ⟨-, hHt, hpair⟩ := hfull i q hqOm
  obtain ⟨hS0_an, hRad, hF0_i⟩ := hF0_prop i q hqW
  have hF0_r : IsOpticalFundamentalOn (ball (0 : ℂ) r_ode)
      (opticalPotential (fun v => M_jac i q (an20ClockInv1 (fun t => (Φ_phys i q t) ^ 2) ρ_jac v)))
      (fun v => F_0 i (q, v)) :=
    ⟨isOpen_ball, mem_ball_self hr_ode, hF0_i.2.2.1, fun t ht j =>
      hF0_i.2.2.2 t (ball_subset_ball (hr_ode_le i) ht) j⟩
  refine ⟨?_, hRad, hF0_r, ?_, ?_⟩
  · intro t ht
    have hrb := hRayB i q hq1 t ht
    have hm := hmain i q hqB t ((mem_ball_zero_iff.mp ht).trans_le (hρ_le_c i))
    have htT : ‖t‖ < T_hit := (mem_ball_zero_iff.mp ht).trans_le hρ_T
    obtain ⟨hcol, -, hgram, -⟩ := hHt t htT
    have hΦa : AnalyticAt ℂ (Φ_phys i q) t :=
      AnalyticAt.comp
        (g := fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => Φ_phys i v.1 v.2)
        (f := fun s : ℂ => (q, s)) (hΦ_an_all i (q, t) ⟨hq1, ht⟩)
        (analyticAt_const.prod analyticAt_id)
    have hη_eq : η_phys i q = fun s =>
        γ_hit (q.1, hitBase (P.physicalChart i) q.2, (B_c i q).col (0, 0), s) :=
      funext fun s => by simp only [η_phys, hBc]
    have hnull : metricPair (g_off q.1.1 q.1.2 (η_phys i q t))
        (deriv (η_phys i q) t) (deriv (η_phys i q) t) = 0 := by
      rw [hη_eq, ← hcol, b5a_metricPair_col, hgram]; simp
    refine ⟨hrb.1, hrb.2.1, hrb.2.2.1, hΦa, hrb.2.2.2, hm.2.2.1, hm.2.2.2.2.1, hnull, ?_⟩
    show opticalPotential (M_jac i q) t = _
    rw [hm.2.2.2.2.2, hm.2.1, hBc]
  · exact fun a_u ha_u ρX r_u hρX hρXle hr_u hru1 hru2 =>
      b5a_pointwise_rescale projCov hr_ode (hr_ode_le i) (M_jac i q) (Φ_phys i q) (fun v => F_0 i (q, v))
        hS0_an hRad hF0_r a_u ha_u ρX r_u hρX hρXle hr_u hru1 hru2
  · intro δ₁ _ h4 h18 hb hd1 hd2
    rw [hBc] at hHt hpair
    have hMfun : (fun t => (Y_j i (q, t))⁻¹ * Z_j i (q, t)) = M_jac i q :=
      funext fun t => (hMeq i q t).symm
    rw [← hMfun]
    exact b5a_pointwise_tsg est tsgRay hT_hit hρ_T (hρ_le_c i)
      (hHitAt q.1 hqOm.1).1 (hHitAt q.1 hqOm.1).2 i hqOm.2 hHt hpair
      (fun t ht =>
        let hm := hmain i q hqB t ht
        ⟨hm.2.2.1, fun a' b' => by
          have ha := AnalyticAt.comp
            (g := fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ => M_jac i v.1 v.2 a' b')
            (f := fun s : ℂ => (q, s)) (hm.2.2.2.1 a' b') (analyticAt_const.prod analyticAt_id)
          exact ha.congr (Filter.Eventually.of_forall fun s => congrFun (congrFun (hMeq i q s) a') b'),
          by rw [hMfun]; exact hm.2.2.2.2.1⟩)
      h4 h18 hb hd1 hd2

/-! ### Part 8: Main assembly -/

/-- Proof of `T_5_9_offshell_physical_jacobi_v1` (Block I-B Card B5a). -/
theorem S_5_9_offshell_physical_jacobi_v1_v1
    (est : T_4_2_hit_estimates)
    (clockFund : T_5_3_clocked_optical_fundamental)
    (real : T_5_3_joint_metric_jacobi_realization)
    (anB : T_5_3_marked_initial_screen_basis_analytic)
    (gram : T_5_3_marked_initial_screen_basis_gram)
    (ric : T_5_3_metric_screen_ricci)
    (inv : T_5_3_normalized_jacobi_at_invertible)
    (eqPot : T_5_3_optical_fundamental_eq_on_same_potential)
    (projCov : T_5_3_projective_covariance)
    (sym : T_5_3_screen_tidal_symmetric)
    (clockFam : T_6_2_an18_clock_family)
    (tsgRay : T_6_2_an26_physical_tsg_ray) :
    T_5_9_offshell_physical_jacobi_v1 := by
  intro k P _present a _ha U₀ U_mid hU₀ hU_mid hclMid hKcl η₁ ρ₀ R_hit T_hit
    g_off F_hit γ_hit A_tr hHitFlow hgA η_e ρE E4 dens hη_e hη_e1 hρE hE4A hdensA hE4B
  obtain ⟨_, hη₁, hR_hit, h3RT, hRρ₀, hFA, hγA, _, _, _, _, hHitAt⟩ := hHitFlow
  have hT_hit : 0 < T_hit := by linarith
  have hρ₀ : 0 < ρ₀ := lt_trans hR_hit hRρ₀
  by_cases hU₀ne : U₀.Nonempty
  · let K₀ : Set ((GenerationParam k × ℂ) × P9Pt) :=
      (closure U₀ ×ˢ {(0 : ℂ)}) ×ˢ b5a_physSkySet (3 / 2)
    have hK₀ : IsCompact K₀ :=
      (hKcl.prod isCompact_singleton).prod (b5a_physSkySet_compact (by norm_num))
    have hΩ_mid : IsOpen (U_mid ×ˢ ball (0 : ℂ) η₁) := hU_mid.prod isOpen_ball
    have hchart (i : K5Chart) :=
      b5a_canonicalPhysicalGraph real inv sym ric gram anB hΩ_mid hT_hit
        (G := fun z => g_off z.1.1 z.1.2 z.2) hgA hFA hγA
        (fun q hq => (hHitAt q hq).1) (P.physicalChart i) hK₀
        (fun x hx => by
          rcases x with ⟨⟨p, ε⟩, w⟩
          obtain ⟨⟨hp, hε⟩, hw⟩ := hx
          change p ∈ closure U₀ at hp
          change ε ∈ ({(0 : ℂ)} : Set ℂ) at hε
          change w ∈ b5a_physSkySet (3 / 2) at hw
          rw [mem_singleton_iff] at hε; subst hε
          exact ⟨⟨hclMid hp, mem_ball_self hη₁⟩,
            b5a_physSkySet_sub_canonChart hR_hit (by norm_num) _ hw⟩)
    choose B_c H_c Y_j V_c Z_j W_c B'_c δ_c hB'o hKB' hB'sub hδ_c hδ_cT hBcol hfull hmain using hchart
    obtain ⟨U_1p, V_1, hU_1po, hV_1o, hK1U, hK2V, hUV1⟩ :=
      generalized_tube_lemma (hKcl.prod isCompact_singleton)
        (b5a_physSkySet_compact (R := 3 / 2) (by norm_num)) (isOpen_iInter_of_finite hB'o) (subset_iInter hKB')
    obtain ⟨U_1, v_1, hU_1o, hv_1o, hclU_1, h0v_1, hUv1⟩ :=
      generalized_tube_lemma hKcl isCompact_singleton hU_1po hK1U
    obtain ⟨η_1₀, hη_1₀, hηv1⟩ := Metric.isOpen_iff.mp hv_1o 0 (h0v_1 (mem_singleton 0))
    obtain ⟨δ_1₀, hδ_1₀, hδV1⟩ :=
      (b5a_physSkySet_compact (R := 3 / 2) (by norm_num)).exists_thickening_subset_open hV_1o hK2V
    let U_1' : Set (GenerationParam k) := U_1 ∩ U_mid
    let η_1 : ℝ := min η_1₀ η_e
    let δ_1 : ℝ := min δ_1₀ (min R_hit (min (ρ₀ / 4) (ρE / 4)))
    have hU_1'o : IsOpen U_1' := hU_1o.inter hU_mid
    have hclU_1' : closure U₀ ⊆ U_1' := subset_inter hclU_1 hclMid
    have hη_1 : 0 < η_1 := lt_min hη_1₀ hη_e
    have hδ_1 : 0 < δ_1 := lt_min hδ_1₀ (lt_min hR_hit (lt_min (div_pos hρ₀ (by norm_num))
      (div_pos hρE (by norm_num))))
    have hδR : δ_1 ≤ R_hit := (min_le_right _ _).trans (min_le_left _ _)
    have hδρ₀ : δ_1 ≤ ρ₀ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδρE : δ_1 ≤ ρE / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hδ_min : 0 < Finset.univ.inf' Finset.univ_nonempty δ_c :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hδ_c i
    let ρ_jac : ℝ := min (Finset.univ.inf' Finset.univ_nonempty δ_c)
      (min T_hit (min (ρ₀ / 20) (ρE / 20)))
    have hρ_jac : 0 < ρ_jac := lt_min hδ_min (lt_min hT_hit
      (lt_min (div_pos hρ₀ (by norm_num)) (div_pos hρE (by norm_num))))
    have hρ_le_c : ∀ i : K5Chart, ρ_jac ≤ δ_c i := fun i =>
      (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    have hρ_T : ρ_jac ≤ T_hit := (min_le_right _ _).trans (min_le_left _ _)
    have hρρ₀ : ρ_jac ≤ ρ₀ / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hρρE : ρ_jac ≤ ρE / 20 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hΩ1_sub_B : ∀ i, (U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2) ⊆ B'_c i := by
      intro i ⟨⟨p, ε⟩, w⟩ ⟨⟨hp, hε⟩, hw⟩
      exact mem_iInter.mp (hUV1 ⟨hUv1 ⟨hp.1, hηv1 (ball_subset_ball (min_le_left _ _) hε)⟩,
        hδV1 (thickening_mono (min_le_left _ _) _ (b5a_launchTube_sub_thickening hδ_1 hw))⟩) i
    have hRayB (i : K5Chart) (q : (GenerationParam k × ℂ) × P9Pt)
        (hq : q ∈ (U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2))
        (t : ℂ) (ht : t ∈ ball (0 : ℂ) ρ_jac) :=
      b5a_ray_bounds (P := P) est hδ_1 hδR hδρ₀ hδρE hρ_jac hρ_T hρρ₀ hρρE hη_e1
        (fun q' hq' => (hHitAt q' hq').1) hE4B i ⟨hq.1.1.2, ball_subset_ball (min_le_right _ _) hq.1.2⟩
        hq.2 ht
    have hclk (i : K5Chart) :=
      b5a_chart_clock_setup clockFam hU_1'o inter_subset_right hη_1 (min_le_right _ _) hη_e1
        hρ_jac hρ_T hFA hγA hE4A hdensA i (b5a_launchTube_sub_canonChart hδ_1 hδR (by norm_num) _)
        (fun q hq => by
          have hq1 : q.1 ∈ U_mid ×ˢ ball (0 : ℂ) η₁ :=
            ⟨hq.1.1.2, ball_subset_ball ((min_le_right _ _).trans hη_e1) hq.1.2⟩
          have hwc := b5a_launchTube_sub_canonChart hδ_1 hδR (by norm_num) (P.physicalChart i) hq.2
          exact (hHitAt q.1 hq1).1.2.2.2.2.2.2.2.1 _ _ _ hwc.1 hwc.2.1 hwc.2.2)
        (hRayB i)
    have hΦ_an_all : ∀ i, AnalyticOnNhd ℂ
        (fun v : ((GenerationParam k × ℂ) × P9Pt) × ℂ =>
          dens (v.1.1, E4 (v.1.1, γ_hit (v.1.1, hitBase (P.physicalChart i) v.1.2,
            canonDir (fun x => F_hit (v.1.1, x)) (P.physicalChart i) v.1.2, v.2))))
        (((U_1' ×ˢ ball (0 : ℂ) η_1) ×ˢ launchPhysicalTube δ_1 (3 / 2)) ×ˢ ball (0 : ℂ) ρ_jac) :=
      fun i => (hclk i).1
    have hT0_ex (i : K5Chart) := (hclk i).2
    choose T_0 hT0_an hT0_prop hClkEq using hT0_ex
    have hglue (i : K5Chart) :=
      b5a_chart_glue_package clockFund eqPot hKcl hU₀ne hU_1'o hclU_1' hη_1 hδ_1 hρ_jac
        (fun q t => dens (q.1, E4 (q.1, γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t))) ^ 2)
        (fun q t => (Y_j i (q, t))⁻¹ * Z_j i (q, t)) (T_0 i)
        (fun a' b' v hv => (hmain i v.1 (hΩ1_sub_B i hv.1) v.2
          ((mem_ball_zero_iff.mp hv.2).trans_le (hρ_le_c i))).2.2.2.1 a' b')
        (fun q hq t ht => (hmain i q (hΩ1_sub_B i hq) t
          ((mem_ball_zero_iff.mp ht).trans_le (hρ_le_c i))).2.2.2.2.1)
        (hT0_an i) (hT0_prop i) (hClkEq i)
    choose W_f r_f F_0 hWfo hKWf hWfsub hrf_pos hrf_le hF0_an hF0_prop using hglue
    obtain ⟨η_5a₀, δ_phys₀, hη_5a₀, hδ_phys₀, hsubW⟩ :=
      b5a_shrink_open hKcl (isOpen_iInter_of_finite hWfo) (subset_iInter hKWf)
    let η_5a : ℝ := min η_5a₀ η_1
    let δ_phys : ℝ := min δ_phys₀ δ_1
    let r_ode : ℝ := Finset.univ.inf' Finset.univ_nonempty r_f
    have hη_5a : 0 < η_5a := lt_min hη_5a₀ hη_1
    have hδ_phys : 0 < δ_phys := lt_min hδ_phys₀ hδ_1
    have hr_ode : 0 < r_ode := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hrf_pos i
    have hr_ode_le : ∀ i, r_ode ≤ r_f i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
    have hr_ode_half : r_ode ≤ ρ_jac / 2 := (hr_ode_le (false, false)).trans (hrf_le (false, false))
    have hδ_phys_R : δ_phys ≤ R_hit := (min_le_right _ _).trans hδR
    have hΩsubW : ∀ i, (U₀ ×ˢ ball (0 : ℂ) η_5a) ×ˢ launchPhysicalTube δ_phys (5 / 4) ⊆ W_f i := by
      intro i ⟨⟨p, ε⟩, w⟩ ⟨⟨hp, hε⟩, hw⟩
      exact mem_iInter.mp (hsubW ⟨⟨hp, ball_subset_ball (min_le_left _ _) hε⟩,
        ⟨hw.1.trans_le (min_le_left _ _), hw.2.1.trans_le (min_le_left _ _),
          hw.2.2.1.trans_le (min_le_left _ _), hw.2.2.2.1, hw.2.2.2.2⟩⟩) i
    refine ⟨η_5a, δ_phys, ρ_jac, r_ode, Y_j, Z_j, F_0,
      hη_5a, (min_le_right _ _).trans (min_le_right _ _), hδ_phys, hρ_jac, hρ_T,
      hr_ode, hr_ode_half, fun c => b5a_launchTube_sub_canonChart hδ_phys hδ_phys_R (by norm_num) c,
      ?_, ?_, ?_⟩
    · intro i a' b' v hv
      exact (hmain i v.1 (hΩ1_sub_B i (hWfsub i (hΩsubW i hv.1))) v.2
        ((mem_ball_zero_iff.mp hv.2).trans_le (hρ_le_c i))).2.2.2.1 a' b'
    · intro i a' b' v hv
      exact hF0_an i a' b' v ⟨hΩsubW i hv.1, ball_subset_ball (hr_ode_le i) hv.2⟩
    · exact b5a_pointwise_assemble est projCov tsgRay
        (fun i q t => (Y_j i (q, t))⁻¹ * Z_j i (q, t))
        (fun i q t => dens (q.1, E4 (q.1, γ_hit (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F_hit (q.1, x)) (P.physicalChart i) q.2, t))))
        hT_hit hρ_T hr_ode hρ_le_c hr_ode_le
        hΩsubW hWfsub hΩ1_sub_B hB'sub (fun q hq => ⟨(hHitAt q hq).1, (hHitAt q hq).2.2⟩)
        hBcol hfull (fun _ _ _ => rfl) hmain hRayB hΦ_an_all hF0_prop
  · have hEmpty : U₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hU₀ne
    refine ⟨η_e, R_hit, T_hit, T_hit / 2, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
      hη_e, le_rfl, hR_hit, hT_hit, le_rfl, half_pos hT_hit, le_rfl,
      fun c => b5a_launchTube_sub_canonChart hR_hit le_rfl (by norm_num) c, ?_, ?_, ?_⟩
    · intro i a' b' v hv; exfalso; rw [hEmpty] at hv; exact hv.1.1.1
    · intro i a' b' v hv; exfalso; rw [hEmpty] at hv; exact hv.1.1.1
    · intro i q hq; exfalso; rw [hEmpty] at hq; exact hq.1.1

end ProjectiveTwistorEinsteinGerms.Cards

end
