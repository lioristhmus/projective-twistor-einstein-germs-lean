module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an26_witness_uniform_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_joint_metric_jacobi_realization
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_at_invertible
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_screen_ricci
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_marked_initial_screen_basis_gram
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_marked_initial_screen_basis_analytic

/-!
# Proof of `T_6_2_an26_witness_uniform_graph` (Section 6.2, block AN26)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

private theorem s_an26_pair_congr {T : ℝ} {R R' Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsNormalizedScreenJacobiPair T R Y V Z W) (hR : ∀ t : ℂ, ‖t‖ < T → R t = R' t) :
    IsNormalizedScreenJacobiPair T R' Y V Z W := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun t ht i j => ?_⟩
  rw [← hR t ht]
  exact h5 t ht i j

private theorem s_an26_jointPhysicalGraph (real : T_5_3_joint_metric_jacobi_realization)
    (inv : T_5_3_normalized_jacobi_at_invertible) (sym : T_5_3_screen_tidal_symmetric)
    (ric : T_5_3_metric_screen_ricci)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q] {Ω : Set Q}
    (hΩ : IsOpen Ω) {G F : Q × Point → Matrix Index Index ℂ}
    {γ : Q × (Point × Point × ℂ) → Point} {ρ R K T : ℝ} (hT : 0 < T)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (Ω ×ˢ Metric.ball (0 : Point) ρ))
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
    · have hp0 : IsNormalizedScreenJacobiPair T
          (fun t => opticalScreenCurvature (fun y => G (q, y))
            (γ (q, x q, (B q).col (0, 0), t)) ((H (q, t)).col (0, 0))
            (fun l => (H (q, t)).col (1, l)))
          (fun t => Y (q, t)) (fun t => V (q, t)) (fun t => Z (q, t)) (fun t => W (q, t)) :=
        hpair q hq
      refine s_an26_pair_congr hp0 (fun t ht => ?_)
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
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hin)] with y hy
    exact (hfl.2.2.2.2.1 y (mem_ball_zero_iff.mp hy)).2.1
  have hRsym : ∀ s : ℂ, ‖s‖ < T →
      (opticalScreenCurvature (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), s))
        ((H (q, s)).col (0, 0)) (fun j => (H (q, s)).col (1, j))).transpose =
      opticalScreenCurvature (fun y => G (q, y)) (γ (q, x q, (B q).col (0, 0), s))
        ((H (q, s)).col (0, 0)) (fun j => (H (q, s)).col (1, j)) :=
    fun s hs => sym _ _ _ _ (hgood s hs).1 (hgood s hs).2.1 (hgood s hs).2.2
  have hmem : (q, t) ∈ B' ×ˢ Metric.ball (0 : ℂ) δ := ⟨hq, mem_ball_zero_iff.mpr ht⟩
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

private theorem s_an26_hitBase_analytic (c : Bool × Bool) (w : Fin 5 → ℂ) :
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

private theorem s_an26_canonChart_isOpen (R : ℝ) (c : Bool × Bool) : IsOpen (canonChart R c) := by
  have hb : Continuous (hitBase c) :=
    continuous_iff_continuousAt.2 fun w => (s_an26_hitBase_analytic c w).continuousAt
  have h3 : Continuous (fun w : Fin 5 → ℂ => w 3) := continuous_apply 3
  have h4 : Continuous (fun w : Fin 5 → ℂ => w 4) := continuous_apply 4
  exact (isOpen_lt (continuous_norm.comp hb) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp h3) continuous_const).inter
      (isOpen_lt (continuous_norm.comp h4) continuous_const))

private theorem s_an26_canonicalPhysicalGraph (real : T_5_3_joint_metric_jacobi_realization)
    (inv : T_5_3_normalized_jacobi_at_invertible) (sym : T_5_3_screen_tidal_symmetric)
    (ric : T_5_3_metric_screen_ricci) (gram : T_5_3_marked_initial_screen_basis_gram)
    (anB : T_5_3_marked_initial_screen_basis_analytic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {G F : E × Point → Matrix Index Index ℂ}
    {γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ} (hT : 0 < T)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (Ω ×ˢ Metric.ball (0 : Point) ρ))
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z => F z i j) (Ω ×ˢ Metric.ball (0 : Point) R))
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
  have hΩ' : IsOpen (Ω ×ˢ canonChart R c) := hΩ.prod (s_an26_canonChart_isOpen R c)
  have hsnd : ∀ q : E × (Fin 5 → ℂ), AnalyticAt ℂ (fun u : E × (Fin 5 → ℂ) => hitBase c u.2) q :=
    fun q => AnalyticAt.comp (g := hitBase c) (f := Prod.snd) (s_an26_hitBase_analytic c q.2)
      analyticAt_snd
  have hG' : ∀ i j, AnalyticOnNhd ℂ
      (fun z : (E × (Fin 5 → ℂ)) × Point => G (z.1.1, z.2) i j)
      ((Ω ×ˢ canonChart R c) ×ˢ Metric.ball (0 : Point) ρ) := by
    intro i j z hz
    have h11 : AnalyticAt ℂ (fun z : (E × (Fin 5 → ℂ)) × Point => z.1.1) z :=
      AnalyticAt.comp (g := fun u : E × (Fin 5 → ℂ) => u.1)
        (f := fun z : (E × (Fin 5 → ℂ)) × Point => z.1) analyticAt_fst analyticAt_fst
    have hin : AnalyticAt ℂ (fun z : (E × (Fin 5 → ℂ)) × Point => (z.1.1, z.2)) z :=
      h11.prod analyticAt_snd
    exact AnalyticAt.comp (g := fun z => G z i j) (f := fun z : (E × (Fin 5 → ℂ)) × Point =>
      (z.1.1, z.2)) (hG i j (z.1.1, z.2) ⟨hz.1.1, hz.2⟩) hin
  have hγ' : AnalyticOnNhd ℂ
      (fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => γ (z.1.1, z.2))
      ((Ω ×ˢ canonChart R c) ×ˢ flowDom R K T) := by
    intro z hz
    have h11 : AnalyticAt ℂ (fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => z.1.1) z :=
      AnalyticAt.comp (g := fun u : E × (Fin 5 → ℂ) => u.1)
        (f := fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => z.1) analyticAt_fst
        analyticAt_fst
    have hin : AnalyticAt ℂ
        (fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => (z.1.1, z.2)) z :=
      h11.prod analyticAt_snd
    exact AnalyticAt.comp (g := γ)
      (f := fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => (z.1.1, z.2))
      (hγ (z.1.1, z.2) ⟨hz.1.1, hz.2⟩) hin
  let B : E × (Fin 5 → ℂ) → Matrix Index Index ℂ := fun q =>
    markedInitialScreenBasis (F (q.1, hitBase c q.2)) c (hitDir q.2)
  have hB : ∀ i j, AnalyticOnNhd ℂ (fun q => B q i j) (Ω ×ˢ canonChart R c) := by
    intro i j q hq
    have hA : ∀ a b, AnalyticAt ℂ
        (fun u : E × (Fin 5 → ℂ) => F (u.1, hitBase c u.2) a b) q := by
      intro a b
      have hin : AnalyticAt ℂ (fun u : E × (Fin 5 → ℂ) => (u.1, hitBase c u.2)) q :=
        analyticAt_fst.prod (hsnd q)
      exact AnalyticAt.comp (g := fun z => F z a b)
        (f := fun u : E × (Fin 5 → ℂ) => (u.1, hitBase c u.2))
        (hF a b (q.1, hitBase c q.2) ⟨hq.1, mem_ball_zero_iff.mpr hq.2.1⟩) hin
    have h3 : AnalyticAt ℂ (fun u : E × (Fin 5 → ℂ) => u.2 3) q :=
      analyticAt_pi_iff.mp analyticAt_snd 3
    have h4 : AnalyticAt ℂ (fun u : E × (Fin 5 → ℂ) => u.2 4) q :=
      analyticAt_pi_iff.mp analyticAt_snd 4
    have hz : AnalyticAt ℂ (fun u : E × (Fin 5 → ℂ) => hitDir u.2) q := h3.prod h4
    exact anB (fun u => F (u.1, hitBase c u.2)) (fun u => hitDir u.2) q hA hz c i j
  have hgramq : ∀ q ∈ Ω ×ˢ canonChart R c,
      (B q).col (0, 0) = (F (q.1, hitBase c q.2)).mulVec (nullDir c (hitDir q.2)) ∧
      (B q).det ≠ 0 ∧
      (B q).transpose * G (q.1, hitBase c q.2) * B q = Matrix.of
        (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) := by
    intro q hq
    have hrad := ((hflow q.1 hq.1).2.2.2.2.2.1).2 (hitBase c q.2)
      (mem_ball_zero_iff.mpr hq.2.1)
    exact gram (G (q.1, hitBase c q.2)) (F (q.1, hitBase c q.2)) hrad.2.1 c (hitDir q.2)
  have hinit : ∀ q ∈ Ω ×ˢ canonChart R c, ‖hitBase c q.2‖ < R ∧ ‖(B q).col (0, 0)‖ < K ∧
      (B q).det ≠ 0 ∧
      (B q).transpose * G (q.1, hitBase c q.2) * B q = Matrix.of
        (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) := by
    intro q hq
    obtain ⟨hcol, hdet, hg⟩ := hgramq q hq
    refine ⟨hq.2.1, ?_, hdet, hg⟩
    rw [hcol]
    exact (hflow q.1 hq.1).2.2.2.2.2.2.2.1 c (hitBase c q.2) (hitDir q.2) hq.2.1 hq.2.2.1
      hq.2.2.2
  obtain ⟨H, Y, V, Z, W, B', δ, hB'o, hKB', hB'Ω, hδ, hδT, hfull, hmain⟩ :=
    s_an26_jointPhysicalGraph (G := fun z : (E × (Fin 5 → ℂ)) × Point => G (z.1.1, z.2))
      (F := fun z : (E × (Fin 5 → ℂ)) × Point => F (z.1.1, z.2))
      (γ := fun z : (E × (Fin 5 → ℂ)) × (Point × Point × ℂ) => γ (z.1.1, z.2))
      real inv sym ric hΩ' hT hG' hγ'
      (fun q hq => hflow q.1 hq.1) (fun q => hitBase c q.2) B (fun q _ => hsnd q) hB hinit
      hK hKΩ
  exact ⟨B, H, Y, V, Z, W, B', δ, hB'o, hKB', hB'Ω, hδ, hδT, fun q hq => (hgramq q hq).1,
    hfull, hmain⟩

private theorem s_an14_einstein_ricci_null {Λ : ℂ} {g : MetricField} {ρ : ℝ}
    (hE : IsMarkedNormalEinsteinOn Λ g ρ) {y : Point} (hy : y ∈ Metric.ball (0 : Point) ρ)
    {v : Point} (hv : metricPair (g y) v v = 0) :
    metricPair (Matrix.of (WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y)) v v = 0 := by
  have hR := (hE.2.2 y hy).2.2.2.1
  have hM : Matrix.of (WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y) = Λ • g y := by
    ext b c
    rw [Matrix.of_apply, hR b c, Matrix.smul_apply, smul_eq_mul]
  rw [hM]
  unfold metricPair at hv ⊢
  rw [Matrix.smul_mulVec, dotProduct_smul, hv, smul_zero]

private theorem s_an26_metricPair_col (M B : Matrix Index Index ℂ) (i j : Index) :
    metricPair M (B.col i) (B.col j) = (B.transpose * M * B) i j := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.col_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem s_an26_canonicalPotentialZero (real : T_5_3_joint_metric_jacobi_realization)
    (inv : T_5_3_normalized_jacobi_at_invertible) (sym : T_5_3_screen_tidal_symmetric)
    (ric : T_5_3_metric_screen_ricci) (gram : T_5_3_marked_initial_screen_basis_gram)
    (anB : T_5_3_marked_initial_screen_basis_analytic)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {G F : E × Point → Matrix Index Index ℂ}
    {γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ} (hT : 0 < T)
    (hG : ∀ i j, AnalyticOnNhd ℂ (fun z => G z i j) (Ω ×ˢ Metric.ball (0 : Point) ρ))
    (hF : ∀ i j, AnalyticOnNhd ℂ (fun z => F z i j) (Ω ×ˢ Metric.ball (0 : Point) R))
    (hγ : AnalyticOnNhd ℂ γ (Ω ×ˢ flowDom R K T))
    (hflow : ∀ p ∈ Ω, IsHitFlowData (fun x => G (p, x)) (fun x => F (p, x))
      (fun x k t => γ (p, x, k, t)) ρ R K T)
    {Λ : E → ℂ} (hE : ∀ p ∈ Ω, IsMarkedNormalEinsteinOn (Λ p) (fun y => G (p, y)) ρ)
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
        opticalPotential (fun s => (Y (q, s))⁻¹ * Z (q, s)) t = 0 := by
  obtain ⟨B, H, Y, V, Z, W, B', δ, hB'o, hKB', hB'Ω, hδ, hδT, hBcol, hfull, hmain⟩ :=
    s_an26_canonicalPhysicalGraph real inv sym ric gram anB hΩ hT hG hF hγ hflow c hK hKΩ
  refine ⟨B, H, Y, V, Z, W, B', δ, hB'o, hKB', hB'Ω, hδ, hδT, hBcol, hfull, ?_⟩
  intro q hq t ht
  obtain ⟨h0, hcol, hdet, han, hMdet, hpot⟩ := hmain q hq t ht
  refine ⟨h0, hcol, hdet, han, hMdet, ?_⟩
  rw [hpot]
  have hq' := hB'Ω hq
  have hfl := hflow q.1 hq'.1
  have hxR : ‖hitBase c q.2‖ < R := hq'.2.1
  have hk : (B q).col (0, 0) = canonDir (fun y => F (q.1, y)) c q.2 := hBcol q hq'
  have hkK : ‖(B q).col (0, 0)‖ < K := by
    rw [hk]
    exact hfl.2.2.2.2.2.2.2.1 c (hitBase c q.2) (hitDir q.2) hxR hq'.2.2.1 hq'.2.2.2
  have htT : ‖t‖ < T := lt_of_lt_of_le ht hδT
  have hin : ‖γ (q.1, hitBase c q.2, (B q).col (0, 0), t)‖ < ρ :=
    hfl.2.2.2.2.2.2.2.2.1 (hitBase c q.2) ((B q).col (0, 0)) t hxR hkK htT
  have hnull0 : metricPair (G (q.1, hitBase c q.2)) ((B q).col (0, 0)) ((B q).col (0, 0)) = 0 := by
    have hrad := (hfl.2.2.2.2.2.1).2 (hitBase c q.2) (mem_ball_zero_iff.mpr hxR)
    obtain ⟨hc0, -, hg0⟩ :=
      gram (G (q.1, hitBase c q.2)) (F (q.1, hitBase c q.2)) hrad.2.1 c (hitDir q.2)
    have e : (B q).col (0, 0) =
        (markedInitialScreenBasis (F (q.1, hitBase c q.2)) c (hitDir q.2)).col (0, 0) :=
      hk.trans hc0.symm
    rw [e, s_an26_metricPair_col, hg0]
    simp [Matrix.of_apply]
  have h12 : metricPair (G (q.1, γ (q.1, hitBase c q.2, (B q).col (0, 0), t)))
      (deriv (fun s : ℂ => γ (q.1, hitBase c q.2, (B q).col (0, 0), s)) t)
      (deriv (fun s : ℂ => γ (q.1, hitBase c q.2, (B q).col (0, 0), s)) t) =
      metricPair (G (q.1, hitBase c q.2)) ((B q).col (0, 0)) ((B q).col (0, 0)) :=
    (hfl.2.2.2.2.2.2.2.2.2.2.2.1 (hitBase c q.2) ((B q).col (0, 0)) t hxR hkK htT).2
  have hnull : metricPair (G (q.1, γ (q.1, hitBase c q.2, (B q).col (0, 0), t)))
      ((H (q, t)).col (0, 0)) ((H (q, t)).col (0, 0)) = 0 := by
    rw [hcol, h12]
    exact hnull0
  rw [s_an14_einstein_ricci_null (hE q.1 hq'.1) (mem_ball_zero_iff.mpr hin) hnull, mul_zero]

private theorem s_an26_witnessFlowConstants {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} (hne : a.base.Nonempty) {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W) :
    0 < W.chartRadius ∧ 3 * W.chartRadius ≤ W.timeRadius ∧ W.chartRadius < W.radius := by
  obtain ⟨p, hp⟩ := hne
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) W.Tb :=
    Metric.mem_closedBall_self (by linarith [hW.1])
  have hfl := (hW.2.2.2.2.2 p hp 0 h0).2.2.2.1
  exact ⟨hfl.1, hfl.2.1, hfl.2.2.1⟩

private theorem s_an26_witnessPotentialZero (real : T_5_3_joint_metric_jacobi_realization)
    (inv : T_5_3_normalized_jacobi_at_invertible) (sym : T_5_3_screen_tidal_symmetric)
    (ric : T_5_3_metric_screen_ricci) (gram : T_5_3_marked_initial_screen_basis_gram)
    (anB : T_5_3_marked_initial_screen_basis_analytic)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} (hbase : IsOpen a.base)
    (hne : a.base.Nonempty) {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W) (hTb : W.Tb = 2)
    (hγ : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) 3) ×ˢ
        flowDom W.chartRadius W.velocityBound W.timeRadius))
    (c : Bool × Bool) {K₀ : Set ((GenerationParam k × ℂ) × (Fin 5 → ℂ))} (hK : IsCompact K₀)
    (hKΩ : K₀ ⊆ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c) :
    ∃ (B : (GenerationParam k × ℂ) × (Fin 5 → ℂ) → Matrix Index Index ℂ)
      (H : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ → Matrix Index Index ℂ)
      (Y Vy Z Wz : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (B' : Set ((GenerationParam k × ℂ) × (Fin 5 → ℂ))) (δ : ℝ),
      IsOpen B' ∧ K₀ ⊆ B' ∧
      B' ⊆ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c ∧
      0 < δ ∧ δ ≤ W.timeRadius ∧
      (∀ q ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c,
        (B q).col (0, 0) = canonDir (W.frame q.1.1 q.1.2) c q.2) ∧
      (∀ q ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c, H (q, 0) = B q ∧
        (∀ t : ℂ, ‖t‖ < W.timeRadius →
          (H (q, t)).col (0, 0) = deriv (fun s : ℂ =>
            W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t ∧
          (H (q, t)).det ≠ 0 ∧
          (H (q, t)).transpose * W.metric q.1.1 q.1.2
              (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t) * H (q, t) =
            Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
          ∀ i : Index, HasDerivAt (fun s => (H (q, s)).col i)
            (-christoffelAction (W.metric q.1.1 q.1.2)
              (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t)
              (deriv (fun s : ℂ =>
                W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t)
              ((H (q, t)).col i)) t) ∧
        IsNormalizedScreenJacobiPair W.timeRadius
          (fun t => opticalScreenCurvature (W.metric q.1.1 q.1.2)
            (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t)
            (deriv (fun s : ℂ =>
              W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t)
            (fun l => (H (q, t)).col (1, l)))
          (fun t => Y (q, t)) (fun t => Vy (q, t)) (fun t => Z (q, t)) (fun t => Wz (q, t))) ∧
      ∀ q ∈ B', ∀ t : ℂ, ‖t‖ < δ →
        H (q, 0) = B q ∧
        (H (q, t)).col (0, 0) =
          deriv (fun s : ℂ => W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t ∧
        (Y (q, t)).det ≠ 0 ∧
        (∀ i j, AnalyticAt ℂ (fun u => ((Y u)⁻¹ * Z u) i j) (q, t)) ∧
        (matDeriv 1 (fun s => (Y (q, s))⁻¹ * Z (q, s)) t).det ≠ 0 ∧
        opticalPotential (fun s => (Y (q, s))⁻¹ * Z (q, s)) t = 0 := by
  obtain ⟨hR0, hRT, hRρ⟩ := s_an26_witnessFlowConstants hne hW
  have hTin : (2 : ℝ) < W.Tin := by rw [← hTb]; exact hW.2.1
  have hΩ : IsOpen (a.base ×ˢ Metric.ball (0 : ℂ) 2) := hbase.prod Metric.isOpen_ball
  have hT : 0 < W.timeRadius := by linarith
  have hassoc : ∀ z : (GenerationParam k × ℂ) × Point,
      AnalyticAt ℂ (fun z : (GenerationParam k × ℂ) × Point => (z.1.1, (z.1.2, z.2))) z := by
    intro z
    have h11 : AnalyticAt ℂ (fun z : (GenerationParam k × ℂ) × Point => z.1.1) z :=
      AnalyticAt.comp (g := fun u : GenerationParam k × ℂ => u.1)
        (f := fun z : (GenerationParam k × ℂ) × Point => z.1) analyticAt_fst analyticAt_fst
    have h12 : AnalyticAt ℂ (fun z : (GenerationParam k × ℂ) × Point => z.1.2) z :=
      AnalyticAt.comp (g := fun u : GenerationParam k × ℂ => u.2)
        (f := fun z : (GenerationParam k × ℂ) × Point => z.1) analyticAt_snd analyticAt_fst
    exact h11.prod (h12.prod analyticAt_snd)
  have hmem : ∀ z : (GenerationParam k × ℂ) × Point, ∀ ρ : ℝ,
      z ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ Metric.ball (0 : Point) ρ →
      (z.1.1, (z.1.2, z.2)) ∈
        a.base ×ˢ (Metric.ball (0 : ℂ) W.Tin ×ˢ Metric.ball (0 : Point) ρ) :=
    fun z ρ hz => ⟨hz.1.1, ⟨Metric.ball_subset_ball hTin.le hz.1.2, hz.2⟩⟩
  have hG : ∀ i j, AnalyticOnNhd ℂ
      (fun z : (GenerationParam k × ℂ) × Point => W.metric z.1.1 z.1.2 z.2 i j)
      ((a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ Metric.ball (0 : Point) W.radius) := by
    intro i j z hz
    exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × Point => W.metric v.1 v.2.1 v.2.2 i j)
      (f := fun z : (GenerationParam k × ℂ) × Point => (z.1.1, (z.1.2, z.2)))
      (hW.2.2.2.1 i j _ (hmem z W.radius hz)) (hassoc z)
  have hF : ∀ i j, AnalyticOnNhd ℂ
      (fun z : (GenerationParam k × ℂ) × Point => W.frame z.1.1 z.1.2 z.2 i j)
      ((a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ Metric.ball (0 : Point) W.chartRadius) := by
    intro i j z hz
    have hz' : z ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ Metric.ball (0 : Point) W.radius :=
      ⟨hz.1, Metric.ball_subset_ball hRρ.le hz.2⟩
    exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × Point => W.frame v.1 v.2.1 v.2.2 i j)
      (f := fun z : (GenerationParam k × ℂ) × Point => (z.1.1, (z.1.2, z.2)))
      (hW.2.2.2.2.1 i j _ (hmem z W.radius hz')) (hassoc z)
  have hγ' : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ
        flowDom W.chartRadius W.velocityBound W.timeRadius) :=
    hγ.mono (Set.prod_mono (Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (by norm_num))) Set.Subset.rfl)
  have hamp : ∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) 2,
      p.2 ∈ Metric.closedBall (0 : ℂ) W.Tb := by
    intro p hp
    rw [hTb]
    exact Metric.ball_subset_closedBall hp.2
  have hflow : ∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) 2,
      IsHitFlowData (W.metric p.1 p.2) (W.frame p.1 p.2) (W.geodesic p.1 p.2)
        W.radius W.chartRadius W.velocityBound W.timeRadius :=
    fun p hp => (hW.2.2.2.2.2 p.1 hp.1 p.2 (hamp p hp)).2.2.2.1
  have hE : ∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) 2,
      IsMarkedNormalEinsteinOn (p.2 * a.label p.1) (W.metric p.1 p.2) W.radius :=
    fun p hp => (hW.2.2.2.2.2 p.1 hp.1 p.2 (hamp p hp)).2.1
  obtain ⟨B, H, Y, Vy, Z, Wz, B', δ, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    s_an26_canonicalPotentialZero real inv sym ric gram anB hΩ
      (G := fun z : (GenerationParam k × ℂ) × Point => W.metric z.1.1 z.1.2 z.2)
      (F := fun z : (GenerationParam k × ℂ) × Point => W.frame z.1.1 z.1.2 z.2)
      (γ := fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (Λ := fun p : GenerationParam k × ℂ => p.2 * a.label p.1)
      hT hG hF hγ' hflow hE c hK hKΩ
  exact ⟨B, H, Y, Vy, Z, Wz, B', δ, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem S_6_2_an26_witness_uniform_graph_v1
    (real : T_5_3_joint_metric_jacobi_realization)
    (inv : T_5_3_normalized_jacobi_at_invertible)
    (sym : T_5_3_screen_tidal_symmetric)
    (ric : T_5_3_metric_screen_ricci)
    (gram : T_5_3_marked_initial_screen_basis_gram)
    (anB : T_5_3_marked_initial_screen_basis_analytic) :
    T_6_2_an26_witness_uniform_graph := by
  intro k P a hbase hne W hW hTb hγ K₁ hK₁ hK₁b S hS hSc
  have hcb : Metric.closedBall (0 : ℂ) (3 / 2) ⊆ Metric.ball (0 : ℂ) 2 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hc : ∀ c : Bool × Bool, ∃ (N' : Set (GenerationParam k)) (V : Set (Fin 5 → ℂ)) (δ : ℝ),
      IsOpen N' ∧ K₁ ⊆ N' ∧ IsOpen V ∧ S c ⊆ V ∧ 0 < δ ∧ δ ≤ W.timeRadius ∧
      ∃ (B : (GenerationParam k × ℂ) × (Fin 5 → ℂ) → Matrix Index Index ℂ)
        (H : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ → Matrix Index Index ℂ)
        (Y Vy Z Wz : ((GenerationParam k × ℂ) × (Fin 5 → ℂ)) × ℂ → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ q ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c,
          (B q).col (0, 0) = canonDir (W.frame q.1.1 q.1.2) c q.2) ∧
        (∀ q ∈ (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c, H (q, 0) = B q ∧
          (∀ t : ℂ, ‖t‖ < W.timeRadius →
            (H (q, t)).col (0, 0) = deriv (fun s : ℂ =>
              W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t ∧
            (H (q, t)).det ≠ 0 ∧
            (H (q, t)).transpose * W.metric q.1.1 q.1.2
                (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t) * H (q, t) =
              Matrix.of (fun i j : Index => if j = Equiv.swap (0, 0) (0, 1) i then 1 else 0) ∧
            ∀ i : Index, HasDerivAt (fun s => (H (q, s)).col i)
              (-christoffelAction (W.metric q.1.1 q.1.2)
                (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t)
                (deriv (fun s : ℂ =>
                  W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t)
                ((H (q, t)).col i)) t) ∧
          IsNormalizedScreenJacobiPair W.timeRadius
            (fun t => opticalScreenCurvature (W.metric q.1.1 q.1.2)
              (W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) t)
              (deriv (fun s : ℂ =>
                W.geodesic q.1.1 q.1.2 (hitBase c q.2) ((B q).col (0, 0)) s) t)
              (fun l => (H (q, t)).col (1, l)))
            (fun t => Y (q, t)) (fun t => Vy (q, t)) (fun t => Z (q, t)) (fun t => Wz (q, t))) ∧
        ∀ p ∈ N', ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ w ∈ V,
          p ∈ a.base ∧ w ∈ canonChart W.chartRadius c ∧
          ∀ t : ℂ, ‖t‖ < δ →
            H (((p, ε), w), 0) = B ((p, ε), w) ∧
            (H (((p, ε), w), t)).col (0, 0) =
              deriv (fun s : ℂ =>
                W.geodesic p ε (hitBase c w) ((B ((p, ε), w)).col (0, 0)) s) t ∧
            (Y (((p, ε), w), t)).det ≠ 0 ∧
            (∀ i j, AnalyticAt ℂ (fun u => ((Y u)⁻¹ * Z u) i j) (((p, ε), w), t)) ∧
            (matDeriv 1 (fun s => (Y (((p, ε), w), s))⁻¹ * Z (((p, ε), w), s)) t).det ≠ 0 ∧
            opticalPotential (fun s => (Y (((p, ε), w), s))⁻¹ * Z (((p, ε), w), s)) t = 0 := by
    intro c
    have hK₀ : IsCompact ((K₁ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2)) ×ˢ S c) :=
      (hK₁.prod (isCompact_closedBall _ _)).prod (hS c)
    have hKΩ : (K₁ ×ˢ Metric.closedBall (0 : ℂ) (3 / 2)) ×ˢ S c ⊆
        (a.base ×ˢ Metric.ball (0 : ℂ) 2) ×ˢ canonChart W.chartRadius c :=
      Set.prod_mono (Set.prod_mono hK₁b hcb) (hSc c)
    obtain ⟨B, H, Y, Vy, Z, Wz, B', δ, hBo, hKB, hBΩ, hδ, hδT, hcol, hfull, hmain⟩ :=
      s_an26_witnessPotentialZero real inv sym ric gram anB hbase hne hW hTb hγ c hK₀ hKΩ
    obtain ⟨u, v, hu, hv, hKu, hSv, huv⟩ :=
      generalized_tube_lemma (hK₁.prod (isCompact_closedBall (0 : ℂ) (3 / 2))) (hS c) hBo hKB
    obtain ⟨u₁, v₁, hu₁, -, hKu₁, hcv₁, huv₁⟩ :=
      generalized_tube_lemma hK₁ (isCompact_closedBall (0 : ℂ) (3 / 2)) hu hKu
    refine ⟨u₁, v, δ, hu₁, hKu₁, hv, hSv, hδ, hδT, B, H, Y, Vy, Z, Wz, hcol, hfull, ?_⟩
    intro p hp ε hε w hw
    have hq : ((p, ε), w) ∈ B' := huv ⟨huv₁ ⟨hp, hcv₁ hε⟩, hw⟩
    have hqΩ := hBΩ hq
    exact ⟨hqΩ.1.1, hqΩ.2, fun t ht => hmain _ hq t ht⟩
  choose N V δ hN hKN hV hSV hδ hδT hrest using hc
  let δ₀ : ℝ := min (min (δ (false, false)) (δ (false, true)))
    (min (δ (true, false)) (δ (true, true)))
  have hδ₀ : ∀ c, δ₀ ≤ δ c := by
    rintro ⟨_ | _, _ | _⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hδ₀pos : 0 < δ₀ :=
    lt_min (lt_min (hδ _) (hδ _)) (lt_min (hδ _) (hδ _))
  refine ⟨⋂ c, N c, V, δ₀, isOpen_iInter_of_finite hN, Set.subset_iInter hKN,
    fun c => ⟨hV c, hSV c⟩, hδ₀pos, (hδ₀ (false, false)).trans (hδT _), ?_⟩
  intro c
  obtain ⟨B, H, Y, Vy, Z, Wz, hcol, hfull, hmain⟩ := hrest c
  refine ⟨B, H, Y, Vy, Z, Wz, hcol, hfull, ?_⟩
  intro p hp ε hε w hw
  obtain ⟨hpb, hwc, ht⟩ := hmain p (Set.mem_iInter.mp hp c) ε hε w hw
  exact ⟨hpb, hwc, fun t htδ => ht t (lt_of_lt_of_le htδ (hδ₀ c))⟩

end ProjectiveTwistorEinsteinGerms.Cards
