module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.3b2b1b0 (`S_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1` directly from `D_h_4c2d_lorentz_real_family_v1`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private abbrev S33b1b0Sky :=
  ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1}) × ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1})

private lemma s33b1b0_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
          simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
        show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
          simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y),
    show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
      Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) (funext fun i => by fin_cases i <;> rfl))]

private lemma s33b1b0_h2ConicTube_mono {c : H2ContactPt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    h2ConicTube c r₁ ⊆ h2ConicTube c r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩

private lemma s33b1b0_conic_open_contains_tube {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {y₀ : P9Pt} (hy₀ : f1ContactToPhase y₀ 1 ∈ U) :
    ∃ r > 0, h2ConicTube (p9ToH2Pt y₀) r ⊆ U := by
  have hC : Continuous (fun y : P9Pt => f1ContactToPhase y 1) :=
    (continuous_pi fun l => by fin_cases l <;> fun_prop).prodMk
      (continuous_pi fun l => by fin_cases l <;> fun_prop)
  obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.mp (hUo.preimage hC) y₀ hy₀
  refine ⟨r, hr, fun q ⟨hq0, hqR⟩ => ?_⟩
  have h2 := hUc _ (hBr (by rw [Metric.mem_ball, s33b1b0_p9ToH2_dist]; exact hqR)) (q.2 0) hq0
  have hEq : ((f1ContactToPhase (f1PhaseToContact q) 1).1,
      q.2 0 • (f1ContactToPhase (f1PhaseToContact q) 1).2) = q :=
    Prod.ext (funext fun l => by fin_cases l <;> rfl)
      (funext fun l => by
        fin_cases l
        · change q.2 0 * 1 = q.2 0; exact mul_one _
        · change q.2 0 * (1 * (q.2 1 / q.2 0)) = q.2 1
          rw [one_mul]; exact mul_div_cancel₀ _ hq0
        · change q.2 0 * (1 * (q.2 2 / q.2 0)) = q.2 2
          rw [one_mul]; exact mul_div_cancel₀ _ hq0)
  rwa [hEq] at h2

private lemma s33b1b0_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33b1b0_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s33b1b0_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (h : AtlasInChart O p i) : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨h, rfl⟩

private lemma s33b1b0_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 z1 a2 b2 z2) : P1P1Same a2 b2 z2 a1 b1 z1 := by
  have hS : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := fun h1 => by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hxy.symm, inv_ne_zero hu0, (inv_inv _).symm⟩
  exact ⟨hS h.1, hS h.2⟩

private lemma s33b1b0_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have hT : ∀ {x y w : Bool} {u v t : ℂ}, P1Same x u y v → P1Same y v w t → P1Same x u w t := by
    intro x y w u v t h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨hyw, hv0, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hyw, hv0, rfl⟩
    · exact Or.inr ⟨hxy, hu0, rfl⟩
    · exact Or.inl ⟨by cases x <;> cases y <;> cases w <;> simp_all, (inv_inv u).symm⟩
  exact ⟨hT h12.1 h23.1, hT h12.2 h23.2⟩

private lemma s33b1b0_p1p1Same_coord {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 z1 a2 b2 z2) :
    (a1 ≠ a2 → z1.1 ≠ 0) ∧ (b1 ≠ b2 → z1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) z1 = z2 := by
  have hF : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → (x ≠ y → u ≠ 0) ∧ p1FactorCoord x y u = v := by
    intro x y u v h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
    · exact ⟨fun hc => (hc rfl).elim, by simp [p1FactorCoord]⟩
    · exact ⟨fun _ => hu0, by simp [p1FactorCoord, hxy]⟩
  exact ⟨(hF h.1).1, (hF h.2).1, Prod.ext (hF h.1).2 (hF h.2).2⟩

private lemma s33b1b0_sky_same_coord {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ}
    (hP : P1P1Same a1 b1 z1 a2 b2 z2) (i : ι) (hIn : AtlasInChart O.OY (O.Q 0 a1 b1 z1) i) :
    AtlasInChart O.OY (O.Q 0 a2 b2 z2) i ∧
      atlasCoord O.phiY (O.Q 0 a2 b2 z2) i = atlasCoord O.phiY (O.Q 0 a1 b1 z1) i := by
  have hTr := s33b1b0_atlasSame_trans hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    (hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.1 a2 b2 z2 a1 b1 z1 (s33b1b0_p1p1Same_symm hP))
    (⟨hIn, rfl⟩ : AtlasSame O.OY O.phiY (O.Q 0 a1 b1 z1) (i, atlasCoord O.phiY (O.Q 0 a1 b1 z1) i))
  exact ⟨hTr.1, hTr.2⟩

private lemma s33b1b0_sky_ball_local {k : ℕ} {ι : Type}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {L : GenerationParam k → ℂ → ℂ}
    (skyRep : S33b1b0Sky → Bool × Bool × (ℂ × ℂ)) (skyPt : Bool → Bool → ℂ × ℂ → S33b1b0Sky)
    (hSkyId : ∀ s : S33b1b0Sky, skyPt (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 = s)
    (hSkySame : ∀ a1 b1 z1 a2 b2 z2, P1P1Same a1 b1 z1 a2 b2 z2 → skyPt a1 b1 z1 = skyPt a2 b2 z2)
    (p_c : H1PassiveParameterV1 k) (hOp : IsIndependentOperatorObjectV2 (L p_c.1 p_c.2) (O p_c.1 p_c.2))
    (K_c : ι → Set S33b1b0Sky) (hKcov : Set.univ ⊆ ⋃ i : ι, K_c i)
    (hKin : ∀ i s, s ∈ K_c i → AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i)
    (hCont : ∀ i s₀, AtlasInChart (O p_c.1 p_c.2).OY
        ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
      (∀ᶠ x : H1PassiveParameterV1 k × S33b1b0Sky in 𝓝 (p_c, s₀),
        AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
      ContinuousAt (fun x : H1PassiveParameterV1 k × S33b1b0Sky =>
        atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i)
        (p_c, s₀))
    (hCompY : IsCompact (Set.univ : Set S33b1b0Sky)) (i : ι) (y₀ : S33b1b0Sky)
    (hy₀ : AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep y₀).1 (skyRep y₀).2.1 (skyRep y₀).2.2) i)
    (ρ_sky : ℝ) (hρ : 0 < ρ_sky) :
    let z₀ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep y₀).1 (skyRep y₀).2.1 (skyRep y₀).2.2) i
    ∃ r_sky > 0, ∀ s : S33b1b0Sky,
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i →
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈
        Metric.closedBall z₀ r_sky →
      s ∈ Metric.ball y₀ ρ_sky := by
  intro z₀; by_contra hNo; push Not at hNo
  have hSeq : ∀ m : ℕ, ∃ s : S33b1b0Sky, s ∈ (Metric.ball y₀ ρ_sky)ᶜ ∧
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
      atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈
        Metric.closedBall z₀ (1 / ((m : ℝ) + 1)) := fun m => by
    obtain ⟨s, h1, h2, h3⟩ := hNo (1 / ((m : ℝ) + 1)) (by positivity); exact ⟨s, h3, h1, h2⟩
  choose s hs_out hs_in hs_ball using hSeq
  obtain ⟨s_lim, hs_lim_out, φ, hφ_mono, hφ_lim⟩ :=
    (hCompY.of_isClosed_subset Metric.isOpen_ball.isClosed_compl (Set.subset_univ _)).tendsto_subseq hs_out
  obtain ⟨i_lim, hi_lim⟩ := Set.mem_iUnion.mp (hKcov (Set.mem_univ s_lim))
  have hC_lim := hCont i_lim s_lim (hKin i_lim s_lim hi_lim)
  have hPair : Filter.Tendsto (fun n => (p_c, s (φ n))) Filter.atTop (𝓝 (p_c, s_lim)) :=
    tendsto_const_nhds.prodMk_nhds hφ_lim
  have hLim_i_lim := hC_lim.2.tendsto.comp hPair
  have hLim_i : Filter.Tendsto (fun n => atlasCoord (O p_c.1 p_c.2).phiY
      ((O p_c.1 p_c.2).Q 0 (skyRep (s (φ n))).1 (skyRep (s (φ n))).2.1 (skyRep (s (φ n))).2.2) i)
      Filter.atTop (𝓝 z₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => lt_of_le_of_lt (Metric.mem_closedBall.mp (hs_ball (φ n))) ?_⟩
    have h2 : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast le_trans hn (hφ_mono.id_le n)
    have hlt : 1 / ε < (φ n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hlt; linarith
  have hAt := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1; have hSky := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hPair.eventually hC_lim.1)
  let u := fun n => atlasCoord (O p_c.1 p_c.2).phiY
    ((O p_c.1 p_c.2).Q 0 (skyRep (s (φ (n + N0)))).1 (skyRep (s (φ (n + N0)))).2.1 (skyRep (s (φ (n + N0)))).2.2) i_lim
  have hu_O : ∀ n, u n ∈ (O p_c.1 p_c.2).OY i_lim i ∧ (O p_c.1 p_c.2).phiY i_lim i (u n) =
      atlasCoord (O p_c.1 p_c.2).phiY
        ((O p_c.1 p_c.2).Q 0 (skyRep (s (φ (n + N0)))).1 (skyRep (s (φ (n + N0)))).2.1 (skyRep (s (φ (n + N0)))).2.2) i := fun n => by
    have hTr := s33b1b0_atlasSame_trans hAt
      (s33b1b0_atlasSame_symm hAt (s33b1b0_atlasSame_coord (φ := (O p_c.1 p_c.2).phiY) (hN0 (n + N0) (Nat.le_add_left N0 n))))
      (s33b1b0_atlasSame_coord (φ := (O p_c.1 p_c.2).phiY) (hs_in (φ (n + N0))))
    exact ⟨hTr.1, hTr.2⟩
  have hHaus := hAt.2.2.2.2.2.2.2 i_lim i
    (atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s_lim).1 (skyRep s_lim).2.1 (skyRep s_lim).2.2) i_lim)
    ((hAt.2.1 i_lim _).2 (hAt.2.2.2.2.1 _ i_lim (hKin i_lim s_lim hi_lim))) z₀
    ((hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ i hy₀))
    ⟨u, fun n => (hu_O n).1, hLim_i_lim.comp (tendsto_add_atTop_nat N0),
      (hLim_i.comp (tendsto_add_atTop_nat N0)).congr (fun n => (hu_O n).2.symm)⟩
  have hSame := s33b1b0_atlasSame_trans hAt
    (s33b1b0_atlasSame_trans hAt (s33b1b0_atlasSame_coord (φ := (O p_c.1 p_c.2).phiY) (hKin i_lim s_lim hi_lim))
      (⟨hHaus.1, hHaus.2⟩ : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY
        (i_lim, atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s_lim).1 (skyRep s_lim).2.1 (skyRep s_lim).2.2) i_lim) (i, z₀)))
    (s33b1b0_atlasSame_symm hAt (s33b1b0_atlasSame_coord (φ := (O p_c.1 p_c.2).phiY) hy₀))
  have hEqY : s_lim = y₀ := by
    rw [← hSkyId s_lim, ← hSkyId y₀]; exact hSkySame _ _ _ _ _ _ (hSky.2.1.1 _ _ _ _ _ _ hSame)
  exact hs_lim_out (hEqY ▸ Metric.mem_ball_self hρ)

private lemma s33b1b0_lebesgue_opParent
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (p_c : H1PassiveParameterV1 k) (hp_param : p_c ∈ F.param)
    (skyRep : S33b1b0Sky → Bool × Bool × (ℂ × ℂ))
    (K_c : ι → Set S33b1b0Sky) (hKclosed : ∀ i, IsClosed (K_c i)) (hKcov : Set.univ ⊆ ⋃ i : ι, K_c i)
    (hKmem : ∀ i s, s ∈ K_c i →
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
      ∃ v : H3ModQ, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2
        ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1) ∧
        ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i)
    (hCont : ∀ i s₀, AtlasInChart (O p_c.1 p_c.2).OY
        ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
      (∀ᶠ x : H1PassiveParameterV1 k × S33b1b0Sky in 𝓝 (p_c, s₀),
        AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
      ContinuousAt (fun x : H1PassiveParameterV1 k × S33b1b0Sky =>
        atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i)
        (p_c, s₀))
    (hCompY : IsCompact (Set.univ : Set S33b1b0Sky)) :
    ∃ (Ω_op : Set (H1PassiveParameterV1 k)) (ρ_op δ_op : ℝ),
      IsOpen Ω_op ∧ p_c ∈ Ω_op ∧ 0 < ρ_op ∧ 0 < δ_op ∧
      ∀ (i₁ i₂ : ι) (s₁ s₂ : S33b1b0Sky),
        s₁ ∈ K_c i₁ → s₂ ∈ K_c i₂ → dist s₁ s₂ < δ_op →
        ∃ b : β, (F.base.opParent b).i = i₁ ∧ (F.base.opParent b).j = i₂ ∧
          Ω_op ⊆ (F.base.opParent b).param ∧
          let z₁ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁
          Metric.ball z₁ ρ_op ⊆ (O p_c.1 p_c.2).OY i₁ i₂ ∧
          h2ConicTube (p9ToH2Pt z₁) ρ_op ⊆ (F.base.opParent b).U_i := by
  have hOp := F.base.fibre p_c (F.param_subset hp_param)
  have hAt := hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hLoc : ∀ y : S33b1b0Sky, ∃ (V_y : Set S33b1b0Sky) (Ω_y : Set (H1PassiveParameterV1 k)) (ρ_y : ℝ),
      IsOpen V_y ∧ y ∈ V_y ∧ IsOpen Ω_y ∧ p_c ∈ Ω_y ∧ 0 < ρ_y ∧
      (∀ i : ι, y ∉ K_c i → V_y ∩ K_c i = ∅) ∧
      (∀ i₁ i₂ : ι, y ∈ K_c i₁ → y ∈ K_c i₂ →
        ∃ b : β, (F.base.opParent b).i = i₁ ∧ (F.base.opParent b).j = i₂ ∧
          Ω_y ⊆ (F.base.opParent b).param ∧
          ∀ s₁ ∈ V_y, AtlasInChart (O p_c.1 p_c.2).OY
              ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁ ∧
            let z₁ := atlasCoord (O p_c.1 p_c.2).phiY
              ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁
            Metric.ball z₁ ρ_y ⊆ (O p_c.1 p_c.2).OY i₁ i₂ ∧
            h2ConicTube (p9ToH2Pt z₁) ρ_y ⊆ (F.base.opParent b).U_i) := by
    intro y
    have hPair : ∀ p : ι × ι, ∃ (V_p : Set S33b1b0Sky) (Ω_p : Set (H1PassiveParameterV1 k)) (ρ_p : ℝ),
        IsOpen V_p ∧ y ∈ V_p ∧ IsOpen Ω_p ∧ p_c ∈ Ω_p ∧ 0 < ρ_p ∧
        (y ∈ K_c p.1 → y ∈ K_c p.2 →
          ∃ b : β, (F.base.opParent b).i = p.1 ∧ (F.base.opParent b).j = p.2 ∧
            Ω_p ⊆ (F.base.opParent b).param ∧
            ∀ s₁ ∈ V_p, AtlasInChart (O p_c.1 p_c.2).OY
                ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) p.1 ∧
              let z₁ := atlasCoord (O p_c.1 p_c.2).phiY
                ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) p.1
              Metric.ball z₁ ρ_p ⊆ (O p_c.1 p_c.2).OY p.1 p.2 ∧
              h2ConicTube (p9ToH2Pt z₁) ρ_p ⊆ (F.base.opParent b).U_i) := by
      rintro ⟨i₁, i₂⟩
      by_cases h12 : y ∈ K_c i₁ ∧ y ∈ K_c i₂
      · obtain ⟨hIn1, v₁, hS1, hLab1⟩ := hKmem i₁ y h12.1
        obtain ⟨hIn2, v₂, hS2, hLab2⟩ := hKmem i₂ y h12.2
        obtain ⟨hLeftNZ, hRightNZ, hC12⟩ := s33b1b0_p1p1Same_coord (s33b1b0_p1p1Same_trans (s33b1b0_p1p1Same_symm hS1) hS2)
        have hV2_eq : (![(p1p1Coord ((O p_c.1 p_c.2).modPatch i₁) ((O p_c.1 p_c.2).modPatch i₂) (v₁ 0, v₁ 1)).1,
            (p1p1Coord ((O p_c.1 p_c.2).modPatch i₁) ((O p_c.1 p_c.2).modPatch i₂) (v₁ 0, v₁ 1)).2] : H3ModQ) = v₂ := by
          rw [hC12]; funext l; fin_cases l <;> rfl
        obtain ⟨b, hbi, hbj, hbp, hcore, _⟩ := F.base.overlap_cover i₁ i₂ (p_c, 0) v₁ hLab1 (hV2_eq ▸ hLab2) hLeftNZ hRightNZ
        have hLift_in : h1SymbolSkyLift (O p_c.1 p_c.2) 0 i₁ ((v₁ 0, v₁ 1), 1) ∈ (F.base.opParent b).U_i := by
          obtain ⟨rb, hrb, hbuf, _⟩ := (F.base.opParent b).buffers; exact hbuf _ hcore (Metric.mem_ball_self hrb)
        have hCoord_eq : atlasCoord (O p_c.1 p_c.2).phiY
            ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch i₁).1 ((O p_c.1 p_c.2).modPatch i₁).2 (v₁ 0, v₁ 1)) i₁ =
            atlasCoord (O p_c.1 p_c.2).phiY
              ((O p_c.1 p_c.2).Q 0 (skyRep y).1 (skyRep y).2.1 (skyRep y).2.2) i₁ :=
          (s33b1b0_sky_same_coord hOp hS1 i₁ hIn1).2
        let z_y := atlasCoord (O p_c.1 p_c.2).phiY
          ((O p_c.1 p_c.2).Q 0 (skyRep y).1 (skyRep y).2.1 (skyRep y).2.2) i₁
        have hLift_eq : h1SymbolSkyLift (O p_c.1 p_c.2) 0 i₁ ((v₁ 0, v₁ 1), 1) = f1ContactToPhase z_y 1 := by
          dsimp only [h1SymbolSkyLift, z_y]; rw [hCoord_eq]
        obtain ⟨r_b, hr_b, hTube_b⟩ := s33b1b0_conic_open_contains_tube
          (F.base.opParent b).U_i_open (F.base.opParent b).U_i_conic (hLift_eq ▸ hLift_in)
        have hz_OY : z_y ∈ (O p_c.1 p_c.2).OY i₁ i₂ :=
          (s33b1b0_atlasSame_trans hAt
            (s33b1b0_atlasSame_symm hAt (s33b1b0_atlasSame_coord (φ := (O p_c.1 p_c.2).phiY) hIn1))
            (s33b1b0_atlasSame_coord (φ := (O p_c.1 p_c.2).phiY) hIn2)).1
        obtain ⟨r_o, hr_o, hBall_o⟩ := Metric.isOpen_iff.mp (hAt.2.1 i₁ i₂).1 z_y hz_OY
        let ρ := min r_b r_o / 2
        have hρ : 0 < ρ := by positivity
        have hC := hCont i₁ y hIn1
        have hEvV : ∀ᶠ s : S33b1b0Sky in 𝓝 y,
            AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∧
            atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∈
              Metric.ball z_y ρ :=
          ((continuousAt_const.prodMk continuousAt_id).eventually hC.1).and
            ((hC.2.comp (f := fun s : S33b1b0Sky => (p_c, s)) (continuousAt_const.prodMk continuousAt_id)).eventually
              (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)))
        let S_v := {s : S33b1b0Sky | AtlasInChart (O p_c.1 p_c.2).OY
              ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∧
            atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∈
              Metric.ball z_y ρ}
        refine ⟨interior S_v, (F.base.opParent b).param, ρ, isOpen_interior,
          mem_interior_iff_mem_nhds.mpr hEvV, (F.base.opParent b).param_open, hbp, hρ,
          fun _ _ => ⟨b, hbi, hbj, subset_rfl, fun s₁ hs₁ => ?_⟩⟩
        have hS1' : s₁ ∈ S_v := interior_subset (s := S_v) hs₁
        refine ⟨hS1'.1, fun z hz => hBall_o (by
          rw [Metric.mem_ball] at hz ⊢
          have h1 := Metric.mem_ball.mp hS1'.2
          have h2 : ρ + ρ ≤ r_o := by dsimp only [ρ]; linarith [min_le_right r_b r_o]
          exact lt_of_le_of_lt (dist_triangle z _ z_y) (by linarith)),
          fun q ⟨hq0, hqR⟩ => hTube_b ⟨hq0, by
            rw [← s33b1b0_p9ToH2_dist] at hqR ⊢
            have h1 := Metric.mem_ball.mp hS1'.2
            have h2 : ρ + ρ ≤ r_b := by dsimp only [ρ]; linarith [min_le_left r_b r_o]
            exact lt_of_le_of_lt (dist_triangle (f1PhaseToContact q) _ z_y) (by linarith)⟩⟩
      · exact ⟨Set.univ, Set.univ, 1, isOpen_univ, trivial, isOpen_univ, trivial, zero_lt_one,
          fun h1 h2 => (h12 ⟨h1, h2⟩).elim⟩
    choose V_p Ω_p ρ_p hVp_o hy_Vp hΩp_o hp_Ωp hρp hP using hPair
    let V_y : Set S33b1b0Sky := (⋂ p : ι × ι, V_p p) \ (⋃ i : {i : ι // y ∉ K_c i}, K_c i.1)
    let Ω_y : Set (H1PassiveParameterV1 k) := ⋂ p : ι × ι, Ω_p p
    have : Nonempty (ι × ι) := by
      obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hKcov (Set.mem_univ y)); exact ⟨(i₀, i₀)⟩
    let ρ_y : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι => ρ_p p)
    have hK_cl : IsClosed (⋃ i : {i : ι // y ∉ K_c i}, K_c i.1) := isClosed_iUnion_of_finite fun i => hKclosed i.1
    have hy_notK : y ∉ ⋃ i : {i : ι // y ∉ K_c i}, K_c i.1 := by
      simp only [Set.mem_iUnion, not_exists]; exact fun i => i.2
    refine ⟨V_y, Ω_y, ρ_y, (isOpen_iInter_of_finite hVp_o).sdiff hK_cl,
      ⟨Set.mem_iInter.mpr hy_Vp, hy_notK⟩, isOpen_iInter_of_finite hΩp_o, Set.mem_iInter.mpr hp_Ωp,
      (Finset.lt_inf'_iff _).mpr fun p _ => hρp p,
      fun i hi => Set.eq_empty_iff_forall_notMem.mpr fun s ⟨hsV, hsK⟩ =>
        hsV.2 (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hsK⟩),
      fun i₁ i₂ h1 h2 => ?_⟩
    obtain ⟨b, hbi, hbj, hsub, hVprop⟩ := hP (i₁, i₂) h1 h2
    have hρ_le : ρ_y ≤ ρ_p (i₁, i₂) := Finset.inf'_le _ (Finset.mem_univ (i₁, i₂))
    refine ⟨b, hbi, hbj, (Set.iInter_subset Ω_p (i₁, i₂)).trans hsub, fun s₁ hs₁ => ?_⟩
    obtain ⟨hIn, hBall, hTube⟩ := hVprop s₁ (Set.mem_iInter.mp hs₁.1 (i₁, i₂))
    exact ⟨hIn, (Metric.ball_subset_ball hρ_le).trans hBall, (s33b1b0_h2ConicTube_mono hρ_le).trans hTube⟩
  choose V_y Ω_y ρ_y hVy_o hy_Vy hΩy_o hp_Ωy hρy hVy_disj hVy_op using hLoc
  obtain ⟨t, ht_cov⟩ := hCompY.elim_finite_subcover V_y hVy_o (fun y _ => Set.mem_iUnion.mpr ⟨y, hy_Vy y⟩)
  have ht_ne : t.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    have h0 : S33b1b0Sky := (⟨(1, 0), by simp⟩, ⟨(1, 0), by simp⟩)
    have hmem := ht_cov (Set.mem_univ h0); simp [hE] at hmem
  obtain ⟨δ_op, hδ_op, hLeb⟩ := lebesgue_number_lemma_of_metric hCompY
    (c := fun y : {y // y ∈ t} => V_y y.1) (fun y => hVy_o y.1)
    (fun s hs => by obtain ⟨y, hy, hsV⟩ := Set.mem_iUnion₂.mp (ht_cov hs); exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hsV⟩)
  refine ⟨⋂ y ∈ t, Ω_y y, t.inf' ht_ne ρ_y, δ_op, t.finite_toSet.isOpen_biInter fun y _ => hΩy_o y,
    Set.mem_iInter₂.mpr fun y _ => hp_Ωy y, (Finset.lt_inf'_iff ht_ne).mpr fun y _ => hρy y, hδ_op,
    fun i₁ i₂ s₁ s₂ hs₁ hs₂ hdist => ?_⟩
  obtain ⟨⟨y, hy_t⟩, hBall_sub⟩ := hLeb s₁ (Set.mem_univ s₁)
  have hs₁_V : s₁ ∈ V_y y := hBall_sub (Metric.mem_ball_self hδ_op)
  have hs₂_V : s₂ ∈ V_y y := hBall_sub (Metric.mem_ball'.mpr hdist)
  have hy_K1 : y ∈ K_c i₁ := by by_contra h; exact Set.notMem_empty s₁ ((hVy_disj y i₁ h) ▸ ⟨hs₁_V, hs₁⟩)
  have hy_K2 : y ∈ K_c i₂ := by by_contra h; exact Set.notMem_empty s₂ ((hVy_disj y i₂ h) ▸ ⟨hs₂_V, hs₂⟩)
  obtain ⟨b, hbi, hbj, hsub, hVprop⟩ := hVy_op y i₁ i₂ hy_K1 hy_K2
  have hρ_le : t.inf' ht_ne ρ_y ≤ ρ_y y := Finset.inf'_le ρ_y hy_t
  obtain ⟨_, hBall, hTube⟩ := hVprop s₁ hs₁_V
  exact ⟨b, hbi, hbj, (Set.biInter_subset_of_mem hy_t).trans hsub,
    (Metric.ball_subset_ball hρ_le).trans hBall, (s33b1b0_h2ConicTube_mono hρ_le).trans hTube⟩

/-- Proof theorem for S3 Helper S3.3b2b1b0. -/
theorem S_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1_v1 :
    T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1 := by
  dsimp only [T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k ι O L skyRep skyPt hSkyId hSkySame p_c hOp K_c hKcov hKin hCont hCompY i y₀ hy₀ ρ_sky hρ
    exact s33b1b0_sky_ball_local skyRep skyPt hSkyId hSkySame p_c hOp K_c hKcov hKin hCont hCompY i y₀ hy₀ ρ_sky hρ
  · intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F p_c hp_param skyRep K_c hKclosed hKcov hKmem hCont hCompY
    exact s33b1b0_lebesgue_opParent F p_c hp_param skyRep K_c hKclosed hKcov hKmem hCont hCompY
  · intro k ι O Ω_u p_c skyRep hOvLim i₁ i₂ y₁ y₂ r₁ r₂ hK₁ hK₂
    by_cases hH : ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∧
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∧
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∈ Metric.closedBall y₁ r₁ ∧
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∈ Metric.closedBall y₂ r₂
    · exact ⟨Set.univ, isOpen_univ, trivial, fun hN => (hN hH).elim⟩
    · obtain ⟨Ω_ov, hΩo, hp_ov, _, hOv⟩ := hOvLim i₁ i₂ (Metric.closedBall y₁ r₁) (Metric.closedBall y₂ r₂) ∅
        (isCompact_closedBall _ _) hK₁ (isCompact_closedBall _ _) hK₂ isOpen_empty
        (fun s h1 h2 h3 h4 => (hH ⟨(skyRep s).1, (skyRep s).2.1, (skyRep s).2.2, h1, h2, h3, h4⟩).elim)
      exact ⟨Ω_ov, hΩo, hp_ov, fun _ p hp ab1 ab2 z h1 h2 h3 h4 => hOv p hp ab1 ab2 z h1 h2 h3 h4⟩
  · intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F p_c hOp skyRep skyPt hP1Sky K_1 K_2 ψ
      Ω_1 Ω_2 Ω_op1 Ω_op2 hSub1 hSub2 ρ_1 ρ_2 δ_1 δ_2 δ_u ρ_sky hδ₂ hρ1_le hρu_le hUC hCov1 hCov2
      j₁ j₂ i₁ i₂ s₁ s₂ t₁ t₂ y₁ y₂ u₁ r_sq1 r_sq2 r_01 r_02
      hs1 hs2 ht1 ht2 hEq1 hEq2 hy1 hu1 hr1 hr2 hLoc1 hLoc2 hHit
    obtain ⟨ab1, ab2, z, hIn1, hIn2, hB1, hB2⟩ := hHit
    let s := skyPt ab1 ab2 z
    have hS1 := s33b1b0_sky_same_coord hOp (hP1Sky ab1 ab2 z) j₁ hIn1
    have hS2 := s33b1b0_sky_same_coord hOp (hP1Sky ab1 ab2 z) j₂ hIn2
    have hd1 : dist s s₁ < ρ_sky := Metric.mem_ball.mp (hLoc1 s hS1.1 (hS1.2.symm ▸ hB1))
    have hd2 : dist s s₂ < ρ_sky := Metric.mem_ball.mp (hLoc2 s hS2.1 (hS2.2.symm ▸ hB2))
    have hd12 : dist s₁ s₂ < 2 * ρ_sky := by
      have htri := dist_triangle s₁ s s₂; rw [dist_comm s₁ s] at htri; linarith
    obtain ⟨b_R, hbRi, hbRj, hbRp, hbRball, hbRtube⟩ := hCov1 j₁ j₂ s₁ s₂ hs1 hs2 (lt_of_lt_of_le hd12 hρ1_le)
    have ht_dist : dist t₁ t₂ < δ_2 := by
      rw [hEq1, hEq2]; exact (hUC s₁ trivial s₂ trivial (lt_of_lt_of_le hd12 hρu_le)).trans (half_lt_self hδ₂)
    obtain ⟨b_L, hbLi, hbLj, hbLp, _, hbLtube⟩ := hCov2 i₁ i₂ t₁ t₂ ht1 ht2 ht_dist
    exact ⟨b_R, b_L, hbRi, hbRj, hSub1.trans hbRp, hy1 ▸ (Metric.ball_subset_ball hr1).trans hbRball,
      hy1 ▸ (s33b1b0_h2ConicTube_mono hr1).trans hbRtube, hbLi, hbLj, hSub2.trans hbLp,
      hu1 ▸ (s33b1b0_h2ConicTube_mono hr2).trans hbLtube⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
