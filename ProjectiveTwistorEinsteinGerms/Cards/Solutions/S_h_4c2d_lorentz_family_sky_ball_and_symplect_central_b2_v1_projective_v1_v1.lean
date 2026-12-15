module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_geom_v1_projective_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

-- Local proposition from T_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1.
section
set_option autoImplicit false
open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Compact central sky-ball geometry for the old retained chart. -/
private def T_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1_projective_v1 : Prop :=
  -- (5) Compact sky-ball neighborhood lemma via `s3-3b1a` & relative Hausdorffness
  (∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_all : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k) (i : ι) (q_c : H3ModQ)
    (V_open : Set H3ModQ),
    IsOpen Ω_all → Ω_all ⊆ F.param → p_c ∈ Ω_all → (p_c, (0 : MPt)) ∈ F.base.pointCore →
    (∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
      (∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₁, y₁) ((O p_c.1 p_c.2).Q 0 b c w)) →
      (∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₂, y₂) ((O p_c.1 p_c.2).Q 0 b c w)) →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_all ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
        Filter.Tendsto ps Filter.atTop (nhds p_c) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p_c.1 p_c.2).OY i₁ i₂ ∧ (O p_c.1 p_c.2).phiY i₁ i₂ y₁ = y₂) →
    IsOpen V_open → q_c ∈ V_open →
    AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (q_c 0, q_c 1)) i →
    let σ := (O p_c.1 p_c.2).modPatch i
    let y_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) i
    ∃ (Ω_sky : Set (H1PassiveParameterV1 k)) (r_sky : ℝ),
      IsOpen Ω_sky ∧ p_c ∈ Ω_sky ∧ Ω_sky ⊆ Ω_all ∧ 0 < r_sky ∧
      ∀ p ∈ Ω_sky, ∀ (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 a' b' z') i →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' z') i ∈ Metric.ball y_c r_sky →
        ∃ q' ∈ V_open, P1P1Same a' b' z' σ.1 σ.2 (q' 0, q' 1))
end

-- Proof adapted from S_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1_v1.
section
set_option autoImplicit false
namespace ProjectiveStep0

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 2: Compact Sky-Ball Neighborhood Lemma via `s3-3b1a` & Relative Hausdorffness -/

private lemma s33b2b1a0_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33b2b1a0_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s33b2b1a0_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 z1 a2 b2 z2) : P1P1Same a2 b2 z2 a1 b1 z1 := by
  have hS : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := fun h1 => by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hxy.symm, inv_ne_zero hu0, (inv_inv _).symm⟩
  exact ⟨hS h.1, hS h.2⟩

private lemma s33b2b1a0_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have hT : ∀ {x y w : Bool} {u v t : ℂ}, P1Same x u y v → P1Same y v w t → P1Same x u w t :=
    fun {x y w u v t} h1 h2 => by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨hyw, hv0, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hyw, hv0, rfl⟩
      · exact Or.inr ⟨hxy, hu0, rfl⟩
      · exact Or.inl ⟨by cases x <;> cases y <;> cases w <;> simp_all, (inv_inv u).symm⟩
  exact ⟨hT h12.1 h23.1, hT h12.2 h23.2⟩

private lemma s33b2b1a0_p1_unit_rep (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (w : ℂ), ‖w‖ ≤ 1 ∧ P1Same a z a' w := by
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨a, z, hz, Or.inl ⟨rfl, rfl⟩⟩
  · push Not at hz
    have hnz : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
    refine ⟨!a, z⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hnz, rfl⟩⟩
    rw [norm_inv]; exact (inv_le_one₀ (by linarith)).mpr hz.le

private lemma s33b2b1a0_p1p1_open_nhds {a b : Bool} {wStar : ℂ × ℂ} {σ : Bool × Bool} {qStar : H3ModQ}
    {V : Set H3ModQ} (hVo : IsOpen V) (hqV : qStar ∈ V)
    (hSame : P1P1Same a b wStar σ.1 σ.2 (qStar 0, qStar 1)) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 wStar, ∃ q ∈ V, P1P1Same a b w σ.1 σ.2 (q 0, q 1) := by
  have hF : ∀ {x y : Bool} {uStar vStar : ℂ}, P1Same x uStar y vStar →
      ContinuousAt (p1FactorCoord x y) uStar ∧ p1FactorCoord x y uStar = vStar ∧
      (∀ᶠ u in 𝓝 uStar, P1Same x u y (p1FactorCoord x y u)) := by
    intro x y uStar vStar h
    rcases h with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
    · refine ⟨by
          have hEq : p1FactorCoord x x = id := funext fun u => by simp [p1FactorCoord]
          rw [hEq]; exact continuousAt_id,
        by simp [p1FactorCoord],
        Filter.Eventually.of_forall fun u => Or.inl ⟨rfl, by simp [p1FactorCoord]⟩⟩
    · refine ⟨?_, by simp [p1FactorCoord, hxy], ?_⟩
      · have hEq : p1FactorCoord x y = fun u => u⁻¹ := funext fun u => by simp [p1FactorCoord, hxy]
        rw [hEq]; exact continuousAt_inv₀ hu0
      · filter_upwards [isOpen_ne.mem_nhds hu0] with u hu
        exact Or.inr ⟨hxy, hu, by simp [p1FactorCoord, hxy]⟩
  obtain ⟨hC1, hE1, hEv1⟩ := hF hSame.1
  obtain ⟨hC2, hE2, hEv2⟩ := hF hSame.2
  let g : ℂ × ℂ → H3ModQ := fun w => ![p1FactorCoord a σ.1 w.1, p1FactorCoord b σ.2 w.2]
  have hCg : ContinuousAt g wStar :=
    continuousAt_pi.mpr fun l => by
      fin_cases l
      · exact hC1.comp continuousAt_fst
      · exact hC2.comp continuousAt_snd
  have hgAt : g wStar = qStar := by ext l; fin_cases l <;> simp [g, hE1, hE2]
  have hEvV : ∀ᶠ w in 𝓝 wStar, g w ∈ V := hCg.preimage_mem_nhds (hgAt.symm ▸ hVo.mem_nhds hqV)
  filter_upwards [hEvV, continuousAt_fst.eventually hEv1, continuousAt_snd.eventually hEv2] with w hw h1 h2
  exact ⟨g w, hw, ⟨h1, h2⟩⟩

private lemma s33b2b1a0_sky_ball_nhds (hTools : T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1) (hStG : T_h_4c2d_lorentz_family_sky_straight_geom_v1_projective_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_all : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k) (i : ι) (q_c : H3ModQ)
    (V_open : Set H3ModQ)
    (hΩo : IsOpen Ω_all) (hΩsub : Ω_all ⊆ F.param) (hpcΩ : p_c ∈ Ω_all) (hpcCore : (p_c, (0 : MPt)) ∈ F.base.pointCore)
    (hHaus : ∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
      (∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₁, y₁) ((O p_c.1 p_c.2).Q 0 b c w)) →
      (∃ (b c : Bool) (w : ℂ × ℂ),
        AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i₂, y₂) ((O p_c.1 p_c.2).Q 0 b c w)) →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_all ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
        Filter.Tendsto ps Filter.atTop (nhds p_c) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p_c.1 p_c.2).OY i₁ i₂ ∧ (O p_c.1 p_c.2).phiY i₁ i₂ y₁ = y₂)
    (hVo : IsOpen V_open) (hqcV : q_c ∈ V_open)
    (hInC : AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (q_c 0, q_c 1)) i) :
    let σ := (O p_c.1 p_c.2).modPatch i
    let y_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) i
    ∃ (Ω_sky : Set (H1PassiveParameterV1 k)) (r_sky : ℝ),
      IsOpen Ω_sky ∧ p_c ∈ Ω_sky ∧ Ω_sky ⊆ Ω_all ∧ 0 < r_sky ∧
      ∀ p ∈ Ω_sky, ∀ (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 a' b' z') i →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' z') i ∈ Metric.ball y_c r_sky →
        ∃ q' ∈ V_open, P1P1Same a' b' z' σ.1 σ.2 (q' 0, q' 1) := by
  dsimp only
  set σ := (O p_c.1 p_c.2).modPatch i
  set y_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) i
  have hOp : IsIndependentOperatorObjectV2 (L p_c.1 p_c.2) (O p_c.1 p_c.2) :=
    F.base.fibre p_c (F.param_subset (hΩsub hpcΩ))
  have hAt : IsHoloAtlas 5 (O p_c.1 p_c.2).UY (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY :=
    hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSkyAt := (hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
  dsimp only [opToCalibratedAffine] at hSkyAt
  by_contra hNo
  push Not at hNo
  obtain ⟨rΩ, hrΩ, hBΩ⟩ := Metric.isOpen_iff.mp hΩo p_c hpcΩ
  have hSeq : ∀ n : ℕ, ∃ (p : H1PassiveParameterV1 k) (a' b' : Bool) (w' : ℂ × ℂ),
      p ∈ Metric.ball p_c (min rΩ ((1 : ℝ) / ((n : ℝ) + 1))) ∧
      ‖w'.1‖ ≤ 1 ∧ ‖w'.2‖ ≤ 1 ∧
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 a' b' w') i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' w') i ∈ Metric.ball y_c ((1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ q' ∈ V_open, ¬ P1P1Same a' b' w' σ.1 σ.2 (q' 0, q' 1)) := fun n => by
    let rn : ℝ := min rΩ ((1 : ℝ) / ((n : ℝ) + 1))
    have hrn : 0 < rn := lt_min hrΩ (by positivity)
    obtain ⟨p, hpB, a0, b0, z0, hIn0, hDist0, hNot0⟩ := hNo (Metric.ball p_c rn) ((1 : ℝ) / ((n : ℝ) + 1))
      Metric.isOpen_ball (Metric.mem_ball_self hrn)
      (fun x hx => hBΩ (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))) (by positivity)
    obtain ⟨a', w1, hw1, hS1⟩ := s33b2b1a0_p1_unit_rep a0 z0.1
    obtain ⟨b', w2, hw2, hS2⟩ := s33b2b1a0_p1_unit_rep b0 z0.2
    have hOpp := F.base.fibre p (F.param_subset (hΩsub (hBΩ (lt_of_lt_of_le (Metric.mem_ball.mp hpB) (min_le_left _ _)))))
    have hAtp : IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
      hOpp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hSkyp := (hOpp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
    dsimp only [opToCalibratedAffine] at hSkyp
    have hSameIn : AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a0 b0 z0)
        (i, atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a0 b0 z0) i) := ⟨hIn0, rfl⟩
    have hTr := s33b2b1a0_atlasSame_trans hAtp
      (hSkyp.1 _ _ _ _ _ _ (s33b2b1a0_p1p1Same_symm (z1 := z0) (z2 := (w1, w2)) ⟨hS1, hS2⟩)) hSameIn
    have hTrEq : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' (w1, w2)) i =
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a0 b0 z0) i := hTr.2
    refine ⟨p, a', b', (w1, w2), hpB, hw1, hw2, hTr.1, by rw [hTrEq]; exact hDist0, fun q' hq' hP =>
      hNot0 q' hq' (s33b2b1a0_p1p1Same_trans ⟨hS1, hS2⟩ hP)⟩
  choose pSeq aSeq bSeq wSeq hpSeq hw1Seq hw2Seq hInSeq hYSeq hNotSeq using hSeq
  have hInf : ∃ ab : Bool × Bool, {n : ℕ | (aSeq n, bSeq n) = ab}.Infinite := by
    have hU : (Set.univ : Set ℕ) ⊆ ⋃ ab : Bool × Bool, {n : ℕ | (aSeq n, bSeq n) = ab} :=
      fun n _ => Set.mem_iUnion.mpr ⟨(aSeq n, bSeq n), rfl⟩
    by_contra hAll
    push Not at hAll
    exact Set.infinite_univ ((Set.finite_iUnion hAll).subset hU)
  obtain ⟨⟨aStar, bStar⟩, hInfAB⟩ := hInf
  let φ1 : ℕ → ℕ := Nat.rec (Classical.choose hInfAB.nonempty)
    (fun _ prev => Classical.choose (hInfAB.exists_gt prev))
  have hφ1_step : ∀ n, φ1 n < φ1 (n + 1) := fun n => (Classical.choose_spec (hInfAB.exists_gt (φ1 n))).2
  have hφ1_mono : StrictMono φ1 := strictMono_nat_of_lt_succ hφ1_step
  have hφ1_ab : ∀ n, aSeq (φ1 n) = aStar ∧ bSeq (φ1 n) = bStar := fun n => by
    cases n with
    | zero => exact Prod.ext_iff.mp (Classical.choose_spec hInfAB.nonempty)
    | succ m => exact Prod.ext_iff.mp (Classical.choose_spec (hInfAB.exists_gt (φ1 m))).1
  have hCompB : IsCompact ((Metric.closedBall (0 : ℂ) 1) ×ˢ (Metric.closedBall (0 : ℂ) 1)) :=
    (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨wStar, _, φ2, hφ2_mono, hWTend⟩ := hCompB.tendsto_subseq (x := fun n => wSeq (φ1 n))
    (fun n => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1Seq (φ1 n),
               by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2Seq (φ1 n)⟩)
  let φ : ℕ → ℕ := φ1 ∘ φ2
  have hφ_mono : StrictMono φ := hφ1_mono.comp hφ2_mono
  have hφ_ab : ∀ n, aSeq (φ n) = aStar ∧ bSeq (φ n) = bStar := fun n => hφ1_ab (φ2 n)
  have hPTend : Filter.Tendsto (fun n => pSeq (φ n)) Filter.atTop (nhds p_c) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_of_lt_of_le (Metric.mem_ball.mp (hpSeq (φ n))) (le_trans (min_le_right _ _) ?_)⟩
    have hle : (N : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hn.trans (hφ_mono.id_le n))
    exact ((one_div_le_one_div (by positivity) (by positivity)).mpr hle).trans hN.le
  have hYTend : Filter.Tendsto (fun n => atlasCoord (O (pSeq (φ n)).1 (pSeq (φ n)).2).phiY
      ((O (pSeq (φ n)).1 (pSeq (φ n)).2).Q 0 aStar bStar (wSeq (φ n))) i) Filter.atTop (nhds y_c) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := Metric.mem_ball.mp (hYSeq (φ n))
    rw [(hφ_ab n).1, (hφ_ab n).2] at h1
    have hle : (N : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hn.trans (hφ_mono.id_le n))
    exact lt_of_lt_of_le h1 (((one_div_le_one_div (by positivity) (by positivity)).mpr hle).trans hN.le)
  obtain ⟨iStar, vStar, hP1Star, hLabStar⟩ := F.base.whole_sky (p_c, (0 : MPt)) hpcCore aStar bStar wStar
  obtain ⟨cStar, hcStarIdx, hcStarCore⟩ := F.base.rootCore_covers iStar ((p_c, (0 : MPt)), vStar) hLabStar
  have hcStarAct := F.base.rootCore_actual cStar hcStarCore
  have hSelfP : p1p1Coord ((O p_c.1 p_c.2).modPatch iStar) ((O p_c.1 p_c.2).modPatch iStar) (vStar 0, vStar 1) =
      (vStar 0, vStar 1) := by
    simp [p1p1Coord, p1FactorCoord]
  obtain ⟨bOp, hbOpI, hbOpJ, hpc_bOp, hLiftCore, _⟩ := F.base.overlap_cover iStar iStar (p_c, (0 : MPt)) vStar hLabStar
    (by rwa [hSelfP, show (![vStar 0, vStar 1] : H3ModQ) = vStar from funext fun l => by fin_cases l <;> rfl]) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  obtain ⟨rBuf, hrBuf, hBufSub, _⟩ := (F.base.opParent bOp).buffers
  have hLiftIn : f1ContactToPhase (atlasCoord (O p_c.1 p_c.2).phiY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2
        (vStar 0, vStar 1)) iStar) 1 ∈ (F.base.opParent bOp).U_i :=
    hBufSub _ hLiftCore (Metric.mem_ball_self hrBuf)
  obtain ⟨ΩStar, rVStar, rZStar, rThStar, _, _, phi_stStar, _, _, _, hΩStarO, hpcΩStar, hΩStarSub, hXStarMem,
      hrVStar, hVStarSub, hrZStar, hrThStar, _, _, _, _, _, _, hPhiStarAn, _, hPhiStarFib, _, _⟩ :=
    hStG F cStar p_c vStar (Ω_all ∩ (F.base.opParent bOp).param) (F.base.opParent bOp).U_i
      hcStarAct.2.1 hcStarAct.2.2 (hΩo.inter (F.base.opParent bOp).param_open) ⟨hpcΩ, hpc_bOp⟩
      (Set.inter_subset_left.trans hΩsub) (F.base.opParent bOp).U_i_open (F.base.opParent bOp).U_i_conic
      (fun p hp => by
        have hA := ((F.base.opParent bOp).actual p hp.2).1
        have hSub : (O p.1 p.2).OOp (F.base.rootAtlas.index cStar) (F.base.rootAtlas.index cStar) ⊆
            (O p.1 p.2).UOp (F.base.rootAtlas.index cStar) :=
          ((F.base.fibre p (F.param_subset (hΩsub hp.1))).1.2.1 _ _).2.2
        rw [hbOpI, hbOpJ] at hA; rw [hcStarIdx] at hSub ⊢; exact hA.trans hSub)
      (by simpa [hcStarIdx] using hLiftIn)
  have hMPStarEv := (continuousAt_id.prodMk continuousAt_const).eventually
    (F.modPatch_locally_constant cStar (p_c, (0 : MPt)) hcStarAct.2.1)
  have hEvVStar := s33b2b1a0_p1p1_open_nhds Metric.isOpen_ball (Metric.mem_ball_self hrVStar) hP1Star
  have hEvN : ∀ᶠ n in Filter.atTop,
      pSeq (φ n) ∈ ΩStar ∧ (O (pSeq (φ n)).1 (pSeq (φ n)).2).modPatch iStar = (O p_c.1 p_c.2).modPatch iStar ∧
      (∃ v ∈ Metric.ball vStar rVStar, P1P1Same aStar bStar (wSeq (φ n))
        ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (v 0, v 1)) := by
    have h1 := hPTend.eventually (hΩStarO.mem_nhds hpcΩStar)
    have h2 := hPTend.eventually hMPStarEv
    have h3 := hWTend.eventually hEvVStar
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    exact ⟨hn1, by rwa [← hcStarIdx], hn3⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hEvN
  let vSeq : ℕ → H3ModQ := fun n =>
    ![p1FactorCoord aStar ((O p_c.1 p_c.2).modPatch iStar).1 (wSeq (φ (n + N0))).1,
      p1FactorCoord bStar ((O p_c.1 p_c.2).modPatch iStar).2 (wSeq (φ (n + N0))).2]
  have hVTend : Filter.Tendsto vSeq Filter.atTop (nhds vStar) := by
    have hF : ∀ {x y : Bool} {uStar sStar : ℂ}, P1Same x uStar y sStar →
        ContinuousAt (p1FactorCoord x y) uStar ∧ p1FactorCoord x y uStar = sStar := by
      intro x y uStar sStar h
      rcases h with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
      · exact ⟨by
            have hEq : p1FactorCoord x x = id := funext fun u => by simp [p1FactorCoord]
            rw [hEq]; exact continuousAt_id,
          by simp [p1FactorCoord]⟩
      · exact ⟨by
          have hEq : p1FactorCoord x y = fun u => u⁻¹ := funext fun u => by simp [p1FactorCoord, hxy]
          rw [hEq]; exact continuousAt_inv₀ hu0, by simp [p1FactorCoord, hxy]⟩
    have hWShift : Filter.Tendsto (fun n => wSeq (φ (n + N0))) Filter.atTop (nhds wStar) :=
      hWTend.comp (Filter.tendsto_add_atTop_nat N0)
    rw [tendsto_pi_nhds]; intro l; fin_cases l
    · change Filter.Tendsto (fun n => p1FactorCoord aStar ((O p_c.1 p_c.2).modPatch iStar).1
        (wSeq (φ (n + N0))).1) Filter.atTop (nhds (vStar 0))
      have hEq0 : p1FactorCoord aStar ((O p_c.1 p_c.2).modPatch iStar).1 wStar.1 = vStar 0 := (hF hP1Star.1).2
      rw [← hEq0]
      exact (hF hP1Star.1).1.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hWShift)
    · change Filter.Tendsto (fun n => p1FactorCoord bStar ((O p_c.1 p_c.2).modPatch iStar).2
        (wSeq (φ (n + N0))).2) Filter.atTop (nhds (vStar 1))
      have hEq1 : p1FactorCoord bStar ((O p_c.1 p_c.2).modPatch iStar).2 wStar.2 = vStar 1 := (hF hP1Star.2).2
      rw [← hEq1]
      exact (hF hP1Star.2).1.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hWShift)
  have hPShift : Filter.Tendsto (fun n => pSeq (φ (n + N0))) Filter.atTop (nhds p_c) :=
    hPTend.comp (Filter.tendsto_add_atTop_nat N0)
  have hYShift : Filter.Tendsto (fun n => atlasCoord (O (pSeq (φ (n + N0))).1 (pSeq (φ (n + N0))).2).phiY
      ((O (pSeq (φ (n + N0))).1 (pSeq (φ (n + N0))).2).Q 0 aStar bStar (wSeq (φ (n + N0)))) i) Filter.atTop (nhds y_c) :=
    hYTend.comp (Filter.tendsto_add_atTop_nat N0)
  have hEvVBall : ∀ᶠ n in Filter.atTop, vSeq n ∈ Metric.ball vStar rVStar :=
    hVTend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrVStar))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hEvVBall
  let ps : ℕ → H1PassiveParameterV1 k := fun m => pSeq (φ (m + N1 + N0))
  let vs : ℕ → H3ModQ := fun m => vSeq (m + N1)
  have hVsMem : ∀ m, vs m ∈ Metric.ball vStar rVStar := fun m => hN1 (m + N1) (Nat.le_add_left N1 m)
  have hPsMem : ∀ m, ps m ∈ ΩStar := fun m => (hN0 (m + N1 + N0) (Nat.le_add_left N0 (m + N1))).1
  have hMPs : ∀ m, (O (ps m).1 (ps m).2).modPatch iStar = (O p_c.1 p_c.2).modPatch iStar :=
    fun m => (hN0 (m + N1 + N0) (Nat.le_add_left N0 (m + N1))).2.1
  have hSameM : ∀ m, P1P1Same aStar bStar (wSeq (φ (m + N1 + N0)))
      ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vs m 0, vs m 1) := fun m => by
    obtain ⟨v0, _, hv0⟩ := (hN0 (m + N1 + N0) (Nat.le_add_left N0 (m + N1))).2.2
    have hF : ∀ {x y : Bool} {u s : ℂ}, P1Same x u y s → p1FactorCoord x y u = s := fun h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨hxy, _, rfl⟩ <;> simp [p1FactorCoord, *]
    have hEqV : (vs m 0, vs m 1) = (v0 0, v0 1) := Prod.ext (hF hv0.1) (hF hv0.2)
    rwa [hEqV]
  have hPhiCont : ContinuousAt (fun x : H1PassiveParameterV1 k × H3ModQ =>
      f1PhaseToContact (phi_stStar x.1 (![0, x.2 0, x.2 1], ![1, 0, 0]))) (p_c, vStar) := by
    have hInT : (![0, vStar 0, vStar 1], ![1, 0, 0]) ∈ h3Tube (Metric.ball vStar rVStar) rZStar rThStar :=
      hTools.2.2.2.2.2 (Metric.mem_ball_self hrVStar) hrZStar hrThStar one_ne_zero
    have hPhiAt := (hPhiStarAn (p_c, (![0, vStar 0, vStar 1], ![1, 0, 0])) ⟨hpcΩStar, hInT⟩).continuousAt
    have hNz0 : (phi_stStar p_c (![0, vStar 0, vStar 1], ![1, 0, 0])).2 0 ≠ 0 := by
      obtain ⟨t', ht', hEq⟩ := (hPhiStarFib p_c hpcΩStar).2.2.2.2.2.2.1 _ ⟨hInT, rfl, rfl, rfl, one_ne_zero⟩
      rw [hEq]; exact ht'
    have hP2C : ContinuousAt f1PhaseToContact (phi_stStar p_c (![0, vStar 0, vStar 1], ![1, 0, 0])) := by
      refine continuousAt_pi.mpr fun l => ?_
      fin_cases l
      · change ContinuousAt (fun q : F1PhasePt => q.1 0) _
        exact ((continuous_apply 0).comp continuous_fst).continuousAt
      · change ContinuousAt (fun q : F1PhasePt => q.1 1) _
        exact ((continuous_apply 1).comp continuous_fst).continuousAt
      · change ContinuousAt (fun q : F1PhasePt => q.2 1 / q.2 0) _
        exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
          ((continuous_apply 0).comp continuous_snd).continuousAt hNz0
      · change ContinuousAt (fun q : F1PhasePt => q.2 2 / q.2 0) _
        exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
          ((continuous_apply 0).comp continuous_snd).continuousAt hNz0
      · change ContinuousAt (fun q : F1PhasePt => q.1 2) _
        exact ((continuous_apply 2).comp continuous_fst).continuousAt
    have hMapC : Continuous (fun x : H1PassiveParameterV1 k × H3ModQ => (x.1, ((![0, x.2 0, x.2 1], ![1, 0, 0]) : F1PhasePt))) :=
      continuous_fst.prodMk ((continuous_pi fun l => by
        fin_cases l
        · exact continuous_const
        · exact (continuous_apply 0).comp continuous_snd
        · exact (continuous_apply 1).comp continuous_snd).prodMk continuous_const)
    have hPhiComp : ContinuousAt (fun x : H1PassiveParameterV1 k × H3ModQ =>
        phi_stStar x.1 (![0, x.2 0, x.2 1], ![1, 0, 0])) (p_c, vStar) :=
      ContinuousAt.comp (g := fun u : H1PassiveParameterV1 k × F1PhasePt => phi_stStar u.1 u.2)
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => (x.1, ((![0, x.2 0, x.2 1], ![1, 0, 0]) : F1PhasePt)))
        hPhiAt (hMapC.continuousAt (x := (p_c, vStar)))
    exact ContinuousAt.comp (g := f1PhaseToContact) hP2C hPhiComp
  let xSeq : ℕ → P9Pt := fun m => f1PhaseToContact (phi_stStar (ps m) (![0, vs m 0, vs m 1], ![1, 0, 0]))
  have hPairM : ∀ m, xSeq m ∈ (O (ps m).1 (ps m).2).OY iStar i ∧
      (O (ps m).1 (ps m).2).phiY iStar i (xSeq m) =
        atlasCoord (O (ps m).1 (ps m).2).phiY ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i := fun m => by
    have hInT := hTools.2.2.2.2.2 (hVsMem m) hrZStar hrThStar one_ne_zero
    obtain ⟨t', ht', hEq⟩ := (hPhiStarFib (ps m) (hPsMem m)).2.2.2.2.2.2.1 _ ⟨hInT, rfl, rfl, rfl, one_ne_zero⟩
    have hPC : xSeq m = atlasCoord (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1 ((O (ps m).1 (ps m).2).modPatch iStar).2
          (vs m 0, vs m 1)) iStar := by
      dsimp only [xSeq]; rw [hEq, hcStarIdx]
      exact hTools.2.2.2.2.1 _ t' ht'
    have hModM : ((vs m 0, vs m 1), (1 : ℂ)) ∈ (O (ps m).1 (ps m).2).modDom 0 iStar := by
      obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard cStar (ps m, (0 : MPt)) (hXStarMem (ps m) (hPsMem m))
      rw [← hcStarIdx]; exact hSt.2.2.2.2.2.1 (vs m) (hVStarSub (hVsMem m)) 1 one_ne_zero
    have hInM : AtlasInChart (O (ps m).1 (ps m).2).OY
        ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1 ((O (ps m).1 (ps m).2).modPatch iStar).2
          (vs m 0, vs m 1)) iStar :=
      ((F.base.locally_standard (ps m, (0 : MPt)) (F.base.rootParent_inside cStar (hXStarMem (ps m) (hPsMem m)))).2.1
        iStar (vs m 0, vs m 1) 1).mp hModM |>.2
    have hOpm := F.base.fibre (ps m) (F.param_subset (hΩsub (hΩStarSub (hPsMem m)).1))
    have hAtpm : IsHoloAtlas 5 (O (ps m).1 (ps m).2).UY (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY :=
      hOpm.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hSkypm := (hOpm.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
    dsimp only [opToCalibratedAffine] at hSkypm
    have hP1m : P1P1Same aStar bStar (wSeq (φ (m + N1 + N0)))
        ((O (ps m).1 (ps m).2).modPatch iStar).1 ((O (ps m).1 (ps m).2).modPatch iStar).2 (vs m 0, vs m 1) := by
      rw [hMPs m]; exact hSameM m
    have hSameAt := hSkypm.1 _ _ _ _ _ _ hP1m
    have hInMSame : AtlasSame (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1
          ((O (ps m).1 (ps m).2).modPatch iStar).2 (vs m 0, vs m 1))
        (iStar, atlasCoord (O (ps m).1 (ps m).2).phiY
          ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1
            ((O (ps m).1 (ps m).2).modPatch iStar).2 (vs m 0, vs m 1)) iStar) := ⟨hInM, rfl⟩
    have hTr := s33b2b1a0_atlasSame_trans hAtpm hSameAt hInMSame
    have hInI : AtlasInChart (O (ps m).1 (ps m).2).OY
        ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i := by
      have h1 := hInSeq (φ (m + N1 + N0))
      rwa [(hφ_ab (m + N1 + N0)).1, (hφ_ab (m + N1 + N0)).2] at h1
    have hTr' : AtlasSame (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) (iStar, xSeq m) := by
      rw [hPC]; exact hTr
    have hToI : AtlasSame (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0))))
        (i, atlasCoord (O (ps m).1 (ps m).2).phiY ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i) :=
      ⟨hInI, rfl⟩
    exact s33b2b1a0_atlasSame_trans hAtpm (s33b2b1a0_atlasSame_symm hAtpm hTr') hToI
  let x_lim : P9Pt := f1PhaseToContact (phi_stStar p_c (![0, vStar 0, vStar 1], ![1, 0, 0]))
  have hXLimEq : x_lim = atlasCoord (O p_c.1 p_c.2).phiY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vStar 0, vStar 1)) iStar := by
    have hInT := hTools.2.2.2.2.2 (V := Metric.ball vStar rVStar) (q := vStar)
      (Metric.mem_ball_self hrVStar) hrZStar hrThStar one_ne_zero
    obtain ⟨t', ht', hEq⟩ := (hPhiStarFib p_c hpcΩStar).2.2.2.2.2.2.1 _ ⟨hInT, rfl, rfl, rfl, one_ne_zero⟩
    dsimp only [x_lim]; rw [hEq, hcStarIdx]
    exact hTools.2.2.2.2.1 _ t' ht'
  have hInLimV : AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vStar 0, vStar 1)) iStar := by
    have hModL : ((vStar 0, vStar 1), (1 : ℂ)) ∈ (O p_c.1 p_c.2).modDom 0 iStar := by
      obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard cStar (p_c, (0 : MPt)) hcStarAct.2.1
      rw [← hcStarIdx]; exact hSt.2.2.2.2.2.1 vStar hcStarAct.2.2 1 one_ne_zero
    exact ((F.base.locally_standard (p_c, (0 : MPt)) (F.base.rootParent_inside cStar hcStarAct.2.1)).2.1
      iStar (vStar 0, vStar 1) 1).mp hModL |>.2
  have hPS : Filter.Tendsto ps Filter.atTop (nhds p_c) := hPShift.comp (Filter.tendsto_add_atTop_nat N1)
  have hVS : Filter.Tendsto vs Filter.atTop (nhds vStar) := hVTend.comp (Filter.tendsto_add_atTop_nat N1)
  have hXTend : Filter.Tendsto xSeq Filter.atTop (nhds x_lim) :=
    (hPhiCont.tendsto).comp (hPS.prodMk_nhds hVS)
  have hPhiYTend : Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY iStar i (xSeq m)) Filter.atTop (nhds y_c) := by
    have hEqF : (fun m => (O (ps m).1 (ps m).2).phiY iStar i (xSeq m)) =
        (fun m => atlasCoord (O (ps m).1 (ps m).2).phiY ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i) :=
      funext fun m => (hPairM m).2
    rw [hEqF]; exact hYShift.comp (Filter.tendsto_add_atTop_nat N1)
  obtain ⟨hxLimOY, hxLimPhi⟩ := hHaus iStar i x_lim y_c
    ⟨_, _, (vStar 0, vStar 1),
      s33b2b1a0_atlasSame_symm hAt ⟨hInLimV, hXLimEq.symm⟩⟩
    ⟨σ.1, σ.2, (q_c 0, q_c 1), s33b2b1a0_atlasSame_symm hAt ⟨hInC, rfl⟩⟩
    ⟨ps, xSeq, fun m => ⟨(hΩStarSub (hPsMem m)).1, (hPairM m).1⟩, hPS, hXTend, hPhiYTend⟩
  have hSameLim : P1P1Same aStar bStar wStar σ.1 σ.2 (q_c 0, q_c 1) := by
    have hA1 := hSkyAt.1 _ _ _ _ _ _ hP1Star
    have hA2 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY
        ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vStar 0, vStar 1))
        (iStar, x_lim) := ⟨hInLimV, hXLimEq.symm⟩
    have hA3 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (iStar, x_lim) (i, y_c) := ⟨hxLimOY, hxLimPhi⟩
    have hA4 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i, y_c) ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) :=
      s33b2b1a0_atlasSame_symm hAt ⟨hInC, rfl⟩
    exact hSkyAt.2.1.1 _ _ _ _ _ _
      (s33b2b1a0_atlasSame_trans hAt (s33b2b1a0_atlasSame_trans hAt (s33b2b1a0_atlasSame_trans hAt hA1 hA2) hA3) hA4)
  have hEvHit := hWTend.eventually (s33b2b1a0_p1p1_open_nhds hVo hqcV hSameLim)
  obtain ⟨n, q', hq'V, hP1Hit⟩ := hEvHit.exists
  have hNot := hNotSeq (φ n) q' hq'V
  rw [(hφ_ab n).1, (hφ_ab n).2] at hNot
  exact hNot hP1Hit

private theorem S_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1_projective_v1_v1 (hTools : T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1)
    (hStG : T_h_4c2d_lorentz_family_sky_straight_geom_v1_projective_v1) : T_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1_projective_v1 :=
  fun F Ω_all p_c i q_c V_open hΩo hΩsub hpcΩ hpcCore hHaus hVo hqcV hInC =>
    s33b2b1a0_sky_ball_nhds hTools hStG F Ω_all p_c i q_c V_open hΩo hΩsub hpcΩ hpcCore hHaus hVo hqcV hInC


end ProjectiveStep0
end

-- Proof adapted from S_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_v3.
section
set_option autoImplicit false
namespace ProjectiveStep1

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem S_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1_v1 (hTools : T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1)
    (hGeo : T_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1_projective_v1) : T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1 :=
    ⟨hTools.1,hTools.2.1,hTools.2.2.1,hTools.2.2.2.1,hGeo⟩


end ProjectiveStep1
end

/-- Compose the private steps with precisely their external inputs. -/
theorem S_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1_v1
    (arg0 : T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1)
    (arg1 : T_h_4c2d_lorentz_family_sky_straight_geom_v1_projective_v1) :
    T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1 := by
  have aux0 : T_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1_projective_v1 := @ProjectiveStep0.S_h_4c2d_lorentz_family_central_b2_sky_ball_geometry_v1_projective_v1_v1 (@arg0) (@arg1)
  exact @ProjectiveStep1.S_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1_v1 (@arg0) (@aux0)

end ProjectiveTwistorEinsteinGerms.Cards
end
