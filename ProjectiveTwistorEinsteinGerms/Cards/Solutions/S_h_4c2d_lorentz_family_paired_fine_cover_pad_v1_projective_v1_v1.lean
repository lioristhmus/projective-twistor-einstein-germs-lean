module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_fine_cover_pad_v1_projective_v1
import Mathlib.Tactic.FinCases

/-! Restrict the given charts to paired parameter balls, pad their indices by
a common multiple, and transport the same cores by the padding surjection.
The two coordinate estimates refer to the original labeled centers. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma fineCover_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => star_star (v i)

private lemma fineCover_h4ConjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (fineCover_conjVec_invol p.1) (star_star p.2)

private lemma fineCover_h4ConjParam_dist {k : ℕ} (p q : H1PassiveParameterV1 k) :
    dist (h4ConjParamV1 p) (h4ConjParamV1 q) = dist p q := by
  simp only [h4ConjParamV1, Prod.dist_eq, dist_pi_def, conjVec, Complex.star_def,
    Complex.dist_conj_conj, Complex.nndist_conj_conj]

private lemma fineCover_h4ConjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  Isometry.continuous (isometry_iff_dist_eq.mpr fineCover_h4ConjParam_dist)

private lemma fineCover_h4ConjParam_ball {k : ℕ} (c : H1PassiveParameterV1 k) (r : ℝ) :
    h4ConjParamV1 ⁻¹' Metric.ball c r = Metric.ball (h4ConjParamV1 c) r := by
  ext p; simp only [Set.mem_preimage, Metric.mem_ball]
  rw [← fineCover_h4ConjParam_dist p (h4ConjParamV1 c), fineCover_h4ConjParam_invol]

private lemma fineCover_paired_ball_cover {k : ℕ}
    {K_sym : Set (H1PassiveParameterV1 k)} (hK : IsCompact K_sym)
    (radOf : H1PassiveParameterV1 k → ℝ) (hrad_pos : ∀ p ∈ K_sym, 0 < radOf p) :
    ∃ (N_real N_pair : ℕ)
      (cR : Fin N_real → H1PassiveParameterV1 k) (rR : Fin N_real → ℝ)
      (cP : Fin N_pair → H1PassiveParameterV1 k) (rP : Fin N_pair → ℝ),
      (∀ l, cR l ∈ K_sym ∧ h4ConjParamV1 (cR l) = cR l ∧ 0 < rR l ∧ rR l ≤ radOf (cR l)) ∧
      (∀ s, cP s ∈ K_sym ∧ h4ConjParamV1 (cP s) ≠ cP s ∧ 0 < rP s ∧
        rP s ≤ radOf (cP s) ∧ rP s ≤ dist (cP s) (h4ConjParamV1 (cP s)) / 2) ∧
      K_sym ⊆ (⋃ l : Fin N_real, Metric.ball (cR l) (rR l / 2)) ∪
        (⋃ s : Fin N_pair, Metric.ball (cP s) (rP s / 2) ∪
          Metric.ball (h4ConjParamV1 (cP s)) (rP s / 2)) := by
  have hFix_cl : IsClosed {p : H1PassiveParameterV1 k | h4ConjParamV1 p = p} :=
    isClosed_eq fineCover_h4ConjParam_cont continuous_id
  have hKreal : IsCompact (K_sym ∩ {p | h4ConjParamV1 p = p}) := hK.inter_right hFix_cl
  obtain ⟨sR, hsR_sub, hsR_cov⟩ := hKreal.elim_nhds_subcover (fun p => Metric.ball p (radOf p / 2))
    (fun p hp => Metric.ball_mem_nhds p (half_pos (hrad_pos p hp.1)))
  let eR := sR.equivFin
  let cR : Fin sR.card → H1PassiveParameterV1 k := fun l => (eR.symm l).1
  let rR : Fin sR.card → ℝ := fun l => radOf (cR l)
  have hcR : ∀ l, cR l ∈ K_sym ∧ h4ConjParamV1 (cR l) = cR l ∧ 0 < rR l ∧ rR l ≤ radOf (cR l) := by
    intro l; have hm := hsR_sub _ (eR.symm l).2; exact ⟨hm.1, hm.2, hrad_pos _ hm.1, le_rfl⟩
  let U_real : Set (H1PassiveParameterV1 k) := ⋃ l : Fin sR.card, Metric.ball (cR l) (rR l / 2)
  have hKoff : IsCompact (K_sym \ U_real) := hK.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hoff_ne : ∀ p ∈ K_sym \ U_real, h4ConjParamV1 p ≠ p := by
    intro p ⟨hpK, hpU⟩ heq
    rcases Set.mem_iUnion₂.mp (hsR_cov ⟨hpK, heq⟩) with ⟨q, hq, hpB⟩
    exact hpU (Set.mem_iUnion.mpr ⟨eR ⟨q, hq⟩, by simpa only [cR, rR, Equiv.symm_apply_apply] using hpB⟩)
  let rOff : H1PassiveParameterV1 k → ℝ := fun p => min (radOf p) (dist p (h4ConjParamV1 p) / 2)
  have hrOff_pos : ∀ p ∈ K_sym \ U_real, 0 < rOff p := fun p hp =>
    lt_min (hrad_pos p hp.1) (half_pos (dist_pos.mpr (hoff_ne p hp).symm))
  obtain ⟨sP, hsP_sub, hsP_cov⟩ := hKoff.elim_nhds_subcover (fun p => Metric.ball p (rOff p / 2))
    (fun p hp => Metric.ball_mem_nhds p (half_pos (hrOff_pos p hp)))
  let eP := sP.equivFin
  let cP : Fin sP.card → H1PassiveParameterV1 k := fun s => (eP.symm s).1
  let rP : Fin sP.card → ℝ := fun s => rOff (cP s)
  refine ⟨sR.card, sP.card, cR, rR, cP, rP, hcR, ?_, ?_⟩
  · intro s; have hm := hsP_sub _ (eP.symm s).2
    exact ⟨hm.1, hoff_ne _ hm, hrOff_pos _ hm, min_le_left _ _, min_le_right _ _⟩
  · intro p hpK
    by_cases hpU : p ∈ U_real
    · exact Or.inl hpU
    · rcases Set.mem_iUnion₂.mp (hsP_cov ⟨hpK, hpU⟩) with ⟨q, hq, hpB⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨eP ⟨q, hq⟩, Or.inl (by simpa only [cP, rP, Equiv.symm_apply_apply] using hpB)⟩)

private structure FineCoverBall {k : ℕ} {ι : Type} (n : ℕ)
    extends H4FineRealChartV1 (k := k) (ι := ι) n where
  rad : ℝ

private def FineCoverData {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point)
    (Ω_s : Set (H1PassiveParameterV1 k)) (ε_ov : ℝ)
    {n : ℕ} (C C' : FineCoverBall (k := k) (ι := ι) n) : Prop :=
  (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_s →
    IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' C.ρ_base n C.ref C'.ref
      C.chartSwap C'.chartSwap C.R C'.R C.h_to C'.h_to C.h_from
      C.J_aff_orig C'.J_aff_orig C.J_aff C'.J_aff C.U_tgt C'.U_tgt C.U_sq C'.U_sq C.U_ov
      C.JOp C'.JOp C.TOp C.ZOp C'.ZOp C.jMod C'.jMod C.comp
      C.V_mod C'.V_mod C.V_mid C'.V_mid C.V_sq C.q0 C.rZ C.rTh
      C.phi_st C.straight C.iso C.isoInv C'.isoInv C.τ_J C'.τ_J) ∧
  (∀ p ∈ Ω_s, (C.J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
    (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
  (∀ p ∈ Ω_s, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
    AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (C.ref j, y) →
    y ∈ (C.R p).UY j → AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1' ab2' z') j) ∧
  (∀ (j : Fin n) (ab1 ab2 : Bool),
    IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_s ∧ ¬ C.InCore x.1 j ab1 ab2 x.2}) ∧
  (∀ p ∈ Ω_s, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
    ∃ j : Fin n, C.InCore p j ab1 ab2 z) ∧
  (∀ p ∈ Ω_s, ∀ (j : Fin n) (ab1 ab2 : Bool) (z : ℂ × ℂ), C.InCore p j ab1 ab2 z →
    let i := C'.chartSwap j
    let q₁ := f1ContactToPhase (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j) 1
    let qbar₁ := opCompPhaseMap (conjOpTuple (C'.R (h4ConjParamV1 p)))
      (conjCalibratedAffineHom (C'.J_aff (h4ConjParamV1 p))) i j q₁
    AtlasInChart (C.R p).OY ((C.R p).Q 0 ab1 ab2 z) j ∧
    q₁ ∈ C.U_sq j ∧
    qbar₁ ∈ f1ConjPhaseSet (C'.U_sq i ∩ C'.U_tgt j) ∧
    (∃ v₁ : H3ModQ, ((C.center, (0 : MPt)), v₁) ∈ F.base.labelledCore (C.ref j) ∧
      dist (atlasCoord (C.R p).phiY ((C.R p).Q 0 ab1 ab2 z) j)
        (atlasCoord (O C.center.1 C.center.2).phiY
          ((O C.center.1 C.center.2).Q 0 ((O C.center.1 C.center.2).modPatch (C.ref j)).1
            ((O C.center.1 C.center.2).modPatch (C.ref j)).2 (v₁ 0, v₁ 1)) (C.ref j)) < ε_ov) ∧
    (∃ v₂ : H3ModQ, ((C'.center, (0 : MPt)), v₂) ∈ F.base.labelledCore (C'.ref i) ∧
      dist (conjVec (f1PhaseToContact qbar₁))
        (atlasCoord (O C'.center.1 C'.center.2).phiY
          ((O C'.center.1 C'.center.2).Q 0 ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).1
            ((O C'.center.1 C'.center.2).modPatch (C'.ref i)).2 (v₂ 0, v₂ 1)) (C'.ref i)) < ε_ov))

set_option maxHeartbeats 1200000 in
theorem S_h_4c2d_lorentz_family_paired_fine_cover_pad_v1_projective_v1_v1
    (hPad : T_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1) :
    T_h_4c2d_lorentz_family_paired_fine_cover_pad_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_sym Ω₀ f₁ φ_exp ψ_exp
    hK hK_ne hK_sym _ _ _ hΩ₀_sym hLocal ε_ov hε_ov
  -- Step 1: Choose local paired chart and ball radius `< ε_ov` at every `p ∈ K_sym`.
  have hLocBall : ∀ p ∈ K_sym,
      ∃ (r : ℝ) (n₀ : ℕ) (Cf Cb : FineCoverBall (k := k) (ι := ι) n₀),
        let Ω_g := Metric.ball p r
        let Ω_gb := h4ConjParamV1 ⁻¹' Ω_g
        0 < r ∧ r < ε_ov ∧ 0 < n₀ ∧ Ω_g ⊆ Ω₀ ∧
        Cf.center = p ∧ Cb.center = h4ConjParamV1 p ∧ Cf.rad = r ∧ Cb.rad = r ∧
        (h4ConjParamV1 p = p → Cb = Cf) ∧
        FineCoverData F f₁ φ_exp ψ_exp Ω_g ε_ov Cf Cb ∧
        FineCoverData F f₁ φ_exp ψ_exp Ω_gb ε_ov Cb Cf := by
    intro p hp
    have hL₀ := hLocal p hp ε_ov hε_ov
    obtain ⟨Ω_p, ρ_p, ρ_bar, n₀, ref, hL₀⟩ := hL₀
    obtain ⟨refBar, chartSwap, chartSwapBar, R, R_bar, hL₀⟩ := hL₀
    obtain ⟨h_to, h_to_bar, h_from, h_from_bar, J_aff_orig, hL₀⟩ := hL₀
    obtain ⟨J_aff_orig_bar, J_aff, J_aff_bar, U_tgt, U_tgt_bar, hL₀⟩ := hL₀
    obtain ⟨U_sq, U_sq_bar, U_ov, U_ov_bar, JOp, hL₀⟩ := hL₀
    obtain ⟨JOp_bar, TOp, TOp_bar, ZOp, ZOp_bar, hL₀⟩ := hL₀
    obtain ⟨jMod, jMod_bar, comp, comp_bar, V_mod, hL₀⟩ := hL₀
    obtain ⟨V_mod_bar, V_mid, V_mid_bar, V_sq, V_sq_bar, hL₀⟩ := hL₀
    obtain ⟨q0, q0_bar, rZ, rTh, rZ_bar, hL₀⟩ := hL₀
    obtain ⟨rTh_bar, phi_st, phi_st_bar, straight, straight_bar, hL₀⟩ := hL₀
    obtain ⟨iso, isoInv, iso_bar, isoInv_bar, τ_J, hL₀⟩ := hL₀
    obtain ⟨τ_J_bar, InCore, InCore_bar, hΩp_o, hp_Ωp, hL₀⟩ := hL₀
    obtain ⟨hΩp_sub, hn₀, hSelf, hCh_f, hCh_b, hL₀⟩ := hL₀
    obtain ⟨hBase_f, hBase_b, hB8_f, hB8_b, hICo_f, hL₀⟩ := hL₀
    obtain ⟨hICo_b, hICc_f, hICc_b, hICp_f, hICp_b⟩ := hL₀
    obtain ⟨r0, hr0, hB0⟩ := Metric.isOpen_iff.mp hΩp_o p hp_Ωp
    let r := min (r0 / 2) (ε_ov / 2)
    have hr_pos : 0 < r := lt_min (half_pos hr0) (half_pos hε_ov)
    have hr_eps : r < ε_ov := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_ov)
    have hB_sub : Metric.ball p r ⊆ Ω_p :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (le_of_lt (half_lt_self hr0)))).trans hB0
    have hBb_sub : h4ConjParamV1 ⁻¹' Metric.ball p r ⊆ h4ConjParamV1 ⁻¹' Ω_p := Set.preimage_mono hB_sub
    let Cf : FineCoverBall (k := k) (ι := ι) n₀ :=
      ⟨⟨p, ref, chartSwap, R, h_to, h_from, J_aff_orig, J_aff, U_tgt, U_sq, U_ov,
       JOp, TOp, ZOp, jMod, comp, V_mod, V_mid, V_sq, q0, rZ, rTh, ρ_p,
       phi_st, straight, iso, isoInv, τ_J, InCore⟩, r⟩
    let Cb : FineCoverBall (k := k) (ι := ι) n₀ :=
      ⟨⟨h4ConjParamV1 p, refBar, chartSwapBar, R_bar, h_to_bar, h_from_bar,
       J_aff_orig_bar, J_aff_bar, U_tgt_bar, U_sq_bar, U_ov_bar,
       JOp_bar, TOp_bar, ZOp_bar, jMod_bar, comp_bar, V_mod_bar, V_mid_bar, V_sq_bar, q0_bar,
       rZ_bar, rTh_bar, ρ_bar, phi_st_bar, straight_bar, iso_bar, isoInv_bar, τ_J_bar, InCore_bar⟩, r⟩
    refine ⟨r, n₀, Cf, Cb, hr_pos, hr_eps, hn₀, hB_sub.trans hΩp_sub, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro hEq
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hSelf hEq
      dsimp only [Cf, Cb]
      rw [hEq]
    · exact ⟨fun Ω'' hO hSub => hCh_f Ω'' hO (hSub.trans hB_sub),
        fun q hq => hBase_f q (hB_sub hq), fun q hq => hB8_f q (hB_sub hq),
        fun j a1 a2 => by
          have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Metric.ball p r ∧ ¬ InCore x.1 j a1 a2 x.2} =
              (Metric.ball p r ×ˢ Set.univ) ∩
                {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_p ∧ ¬ InCore x.1 j a1 a2 x.2} := by
            ext x; exact ⟨fun h => ⟨⟨h.1, trivial⟩, ⟨hB_sub h.1, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
          rw [hEq]; exact (Metric.isOpen_ball.prod isOpen_univ).inter (hICo_f j a1 a2),
        fun q hq => hICc_f q (hB_sub hq), fun q hq => hICp_f q (hB_sub hq)⟩
    · exact ⟨fun Ω'' hO hSub => hCh_b Ω'' hO (hSub.trans hBb_sub),
        fun qb hqb => hBase_b qb (hBb_sub hqb), fun qb hqb => hB8_b qb (hBb_sub hqb),
        fun j a1 a2 => by
          have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ h4ConjParamV1 ⁻¹' Metric.ball p r ∧ ¬ InCore_bar x.1 j a1 a2 x.2} =
              ((h4ConjParamV1 ⁻¹' Metric.ball p r) ×ˢ Set.univ) ∩
                {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ h4ConjParamV1 ⁻¹' Ω_p ∧ ¬ InCore_bar x.1 j a1 a2 x.2} := by
            ext x; exact ⟨fun h => ⟨⟨h.1, trivial⟩, ⟨hBb_sub h.1, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
          rw [hEq]; exact ((Metric.isOpen_ball.preimage fineCover_h4ConjParam_cont).prod isOpen_univ).inter (hICo_b j a1 a2),
        fun qb hqb => hICc_b qb (hBb_sub hqb), fun qb hqb => hICp_b qb (hBb_sub hqb)⟩
  let rChoice : H1PassiveParameterV1 k → ℝ := fun p =>
    @dite _ (p ∈ K_sym) (Classical.propDecidable _) (fun hp => (hLocBall p hp).choose) (fun _ => 1)
  have hrChoice_pos : ∀ p ∈ K_sym, 0 < rChoice p := fun p hp => by
    dsimp only [rChoice]; rw [dite_eq_left hp]; exact (hLocBall p hp).choose_spec.choose_spec.choose_spec.choose_spec.1
  -- Step 2: Finite paired ball cover `(N_real, N_pair, cR, rR, cP, rP)`.
  obtain ⟨N_real, N_pair, cR, rR, cP, rP, hcR, hcP, hCov⟩ :=
    fineCover_paired_ball_cover hK rChoice hrChoice_pos
  -- Step 3: Generator family indexed by `G := N_real + N_pair`, uniformly padded to `n := ∏ nRaw`.
  let G := N_real + N_pair
  let cGen : Fin G → H1PassiveParameterV1 k := fun g =>
    if hg : g.1 < N_real then cR ⟨g.1, hg⟩ else cP ⟨g.1 - N_real, by omega⟩
  let rGen : Fin G → ℝ := fun g =>
    if hg : g.1 < N_real then rR ⟨g.1, hg⟩ else rP ⟨g.1 - N_real, by omega⟩
  have hcGen_K : ∀ g : Fin G, cGen g ∈ K_sym := fun g => by
    dsimp only [cGen]; split_ifs with hg
    · exact (hcR ⟨g.1, hg⟩).1
    · exact (hcP ⟨g.1 - N_real, by omega⟩).1
  have hrGen_pos : ∀ g : Fin G, 0 < rGen g := fun g => by
    dsimp only [rGen]; split_ifs with hg
    · exact (hcR ⟨g.1, hg⟩).2.2.1
    · exact (hcP ⟨g.1 - N_real, by omega⟩).2.2.1
  have hrGen_le : ∀ g : Fin G, rGen g ≤ (hLocBall (cGen g) (hcGen_K g)).choose := fun g => by
    have h1 : rGen g ≤ rChoice (cGen g) := by
      dsimp only [cGen, rGen]; split_ifs with hg
      · exact (hcR ⟨g.1, hg⟩).2.2.2
      · exact (hcP ⟨g.1 - N_real, by omega⟩).2.2.2.1
    simpa only [rChoice, dite_eq_left (hcGen_K g)] using h1
  let nRaw : Fin G → ℕ := fun g => (hLocBall (cGen g) (hcGen_K g)).choose_spec.choose
  let n : ℕ := ∏ g : Fin G, nRaw g
  have hn_pos : 0 < n := Finset.prod_pos fun g _ =>
    (hLocBall (cGen g) (hcGen_K g)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hSide_sub : ∀ {m : ℕ} {C C' : FineCoverBall (k := k) (ι := ι) m}
      {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} (hO₂ : IsOpen Ω₂) (hSub : Ω₂ ⊆ Ω₁),
      FineCoverData F f₁ φ_exp ψ_exp Ω₁ ε_ov C C' → FineCoverData F f₁ φ_exp ψ_exp Ω₂ ε_ov C C' := by
    intro m C C' Ω₁ Ω₂ hO₂ hSub hS
    exact ⟨fun Ω'' hO hS' => hS.1 Ω'' hO (hS'.trans hSub),
      fun p hp => hS.2.1 p (hSub hp), fun p hp => hS.2.2.1 p (hSub hp),
      fun j a1 a2 => by
        have hEq : {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω₂ ∧ ¬ C.InCore x.1 j a1 a2 x.2} =
            (Ω₂ ×ˢ Set.univ) ∩ {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω₁ ∧ ¬ C.InCore x.1 j a1 a2 x.2} := by
          ext x; exact ⟨fun h => ⟨⟨h.1, trivial⟩, ⟨hSub h.1, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
        rw [hEq]; exact (hO₂.prod isOpen_univ).inter (hS.2.2.2.1 j a1 a2),
      fun p hp => hS.2.2.2.2.1 p (hSub hp), fun p hp => hS.2.2.2.2.2 p (hSub hp)⟩
  have hGenPad : ∀ g : Fin G,
      ∃ (Cf Cb : FineCoverBall (k := k) (ι := ι) n),
        let Ω_g := Metric.ball (cGen g) (rGen g)
        let Ω_gb := h4ConjParamV1 ⁻¹' Ω_g
        Cf.center = cGen g ∧ Cb.center = h4ConjParamV1 (cGen g) ∧
        Cf.rad = rGen g ∧ Cb.rad = rGen g ∧ rGen g < ε_ov ∧ Ω_g ⊆ Ω₀ ∧
        (h4ConjParamV1 (cGen g) = cGen g → Cb = Cf) ∧
        FineCoverData F f₁ φ_exp ψ_exp Ω_g ε_ov Cf Cb ∧
        FineCoverData F f₁ φ_exp ψ_exp Ω_gb ε_ov Cb Cf := by
    intro g
    rcases (hLocBall (cGen g) (hcGen_K g)).choose_spec.choose_spec with
      ⟨Cf0, Cb0, _, hr0_eps, hn0, hΩ0_sub, hc_f, hc_b, _, _, hSelf0, hSf0_big, hSb0_big⟩
    have hBall_sub : Metric.ball (cGen g) (rGen g) ⊆ Metric.ball (cGen g) (hLocBall (cGen g) (hcGen_K g)).choose :=
      Metric.ball_subset_ball (hrGen_le g)
    have hSf0 := hSide_sub Metric.isOpen_ball hBall_sub hSf0_big
    have hSb0 := hSide_sub (Metric.isOpen_ball.preimage fineCover_h4ConjParam_cont) (Set.preimage_mono hBall_sub) hSb0_big
    have hdiv : nRaw g ∣ n := Finset.dvd_prod_of_mem nRaw (Finset.mem_univ g)
    have hL₀ := hPad F f₁ (Metric.ball (cGen g) (rGen g)) Cf0.ρ_base Cb0.ρ_base (nRaw g) n Cf0.ref
        Cb0.ref Cf0.chartSwap Cb0.chartSwap Cf0.R Cb0.R Cf0.h_to Cb0.h_to Cf0.h_from Cb0.h_from
        Cf0.J_aff_orig Cb0.J_aff_orig Cf0.J_aff Cb0.J_aff Cf0.U_tgt Cb0.U_tgt Cf0.U_sq Cb0.U_sq
        Cf0.U_ov Cb0.U_ov Cf0.JOp Cb0.JOp Cf0.TOp Cb0.TOp Cf0.ZOp Cb0.ZOp Cf0.jMod Cb0.jMod
        Cf0.comp Cb0.comp Cf0.V_mod Cb0.V_mod Cf0.V_mid Cb0.V_mid Cf0.V_sq Cb0.V_sq Cf0.q0 Cb0.q0
        Cf0.rZ Cf0.rTh Cb0.rZ Cb0.rTh Cf0.phi_st Cb0.phi_st Cf0.straight Cb0.straight Cf0.iso
        Cf0.isoInv Cb0.iso Cb0.isoInv Cf0.τ_J Cb0.τ_J hn0 hn_pos hdiv
        (hSf0.1 _ Metric.isOpen_ball subset_rfl)
        (hSb0.1 _ (Metric.isOpen_ball.preimage fineCover_h4ConjParam_cont) subset_rfl)
    obtain ⟨ref_p, refBar_p, sw_p, swBar_p, R_p, hL₀⟩ := hL₀
    obtain ⟨R_bar_p, h_to_p, h_to_bar_p, h_from_p, h_from_bar_p, hL₀⟩ := hL₀
    obtain ⟨J_aff_p, J_aff_bar_p, U_tgt_p, U_tgt_bar_p, U_sq_p, hL₀⟩ := hL₀
    obtain ⟨U_sq_bar_p, U_ov_p, U_ov_bar_p, JOp_p, JOp_bar_p, hL₀⟩ := hL₀
    obtain ⟨TOp_p, TOp_bar_p, ZOp_p, ZOp_bar_p, jMod_p, hL₀⟩ := hL₀
    obtain ⟨jMod_bar_p, comp_p, comp_bar_p, V_mod_p, V_mod_bar_p, hL₀⟩ := hL₀
    obtain ⟨V_mid_p, V_mid_bar_p, V_sq_p, V_sq_bar_p, q0_p, hL₀⟩ := hL₀
    obtain ⟨q0_bar_p, phi_st_p, phi_st_bar_p, straight_p, straight_bar_p, hL₀⟩ := hL₀
    obtain ⟨iso_p, isoInv_p, iso_bar_p, isoInv_bar_p, τ_J_p, hL₀⟩ := hL₀
    obtain ⟨τ_J_bar_p, π, hπ_surj, _, _, hL₀⟩ := hL₀
    obtain ⟨hPull_i, hPull_Q, _, hPull_UY, hPull_op, hL₀⟩ := hL₀
    obtain ⟨hPad_f, hPad_b, hPad_self⟩ := hL₀
    let Cf : FineCoverBall (k := k) (ι := ι) n :=
      ⟨⟨Cf0.center, ref_p, sw_p, R_p, h_to_p, h_from_p, Cf0.J_aff_orig, J_aff_p,
       U_tgt_p, U_sq_p, U_ov_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p,
       V_mod_p, V_mid_p, V_sq_p, q0_p, Cf0.rZ, Cf0.rTh, Cf0.ρ_base,
       phi_st_p, straight_p, iso_p, isoInv_p, τ_J_p,
       fun p j a1 a2 z => Cf0.InCore p (π j) a1 a2 z⟩, rGen g⟩
    let Cb : FineCoverBall (k := k) (ι := ι) n :=
      ⟨⟨Cb0.center, refBar_p, swBar_p, R_bar_p, h_to_bar_p, h_from_bar_p, Cb0.J_aff_orig, J_aff_bar_p,
       U_tgt_bar_p, U_sq_bar_p, U_ov_bar_p, JOp_bar_p, TOp_bar_p, ZOp_bar_p, jMod_bar_p, comp_bar_p,
       V_mod_bar_p, V_mid_bar_p, V_sq_bar_p, q0_bar_p, Cb0.rZ, Cb0.rTh, Cb0.ρ_base,
       phi_st_bar_p, straight_bar_p, iso_bar_p, isoInv_bar_p, τ_J_bar_p,
       fun p j a1 a2 z => Cb0.InCore p (π j) a1 a2 z⟩, rGen g⟩
    refine ⟨Cf, Cb, hc_f, hc_b, rfl, rfl, lt_of_le_of_lt (hrGen_le g) hr0_eps, hBall_sub.trans hΩ0_sub, ?_, ?_, ?_⟩
    · intro hEqc
      have h0 := hSelf0 hEqc
      subst h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hPad_self ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    · refine ⟨fun Ω'' hO hSub => hPad_f Ω'' (hSf0.1 Ω'' hO hSub), hSf0.2.1,
        fun p hp a1 a2 z j y hS hy => (hPull_Q p a1 a2 z j).1.mpr
          (hSf0.2.2.1 p hp a1 a2 z (π j) y ((hPull_i j).1 ▸ hS) ((hPull_UY p j).1 ▸ hy)),
        fun j a1 a2 => hSf0.2.2.2.1 (π j) a1 a2,
        fun p hp a1 a2 z h1 h2 => by
          obtain ⟨j0, hj0⟩ := hSf0.2.2.2.2.1 p hp a1 a2 z h1 h2
          obtain ⟨j, rfl⟩ := hπ_surj j0
          exact ⟨j, hj0⟩,
        fun p hp j a1 a2 z hIC => ?_⟩
      have h0 := hSf0.2.2.2.2.2 p hp (π j) a1 a2 z hIC
      have hQ := hPull_Q p a1 a2 z j; have hPi := hPull_i j; have hPi_sw := hPull_i (swBar_p j)
      have hOpEq := congrFun (hPull_op (h4ConjParamV1 p) (swBar_p j) j).1
        (f1ContactToPhase (atlasCoord (Cf0.R p).phiY ((Cf0.R p).Q 0 a1 a2 z) (π j)) 1)
      rw [hPi.2.2.2.2.2.2.2] at hOpEq
      dsimp only [Cf, Cb]
      refine ⟨hQ.1.mpr h0.1, by rw [hPi.2.2.1, hQ.2.1]; exact h0.2.1,
        by rw [hQ.2.1, hOpEq, hPi_sw.2.2.2.1, hPi.2.2.2.2.2.1, hPi.2.2.2.2.2.2.2]; exact h0.2.2.1,
        ?_, ?_⟩
      · rcases h0.2.2.2.1 with ⟨v₁, hv₁, hd⟩
        exact ⟨v₁, by rw [hPi.1]; exact hv₁, by rw [hQ.2.1, hPi.1]; exact hd⟩
      · rcases h0.2.2.2.2 with ⟨v₂, hv₂, hd⟩
        exact ⟨v₂, by rw [hPi_sw.2.1, hPi.2.2.2.2.2.2.2]; exact hv₂,
          by rw [hQ.2.1, hOpEq, hPi_sw.2.1, hPi.2.2.2.2.2.2.2]; exact hd⟩
    · refine ⟨fun Ω'' hO hSub => hPad_b Ω'' (hSb0.1 Ω'' hO hSub), hSb0.2.1,
        fun pb hpb a1 a2 z j y hS hy => (hPull_Q pb a1 a2 z j).2.2.1.mpr
          (hSb0.2.2.1 pb hpb a1 a2 z (π j) y ((hPull_i j).2.1 ▸ hS) ((hPull_UY pb j).2 ▸ hy)),
        fun j a1 a2 => hSb0.2.2.2.1 (π j) a1 a2,
        fun pb hpb a1 a2 z h1 h2 => by
          obtain ⟨j0, hj0⟩ := hSb0.2.2.2.2.1 pb hpb a1 a2 z h1 h2
          obtain ⟨j, rfl⟩ := hπ_surj j0
          exact ⟨j, hj0⟩,
        fun pb hpb i a1 a2 z hIC => ?_⟩
      have h0 := hSb0.2.2.2.2.2 pb hpb (π i) a1 a2 z hIC
      have hQ := hPull_Q pb a1 a2 z i; have hPi := hPull_i i; have hPi_sw := hPull_i (sw_p i)
      have hOpEq := congrFun (hPull_op (h4ConjParamV1 pb) (sw_p i) i).2
        (f1ContactToPhase (atlasCoord (Cb0.R pb).phiY ((Cb0.R pb).Q 0 a1 a2 z) (π i)) 1)
      rw [hPi.2.2.2.2.2.2.1] at hOpEq
      dsimp only [Cf, Cb]
      refine ⟨hQ.2.2.1.mpr h0.1, by rw [hPi.2.2.2.1, hQ.2.2.2]; exact h0.2.1,
        by rw [hQ.2.2.2, hOpEq, hPi_sw.2.2.1, hPi.2.2.2.2.1, hPi.2.2.2.2.2.2.1]; exact h0.2.2.1,
        ?_, ?_⟩
      · rcases h0.2.2.2.1 with ⟨v₁, hv₁, hd⟩
        exact ⟨v₁, by rw [hPi.2.1]; exact hv₁, by rw [hQ.2.2.2, hPi.2.1]; exact hd⟩
      · rcases h0.2.2.2.2 with ⟨v₂, hv₂, hd⟩
        exact ⟨v₂, by rw [hPi_sw.1, hPi.2.2.2.2.2.2.1]; exact hv₂,
          by rw [hQ.2.2.2, hOpEq, hPi_sw.1, hPi.2.2.2.2.2.2.1]; exact hd⟩
  have hGenKey : ∀ a b : Fin G, a.1 = b.1 →
      (hGenPad a).choose_spec.choose = (hGenPad b).choose_spec.choose := fun a b h => by
    obtain rfl := Fin.ext h; rfl
  -- Step 4: Assemble the `M₀ := N_real + N_pair + N_pair` paired family `(swap₀, C_arr)`.
  let M₀ := N_real + N_pair + N_pair
  let swap₀ : Fin M₀ → Fin M₀ := fun m =>
    if h1 : m.1 < N_real then m
    else if h2 : m.1 < N_real + N_pair then ⟨m.1 + N_pair, by omega⟩
    else ⟨m.1 - N_pair, by omega⟩
  have hSwap_invol : ∀ m : Fin M₀, swap₀ (swap₀ m) = m := fun m => by
    apply Fin.ext
    by_cases h1 : m.1 < N_real
    · have e : swap₀ m = m := by dsimp only [swap₀]; rw [dite_eq_left h1]
      rw [e, e]
    · by_cases h2 : m.1 < N_real + N_pair
      · have e : swap₀ m = ⟨m.1 + N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_left h2]
        have e2 : swap₀ ⟨m.1 + N_pair, by omega⟩ = ⟨m.1 + N_pair - N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [e, e2]; exact Nat.add_sub_cancel m.1 N_pair
      · have e : swap₀ m = ⟨m.1 - N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_right h2]
        have e2 : swap₀ ⟨m.1 - N_pair, by omega⟩ = ⟨m.1 - N_pair + N_pair, by omega⟩ := by
          dsimp only [swap₀]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        rw [e, e2]; exact Nat.sub_add_cancel (by omega)
  let C_arr : Fin M₀ → FineCoverBall (k := k) (ι := ι) n := fun m =>
    if h1 : m.1 < N_real + N_pair then (hGenPad ⟨m.1, h1⟩).choose
    else (hGenPad ⟨m.1 - N_pair, by omega⟩).choose_spec.choose
  let Ω_raw : Fin M₀ → Set (H1PassiveParameterV1 k) := fun m =>
    Metric.ball (C_arr m).center (C_arr m).rad
  let Ω_mid : Fin M₀ → Set (H1PassiveParameterV1 k) := fun m =>
    Metric.ball (C_arr m).center ((C_arr m).rad / 2)
  have hCarr_props : ∀ m : Fin M₀,
      let m' := swap₀ m
      (C_arr m).center ∈ K_sym ∧ 0 < (C_arr m).rad ∧ (C_arr m).rad < ε_ov ∧
      Ω_raw m ⊆ Ω₀ ∧ Ω_raw m' = h4ConjParamV1 ⁻¹' (Ω_raw m) ∧
      Ω_mid m' = h4ConjParamV1 ⁻¹' (Ω_mid m) ∧
      (∀ p ∈ Ω_raw m, h4ConjParamV1 p = p → m' = m) ∧
      (C_arr m').center = h4ConjParamV1 (C_arr m).center ∧
      FineCoverData F f₁ φ_exp ψ_exp (Ω_raw m) ε_ov (C_arr m) (C_arr m') := by
    intro m
    by_cases h1 : m.1 < N_real
    · let g : Fin G := ⟨m.1, by omega⟩
      have hSw : swap₀ m = m := by dsimp only [swap₀]; rw [dite_eq_left h1]
      have hCm : C_arr m = (hGenPad g).choose := by dsimp only [C_arr]; rw [dite_eq_left (by omega : m.1 < N_real + N_pair)]
      rcases (hGenPad g).choose_spec.choose_spec with ⟨hc_f, _, hr_f, _, hr_eps, hΩsub, hSelf, hSf, _⟩
      have hFix : h4ConjParamV1 (cGen g) = cGen g := by dsimp only [cGen]; rw [dite_eq_left h1]; exact (hcR ⟨m.1, h1⟩).2.1
      have hCbEq : (hGenPad g).choose_spec.choose = (hGenPad g).choose := hSelf hFix
      have hΩeq : Ω_raw m = Metric.ball (cGen g) (rGen g) := by dsimp only [Ω_raw]; rw [hCm, hc_f, hr_f]
      have hΩmeq : Ω_mid m = Metric.ball (cGen g) (rGen g / 2) := by dsimp only [Ω_mid]; rw [hCm, hc_f, hr_f]
      rw [hSw]
      refine ⟨by rw [hCm, hc_f]; exact hcGen_K g, by rw [hCm, hr_f]; exact hrGen_pos g,
        by rw [hCm, hr_f]; exact hr_eps, hΩeq ▸ hΩsub,
        by rw [hΩeq, fineCover_h4ConjParam_ball, hFix], by rw [hΩmeq, fineCover_h4ConjParam_ball, hFix],
        fun _ _ _ => rfl, by rw [hCm, hc_f, hFix], ?_⟩
      rw [hΩeq, hCm]; have h := hSf; rw [hCbEq] at h; exact h
    · by_cases h2 : m.1 < N_real + N_pair
      · let g : Fin G := ⟨m.1, h2⟩; let s : Fin N_pair := ⟨m.1 - N_real, by omega⟩
        have hSw : swap₀ m = ⟨m.1 + N_pair, by omega⟩ := by dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_left h2]
        have hCm : C_arr m = (hGenPad g).choose := by dsimp only [C_arr]; rw [dite_eq_left h2]
        have hCm' : C_arr (swap₀ m) = (hGenPad g).choose_spec.choose := by
          rw [hSw]; dsimp only [C_arr]; rw [dite_eq_right (by omega : ¬ m.1 + N_pair < N_real + N_pair)]
          exact hGenKey _ _ (by simp only [g]; omega)
        rcases (hGenPad g).choose_spec.choose_spec with ⟨hc_f, hc_b, hr_f, hr_b, hr_eps, hΩsub, _, hSf, _⟩
        have hΩeq : Ω_raw m = Metric.ball (cGen g) (rGen g) := by dsimp only [Ω_raw]; rw [hCm, hc_f, hr_f]
        have hΩeq' : Ω_raw (swap₀ m) = Metric.ball (h4ConjParamV1 (cGen g)) (rGen g) := by
          dsimp only [Ω_raw]; rw [hCm', hc_b, hr_b]
        have hΩmeq : Ω_mid m = Metric.ball (cGen g) (rGen g / 2) := by dsimp only [Ω_mid]; rw [hCm, hc_f, hr_f]
        have hΩmeq' : Ω_mid (swap₀ m) = Metric.ball (h4ConjParamV1 (cGen g)) (rGen g / 2) := by
          dsimp only [Ω_mid]; rw [hCm', hc_b, hr_b]
        have hr_half : rGen g ≤ dist (cGen g) (h4ConjParamV1 (cGen g)) / 2 := by
          dsimp only [cGen, rGen]; rw [dite_eq_right h1, dite_eq_right h1]; exact (hcP s).2.2.2.2
        refine ⟨by rw [hCm, hc_f]; exact hcGen_K g, by rw [hCm, hr_f]; exact hrGen_pos g,
          by rw [hCm, hr_f]; exact hr_eps, hΩeq ▸ hΩsub,
          by rw [hΩeq, hΩeq', fineCover_h4ConjParam_ball], by rw [hΩmeq, hΩmeq', fineCover_h4ConjParam_ball],
          fun p hp hFix => by
            rw [hΩeq, Metric.mem_ball] at hp
            have h1' := dist_triangle (cGen g) p (h4ConjParamV1 (cGen g))
            have h2' : dist p (h4ConjParamV1 (cGen g)) = dist p (cGen g) := by
              conv_lhs => rw [← hFix]
              exact fineCover_h4ConjParam_dist p (cGen g)
            rw [dist_comm (cGen g) p, h2'] at h1'; linarith,
          by rw [hCm, hCm', hc_b, hc_f],
          by rw [hΩeq, hCm, hCm']; exact hSf⟩
      · let g : Fin G := ⟨m.1 - N_pair, by omega⟩; let s : Fin N_pair := ⟨m.1 - N_pair - N_real, by omega⟩
        have hg_ge : ¬ g.1 < N_real := by dsimp only [g]; omega
        have hSw : swap₀ m = ⟨m.1 - N_pair, by omega⟩ := by dsimp only [swap₀]; rw [dite_eq_right h1, dite_eq_right h2]
        have hCm : C_arr m = (hGenPad g).choose_spec.choose := by dsimp only [C_arr]; rw [dite_eq_right h2]
        have hCm' : C_arr (swap₀ m) = (hGenPad g).choose := by
          rw [hSw]; dsimp only [C_arr]; rw [dite_eq_left (by omega : m.1 - N_pair < N_real + N_pair)]
        rcases (hGenPad g).choose_spec.choose_spec with ⟨hc_f, hc_b, hr_f, hr_b, hr_eps, hΩsub, _, _, hSb⟩
        have hΩeq : Ω_raw m = h4ConjParamV1 ⁻¹' Metric.ball (cGen g) (rGen g) := by
          dsimp only [Ω_raw]; rw [hCm, hc_b, hr_b, fineCover_h4ConjParam_ball]
        have hΩeq' : Ω_raw (swap₀ m) = Metric.ball (cGen g) (rGen g) := by dsimp only [Ω_raw]; rw [hCm', hc_f, hr_f]
        have hΩmeq : Ω_mid m = h4ConjParamV1 ⁻¹' Metric.ball (cGen g) (rGen g / 2) := by
          dsimp only [Ω_mid]; rw [hCm, hc_b, hr_b, fineCover_h4ConjParam_ball]
        have hΩmeq' : Ω_mid (swap₀ m) = Metric.ball (cGen g) (rGen g / 2) := by
          dsimp only [Ω_mid]; rw [hCm', hc_f, hr_f]
        have hr_half : rGen g ≤ dist (cGen g) (h4ConjParamV1 (cGen g)) / 2 := by
          dsimp only [cGen, rGen]; rw [dite_eq_right hg_ge, dite_eq_right hg_ge]; exact (hcP s).2.2.2.2
        refine ⟨by rw [hCm, hc_b]; exact hK_sym _ (hcGen_K g), by rw [hCm, hr_b]; exact hrGen_pos g,
          by rw [hCm, hr_b]; exact hr_eps,
          fun p hp => by rw [hΩeq] at hp; have h := hΩ₀_sym _ (hΩsub hp); rwa [fineCover_h4ConjParam_invol] at h,
          by rw [hΩeq, hΩeq']; ext p; simp only [Set.mem_preimage, fineCover_h4ConjParam_invol],
          by rw [hΩmeq, hΩmeq']; ext p; simp only [Set.mem_preimage, fineCover_h4ConjParam_invol],
          fun p hp hFix => by
            rw [hΩeq, Set.mem_preimage, hFix, Metric.mem_ball] at hp
            have h1' := dist_triangle (cGen g) p (h4ConjParamV1 (cGen g))
            have h2' : dist p (h4ConjParamV1 (cGen g)) = dist p (cGen g) := by
              conv_lhs => rw [← hFix]
              exact fineCover_h4ConjParam_dist p (cGen g)
            rw [dist_comm (cGen g) p, h2'] at h1'; linarith,
          by rw [hCm, hCm', hc_b, hc_f, fineCover_h4ConjParam_invol],
          by rw [hΩeq, hCm, hCm']; exact hSb⟩
  have hMid_cov : K_sym ⊆ ⋃ m : Fin M₀, Ω_mid m := by
    intro p hpK
    rcases hCov hpK with hR | hP
    · rcases Set.mem_iUnion.mp hR with ⟨l, hl⟩
      let m : Fin M₀ := ⟨l.1, by omega⟩
      have hCm : C_arr m = (hGenPad ⟨l.1, by omega⟩).choose := by
        dsimp only [C_arr]; rw [dite_eq_left (by omega : l.1 < N_real + N_pair)]
      have hSpec := (hGenPad ⟨l.1, by omega⟩).choose_spec.choose_spec
      refine Set.mem_iUnion.mpr ⟨m, ?_⟩
      dsimp only [Ω_mid]; rw [hCm, hSpec.1, hSpec.2.2.1]; simpa only [cGen, rGen, dite_eq_left l.2] using hl
    · rcases Set.mem_iUnion.mp hP with ⟨s, hs | hsb⟩
      · let m : Fin M₀ := ⟨N_real + s.1, by omega⟩
        have hCm : C_arr m = (hGenPad ⟨N_real + s.1, by omega⟩).choose := by
          dsimp only [C_arr]; rw [dite_eq_left (by omega : N_real + s.1 < N_real + N_pair)]
        have hSpec := (hGenPad ⟨N_real + s.1, by omega⟩).choose_spec.choose_spec
        refine Set.mem_iUnion.mpr ⟨m, ?_⟩
        dsimp only [Ω_mid]; rw [hCm, hSpec.1, hSpec.2.2.1]
        have hEqc : cGen ⟨N_real + s.1, by omega⟩ = cP s := by
          dsimp only [cGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        have hEqr : rGen ⟨N_real + s.1, by omega⟩ = rP s := by
          dsimp only [rGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        rwa [hEqc, hEqr]
      · let m : Fin M₀ := ⟨N_real + N_pair + s.1, by omega⟩
        have hCm : C_arr m = (hGenPad ⟨N_real + s.1, by omega⟩).choose_spec.choose := by
          dsimp only [C_arr]; rw [dite_eq_right (by omega : ¬ N_real + N_pair + s.1 < N_real + N_pair)]
          exact hGenKey _ _ (by dsimp only [m]; omega)
        have hSpec := (hGenPad ⟨N_real + s.1, by omega⟩).choose_spec.choose_spec
        refine Set.mem_iUnion.mpr ⟨m, ?_⟩
        dsimp only [Ω_mid]; rw [hCm, hSpec.2.1, hSpec.2.2.2.1]
        have hEqc : cGen ⟨N_real + s.1, by omega⟩ = cP s := by
          dsimp only [cGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        have hEqr : rGen ⟨N_real + s.1, by omega⟩ = rP s := by
          dsimp only [rGen]; rw [dite_eq_right (by omega)]; congr 1; ext; dsimp only; omega
        rwa [hEqc, hEqr]
  have hM0_ne : (Finset.univ : Finset (Fin M₀)).Nonempty := by
    rcases hK_ne with ⟨p0, hp0⟩; rcases Set.mem_iUnion.mp (hMid_cov hp0) with ⟨m0, _⟩
    exact ⟨m0, Finset.mem_univ m0⟩
  let d_pad : ℝ := Finset.univ.inf' hM0_ne (fun m => (C_arr m).rad / 2)
  have hd_pad_pos : 0 < d_pad :=
    (Finset.lt_inf'_iff hM0_ne).mpr fun m _ => half_pos (hCarr_props m).2.1
  -- The same padded charts and the same core predicates persist on restrictions.
  refine ⟨M₀, swap₀, Ω_raw, Ω_mid, n, fun m => (C_arr m).toH4FineRealChartV1,
    d_pad, hn_pos, hd_pad_pos, hMid_cov, ?_⟩
  intro m
  obtain ⟨hc, _, hr, hΩ, hraw, hmid, hfix, hcenter, hS⟩ := hCarr_props m
  refine ⟨hSwap_invol m, Metric.isOpen_ball, Metric.isOpen_ball, hΩ, hraw, hmid,
    ?_, hfix, hcenter, hS.2.1, ?_⟩
  · intro x hx y hy
    have hle : d_pad ≤ (C_arr m).rad / 2 := Finset.inf'_le (fun u => (C_arr u).rad / 2) (Finset.mem_univ m)
    rw [Metric.mem_ball] at hx hy ⊢
    calc dist y (C_arr m).center ≤ dist y x + dist x (C_arr m).center := dist_triangle _ _ _
      _ < d_pad + (C_arr m).rad / 2 := add_lt_add hy hx
      _ ≤ (C_arr m).rad / 2 + (C_arr m).rad / 2 := by linarith
      _ = (C_arr m).rad := add_halves _
  · intro Ω' hO hSub δ hδ
    have h := hSide_sub hO hSub hS
    refine ⟨hc, hSub.trans hΩ, fun p hp => ((Metric.mem_ball.mp (hSub hp)).trans hr).trans_le hδ,
      h.1 Ω' hO subset_rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
    intro p hp j u v z hz
    obtain ⟨ha, hq, hb, ⟨v₁, hv₁, hd₁⟩, ⟨v₂, hv₂, hd₂⟩⟩ :=
      h.2.2.2.2.2 p hp j u v z hz
    exact ⟨ha, hq, hb, ⟨v₁, hv₁, hd₁.trans_le hδ⟩, ⟨v₂, hv₂, hd₂.trans_le hδ⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
