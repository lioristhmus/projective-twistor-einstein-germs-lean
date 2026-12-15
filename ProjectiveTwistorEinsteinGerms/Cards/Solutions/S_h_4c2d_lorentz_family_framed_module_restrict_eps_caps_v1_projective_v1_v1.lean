module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1
import Mathlib.Tactic.Linarith

/-!
# Proof of S3 Helper S3.3x-D1 (`S_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1_v1`)

Adaptation of the accepted S3.3 assembly (`S_h_4c2d_lorentz_family_framed_module_v1_v1`):
- the cover is the `ε`-fine `T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1`;
- the straightening step is the restriction-stable `T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1`,
  so `IsRootedOpRealFamilyChartV1Projective` holds on every open `Ω'' ⊆ Ω_fin` (resp. `⊆ Ω_fin_bar`);
- the sky-core glue (2e)/(2f) is read off `cover_to_ref_jop` (tubes, linking identities, B1),
  `straight_transfer_and_dom` (B8), the cover's cells and Clause (6), and
  `T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1` (`P1P1Same` coordinate agreement).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private abbrev s33ConjAng (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]

private lemma s33_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma s33_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s33_conjVec_invol p.1) (star_star p.2)

private lemma s33_h2ConicTube_mono {y : H2ContactPt} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    h2ConicTube y r₁ ⊆ h2ConicTube y r₂ := fun _ ⟨h1, h2⟩ => ⟨h1, h2.trans_le hr⟩

private lemma s33_f4_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω₁ Ω₂ : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hO1 : IsOpen Ω₁) (hSub : Ω₁ ⊆ Ω₂) (h : f4FamilyIsAnalytic m Ω₂ U P) : f4FamilyIsAnalytic m Ω₁ U P :=
  ⟨⟨hO1, h.1.2.1, h.1.2.2.1,
    fun μ hμ => h.1.2.2.2.1 μ (hSub hμ),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hSub subset_rfl),
      fun μ hμ => (h.1.2.2.2.2 r).2 μ (hSub hμ)⟩⟩,
   fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hSub) hKc hK⟩

private lemma s33_f4_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (h : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ p ∈ Ω, Q p = P p) : f4FamilyIsAnalytic m Ω U Q :=
  ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1,
    fun μ hμ r hr q hq => by rw [hEq μ hμ]; exact h.1.2.2.2.1 μ hμ r hr q hq,
    fun r => ⟨fun ⟨p, q⟩ hpq => ((h.1.2.2.2.2 r).1 (p, q) hpq).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (h.1.1.prod h.1.2.1).mem_nhds hpq,
          fun ⟨p', q'⟩ hpq' => by dsimp only; rw [hEq p' hpq'.1]⟩),
      fun μ hμ q hq c hc => by rw [hEq μ hμ]; exact (h.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
   fun S K hSc hS hKc hK => by
     obtain ⟨M, A', hM, hA, hG⟩ := h.2 S K hSc hS hKc hK
     exact ⟨M, A', hM, hA, fun μ hμ => by dsimp only; rw [hEq μ (hS hμ)]; exact hG μ hμ⟩⟩

private lemma s33_paired_aff_mono {k : ℕ} {ι : Type}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)} {ρ : ℝ}
    {J Jb : H1PassiveParameterV1 k → CalibratedAffineHom ι ι}
    (hO1 : IsOpen Ω₁) (hSub : Ω₁ ⊆ Ω₂)
    (h : IsPairedCalibratedAffineRealFamilyV1 O Ω₂ ρ J Jb) :
    IsPairedCalibratedAffineRealFamilyV1 O Ω₁ ρ J Jb := by
  rcases h with ⟨_, hρ, hBase, hFib, n_c, src, tgt, cell, hCellO, hCov, hCell⟩
  exact ⟨hO1, hρ, hBase.mono (Set.prod_mono hSub subset_rfl), fun p hp => hFib p (hSub hp),
    n_c, src, tgt, cell, hCellO, fun p hp => hCov p (hSub hp),
    fun a => ⟨fun p hp => (hCell a).1 p (hSub hp),
      (hCell a).2.1.mono (Set.prod_mono hSub subset_rfl),
      (hCell a).2.2.1.mono (Set.prod_mono hSub subset_rfl),
      (hCell a).2.2.2.mono (Set.prod_mono hSub subset_rfl)⟩⟩

private lemma s33_p1p1Coord_eq {ab1 ab2 : Bool} {z : ℂ × ℂ} {τ : Bool × Bool} {q : H3ModQ}
    (hSame : P1P1Same ab1 ab2 z τ.1 τ.2 (q 0, q 1)) :
    p1p1Coord (ab1, ab2) τ z = (q 0, q 1) := by
  have f : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → (if x = y then u else u⁻¹) = v := by
    rintro x y u v (⟨rfl, rfl⟩ | ⟨hxy, _, rfl⟩)
    · simp
    · simp only [hxy, ↓reduceIte]
  exact Prod.ext (f hSame.1) (f hSame.2)

private lemma s3xd1_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s3xd1_dtgt {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} {q : F1PhasePt} (hq : q ∈ opCompDtgt O1 O2 h i j) :
    q ∈ O2.UOp j ∧ f1PhaseToContact q ∈ h.Vtgt j := by
  unfold opCompDtgt at hq; exact ⟨hq.1, hq.2.1⟩

/-- Prove `h4ModTgtAtV1` sky coverage on one side using `s3-3b2c2a` Clauses (2) and (3). -/
private lemma s33_sky_mod_tgt
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1)
    {ι : Type} {n : ℕ} {Lam LamB : ℂ}
    {O Ob : IndependentOperatorTuple ι}
    {R Rb : IndependentOperatorTuple (Fin n)}
    {ref refBar : Fin n → ι} {chartSwap chartSwapBar : Fin n → Fin n}
    {J_rev : CalibratedAffineHom (Fin n) (Fin n)}
    {y_c u_c : Fin n → P9Pt} {r_tgt r_tgt_bar : Fin n → ℝ}
    {Φ : Fin n → P9Pt → P9Pt} {c : Fin n → P9Pt → ℂ}
    {q_c q_c_bar : Fin n → H3ModQ}
    {r_mod r_mid r_sq_ang r_mod_bar : Fin n → ℝ}
    {rZ_mod rTh_mod rZ_mid rTh_mid rZ_mod_bar rTh_mod_bar : Fin n → ℝ}
    {U_st_rev U_st_rev_bar : Fin n → Set F1PhasePt}
    {phi_st phi_st_bar phiInv_st_bar : Fin n → F1PhasePt → F1PhasePt}
    {straight straight_bar : Fin n → F1ZSym → F1ZSym}
    {iso isoInv iso_bar isoInv_bar : Fin n → OpModSec → OpModSec}
    {χ : Fin n → H3ModQ → H3ModQ} {lam : Fin n → H3ModQ → ℂ}
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hO : IsIndependentOperatorObjectV2 Lam O) (hOb : IsIndependentOperatorObjectV2 LamB Ob)
    (hR : IsIndependentOperatorObjectV2 Lam R) (hRbar : IsIndependentOperatorObjectV2 Lam (conjOpTuple Rb))
    (hRb : IsIndependentOperatorObjectV2 LamB Rb)
    (hRef : IsOpFiniteRefinementV2 O R ref) (hRefB : IsOpFiniteRefinementV2 Ob Rb refBar)
    (hJrev : IsCalibratedAffineComparison (opToCalibratedAffine (conjOpTuple Rb)) (opToCalibratedAffine R) J_rev)
    (hJrev0 : J_rev.base 0 = 0)
    (hOY : ∀ a b : Fin n, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ R.UY a ∧ O.phiY (ref a) (ref b) y ∈ R.UY b} ∧
      R.phiY a b = O.phiY (ref a) (ref b))
    (hOYb : ∀ a b : Fin n, Rb.OY a b = {y ∈ Ob.OY (refBar a) (refBar b) | y ∈ Rb.UY a ∧ Ob.phiY (refBar a) (refBar b) y ∈ Rb.UY b} ∧
      Rb.phiY a b = Ob.phiY (refBar a) (refBar b))
    (hBalls : ∀ j : Fin n, Metric.ball (y_c j) (r_tgt j) ⊆ R.UY j ∧ h2ConicTube (p9ToH2Pt (y_c j)) (r_tgt j) ⊆ R.UOp j)
    (hBallsB : ∀ i : Fin n, Metric.ball (u_c i) (r_tgt_bar i) ⊆ Rb.UY i ∧ h2ConicTube (p9ToH2Pt (u_c i)) (r_tgt_bar i) ⊆ Rb.UOp i)
    (hVsrc : ∀ i : Fin n, J_rev.Vsrc i = (conjOpTuple Rb).UY i)
    (hDtgt : ∀ i : Fin n, opCompDtgt (conjOpTuple Rb) R J_rev i (chartSwap i) = R.UOp (chartSwap i))
    (hPhase : ∀ i : Fin n, ∀ q ∈ R.UOp (chartSwap i),
      opCompPhaseMap (conjOpTuple Rb) J_rev i (chartSwap i) q = f1ContactSymplect (Φ (chartSwap i)) (c (chartSwap i)) q)
    (hcNe : ∀ j : Fin n, ∀ y ∈ R.UY j, c j y ≠ 0)
    (hSt : ∀ j : Fin n,
      let i := chartSwapBar j
      r_sq_ang j < r_mid j ∧ r_mid j < r_mod j ∧
      0 < rZ_mid j ∧ rZ_mid j ≤ rZ_mod j ∧ 0 < rTh_mid j ∧ rTh_mid j ≤ rTh_mod j ∧
      U_st_rev j ⊆ h2ConicTube (p9ToH2Pt (y_c j)) (r_tgt j) ∧
      H1ChosenStraighteningV1 O 0 (ref j) (q_c j 0, q_c j 1) (Metric.ball (q_c j) (r_mod j)) (rZ_mod j) (rTh_mod j)
        (phi_st j) (straight j) (iso j) (isoInv j) ∧
      Set.MapsTo (phi_st j) (h3Tube (Metric.ball (q_c j) (r_mod j)) (rZ_mod j) (rTh_mod j)) (U_st_rev j) ∧
      (∀ q ∈ Metric.ball (q_c j) (r_mod j),
        let σ := O.modPatch (ref j)
        AtlasInChart O.OY (O.Q 0 σ.1 σ.2 (q 0, q 1)) (ref j) ∧
        atlasCoord O.phiY (O.Q 0 σ.1 σ.2 (q 0, q 1)) (ref j) ∈ Metric.ball (y_c j) (r_tgt j)) ∧
      Set.MapsTo (fun pt => f1ContactSymplect (Φ j) (c j) (phi_st j pt))
        (h3Tube (Metric.ball (q_c j) (r_mid j)) (rZ_mid j) (rTh_mid j)) (f1ConjPhaseSet (U_st_rev_bar i)) ∧
      Set.MapsTo (χ j) (Metric.ball (q_c j) (r_mid j)) (s33ConjAng ⁻¹' Metric.ball (q_c_bar i) (r_mod_bar i)) ∧
      (∀ q ∈ Metric.ball (q_c j) (r_mod j), lam j q ≠ 0 ∧
        (let pt := g5ConjPhasePt (f1ContactSymplect (Φ j) (c j) (phi_st j (![0, q 0, q 1], ![1, 0, 0])))
         let z := phiInv_st_bar i pt
         (![star (z.1 0), star (z.1 2), star (z.1 1)], ![star (z.2 0), star (z.2 2), star (z.2 1)]) =
           (![0, χ j q 0, χ j q 1], ![lam j q * 1, 0, 0]))))
    (hStB : ∀ i : Fin n,
      U_st_rev_bar i ⊆ h2ConicTube (p9ToH2Pt (u_c i)) (r_tgt_bar i) ∧
      H1ChosenStraighteningV1 Ob 0 (refBar i) (q_c_bar i 0, q_c_bar i 1)
        (Metric.ball (q_c_bar i) (r_mod_bar i)) (rZ_mod_bar i) (rTh_mod_bar i)
        (phi_st_bar i) (straight_bar i) (iso_bar i) (isoInv_bar i) ∧
      Set.MapsTo (phi_st_bar i) (h3Tube (Metric.ball (q_c_bar i) (r_mod_bar i)) (rZ_mod_bar i) (rTh_mod_bar i)) (U_st_rev_bar i) ∧
      (∀ z ∈ U_st_rev_bar i, phi_st_bar i (phiInv_st_bar i z) = z) ∧
      (∀ q ∈ Metric.ball (q_c_bar i) (r_mod_bar i),
        let σ := Ob.modPatch (refBar i)
        AtlasInChart Ob.OY (Ob.Q 0 σ.1 σ.2 (q 0, q 1)) (refBar i) ∧
        atlasCoord Ob.phiY (Ob.Q 0 σ.1 σ.2 (q 0, q 1)) (refBar i) ∈ Metric.ball (u_c i) (r_tgt_bar i)))
    (hCov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
      let τ := O.modPatch (ref j)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      ∃ q : H3ModQ, P1P1Same ab1 ab2 z τ.1 τ.2 (q 0, q 1) ∧ q ∈ Metric.ball (q_c j) (r_sq_ang j)) :
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      let σ := R.modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple Rb) R J_rev 0 i (chartSwap i) := by
  intro ab1 ab2 z
  obtain ⟨j, h1, h2, q, hSame, hqSq⟩ := hCov ab1 ab2 z
  let i := chartSwapBar j
  have hSwij : chartSwap i = j := (hSwap j).1
  have hmp : R.modPatch j = O.modPatch (ref j) := (hRef.1 j).1
  refine ⟨i, by rw [hSwij, hmp]; exact h1, by rw [hSwij, hmp]; exact h2, ?_⟩
  rw [hSwij, hmp, s33_p1p1Coord_eq hSame]
  have hSj := hSt j; have hSbi := hStB i
  have hqMid : q ∈ Metric.ball (q_c j) (r_mid j) := Metric.ball_subset_ball hSj.1.le hqSq
  have hqMod : q ∈ Metric.ball (q_c j) (r_mod j) := Metric.ball_subset_ball hSj.2.1.le hqMid
  have hStR_mod : H1ChosenStraighteningV1 R 0 j (q_c j 0, q_c j 1)
      (Metric.ball (q_c j) (r_mod j)) (rZ_mod j) (rTh_mod j) (phi_st j) (straight j) (iso j) (isoInv j) :=
    hC2a.2.1.1 hO hR hRef hOY hSj.2.2.2.2.2.2.2.1
      (fun _ hpt => (hBalls j).2 (hSj.2.2.2.2.2.2.1 (hSj.2.2.2.2.2.2.2.2.1 hpt)))
      (fun w hw => let hw' := hSj.2.2.2.2.2.2.2.2.2.1 w hw; ⟨hw'.1, (hBalls j).1 hw'.2⟩)
  have hStR_mid : H1ChosenStraighteningV1 R 0 j (q_c j 0, q_c j 1)
      (Metric.ball (q_c j) (r_mid j)) (rZ_mid j) (rTh_mid j) (phi_st j) (straight j) (iso j) (isoInv j) :=
    hC2a.2.1.2 hStR_mod Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (by
        have hqEq : (![(q_c j 0, q_c j 1).1, (q_c j 0, q_c j 1).2] : H3ModQ) = q_c j := by ext l; fin_cases l <;> rfl
        rw [hqEq]; exact Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg ((Metric.mem_ball.mp hqSq).trans hSj.1)))
      (Metric.ball_subset_ball hSj.2.1.le) hSj.2.2.1 hSj.2.2.2.1 hSj.2.2.2.2.1 hSj.2.2.2.2.2.1
  have hStRb : H1ChosenStraighteningV1 Rb 0 i (q_c_bar i 0, q_c_bar i 1)
      (Metric.ball (q_c_bar i) (r_mod_bar i)) (rZ_mod_bar i) (rTh_mod_bar i)
      (phi_st_bar i) (straight_bar i) (iso_bar i) (isoInv_bar i) :=
    hC2a.2.1.1 hOb hRb hRefB hOYb hSbi.2.1
      (fun _ hpt => (hBallsB i).2 (hSbi.1 (hSbi.2.2.1 hpt)))
      (fun w hw => let hw' := hSbi.2.2.2.2 w hw; ⟨hw'.1, (hBallsB i).1 hw'.2⟩)
  have hLam := hSj.2.2.2.2.2.2.2.2.2.2.2.2 q hqMod
  have hDom := hC2a.2.2.1 hR hRbar hRb hJrev hJrev0 (hVsrc i)
    (by simpa only [hSwij] using hDtgt i)
    (fun pt hpt => by simpa only [hSwij] using hPhase i pt (by rwa [hSwij]))
    (hcNe j) hStR_mid hStRb hSbi.2.2.2.1 hSj.2.2.2.2.2.2.2.2.2.2.1 hqMid
    (hSj.2.2.2.2.2.2.2.2.2.2.2.1 hqMid) hLam.1 (by simpa only [mul_one] using hLam.2)
  exact (hDom.2.2 1 one_ne_zero).1

/-- Assemble `IsRootedOpRealFamilyChartV1Projective` on one chart side (`Ω_fin` or `Ω_fin_bar`). -/
private lemma s33_mkChart
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω_fin Ω' Ω_ep : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
    (h_from : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
    (U_ov : Fin n → Fin n → Set F1PhasePt)
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym)
    (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (comp : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
    (q_c q_c_bar : Fin n → H3ModQ) (r_mod r_mid r_sq_ang r_mod_bar r_mid_bar : Fin n → ℝ)
    (rZ rTh : ℝ)
    (phi_st : Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (iso isoInv isoInv_bar : Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec)
    (τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (hΩo : IsOpen Ω_fin) (hSubEp : Ω_fin ⊆ Ω_ep) (hSub' : Ω_ep ⊆ Ω')
    (hΩF : Ω_fin ⊆ F.param) (hΩbarF : ∀ p ∈ Ω_fin, h4ConjParamV1 p ∈ F.param)
    (hSwap : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i)
    (hPaired : IsPairedCalibratedAffineRealFamilyV1 O Ω_fin ρ_base J_aff_orig J_aff_orig_bar)
    (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hCl0 : ∀ p ∈ Ω',
      let pbar := h4ConjParamV1 p; let O_p := O p.1 p.2; let Λ_p := L p.1 p.2
      let Rbar_p := conjOpTuple (R_bar pbar); let J_rev_p := conjCalibratedAffineHom (J_aff_bar pbar)
      IsIndependentOperatorObjectV2 Λ_p (R p) ∧ IsIndependentOperatorObjectV2 Λ_p Rbar_p ∧
      IsOpFiniteRefinementV2 O_p (R p) ref ∧ IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
      (h_to p).base = id ∧ (h_from p).base = id ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O_p) (opToCalibratedAffine (R p)) (h_to p) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine O_p) (h_from p) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine O_p) (opToCalibratedAffine O_p)
        (h4CompAffHom (opToCalibratedAffine (R p)) (h_to p) (h_from p)) (idCalibratedAffineHom (opToCalibratedAffine O_p)) ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (R p))
        (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (h_to p)) (idCalibratedAffineHom (opToCalibratedAffine (R p))) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine Rbar_p) (J_aff p) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Rbar_p) (opToCalibratedAffine (R p)) J_rev_p ∧
      J_rev_p.base 0 = 0 ∧
      (fun x : MPt => J_rev_p.base ((J_aff p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      (fun x : MPt => (J_aff p).base (J_rev_p.base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
      CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine Rbar_p) (J_aff p)
        (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O pbar.1 pbar.2)))
          (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (J_aff_orig p)) (conjCalibratedAffineHom (h_to_bar pbar))))
    (hUtgt : ∀ i : Fin n, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧
      ∀ p ∈ Ω', U_tgt i ⊆ opCompDtgt (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i (chartSwap i))
    (hUsq : ∀ j : Fin n, IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ U_sq j ⊆ f1ConicSector ∧ U_sq j ⊆ U_tgt (chartSwapBar j) ∧
      ∀ p ∈ Ω', U_sq j ⊆ opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j)
    (hB1 : ∀ p ∈ Ω', ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∃ j : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
      let q := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t
      q ∈ U_sq j ∧ q ∈ U_tgt (chartSwapBar j) ∧
      opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) (chartSwapBar j) j q ∈
        f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j))
    (hUov : ∀ i₁ i₂ : Fin n, IsOpen (U_ov i₁ i₂) ∧ f1IsConic (U_ov i₁ i₂) ∧ U_ov i₁ i₂ ⊆ f1ConicSector ∧
      ∀ p ∈ Ω', U_ov i₁ i₂ ⊆ opCompDov (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i₁ i₂ (chartSwap i₁) (chartSwap i₂))
    (hOvCov : ∀ p ∈ Ω', ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i₁ i₂ : Fin n,
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁) → AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₂) →
      let q := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁)) t
      q ∈ U_sq (chartSwap i₁) →
      f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂)) ((R p).cY (chartSwap i₁) (chartSwap i₂)) q ∈ U_sq (chartSwap i₂) →
      q ∈ U_ov i₁ i₂)
    (hJOpAn : ∀ i : Fin n,
      (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω' (U_tgt i) (fun p => JOp p i (f1ZCoordY c)) ∧
        f4FamilyIsAnalytic 1 Ω' (U_tgt i) (fun p => JOp p i (f1ZCoordP c))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' → IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (conjOpTuple (R_bar (h4ConjParamV1 p))).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
        (∀ p ∈ Ω'', Set.MapsTo (opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i (chartSwap i)) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => JOp p i (P p))))
    (hZOpAn : ∀ j : Fin n,
      (∀ c : Fin 3, f4FamilyIsAnalytic 0 Ω' (U_sq j) (fun p => f4CoordDiff (fun p P => JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZConj P)))) p c)) ∧
      f4FamilyIsAnalytic 0 Ω' (U_sq j) (fun p => ZOp p j) ∧
      f4FamilyIsAnalytic 0 Ω' (U_sq j) (fun p => f1ZAdjoint 0 (ZOp p j)) ∧
      (∀ p ∈ Ω', f1ZEqOn (U_sq j) (ZOp p j) (f1EulerInnerUnit (f4CoordDiff (fun p P => JOp p (chartSwapBar j) (f1ZConj (JOp_bar (h4ConjParamV1 p) j (f1ZConj P)))) p))))
    (hTOpAn : ∀ i₁ i₂ : Fin n, f4FamilyIsAnalytic 0 Ω' (U_ov i₁ i₂) (fun p => TOp p i₁ i₂) ∧
      f4FamilyIsAnalytic 0 Ω' (U_ov i₁ i₂) (fun p => f1ZAdjoint 0 (TOp p i₁ i₂)))
    (hCl3 : ∀ p ∈ Ω',
      let pbar := h4ConjParamV1 p
      let Rbar := conjOpTuple (R_bar pbar); let J_rev := conjCalibratedAffineHom (J_aff_bar pbar)
      let Dsq : Fin n → Set F1PhasePt := fun j => opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
      (∀ i : Fin n, f1IsSheafLocalOpMap (Rbar.UOp i) (opCompDtgt Rbar (R p) J_rev i (chartSwap i)) (JOp p i) (opCompPhaseMap Rbar J_rev i (chartSwap i)) ∧
        f1ZEqOn (Dsq (chartSwap i)) (JOp p i (f1ZConj (ZOp_bar pbar i))) (ZOp p (chartSwap i))) ∧
      (∀ j : Fin n, g5IsNormalizedUnitary (Dsq j) (ZOp p j) ∧
        ∀ V_src V_tgt : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ (R p).UOp j →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq j → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp p (chartSwapBar j) (f1ZConj (JOp_bar pbar j (f1ZConj P)))) (g5Ad (ZOp p j) m P)) ∧
      (∀ i₁ i₂ : Fin n, let Dov := opCompDov Rbar (R p) J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂)
        g5IsNormalizedUnitary Dov (TOp p i₁ i₂) ∧
        ∀ V_src V_tgt : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i₂ →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q => opCompPhaseMap Rbar J_rev i₂ (chartSwap i₂) (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂)) ((R p).cY (chartSwap i₁) (chartSwap i₂)) q)) V_tgt V_src →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_tgt (JOp p i₁ (Rbar.phiOp i₁ i₂ P)) (g5Ad (TOp p i₁ i₂) m ((R p).phiOp (chartSwap i₁) (chartSwap i₂) (JOp p i₂ P)))) ∧
      (∀ i₁ i₂ i₃ : Fin n, let D3 := opCompD3 Rbar (R p) J_rev i₁ i₂ i₃ (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)
        f1ZEqOn D3 (f1ZProd 0 0 (f1ZProd 0 0 (TOp p i₁ i₂) ((R p).phiOp (chartSwap i₁) (chartSwap i₂) (TOp p i₂ i₃))) ((R p).COp (chartSwap i₁) (chartSwap i₂) (chartSwap i₃)))
          (f1ZProd 0 0 (JOp p i₁ (Rbar.COp i₁ i₂ i₃)) (TOp p i₁ i₃))))
    (hCl4_std :
      (∀ j : Fin n,
        let Vm := Metric.ball (q_c j) (r_mod j); let Vmi := Metric.ball (q_c j) (r_mid j); let Vsq := Metric.ball (q_c j) (r_sq_ang j)
        IsOpen Vm ∧ IsPreconnected Vm ∧ IsOpen Vmi ∧ Vmi ⊆ Vm ∧ IsOpen Vsq ∧ Vsq ⊆ Vmi ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st j x.1 x.2) (Ω_fin ×ˢ h3Tube Vm rZ rTh) ∧
        (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω_fin, V_src ⊆ (R p).UOp j) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube Vm rZ rTh →
          (∀ p ∈ Ω_fin, Set.MapsTo (phi_st j p) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω_fin V_src P → f4FamilyIsAnalytic m Ω_fin V_tgt (fun p => straight j p (P p))) ∧
        (∀ p ∈ Ω_fin, H1ChosenStraighteningV1 (R p) 0 j (q_c j 0, q_c j 1) Vm rZ rTh (phi_st j p) (straight j p) (iso j p) (isoInv j p) ∧
          h1SymbolCone Vsq ⊆ opPairedRealDmodSqV1 (R p) (R_bar (h4ConjParamV1 p)) (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec), h4JointModuleFamilyV1 Ω_fin Vm d w →
          h4JointModuleFamilyV1 Ω_fin Vsq d (fun p => τ_J p (chartSwapBar j) (opModSecConj (τ_J_bar (h4ConjParamV1 p) j (opModSecConj (w p))))) ∧
          h4JointModuleFamilyV1 Ω_fin Vsq d (fun p => opStdModAct 0 d (straight j p (ZOp p j)) (w p)) ∧
          ∀ p ∈ Ω_fin, opModEqOn (h1SymbolCone Vsq)
            (τ_J p (chartSwapBar j) (opModSecConj (τ_J_bar (h4ConjParamV1 p) j (opModSecConj (w p)))))
            (opStdModAct 0 d (straight j p (ZOp p j)) (w p)))) ∧
      (∀ p ∈ Ω_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (j : Fin n) (q : H3ModQ),
        P1P1Same ab1 ab2 z ((R p).modPatch j).1 ((R p).modPatch j).2 (q 0, q 1) ∧ q ∈ Metric.ball (q_c j) (r_sq_ang j)) ∧
      (∀ i : Fin n,
        let Vmb := Metric.ball (q_c_bar i) (r_mod_bar i); let Vmib := Metric.ball (q_c_bar i) (r_mid_bar i)
        let Vmi := Metric.ball (q_c (chartSwap i)) (r_mid (chartSwap i)); let Vsq := Metric.ball (q_c (chartSwap i)) (r_sq_ang (chartSwap i))
        (∀ p ∈ Ω_fin,
          (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33ConjAng q ∈ Vmb}) v →
            opModEqOn (h1SymbolCone Vmi) (iso (chartSwap i) p (jMod p i (opModSecConj (isoInv_bar i (h4ConjParamV1 p) (opModSecConj v))))) (τ_J p i v)) ∧
          (∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d (h1SymbolCone {q : H3ModQ | s33ConjAng q ∈ Vmib}) v →
            opModEqOn (h1SymbolCone Vsq) (iso (chartSwap i) p (jMod p i (opModSecConj (isoInv_bar i (h4ConjParamV1 p) (opModSecConj v))))) (τ_J p i v))) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 Ω_fin {q : H3ModQ | s33ConjAng q ∈ Vmb} d w → h4JointModuleFamilyV1 Ω_fin Vmi d (fun p => τ_J p i (w p))) ∧
        (∀ (d : ℤ) (w : H1PassiveParameterV1 k → OpModSec),
          h4JointModuleFamilyV1 Ω_fin {q : H3ModQ | s33ConjAng q ∈ Vmib} d w → h4JointModuleFamilyV1 Ω_fin Vsq d (fun p => τ_J p i (w p)))))
    (hCl4_intr : ∀ p ∈ Ω_ep,
      let pbar := h4ConjParamV1 p
      let Rbar := conjOpTuple (R_bar pbar); let J_rev := conjCalibratedAffineHom (J_aff_bar pbar)
      let DmodSq : Fin n → Set ((ℂ × ℂ) × ℂ) := fun j => opPairedRealDmodSqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
      (∀ i : Fin n,
        (∀ W_src W_tgt, OpCompModPair Rbar (R p) J_rev i (chartSwap i) W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod p i m1) (jMod p i m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 → opModEqOn W_tgt (jMod p i (opModAdd m1 m2)) (opModAdd (jMod p i m1) (jMod p i m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_src v → opModEqOn W_tgt (jMod p i (opModSmul c v)) (opModSmul c (jMod p i v))) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod p i v))) ∧
        (∀ U_src U_tgt W_src W_tgt, OpCompModPair Rbar (R p) J_rev i (chartSwap i) W_src W_tgt →
          OpModDomLiftsInto Rbar 0 i U_src W_src → OpModDomLiftsInto (R p) 0 (chartSwap i) U_tgt W_tgt →
          U_tgt ⊆ opCompDtgt Rbar (R p) J_rev i (chartSwap i) → Set.MapsTo (opCompPhaseMap Rbar J_rev i (chartSwap i)) U_tgt U_src →
          ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
            opModEqOn W_tgt (jMod p i (Rbar.modAct 0 i P v)) ((R p).modAct 0 (chartSwap i) (JOp p i P) (jMod p i v)))) ∧
      (∀ j : Fin n, ∀ W_sq, IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
        W_sq ⊆ DmodSq j → ∀ d v, opModIsAnalytic d W_sq v →
          opModEqOn W_sq (jMod p (chartSwapBar j) (opModSecConj (jMod_bar pbar j (opModSecConj v)))) ((R p).modAct 0 j (ZOp p j) v)) ∧
      (∀ i₁ i₂ W_src W_ov,
        IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
        W_src ⊆ opCompModDsrcV2 Rbar (R p) J_rev i₂ (chartSwap i₂) ∩ opModDomOv Rbar 0 i₂ i₁ →
        IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
        W_ov ⊆ opCompModDovV2 Rbar (R p) J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂) →
        (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
          AtlasMapsTo Rbar.OY Rbar.phiY (R p).OY (R p).phiY J_rev.Vsrc J_rev.f
            (Rbar.Q 0 (Rbar.modPatch i₁).1 (Rbar.modPatch i₁).2 q1) ((R p).Q 0 ((R p).modPatch (chartSwap i₁)).1 ((R p).modPatch (chartSwap i₁)).2 pt'.1) →
          (p1p1Coord (Rbar.modPatch i₁) (Rbar.modPatch i₂) q1, pt'.2) ∈ W_src) →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_ov (jMod p i₁ (Rbar.tauMod 0 i₁ i₂ v)) ((R p).modAct 0 (chartSwap i₁) (TOp p i₁ i₂) ((R p).tauMod 0 (chartSwap i₁) (chartSwap i₂) (jMod p i₂ v)))))
    (hCl5 : ∀ p ∈ Ω_ep,
      let pbar := h4ConjParamV1 p
      let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 c
      let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (conjOpTuple (R_bar pbar)).modDom 0 c
      ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
        (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
        (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
        letI := fγ; letI := fγBar
        ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p) (fun _ : MPt => (conjCalibratedAffineHom (J_aff_bar pbar)).base 0) keepP)
          (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple (R_bar pbar)) (fun _ : MPt => (0 : MPt)) keepPBar)
          (old_p : γ → α) (oldBar_p : γBar → α),
          h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
          h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
          h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
          (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
          h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
          (∀ (c : γ) (s : MPt) (q : H3ModQ), (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
          (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
            (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧ (0 : MPt) ∈ Cbar_p.X c ∧
            Cbar_p.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
          (∀ (c : γBar) (q : H3ModQ), (Cbar_p.line c).frame.line (0, q) 1 = star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
          (∀ (c : γBar) (s : MPt) (v : OpModSec), Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
          (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ) (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
            (v : H1RootGermRepV1 (conjOpTuple (R_bar pbar)) 0 (Cbar_p.index c) pt), v.W ⊆ h1SymbolCone (Cbar_p.V c) →
            h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
              star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val)) (conjAngular pt.1) (star pt.2))) ∧
          (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I → C_p.flat s I z = f₁ (p, (0 : MPt)) I z) ∧
          (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I → Cbar_p.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
          (comp p).affHom = conjCalibratedAffineHom (J_aff_bar pbar) ∧ (comp p).spin = 1 ∧
          (∀ i : Fin n, (comp p).kOp i (chartSwap i) = JOp p i ∧ (comp p).FMod i (chartSwap i) = jMod p i) ∧
          (∀ i₁ i₂ : Fin n, (comp p).TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp p i₁ i₂) ∧
          (∀ h_eq : (comp p).affHom.base 0 = (conjCalibratedAffineHom (J_aff_bar pbar)).base 0,
            let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p) (fun _ : MPt => (comp p).affHom.base 0) keepP :=
              Eq.rec (motive := fun x0 _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p) (fun _ : MPt => x0) keepP) C_p h_eq.symm
            IsRootedOpPhysicalComparisonV1 (conjOpTuple (R_bar pbar)) (R p) 1 (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (comp p) Cbar_p C_comp) ∧
          (h4ConjParamV1 p = p →
           ∀ (h_R : R_bar (h4ConjParamV1 p) = R p) (h_J : J_aff_bar (h4ConjParamV1 p) = J_aff p),
            chartSwapBar = chartSwap → JOp_bar p = JOp p → ZOp_bar p = ZOp p → jMod_bar p = jMod p →
            let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple (R p)) (fun _ : MPt => (0 : MPt))
                (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (R p)).modDom 0 c) :=
              Eq.rec (motive := fun T _ => H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T) (fun _ : MPt => (0 : MPt))
                (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c)) Cbar_p h_R
            let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p) (fun _ : MPt => (conjCalibratedAffineHom (J_aff p)).base 0) keepP :=
              Eq.rec (motive := fun H _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p) (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP) C_p h_J
            IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p) (jMod p) Cbar_r C_r ∧
            ∀ s : ℂ, s ≠ 1 → ¬ IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p) (fun i v => opModSmul s (jMod p i v)) Cbar_r C_r)) :
    IsRootedOpRealFamilyChartV1Projective F f₁ Ω_fin ρ_base n ref refBar chartSwap chartSwapBar R R_bar
      h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar
      jMod jMod_bar comp (fun j => Metric.ball (q_c j) (r_mod j)) (fun i => Metric.ball (q_c_bar i) (r_mod_bar i))
      (fun j => Metric.ball (q_c j) (r_mid j)) (fun i => Metric.ball (q_c_bar i) (r_mid_bar i))
      (fun j => Metric.ball (q_c j) (r_sq_ang j)) (fun j => (q_c j 0, q_c j 1)) rZ rTh
      (fun p j => phi_st j p) (fun p j => straight j p) (fun p j => iso j p)
      (fun p j => isoInv j p) (fun p i => isoInv_bar i p) τ_J τ_J_bar := by
  have hSub : Ω_fin ⊆ Ω' := hSubEp.trans hSub'
  exact ⟨hΩo, hΩF, hΩbarF, hSwap, hPaired, hrZ, hrTh, fun p hp => hCl0 p (hSub hp),
    fun i => let h := hUtgt i; ⟨h.1, h.2.1, h.2.2.1, fun p hp => h.2.2.2 p (hSub hp)⟩,
    fun j => let h := hUsq j; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => h.2.2.2.2 p (hSub hp)⟩,
    fun p hp => hB1 p (hSub hp),
    fun i₁ i₂ => let h := hUov i₁ i₂; ⟨h.1, h.2.1, h.2.2.1, fun p hp => h.2.2.2 p (hSub hp)⟩,
    fun p hp => hOvCov p (hSub hp),
    fun i => ⟨fun c => ⟨s33_f4_mono hΩo hSub ((hJOpAn i).1 c).1, s33_f4_mono hΩo hSub ((hJOpAn i).1 c).2⟩,
      fun V_src V_tgt m P => (hJOpAn i).2 Ω_fin V_src V_tgt m P hΩo hSub⟩,
    fun j => ⟨fun c => s33_f4_mono hΩo hSub ((hZOpAn j).1 c), s33_f4_mono hΩo hSub (hZOpAn j).2.1,
      s33_f4_mono hΩo hSub (hZOpAn j).2.2.1, fun p hp => (hZOpAn j).2.2.2 p (hSub hp)⟩,
    fun i₁ i₂ => ⟨s33_f4_mono hΩo hSub (hTOpAn i₁ i₂).1, s33_f4_mono hΩo hSub (hTOpAn i₁ i₂).2⟩,
    fun p hp => hCl3 p (hSub hp),
    hCl4_std.1, hCl4_std.2.1, hCl4_std.2.2,
    fun p hp => hCl4_intr p (hSubEp hp),
    fun p hp => hCl5 p (hSubEp hp)⟩

private lemma s33_hide {P : Prop} (h : ∀ G : Prop, (P → G) → G) : P := h P id

private lemma s33_and4 {A1 A2 A3 A4 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4)
    (k : A1 → A2 → A3 → A4 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2
private lemma s33_and7 {A1 A2 A3 A4 A5 A6 A7 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2
private lemma s33_and9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
private lemma s33_and10 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2
private lemma s33_and12 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2
private lemma s33_and14 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma s33_and18 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ A17 ∧ A18)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma s33_and19 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → A19 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma s33_and20 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → A19 → A20 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma s33_and23 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20 ∧ A21 ∧ A22 ∧ A23)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → A19 → A20 → A21 → A22 → A23 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma s33_and29 {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16 A17 A18 A19 A20 A21 A22 A23 A24 A25 A26 A27 A28 A29 G : Prop} (h : A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ A6 ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧ A12 ∧ A13 ∧ A14 ∧ A15 ∧ A16 ∧ A17 ∧ A18 ∧ A19 ∧ A20 ∧ A21 ∧ A22 ∧ A23 ∧ A24 ∧ A25 ∧ A26 ∧ A27 ∧ A28 ∧ A29)
    (k : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → A10 → A11 → A12 → A13 → A14 → A15 → A16 → A17 → A18 → A19 → A20 → A21 → A22 → A23 → A24 → A25 → A26 → A27 → A28 → A29 → G) : G :=
  k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private lemma s33_ex4 {α1 α2 α3 α4 : Sort*} {P : α1 → α2 → α3 → α4 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4, P a1 a2 a3 a4) (k : ∀ a1 a2 a3 a4, P a1 a2 a3 a4 → G) : G := by
  obtain ⟨a1, a2, a3, a4, h⟩ := h; exact k a1 a2 a3 a4 h
private lemma s33_ex5 {α1 α2 α3 α4 α5 : Sort*} {P : α1 → α2 → α3 → α4 → α5 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5, P a1 a2 a3 a4 a5) (k : ∀ a1 a2 a3 a4 a5, P a1 a2 a3 a4 a5 → G) : G := by
  obtain ⟨a1, a2, a3, a4, a5, h⟩ := h; exact k a1 a2 a3 a4 a5 h
private lemma s33_ex19 {α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 α12 α13 α14 α15 α16 α17 α18 α19 : Sort*} {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → α9 → α10 → α11 → α12 → α13 → α14 → α15 → α16 → α17 → α18 → α19 → Prop} {G : Prop}
    (h : ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19, P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19) (k : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19, P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 → G) : G := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, h⟩ := h; exact k a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 h
private lemma s33_exI50 {α1 α2 α3 α4 α5 α6 α7 α8 α9 α10 α11 α12 α13 α14 α15 α16 α17 α18 α19 α20 α21 α22 α23 α24 α25 α26 α27 α28 α29 α30 α31 α32 α33 α34 α35 α36 α37 α38 α39 α40 α41 α42 α43 α44 α45 α46 α47 α48 α49 α50 : Sort*}
    {P : α1 → α2 → α3 → α4 → α5 → α6 → α7 → α8 → α9 → α10 → α11 → α12 → α13 → α14 → α15 → α16 → α17 → α18 → α19 → α20 → α21 → α22 → α23 → α24 → α25 → α26 → α27 → α28 → α29 → α30 → α31 → α32 → α33 → α34 → α35 → α36 → α37 → α38 → α39 → α40 → α41 → α42 → α43 → α44 → α45 → α46 → α47 → α48 → α49 → α50 → Prop}
    (a1 : α1) (a2 : α2) (a3 : α3) (a4 : α4) (a5 : α5) (a6 : α6) (a7 : α7) (a8 : α8) (a9 : α9) (a10 : α10) (a11 : α11) (a12 : α12) (a13 : α13) (a14 : α14) (a15 : α15) (a16 : α16) (a17 : α17) (a18 : α18) (a19 : α19) (a20 : α20) (a21 : α21) (a22 : α22) (a23 : α23) (a24 : α24) (a25 : α25) (a26 : α26) (a27 : α27) (a28 : α28) (a29 : α29) (a30 : α30) (a31 : α31) (a32 : α32) (a33 : α33) (a34 : α34) (a35 : α35) (a36 : α36) (a37 : α37) (a38 : α38) (a39 : α39) (a40 : α40) (a41 : α41) (a42 : α42) (a43 : α43) (a44 : α44) (a45 : α45) (a46 : α46) (a47 : α47) (a48 : α48) (a49 : α49) (a50 : α50)
    (h : P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50) : ∃ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50, P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, h⟩
private lemma s33_exd10 {α1 : Sort*} {α2 : (a1 : α1) → Sort*} {α3 : (a1 : α1) → (a2 : α2 a1) → Sort*} {α4 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → Sort*} {α5 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → Sort*} {α6 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → Sort*} {α7 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → Sort*} {α8 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → Sort*} {α9 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → (a8 : α8 a1 a2 a3 a4 a5 a6 a7) → Sort*} {α10 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → (a8 : α8 a1 a2 a3 a4 a5 a6 a7) → (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) → Sort*}
    {P : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → (a8 : α8 a1 a2 a3 a4 a5 a6 a7) → (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) → (a10 : α10 a1 a2 a3 a4 a5 a6 a7 a8 a9) → Prop} {G : Prop}
    (h : ∃ (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3) (a5 : α5 a1 a2 a3 a4) (a6 : α6 a1 a2 a3 a4 a5) (a7 : α7 a1 a2 a3 a4 a5 a6) (a8 : α8 a1 a2 a3 a4 a5 a6 a7) (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) (a10 : α10 a1 a2 a3 a4 a5 a6 a7 a8 a9), P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) (k : ∀ (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3) (a5 : α5 a1 a2 a3 a4) (a6 : α6 a1 a2 a3 a4 a5) (a7 : α7 a1 a2 a3 a4 a5 a6) (a8 : α8 a1 a2 a3 a4 a5 a6 a7) (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) (a10 : α10 a1 a2 a3 a4 a5 a6 a7 a8 a9), P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 → G) : G := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h⟩ := h; exact k a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 h
private lemma s33_exdI10 {α1 : Sort*} {α2 : (a1 : α1) → Sort*} {α3 : (a1 : α1) → (a2 : α2 a1) → Sort*} {α4 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → Sort*} {α5 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → Sort*} {α6 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → Sort*} {α7 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → Sort*} {α8 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → Sort*} {α9 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → (a8 : α8 a1 a2 a3 a4 a5 a6 a7) → Sort*} {α10 : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → (a8 : α8 a1 a2 a3 a4 a5 a6 a7) → (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) → Sort*}
    {P : (a1 : α1) → (a2 : α2 a1) → (a3 : α3 a1 a2) → (a4 : α4 a1 a2 a3) → (a5 : α5 a1 a2 a3 a4) → (a6 : α6 a1 a2 a3 a4 a5) → (a7 : α7 a1 a2 a3 a4 a5 a6) → (a8 : α8 a1 a2 a3 a4 a5 a6 a7) → (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) → (a10 : α10 a1 a2 a3 a4 a5 a6 a7 a8 a9) → Prop}
    (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3) (a5 : α5 a1 a2 a3 a4) (a6 : α6 a1 a2 a3 a4 a5) (a7 : α7 a1 a2 a3 a4 a5 a6) (a8 : α8 a1 a2 a3 a4 a5 a6 a7) (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) (a10 : α10 a1 a2 a3 a4 a5 a6 a7 a8 a9) (h : P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) : ∃ (a1 : α1) (a2 : α2 a1) (a3 : α3 a1 a2) (a4 : α4 a1 a2 a3) (a5 : α5 a1 a2 a3 a4) (a6 : α6 a1 a2 a3 a4 a5) (a7 : α7 a1 a2 a3 a4 a5 a6) (a8 : α8 a1 a2 a3 a4 a5 a6 a7) (a9 : α9 a1 a2 a3 a4 a5 a6 a7 a8) (a10 : α10 a1 a2 a3 a4 a5 a6 a7 a8 a9), P a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 :=
  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h⟩

set_option maxHeartbeats 800000 in
/-- Final solution theorem for S3 Helper S3.3x-D1 (`T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1`). -/
theorem S_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1_v1
    (hCov : T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1)
    (hRef : T_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1)
    (hTZ : T_h_4c2d_lorentz_family_ref_to_top_zop_v1_projective_v1)
    (hJMod : T_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1)
    (hTau : T_h_4c2d_lorentz_family_chart_tau_j_and_sq_restrict_v1_projective_v1)
    (hC2a : T_h_4c2d_lorentz_family_straight_transfer_and_dom_v1)
    (hC : T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1) :
    T_h_4c2d_lorentz_family_framed_module_restrict_eps_caps_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F f₁ Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ ε
    g₁ e₁ S₁ Ωbar_m p₀bar hF1 hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hLam hPaired hPairedBar Ω_g r_g W_g hCapOpen
    _ hCapKeep hCapB2 hε
  apply s33_hide; intro G hG
  -- Step 1: Finite paired straightened sky cover (`s3-3b2b1b`)
  obtain ⟨Ω_c, n, W_cov, hCovAll⟩ :=
    hCov F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ ε hΩsub hΩbar_sub hp₀ hp₀_core hp₀bar_core hPaired hPairedBar Ω_g r_g W_g hCapOpen hCapKeep hCapB2 hε
  refine s33_and19 hCovAll (fun hΩco hp₀_c hΩc_sub hn_pos hΩc_sc hCov_sc hSwap hRad hRadB
      hCell hCellB hSky hSkyB hHit hHitB hOOp hOOpB hSt hStBE => ?_)
  obtain ⟨hStB, hEpsF, hEpsB⟩ := hStBE
  let G1 := W_cov.1; let G2 := W_cov.2.1; let G3 := W_cov.2.2.1; let G4 := W_cov.2.2.2.1; let G5 := W_cov.2.2.2.2.1; let G6 := W_cov.2.2.2.2.2
  let ref := G1.1; let refBar := G1.2.1; let chartSwap := G1.2.2.1; let chartSwapBar := G1.2.2.2.1; let y_c := G1.2.2.2.2.1; let u_c := G1.2.2.2.2.2.1
  let r_0 := G1.2.2.2.2.2.2.1; let r_0_bar := G1.2.2.2.2.2.2.2.1; let r_tgt := G1.2.2.2.2.2.2.2.2.1; let r_tgt_bar := G1.2.2.2.2.2.2.2.2.2.1; let r_ov := G1.2.2.2.2.2.2.2.2.2.2.1; let r_ov_bar := G1.2.2.2.2.2.2.2.2.2.2.2.1
  let r_ov2 := G1.2.2.2.2.2.2.2.2.2.2.2.2.1; let r_ov2_bar := G1.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let r_sq := G1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let r_sq_bar := G1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let Φ := G2.1; let Φ_bar := G2.2.1; let c := G2.2.2.1; let c_bar := G2.2.2.2.1; let U_src_q := G2.2.2.2.2.1; let U_tgt_q := G2.2.2.2.2.2.1
  let U_rev_q := G2.2.2.2.2.2.2.1; let U_inv_q := G2.2.2.2.2.2.2.2.1; let U_src_q_bar := G2.2.2.2.2.2.2.2.2.1; let U_tgt_q_bar := G2.2.2.2.2.2.2.2.2.2.1; let U_rev_q_bar := G2.2.2.2.2.2.2.2.2.2.2.1; let U_inv_q_bar := G2.2.2.2.2.2.2.2.2.2.2.2.1
  let kQ := G2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kQ_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let c_st := G3.1; let c_st_bar := G3.2.1; let q_c := G3.2.2.1; let q_c_bar := G3.2.2.2.1; let r_mod := G3.2.2.2.2.1; let r_mid := G3.2.2.2.2.2.1
  let r_sq_ang := G3.2.2.2.2.2.2.1; let r_mod_bar := G3.2.2.2.2.2.2.2.1; let r_mid_bar := G3.2.2.2.2.2.2.2.2.1; let r_sq_ang_bar := G3.2.2.2.2.2.2.2.2.2.1; let rZ_mod := G3.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod := G3.2.2.2.2.2.2.2.2.2.2.2.1
  let rZ_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let rZ_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let U_st_rev := G4.1; let U_st_rev_bar := G4.2.1; let phi_st_c := G4.2.2.1; let phiInv_st_c := G4.2.2.2.1; let phi_st_c_bar := G4.2.2.2.2.1; let phiInv_st_c_bar := G4.2.2.2.2.2.1
  let straight_c := G4.2.2.2.2.2.2.1; let straightInv_c := G4.2.2.2.2.2.2.2.1; let straight_c_bar := G4.2.2.2.2.2.2.2.2.1; let straightInv_c_bar := G4.2.2.2.2.2.2.2.2.2.1; let iso_c := G4.2.2.2.2.2.2.2.2.2.2.1; let isoInv_c := G4.2.2.2.2.2.2.2.2.2.2.2.1
  let iso_c_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.1; let isoInv_c_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.2
  let V_t1 := G5.1; let V_s1 := G5.2.1; let V_t1_bar := G5.2.2.1; let V_s1_bar := G5.2.2.2.1; let rZ_t1 := G5.2.2.2.2.1; let rTh_t1 := G5.2.2.2.2.2.1
  let rZ_s1 := G5.2.2.2.2.2.2.1; let rTh_s1 := G5.2.2.2.2.2.2.2.1; let rZ_t1_bar := G5.2.2.2.2.2.2.2.2.1; let rTh_t1_bar := G5.2.2.2.2.2.2.2.2.2.1; let rZ_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.1; let rTh_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.2
  let χ := G6.1; let χInv := G6.2.1; let χ_bar := G6.2.2.1; let χInv_bar := G6.2.2.2.1; let lam := G6.2.2.2.2.1; let J := G6.2.2.2.2.2.1
  let lam_bar := G6.2.2.2.2.2.2.1; let J_bar := G6.2.2.2.2.2.2.2.1; let A := G6.2.2.2.2.2.2.2.2.1; let AInv := G6.2.2.2.2.2.2.2.2.2.1; let A_bar := G6.2.2.2.2.2.2.2.2.2.2.1; let AInv_bar := G6.2.2.2.2.2.2.2.2.2.2.2
  -- Step 2: Exact paired operator refinement, fixed tubes, & `(JOp, JOpInv)` (`s3-3b2b2a`)
  refine s33_ex19 (hRef F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ Ω_c n ref refBar chartSwap chartSwapBar y_c u_c
      r_0 r_0_bar r_tgt r_tgt_bar r_ov r_ov_bar r_ov2 r_ov2_bar r_sq r_sq_bar Φ Φ_bar c c_bar
      U_src_q U_tgt_q U_rev_q U_inv_q U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar kQ kInv kQ_bar kInv_bar
      hΩsub hΩbar_sub hp₀ hLam hPaired hPairedBar hΩco hp₀_c hΩc_sub hn_pos hΩc_sc (fun h1 h2 => (hCov_sc h1 h2).1)
      hSwap hRad hRadB hCell hCellB
      (fun p hp ab1 ab2 z => let ⟨j, a1, a2, a3, a4, a5, a6, a7, _⟩ := hSky p hp ab1 ab2 z; ⟨j, a1, a2, a3, a4, a5, a6, a7⟩)
      (fun pb hpb ab1 ab2 z => let ⟨i, a1, a2, a3, a4, a5, a6, a7, _⟩ := hSkyB pb hpb ab1 ab2 z; ⟨i, a1, a2, a3, a4, a5, a6, a7⟩)
      hHit hHitB hOOp hOOpB)
    (fun Ω' R R_bar h_to h_to_bar h_from h_from_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar JOp JOpInv JOp_bar JOpInv_bar hRefAll => ?_)
  refine s33_and23 hRefAll (fun hΩ'o hp₀' hΩ'sub_c hΩ'_sc hRef_sc hRef0b hRef0c hRroot hRrootB
      hUtgt hUsq hB1 hUov hOvCov hUtgtB hUsqB hB1B hUovB hOvCovB hJOp hJOpB hLink hLinkB => ?_)
  have hΩ'sub : Ω' ⊆ Ω_m := hΩ'sub_c.trans hΩc_sub
  have hΩ'F : Ω' ⊆ F.param := hΩ'sub.trans hΩsub
  have hΩ'barF : h4ConjParamV1 ⁻¹' Ω' ⊆ F.param := (Set.preimage_mono hΩ'sub).trans hΩbar_sub
  -- Step 3: `(TOp, TOp_bar, ZOp, ZOp_bar)` & 1-parameter `f4ParamJet N` (`s3-3b2b2b`)
  refine s33_ex4 (hTZ F Ω' n ref refBar chartSwap chartSwapBar R R_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar JOp JOpInv JOp_bar JOpInv_bar
      hΩ'o hΩ'F hΩ'barF hSwap
      (fun p hp => by
        apply s33_hide; intro G_ hG_
        refine s33_and20 (hRef0b p hp) (fun h1 h2 h3 h4 h5 _ _ _ _ _ _ _ _ h14 _ _ _ _ h19 h20 => ?_)
        exact hG_ ⟨h1, h2, h3, h4, h5, h14, h19, h20⟩)
      (fun pb hpb => by
        apply s33_hide; intro G_ hG_
        refine s33_and20 (hRef0c pb hpb) (fun h1 h2 h3 h4 h5 _ _ _ _ _ _ _ _ h14 _ _ _ _ h19 h20 => ?_)
        exact hG_ ⟨h1, h2, h3, h4, h5, h14, h19, h20⟩)
      hUtgt hUsq hUov hUtgtB hUsqB hUovB
      (fun i => let h := hJOp i; ⟨fun p hp => let hp' := h.1 p hp; ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2.1, hp'.2.2.2.2.2.2.2⟩,
        h.2.1, h.2.2.1, h.2.2.2⟩)
      (fun i => let h := hJOpB i; ⟨fun pb hpb => let hp' := h.1 pb hpb; ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2.1, hp'.2.2.2.2.2.2.2⟩,
        h.2.1, h.2.2.1, h.2.2.2⟩))
    (fun TOp TOp_bar ZOp ZOp_bar hTZAll => ?_)
  refine s33_and7 hTZAll (fun hTZ_sc hZOpAn hTOpAn hZOpAnB hTOpAnB hCl3 hCl3B => ?_)
  -- Step 4: Intrinsic `(jMod, comp)`, full B3 root-atlas anchoring, & real-slice rigidity (`s3-3b2c1`)
  have hSkyModF : ∀ p ∈ Ω', ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      let σ := (R p).modPatch (chartSwap i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple (R_bar (h4ConjParamV1 p))) (R p)
        (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) 0 i (chartSwap i) := by
    intro p hp; let pbar := h4ConjParamV1 p
    have hpc : p ∈ Ω_c := hΩ'sub_c hp; have hpbc : pbar ∈ h4ConjParamV1 ⁻¹' Ω_c := by simpa [pbar, Set.mem_preimage, s33_conjParam_invol] using hpc
    have hpb' : pbar ∈ h4ConjParamV1 ⁻¹' Ω' := by simpa [pbar, Set.mem_preimage, s33_conjParam_invol] using hp
    refine s33_and20 (hRef0b p hp) (fun hR_p hRbar_p hRef_p _ _ _ _ _ _ _ _ _ _ hJrev_p hJrev0_p _ _ _ hDtgt_p _ => ?_)
    refine s33_and4 (hRef0c pbar hpb') (fun hRb_p _ hRefB_p _ => ?_)
    have hL := hLink p hp; have hLb := hLinkB pbar hpb'
    exact s33_sky_mod_tgt (phiInv_st_bar := fun i => phiInv_st_c_bar i pbar) hC2a hSwap (F.base.fibre p (F.param_subset (hΩ'F hp))) (F.base.fibre pbar (F.param_subset (hΩ'barF hpb')))
      hR_p hRbar_p hRb_p hRef_p hRefB_p hJrev_p hJrev0_p
      hL.1 hLb.1 (fun j => ⟨(hL.2.1 j).1, (hL.2.1 j).2.2.1⟩) (fun i => ⟨(hLb.2.1 i).1, (hLb.2.1 i).2.2.1⟩)
      (fun i => (hL.2.2.1 i).2.2.1) hDtgt_p (fun i => (hL.2.2.1 i).2.2.2)
      (fun j y hy => (((hCell j).2.1 p hpc).2.2.2.2 y ((hL.2.1 j).2.1 hy)).2.2.1)
      (fun j => by
        apply s33_hide; intro G_ hG_
        refine s33_and29 (hSt j) (fun _ _ hAng hRZ hRTh _ _ _ hUrevSub _ _ _ hStPt _ hVmSub _ _ _ _ _ _ _ _ _ _ _ _ hRawPt _ => ?_)
        refine s33_and10 (hStPt p hpc) (fun sf1 sf2 _ _ _ _ _ _ sf9 _ => ?_)
        refine s33_and7 (hRawPt p hpc) (fun sr1 sr2 _ _ _ sr6 _ => ?_)
        exact hG_ ⟨hAng.2.1, hAng.2.2.1, hRZ.1.trans_le hRZ.2.1, hRZ.2.2.1, hRTh.1.trans_le hRTh.2.1, hRTh.2.2.1,
          hUrevSub, sf1, sf2, sf9, sr1, sr2,
          fun q hq => let hq1 := sr6 q (hVmSub hq); ⟨hq1.2.2.1, hq1.2.2.2.2.2 1 one_ne_zero⟩⟩)
      (fun i => by
        apply s33_hide; intro G_ hG_
        refine s33_and14 (hStB i) (fun _ _ _ _ _ _ _ _ hUrevSub _ _ _ hStPt _ => ?_)
        refine s33_and10 (hStPt pbar hpbc) (fun sf1 sf2 _ _ sf5 _ _ _ sf9 _ => ?_)
        exact hG_ ⟨hUrevSub, sf1, sf2, sf5, sf9⟩)
      (fun ab1 ab2 z => let ⟨j, a1, a2, _, _, _, _, _, a8⟩ := hSky p hpc ab1 ab2 z; ⟨j, a1, a2, a8⟩)
  have hSkyModB : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω', ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      let σ := (R_bar pbar).modPatch (chartSwapBar i)
      (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
      (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (conjOpTuple (R (h4ConjParamV1 pbar))) (R_bar pbar)
        (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))) 0 i (chartSwapBar i) := by
    intro pbar hpb'; let p := h4ConjParamV1 pbar
    have hpbc : pbar ∈ h4ConjParamV1 ⁻¹' Ω_c := Set.preimage_mono hΩ'sub_c hpb'; have hpc : p ∈ Ω_c := hpbc
    have hp' : p ∈ Ω' := hpb'
    refine s33_and20 (hRef0c pbar hpb') (fun hRb_p hRbarb_p hRefB_p _ _ _ _ _ _ _ _ _ _ hJrevB_p hJrev0B_p _ _ _ hDtgtB_p _ => ?_)
    refine s33_and4 (hRef0b p hp') (fun hR_p _ hRef_p _ => ?_)
    have hLb := hLinkB pbar hpb'; have hL := hLink p hp'
    exact s33_sky_mod_tgt (phiInv_st_bar := fun j => phiInv_st_c j p) hC2a (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) (F.base.fibre pbar (F.param_subset (hΩ'barF hpb')))
      (F.base.fibre p (F.param_subset (hΩ'F hp'))) hRb_p hRbarb_p hR_p hRefB_p hRef_p hJrevB_p hJrev0B_p
      hLb.1 hL.1 (fun i => ⟨(hLb.2.1 i).1, (hLb.2.1 i).2.2.1⟩) (fun j => ⟨(hL.2.1 j).1, (hL.2.1 j).2.2.1⟩)
      (fun i => (hLb.2.2.1 i).2.2.1) hDtgtB_p (fun i => (hLb.2.2.1 i).2.2.2)
      (fun i u hu => (((hCellB i).2.1 pbar hpbc).2.2.2.2 u ((hLb.2.1 i).2.1 hu)).2.2.1)
      (fun i => by
        apply s33_hide; intro G_ hG_
        refine s33_and29 (hStB i) (fun _ _ hAng hRZ hRTh _ _ _ hUrevSub _ _ _ hStPt _ hVmSub _ _ _ _ _ _ _ _ _ _ _ _ hRawPt _ => ?_)
        refine s33_and10 (hStPt pbar hpbc) (fun sf1 sf2 _ _ _ _ _ _ sf9 _ => ?_)
        refine s33_and7 (hRawPt pbar hpbc) (fun sr1 sr2 _ _ _ sr6 _ => ?_)
        exact hG_ ⟨hAng.2.1, hAng.2.2.1, hRZ.1.trans_le hRZ.2.1, hRZ.2.2.1, hRTh.1.trans_le hRTh.2.1, hRTh.2.2.1,
          hUrevSub, sf1, sf2, sf9, sr1, sr2,
          fun q hq => let hq1 := sr6 q (hVmSub hq); ⟨hq1.2.2.1, hq1.2.2.2.2.2 1 one_ne_zero⟩⟩)
      (fun j => by
        apply s33_hide; intro G_ hG_
        refine s33_and14 (hSt j) (fun _ _ _ _ _ _ _ _ hUrevSub _ _ _ hStPt _ => ?_)
        refine s33_and10 (hStPt p hpc) (fun sf1 sf2 _ _ sf5 _ _ _ sf9 _ => ?_)
        exact hG_ ⟨hUrevSub, sf1, sf2, sf5, sf9⟩)
      (fun ab1 ab2 z => let ⟨i, a1, a2, _, _, _, _, _, a8⟩ := hSkyB pbar hpbc ab1 ab2 z; ⟨i, a1, a2, a8⟩)
  refine s33_ex5 (hJMod F f₁ Ω' p₀ n ref refBar chartSwap chartSwapBar R R_bar J_aff J_aff_bar JOp JOp_bar TOp TOp_bar ZOp ZOp_bar
      hF1 hΩ'o hp₀' hΩ'F hΩ'barF hp₀_core hp₀bar_core hΩ'_sc (fun p hp => hLam p (Or.inl (hΩ'sub hp))) hSwap
      (fun p hp => by
        apply s33_hide; intro G_ hG_
        refine s33_and20 (hRef0b p hp) (fun h1 h2 h3 _ _ _ _ _ _ _ _ _ h13 h14 h15 _ _ _ h19 _ => ?_)
        have hL := hLink p hp; have h3c := hCl3 p hp
        exact hG_ ⟨h1, h2, h3, h13, h14, h15, fun i => (hL.2.2.1 i).2.2.1, hL.2.2.2.1, h19, hL.2.2.2.2, hRroot p hp,
          h3c.1, h3c.2.1, h3c.2.2.1,
          fun ab1 ab2 z t ht => let ⟨j, hIn, hqSq, _, _⟩ := hB1 p hp ab1 ab2 z t ht; ⟨j, hIn, (hUsq j).2.2.2.2 p hp |>.1 hqSq⟩,
          hSkyModF p hp⟩)
      (fun pb hpb => by
        apply s33_hide; intro G_ hG_
        refine s33_and20 (hRef0c pb hpb) (fun h1 h2 h3 _ _ _ _ _ _ _ _ _ h13 h14 h15 _ _ _ h19 _ => ?_)
        have hLb := hLinkB pb hpb; have h3c := hCl3B pb hpb
        exact hG_ ⟨h1, h2, h3, h13, h14, h15, fun i => (hLb.2.2.1 i).2.2.1, hLb.2.2.2.1, h19, hLb.2.2.2.2, hRrootB pb hpb,
          h3c.1, h3c.2.1, h3c.2.2.1,
          fun ab1 ab2 z t ht => let ⟨j, hIn, hqSq, _, _⟩ := hB1B pb hpb ab1 ab2 z t ht; ⟨j, hIn, (hUsqB j).2.2.2.2 pb hpb |>.1 hqSq⟩,
          hSkyModB pb hpb⟩)
      (fun p hp _ hR_eq hJ_eq => by
        apply s33_hide; intro G_ hG_
        refine s33_and18 (hRef0b p hp) (fun _ _ _ _ _ _ _ _ _ _ _ _ h13 h14 _ h16 h17 _ => ?_)
        have hOpC : ∀ X : IndependentOperatorTuple (Fin n), opToCalibratedAffine (conjOpTuple X) = conjCalibratedAffineTuple (opToCalibratedAffine X) := fun _ => rfl
        exact hG_ ⟨by simpa only [hR_eq, hOpC] using h13, by simpa only [hR_eq, hJ_eq, hOpC] using h14,
          by simpa only [hJ_eq] using h16, by simpa only [hJ_eq] using h17⟩)
      (fun pb hpb _ hR_eq hJ_eq => by
        apply s33_hide; intro G_ hG_
        refine s33_and18 (hRef0c pb hpb) (fun _ _ _ _ _ _ _ _ _ _ _ _ h13 h14 _ h16 h17 _ => ?_)
        have hOpC : ∀ X : IndependentOperatorTuple (Fin n), opToCalibratedAffine (conjOpTuple X) = conjCalibratedAffineTuple (opToCalibratedAffine X) := fun _ => rfl
        exact hG_ ⟨by simpa only [hR_eq, hOpC] using h13, by simpa only [hR_eq, hJ_eq, hOpC] using h14,
          by simpa only [hJ_eq] using h16, by simpa only [hJ_eq] using h17⟩))
    (fun Ω_ep jMod jMod_bar comp comp_bar hJModAll => ?_)
  refine s33_and10 hJModAll (fun hΩep_o hp₀_ep hΩep_sub' hS1_ep hΩep_sc hJM_sc hIntrF hIntrB hCl5F hCl5B => ?_)
  -- Step 5: Uniform straightening on `(R, R_bar)`, normalized `(τ_J, τ_J_bar)`, & standardized real square (`s3-3b2c2`)
  have hΩep_c : Ω_ep ⊆ Ω_c := hΩep_sub'.trans hΩ'sub_c
  have hΩepbar_c : h4ConjParamV1 ⁻¹' Ω_ep ⊆ h4ConjParamV1 ⁻¹' Ω_c := Set.preimage_mono hΩep_c
  have hΩepbar_sub' : h4ConjParamV1 ⁻¹' Ω_ep ⊆ h4ConjParamV1 ⁻¹' Ω' := Set.preimage_mono hΩep_sub'
  refine s33_ex5 (hTau F Ω_ep p₀ n ref refBar chartSwap chartSwapBar y_c u_c r_0 r_0_bar r_tgt r_tgt_bar r_sq r_sq_bar
      Φ Φ_bar c c_bar R R_bar J_aff J_aff_bar
      (fun j => h2ConicTube (p9ToH2Pt (y_c j)) (r_sq j)) (fun i => h2ConicTube (p9ToH2Pt (u_c i)) (r_sq_bar i))
      JOp JOp_bar ZOp ZOp_bar jMod jMod_bar comp comp_bar
      c_st c_st_bar q_c q_c_bar r_mod r_mid r_sq_ang r_mod_bar r_mid_bar r_sq_ang_bar
      rZ_mod rTh_mod rZ_mid rTh_mid rZ_sq rTh_sq rZ_mod_bar rTh_mod_bar rZ_mid_bar rTh_mid_bar rZ_sq_bar rTh_sq_bar
      U_st_rev U_st_rev_bar phi_st_c phiInv_st_c phi_st_c_bar phiInv_st_c_bar
      straight_c straightInv_c straight_c_bar straightInv_c_bar iso_c isoInv_c iso_c_bar isoInv_c_bar
      V_t1 V_s1 V_t1_bar V_s1_bar rZ_t1 rTh_t1 rZ_s1 rTh_s1 rZ_t1_bar rTh_t1_bar rZ_s1_bar rTh_s1_bar
      χ χInv χ_bar χInv_bar lam J lam_bar J_bar A AInv A_bar AInv_bar
      hΩep_o hp₀_ep hn_pos
      (fun p hp => ⟨hΩ'F (hΩep_sub' hp), hΩ'barF (by simpa [Set.mem_preimage, s33_conjParam_invol] using hΩep_sub' hp),
        (hS1_ep p hp).1.1, (hS1_ep p hp).2.1⟩)
      hΩep_sc hSwap
      ⟨fun j => by
        apply s33_hide; intro G_ hG_
        have r := hRad j; have cl := hCell j
        refine s33_and29 (hSt j) (fun hIdx hXmp hAng hRZ hRTh hRBar hUrevO hUrevC hUrevSub
          hPhiAn hPhiInvAn hStFam hStPt hVt1O hVmSub hVs1O hVmbSub
          hrZt1 hrTht1 hrZs1 hrThs1 hΦstAn hΦstIAn hχAn hχInvAn hJAn hAGen hRawPt hψFam => ?_)
        have hJeq : ∀ p ∈ Ω_ep, JOp p (chartSwapBar j) = kQ j p := fun p hp => by
          have h := ((hLink p (hΩep_sub' hp)).2.2.1 (chartSwapBar j)).1
          dsimp only [chartSwap, chartSwapBar] at h ⊢; rwa [(hSwap j).1] at h
        exact hG_ ⟨r.1, by linarith [r.2.1, r.2.2.1, r.2.2.2.1], r.2.2.2.2, rfl,
          cl.1.mono (Set.prod_mono hΩep_c subset_rfl),
          fun p hp y hy => let hc := (cl.2.1 p (hΩep_c hp)).2.2.2.2 y hy; ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩,
          hIdx, fun p hp => (hXmp p (hΩep_c hp)).1, hAng, hRZ, hRTh, hRBar,
          hUrevO, hUrevC, hUrevSub,
          hPhiAn.mono (Set.prod_mono hΩep_c subset_rfl),
          hPhiInvAn.mono (Set.prod_mono hΩep_c subset_rfl),
          fun Ω'' V_src V_tgt m P h1 h2 => hStFam Ω'' V_src V_tgt m P h1 (h2.trans hΩep_c),
          fun p hp => by
            apply s33_hide; intro G2_ hG2_
            refine s33_and12 (hStPt p (hΩep_c hp)) (fun sf1 sf2 sf3 sf4 sf5 sf6 sf7 sf8 sf9 sf10 sf11 sf12 => ?_)
            exact hG2_ ⟨sf1, sf2, sf3, sf4, sf5, sf6, sf7, sf8, sf9, fun q hq => (sf10 q hq).1, sf11, sf12⟩,
          hVt1O, hVmSub, hVs1O, hVmbSub, hrZt1, hrTht1, hrZs1, hrThs1,
          hΦstAn.mono (Set.prod_mono hΩep_c subset_rfl),
          hΦstIAn.mono (Set.prod_mono hΩep_c subset_rfl),
          hχAn.mono (Set.prod_mono hΩep_c subset_rfl),
          hχInvAn.mono (Set.prod_mono hΩep_c subset_rfl),
          hJAn.mono (Set.prod_mono hΩep_c subset_rfl),
          ⟨fun p hp => hAGen.1 p (hΩep_c hp),
           fun r' => (hAGen.2.1 r').mono (Set.prod_mono hΩep_c subset_rfl),
           fun K W hKc hK hWc hW => hAGen.2.2 K W hKc (hK.trans hΩep_c) hWc hW⟩,
          ⟨fun p T => h4LinearBaseOp (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]])
             (f1ZConj (straight_c_bar (chartSwapBar j) (h4ConjParamV1 p) (f1ZConj (kInv j p (straightInv_c j p T))))),
           fun p hp => by simpa only [hJeq p hp] using hRawPt p (hΩep_c hp)⟩,
          fun Ω'' V1 V2 m P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
            s33_f4_congr (hψFam Ω'' V1 V2 m P h1 (h2.trans hΩep_c) h3 h4 h5 h6 h7 h8 h9 h10)
              (fun p hp => by dsimp only; rw [hJeq p (h2 hp)])⟩,
       fun p hp => by
        apply s33_hide; intro G_ hG_
        have hp' := hΩep_sub' hp; have hpc := hΩep_c hp
        have hpb' : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω' := by simpa [Set.mem_preimage, s33_conjParam_invol] using hp'
        refine s33_and20 (hRef0b p hp') (fun hR_p hRbar_p hRef_p _ _ _ _ _ _ _ _ _ _ hJrev_p hJrev0_p _ _ _ hDtgt_p hDsq_p => ?_)
        refine s33_and4 (hRef0c (h4ConjParamV1 p) hpb') (fun hRb_p _ hRefB_p _ => ?_)
        have hL := hLink p hp'; have h3 := hCl3 p hp'; have hIn := hIntrF p hp
        apply hG_; refine ⟨F.base.fibre p (F.param_subset (hΩ'F hp')), F.base.fibre (h4ConjParamV1 p) (F.param_subset (hΩ'barF hpb')),
          hR_p, hRbar_p, hRb_p, hRef_p, hRefB_p, hJrev_p, hJrev0_p, hL.1,
          fun j => let r := hRad j; ⟨(hL.2.1 j).1, (hL.2.1 j).2.1, (hL.2.1 j).2.2.1, (hL.2.1 j).2.2.2,
            by dsimp only; rw [hDsq_p j]; exact (s33_h2ConicTube_mono (by linarith [r.1, r.2.1, r.2.2.1, r.2.2.2.1])).trans (hL.2.1 j).2.2.1,
            ((h3.2.1 j).1).1⟩,
          fun i => ⟨(hL.2.2.1 i).2.2.1, hDtgt_p i, (hL.2.2.1 i).2.2.2, (h3.1 i).1, (hIn.1 i).1, (hIn.1 i).2⟩,
          fun j => ⟨hL.2.2.2.1 j, hIn.2.1 j⟩,
          fun ab1 ab2 z => let ⟨j, _, _, _, _, _, _, _, q, hSame, hq⟩ := hSky p hpc ab1 ab2 z
            ⟨j, q, by rw [(hRef_p.1 j).1]; exact hSame, hq⟩,
          ?_⟩
        apply s33_hide; intro G2_ hG2_
        refine s33_exd10 (hCl5F p hp) (fun K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p hA => ?_)
        refine s33_and20 hA (fun a1 a2 _ _ a5 a6 _ a8 _ _ a11 _ _ a14 _ a16 _ a18 _ _ => ?_)
        exact hG2_ (s33_exdI10 K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p
          ⟨a14, fun i => (a16 i).2, a1, a2, a5, a6, fun c => ⟨(a8 c).1, (a8 c).2.1, (a8 c).2.2.2⟩, a11, a18⟩)⟩
      ⟨fun i => by
        apply s33_hide; intro G_ hG_
        have r := hRadB i; have cl := hCellB i
        refine s33_and29 (hStB i) (fun hIdx hXmp hAng hRZ hRTh hRBar hUrevO hUrevC hUrevSub
          hPhiAn hPhiInvAn hStFam hStPt hVt1O hVmSub hVs1O hVmbSub
          hrZt1 hrTht1 hrZs1 hrThs1 hΦstAn hΦstIAn hχAn hχInvAn hJAn hAGen hRawPt hψFam => ?_)
        have hJeqB : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_ep, JOp_bar pb (chartSwap i) = kQ_bar i pb := fun pb hpb => by
          have h := ((hLinkB pb (hΩepbar_sub' hpb)).2.2.1 (chartSwap i)).1
          dsimp only [chartSwap, chartSwapBar] at h ⊢; rwa [(hSwap i).2] at h
        exact hG_ ⟨r.1, by linarith [r.2.1, r.2.2.1, r.2.2.2.1], r.2.2.2.2, rfl,
          cl.1.mono (Set.prod_mono hΩepbar_c subset_rfl),
          fun pb hpb u hu => let hc := (cl.2.1 pb (hΩepbar_c hpb)).2.2.2.2 u hu; ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩,
          hIdx, fun pb hpb => (hXmp pb (hΩepbar_c hpb)).1, hAng, hRZ, hRTh, hRBar,
          hUrevO, hUrevC, hUrevSub,
          hPhiAn.mono (Set.prod_mono hΩepbar_c subset_rfl),
          hPhiInvAn.mono (Set.prod_mono hΩepbar_c subset_rfl),
          fun Ω'' V_src V_tgt m P h1 h2 => hStFam Ω'' V_src V_tgt m P h1 (h2.trans hΩepbar_c),
          fun pb hpb => by
            apply s33_hide; intro G2_ hG2_
            refine s33_and12 (hStPt pb (hΩepbar_c hpb)) (fun sf1 sf2 sf3 sf4 sf5 sf6 sf7 sf8 sf9 sf10 sf11 sf12 => ?_)
            exact hG2_ ⟨sf1, sf2, sf3, sf4, sf5, sf6, sf7, sf8, sf9, fun q hq => (sf10 q hq).1, sf11, sf12⟩,
          hVt1O, hVmSub, hVs1O, hVmbSub, hrZt1, hrTht1, hrZs1, hrThs1,
          hΦstAn.mono (Set.prod_mono hΩepbar_c subset_rfl),
          hΦstIAn.mono (Set.prod_mono hΩepbar_c subset_rfl),
          hχAn.mono (Set.prod_mono hΩepbar_c subset_rfl),
          hχInvAn.mono (Set.prod_mono hΩepbar_c subset_rfl),
          hJAn.mono (Set.prod_mono hΩepbar_c subset_rfl),
          ⟨fun pb hpb => hAGen.1 pb (hΩepbar_c hpb),
           fun r' => (hAGen.2.1 r').mono (Set.prod_mono hΩepbar_c subset_rfl),
           fun K W hKc hK hWc hW => hAGen.2.2 K W hKc (hK.trans hΩepbar_c) hWc hW⟩,
          ⟨fun pb T => h4LinearBaseOp (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]])
             (f1ZConj (straight_c (chartSwap i) (h4ConjParamV1 pb) (f1ZConj (kInv_bar i pb (straightInv_c_bar i pb T))))),
           fun pb hpb => by simpa only [hJeqB pb hpb] using hRawPt pb (hΩepbar_c hpb)⟩,
          fun Ω'' V1 V2 m P h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
            s33_f4_congr (hψFam Ω'' V1 V2 m P h1 (h2.trans hΩepbar_c) h3 h4 h5 h6 h7 h8 h9 h10)
              (fun pb hpb => by dsimp only; rw [hJeqB pb (h2 hpb)])⟩,
       fun pb hpb => by
        apply s33_hide; intro G_ hG_
        have hpb' := hΩepbar_sub' hpb; have hpbc := hΩepbar_c hpb; have hp' : h4ConjParamV1 pb ∈ Ω' := hpb'
        refine s33_and20 (hRef0c pb hpb') (fun hRb_p hRbarb_p hRefB_p _ _ _ _ _ _ _ _ _ _ hJrevB_p hJrev0B_p _ _ _ hDtgtB_p hDsqB_p => ?_)
        refine s33_and4 (hRef0b (h4ConjParamV1 pb) hp') (fun hR_p _ hRef_p _ => ?_)
        have hLb := hLinkB pb hpb'; have h3 := hCl3B pb hpb'; have hIn := hIntrB pb hpb
        apply hG_; refine ⟨F.base.fibre pb (F.param_subset (hΩ'barF hpb')), F.base.fibre (h4ConjParamV1 pb) (F.param_subset (hΩ'F hp')),
          hRb_p, hRbarb_p, hR_p, hRefB_p, hRef_p, hJrevB_p, hJrev0B_p, hLb.1,
          fun i => let r := hRadB i; ⟨(hLb.2.1 i).1, (hLb.2.1 i).2.1, (hLb.2.1 i).2.2.1, (hLb.2.1 i).2.2.2,
            by dsimp only; rw [hDsqB_p i]; exact (s33_h2ConicTube_mono (by linarith [r.1, r.2.1, r.2.2.1, r.2.2.2.1])).trans (hLb.2.1 i).2.2.1,
            ((h3.2.1 i).1).1⟩,
          fun i => ⟨(hLb.2.2.1 i).2.2.1, hDtgtB_p i, (hLb.2.2.1 i).2.2.2, (h3.1 i).1, (hIn.1 i).1, (hIn.1 i).2⟩,
          fun j => ⟨hLb.2.2.2.1 j, hIn.2.1 j⟩,
          fun ab1 ab2 z => let ⟨i, _, _, _, _, _, _, _, q, hSame, hq⟩ := hSkyB pb hpbc ab1 ab2 z
            ⟨i, q, by rw [(hRefB_p.1 i).1]; exact hSame, hq⟩,
          ?_⟩
        apply s33_hide; intro G2_ hG2_
        refine s33_exd10 (hCl5B pb hpb) (fun K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p hA => ?_)
        refine s33_and20 hA (fun a1 a2 _ _ a5 a6 _ a8 _ _ a11 _ _ a14 _ a16 _ a18 _ _ => ?_)
        exact hG2_ (s33_exdI10 K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p
          ⟨a14, fun i => (a16 i).2, a1, a2, a5, a6, fun c => ⟨(a8 c).1, (a8 c).2.1, (a8 c).2.2.2⟩, a11, a18⟩)⟩)
    (fun Ω_fin rZ rTh τ_J τ_J_bar hTauAll => ?_)
  refine s33_and9 hTauAll (fun hΩfin_o hp₀_fin hΩfin_sub_ep hrZ hrTh hΩfin_sc hTau_sc hSideOutF hSideOutB => ?_)
  -- Step 6: Package final outputs (`exists` BEFORE `refine` to avoid OOM!)
  have hΩfin_sub' : Ω_fin ⊆ Ω' := hΩfin_sub_ep.trans hΩep_sub'
  have hΩfin_sub : Ω_fin ⊆ Ω_m := hΩfin_sub'.trans hΩ'sub
  have hΩfin_bar_o : IsOpen (h4ConjParamV1 ⁻¹' Ω_fin) :=
    hΩfin_o.preimage (((continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)).comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd))
  have hΩfin_bar_sub_ep : h4ConjParamV1 ⁻¹' Ω_fin ⊆ h4ConjParamV1 ⁻¹' Ω_ep := Set.preimage_mono hΩfin_sub_ep
  have hΩfin_bar_sub' : h4ConjParamV1 ⁻¹' Ω_fin ⊆ h4ConjParamV1 ⁻¹' Ω' := Set.preimage_mono hΩfin_sub'
  have hChartF := fun (Ω'' : Set (H1PassiveParameterV1 k)) (hO'' : IsOpen Ω'') (hSub'' : Ω'' ⊆ Ω_fin) =>
   s33_mkChart F f₁ Ω'' Ω' Ω_ep ρ_base n ref refBar chartSwap chartSwapBar R R_bar
    h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar U_tgt U_tgt_bar U_sq U_sq_bar U_ov
    JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp q_c q_c_bar r_mod r_mid r_sq_ang r_mod_bar r_mid_bar rZ rTh
    phi_st_c straight_c iso_c isoInv_c isoInv_c_bar τ_J τ_J_bar
    hO'' (hSub''.trans hΩfin_sub_ep) hΩep_sub' ((hSub''.trans hΩfin_sub).trans hΩsub)
    (fun p hp => hΩbar_sub (show h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω_m by rw [s33_conjParam_invol]; exact hΩfin_sub (hSub'' hp)))
    hSwap (s33_paired_aff_mono hO'' (hSub''.trans hΩfin_sub) hPaired) hrZ hrTh
    (fun p hp => by
      apply s33_hide; intro G_ hG_
      refine s33_and20 (hRef0b p hp) (fun h1 h2 h3 h4 _ _ h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 _ _ => ?_)
      exact hG_ ⟨h1, h2, h3, h4, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩)
    hUtgt (fun j => let h := hUsq j; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => (h.2.2.2.2 p hp).1⟩)
    hB1 (fun i₁ i₂ => let h := hUov i₁ i₂; ⟨h.1, h.2.1, h.2.2.1, fun p hp => (h.2.2.2.2.1 p hp).1⟩)
    hOvCov (fun i => ⟨(hJOp i).2.1, (hJOp i).2.2.1⟩)
    (fun j => let h := hZOpAn j; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hTOpAn hCl3 (hSideOutF Ω'' hO'' hSub'') hIntrF
    (fun p hp => by
      apply s33_hide; intro G_ hG_
      refine s33_exd10 (hCl5F p hp) (fun K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p hA => ?_)
      refine s33_and20 hA (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 => ?_)
      exact hG_ (s33_exdI10 K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a19, a20⟩))
  have hChartB := fun (Ω'' : Set (H1PassiveParameterV1 k)) (hO'' : IsOpen Ω'') (hSub'' : Ω'' ⊆ h4ConjParamV1 ⁻¹' Ω_fin) =>
   s33_mkChart F f₁ Ω'' (h4ConjParamV1 ⁻¹' Ω') (h4ConjParamV1 ⁻¹' Ω_ep)
    ρ_base n refBar ref chartSwapBar chartSwap R_bar R
    h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig J_aff_bar J_aff U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar
    JOp_bar JOp TOp_bar ZOp_bar ZOp jMod_bar jMod comp_bar q_c_bar q_c r_mod_bar r_mid_bar r_sq_ang_bar r_mod r_mid rZ rTh
    phi_st_c_bar straight_c_bar iso_c_bar isoInv_c_bar isoInv_c τ_J_bar τ_J
    hO'' (hSub''.trans hΩfin_bar_sub_ep) hΩepbar_sub' ((hSub''.trans (Set.preimage_mono hΩfin_sub)).trans hΩbar_sub)
    (fun pb hpb => hΩsub (hΩfin_sub (hSub'' hpb)))
    (fun i => ⟨(hSwap i).2, (hSwap i).1⟩) (s33_paired_aff_mono hO'' (hSub''.trans (Set.preimage_mono hΩfin_sub)) hPairedBar) hrZ hrTh
    (fun pb hpb => by
      apply s33_hide; intro G_ hG_
      refine s33_and20 (hRef0c pb hpb) (fun h1 h2 h3 h4 _ _ h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 _ _ => ?_)
      exact hG_ ⟨h1, h2, h3, h4, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩)
    hUtgtB (fun j => let h := hUsqB j; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun pb hpb => (h.2.2.2.2 pb hpb).1⟩)
    hB1B (fun i₁ i₂ => let h := hUovB i₁ i₂; ⟨h.1, h.2.1, h.2.2.1, fun pb hpb => (h.2.2.2.2.1 pb hpb).1⟩)
    hOvCovB (fun i => ⟨(hJOpB i).2.1, (hJOpB i).2.2.1⟩)
    (fun j => let h := hZOpAnB j; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hTOpAnB hCl3B (hSideOutB Ω'' hO'' hSub'') hIntrB
    (fun pb hpb => by
      apply s33_hide; intro G_ hG_
      refine s33_exd10 (hCl5B pb hpb) (fun K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p hA => ?_)
      refine s33_and20 hA (fun a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 _ a19 a20 => ?_)
      exact hG_ (s33_exdI10 K_ep K_epBar γ γBar fγ fγBar C_p Cbar_p old_p oldBar_p
        ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a19, a20⟩))
  have hB8F : ∀ p ∈ Ω_fin, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
      AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j, y) →
      y ∈ (R p).UY j → AtlasInChart (R p).OY ((R p).Q 0 ab1' ab2' z') j := by
    intro p hp ab1' ab2' z' j y hSame hy
    have h0 := hRef0b p (hΩfin_sub' hp); have hL := hLink p (hΩfin_sub' hp)
    exact (hC2a.1 (F.base.fibre p (F.param_subset (hΩ'F (hΩfin_sub' hp)))) h0.1 h0.2.2.1 hL.1 hSame.1
      (by rw [show atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j) = y from hSame.2]; exact hy)).1
  have hB8B : ∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_fin, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n) (y : P9Pt),
      AtlasSame (O pbar.1 pbar.2).OY (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1' ab2' z') (refBar j, y) →
      y ∈ (R_bar pbar).UY j → AtlasInChart (R_bar pbar).OY ((R_bar pbar).Q 0 ab1' ab2' z') j := by
    intro pb hpb ab1' ab2' z' j y hSame hy
    have h0 := hRef0c pb (hΩfin_bar_sub' hpb); have hLb := hLinkB pb (hΩfin_bar_sub' hpb)
    exact (hC2a.1 (F.base.fibre pb (F.param_subset (hΩ'barF (hΩfin_bar_sub' hpb)))) h0.1 h0.2.2.1 hLb.1 hSame.1
      (by rw [show atlasCoord (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (refBar j) = y from hSame.2]; exact hy)).1
  have hSC_all : h4ConjParamV1 p₀ = p₀ → J_aff_orig_bar = J_aff_orig →
      refBar = ref ∧ chartSwapBar = chartSwap ∧ R_bar = R ∧ h_to_bar = h_to ∧ h_from_bar = h_from ∧
      J_aff_bar = J_aff ∧ U_tgt_bar = U_tgt ∧ U_sq_bar = U_sq ∧ U_ov_bar = U_ov ∧
      JOp_bar = JOp ∧ JOpInv_bar = JOpInv ∧ TOp_bar = TOp ∧ ZOp_bar = ZOp ∧ jMod_bar = jMod ∧ comp_bar = comp ∧
      (fun i => Metric.ball (q_c_bar i) (r_mod_bar i)) = (fun j => Metric.ball (q_c j) (r_mod j)) ∧
      (fun i => Metric.ball (q_c_bar i) (r_mid_bar i)) = (fun j => Metric.ball (q_c j) (r_mid j)) ∧
      (fun i => Metric.ball (q_c_bar i) (r_sq_ang_bar i)) = (fun j => Metric.ball (q_c j) (r_sq_ang j)) ∧
      (fun i => (q_c_bar i 0, q_c_bar i 1)) = (fun j => (q_c j 0, q_c j 1)) ∧
      (fun p i => phi_st_c_bar i p) = (fun p j => phi_st_c j p) ∧
      (fun p i => straight_c_bar i p) = (fun p j => straight_c j p) ∧
      (fun p i => iso_c_bar i p) = (fun p j => iso_c j p) ∧
      (fun p i => isoInv_c_bar i p) = (fun p j => isoInv_c j p) ∧ τ_J_bar = τ_J := by
    intro h1 h2
    apply s33_hide; intro G_ hG_
    rcases hCov_sc h1 h2 with
      ⟨⟨href_eq, hsw_eq, _⟩,
       ⟨_, hqc_eq, hrmod_eq, hrmid_eq, hrsqa_eq, _, _, _, _, _, _, _,
        hphist_eq, _, hst_eq, _, hiso_eq, hisoInv_eq, _, _, _, _, _, _, _, _, _, hJ_eq, hA_eq, _⟩⟩
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hRef_sc h1 h2
    obtain ⟨t1, t2⟩ := hTZ_sc hsw_eq r1 r4 r8
    obtain ⟨m1, m2⟩ := hJM_sc h1 href_eq hsw_eq r1 r4 r8 t1 t2
    have hτ := hTau_sc h1 hsw_eq hqc_eq hiso_eq hisoInv_eq m1 hJ_eq hA_eq
    apply hG_
    refine ⟨href_eq, hsw_eq, r1, r2, r3, r4, r5, r6, r7, r8, r9, t1, t2, m1, m2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hτ⟩
    · dsimp only [q_c_bar, q_c, r_mod_bar, r_mod, G3]; rw [hqc_eq, hrmod_eq]
    · dsimp only [q_c_bar, q_c, r_mid_bar, r_mid, G3]; rw [hqc_eq, hrmid_eq]
    · dsimp only [q_c_bar, q_c, r_sq_ang_bar, r_sq_ang, G3]; rw [hqc_eq, hrsqa_eq]
    · dsimp only [q_c_bar, q_c, G3]; rw [hqc_eq]
    · dsimp only [phi_st_c_bar, phi_st_c, G4]; rw [hphist_eq]
    · dsimp only [straight_c_bar, straight_c, G4]; rw [hst_eq]
    · dsimp only [iso_c_bar, iso_c, G4]; rw [hiso_eq]
    · dsimp only [isoInv_c_bar, isoInv_c, G4]; rw [hisoInv_eq]
  -- Step 7: Sky-core glue (2e)/(2f)
  have hSwap' : ∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i := hSwap
  have hp₀bar' : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω' := by
    show h4ConjParamV1 (h4ConjParamV1 p₀) ∈ Ω'; rw [s33_conjParam_invol]; exact hp₀'
  have hE1F : ∀ p ∈ Ω_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) →
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∈ (R p).UY j →
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
      atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j =
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) := by
    intro p hp ab1 ab2 z j hIn hy
    have h0 := hRef0b p (hΩfin_sub' hp); have hL := hLink p (hΩfin_sub' hp)
    exact hC2a.1 (F.base.fibre p (F.param_subset (hΩ'F (hΩfin_sub' hp)))) h0.1 h0.2.2.1 hL.1 hIn hy
  have hE2F : ∀ p ∈ Ω_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : Fin n),
      AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j →
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) =
        atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j := by
    intro p hp ab1 ab2 z j hIn
    have h0 := hRef0b p (hΩfin_sub' hp)
    have hS := s3xd1_atlasSame_symm (F.base.fibre p (F.param_subset (hΩ'F (hΩfin_sub' hp)))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      ((h0.2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 j hIn).1
    exact ⟨hS.1, hS.2⟩
  have hE3F : ∀ p ∈ Ω', ∀ (j : Fin n), ∀ q ∈ U_sq j, q ∈ (R p).UOp j ∧ f1PhaseToContact q ∈ (R p).UY j := by
    intro p hp j q hq
    have h1 := s3xd1_dtgt ((hUtgt (chartSwapBar j)).2.2.2 p hp ((hUsq j).2.2.2.1 hq))
    rw [(hSwap' j).1] at h1
    exact ⟨h1.1, by rw [← (hLink p hp).2.2.2.1 j]; exact h1.2⟩
  have hE4F : ∀ p ∈ Ω_fin, ∀ (j : Fin n),
      (∀ q ∈ (R p).UOp j,
        opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p)))
          (chartSwapBar j) j q = f1ContactSymplect (Φ j p) (c j p) q) ∧
      (∀ y ∈ (R p).UY j, c j p y ≠ 0 ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => Φ j x.1 x.2) (p, y)) := by
    intro p hp j
    have hp' := hΩfin_sub' hp; have hpc := hΩ'sub_c hp'
    have hL := hLink p hp'
    have h := (hL.2.2.1 (chartSwapBar j)).2.2.2
    rw [(hSwap' j).1] at h
    exact ⟨fun q hq => h q hq, fun y hy => ⟨(((hCell j).2.1 p hpc).2.2.2.2 y ((hL.2.1 j).2.1 hy)).2.2.1,
      ((hCell j).1 (p, y) (Set.mk_mem_prod hpc ((hL.2.1 j).2.1 hy))).continuousAt⟩⟩
  have hE5F : ∀ (j : Fin n), ∃ v : H3ModQ, ((p₀, (0 : MPt)), v) ∈ F.base.labelledCore (ref j) ∧
      ∀ q ∈ U_sq j, dist (f1PhaseToContact q)
        (atlasCoord (O p₀.1 p₀.2).phiY
          ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
            ((O p₀.1 p₀.2).modPatch (ref j)).2 (v 0, v 1)) (ref j)) < ε := by
    intro j
    obtain ⟨hr0, ab1, ab2, z, v, hIn, hSame, hLab, hyc⟩ := hEpsF j
    refine ⟨v, hLab, fun q hq => ?_⟩
    have hCv := (hC F p₀ hp₀_core).2 ab1 ab2 z _ _ (v 0, v 1) (ref j) hSame hIn
    have h2 : dist (f1PhaseToContact q) (y_c j) < ε :=
      (Metric.mem_ball.1 (((hLink p₀ hp₀').2.1 j).2.1 (hE3F p₀ hp₀' j q hq).2)).trans hr0
    have h1 : atlasCoord (O p₀.1 p₀.2).phiY
        ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
          ((O p₀.1 p₀.2).modPatch (ref j)).2 (v 0, v 1)) (ref j) = y_c j := hCv.2.trans hyc.symm
    rw [h1]; exact h2
  have hE6F : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
      AtlasInChart (R p₀).OY ((R p₀).Q 0 ab1 ab2 z) j ∧
      f1ContactToPhase (atlasCoord (R p₀).phiY ((R p₀).Q 0 ab1 ab2 z) j) 1 ∈ U_sq j ∧
      opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p₀))) (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p₀)))
        (chartSwapBar j) j (f1ContactToPhase (atlasCoord (R p₀).phiY ((R p₀).Q 0 ab1 ab2 z) j) 1) ∈
        f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j) := fun ab1 ab2 z =>
    let ⟨j, hIn, hqSq, _, hqbar⟩ := hB1 p₀ hp₀' ab1 ab2 z 1 one_ne_zero; ⟨j, hIn, hqSq, hqbar⟩
  have hE7F : ∀ (j : Fin n), IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ IsOpen (U_tgt j) ∧ f1IsConic (U_tgt j) :=
    fun j => ⟨(hUsq j).1, (hUsq j).2.1, (hUtgt j).1, (hUtgt j).2.1⟩
  have hE1B : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : Fin n),
      AtlasInChart (O pb.1 pb.2).OY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) →
      atlasCoord (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) ∈ (R_bar pb).UY i →
      AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1 ab2 z) i ∧
      atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i =
        atlasCoord (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) := by
    intro pb hpb ab1 ab2 z i hIn hy
    have h0 := hRef0c pb (hΩfin_bar_sub' hpb); have hLb := hLinkB pb (hΩfin_bar_sub' hpb)
    exact hC2a.1 (F.base.fibre pb (F.param_subset (hΩ'barF (hΩfin_bar_sub' hpb)))) h0.1 h0.2.2.1 hLb.1 hIn hy
  have hE2B : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_fin, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : Fin n),
      AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1 ab2 z) i →
      AtlasInChart (O pb.1 pb.2).OY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) ∧
      atlasCoord (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1 ab2 z) (refBar i) =
        atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i := by
    intro pb hpb ab1 ab2 z i hIn
    have h0 := hRef0c pb (hΩfin_bar_sub' hpb)
    have hS := s3xd1_atlasSame_symm (F.base.fibre pb (F.param_subset (hΩ'barF (hΩfin_bar_sub' hpb)))).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      ((h0.2.2.1.2.2.2.2.1.self_of_nhds ab1 ab2 z).2 i hIn).1
    exact ⟨hS.1, hS.2⟩
  have hE3B : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω', ∀ (i : Fin n), ∀ q ∈ U_sq_bar i,
      q ∈ (R_bar pb).UOp i ∧ f1PhaseToContact q ∈ (R_bar pb).UY i := by
    intro pb hpb i q hq
    have h1 := s3xd1_dtgt ((hUtgtB (chartSwap i)).2.2.2 pb hpb ((hUsqB i).2.2.2.1 hq))
    rw [(hSwap' i).2] at h1
    exact ⟨h1.1, by rw [← (hLinkB pb hpb).2.2.2.1 i]; exact h1.2⟩
  have hE4B : ∀ pb ∈ h4ConjParamV1 ⁻¹' Ω_fin, ∀ (i : Fin n),
      (∀ q ∈ (R_bar pb).UOp i,
        opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pb))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pb)))
          (chartSwap i) i q = f1ContactSymplect (Φ_bar i pb) (c_bar i pb) q) ∧
      (∀ u ∈ (R_bar pb).UY i, c_bar i pb u ≠ 0 ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => Φ_bar i x.1 x.2) (pb, u)) := by
    intro pb hpb i
    have hpb' := hΩfin_bar_sub' hpb
    have hpbc : pb ∈ h4ConjParamV1 ⁻¹' Ω_c := Set.preimage_mono hΩ'sub_c hpb'
    have hLb := hLinkB pb hpb'
    have h := (hLb.2.2.1 (chartSwap i)).2.2.2
    rw [(hSwap' i).2] at h
    exact ⟨fun q hq => h q hq, fun u hu => ⟨(((hCellB i).2.1 pb hpbc).2.2.2.2 u ((hLb.2.1 i).2.1 hu)).2.2.1,
      ((hCellB i).1 (pb, u) (Set.mk_mem_prod hpbc ((hLb.2.1 i).2.1 hu))).continuousAt⟩⟩
  have hE5B : ∀ (i : Fin n), ∃ v : H3ModQ, ((p₀bar, (0 : MPt)), v) ∈ F.base.labelledCore (refBar i) ∧
      ∀ q ∈ U_sq_bar i, dist (f1PhaseToContact q)
        (atlasCoord (O p₀bar.1 p₀bar.2).phiY
          ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1
            ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v 0, v 1)) (refBar i)) < ε := by
    intro i
    obtain ⟨hr0, ab1, ab2, z, v, hIn, hSame, hLab, huc⟩ := hEpsB i
    refine ⟨v, hLab, fun q hq => ?_⟩
    have hCv := (hC F p₀bar hp₀bar_core).2 ab1 ab2 z _ _ (v 0, v 1) (refBar i) hSame hIn
    have h2 : dist (f1PhaseToContact q) (u_c i) < ε :=
      (Metric.mem_ball.1 (((hLinkB p₀bar hp₀bar').2.1 i).2.1 (hE3B p₀bar hp₀bar' i q hq).2)).trans hr0
    have h1 : atlasCoord (O p₀bar.1 p₀bar.2).phiY
        ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1
          ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v 0, v 1)) (refBar i) = u_c i := hCv.2.trans huc.symm
    rw [h1]; exact h2
  have hE6B : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      AtlasInChart (R_bar p₀bar).OY ((R_bar p₀bar).Q 0 ab1 ab2 z) i ∧
      f1ContactToPhase (atlasCoord (R_bar p₀bar).phiY ((R_bar p₀bar).Q 0 ab1 ab2 z) i) 1 ∈ U_sq_bar i ∧
      opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 p₀bar))) (conjCalibratedAffineHom (J_aff (h4ConjParamV1 p₀bar)))
        (chartSwap i) i (f1ContactToPhase (atlasCoord (R_bar p₀bar).phiY ((R_bar p₀bar).Q 0 ab1 ab2 z) i) 1) ∈
        f1ConjPhaseSet (U_sq (chartSwap i) ∩ U_tgt i) := fun ab1 ab2 z =>
    let ⟨i, hIn, hqSq, _, hqbar⟩ := hB1B p₀bar hp₀bar' ab1 ab2 z 1 one_ne_zero; ⟨i, hIn, hqSq, hqbar⟩
  have hE7B : ∀ (i : Fin n), IsOpen (U_sq_bar i) ∧ f1IsConic (U_sq_bar i) ∧ IsOpen (U_tgt_bar i) ∧ f1IsConic (U_tgt_bar i) :=
    fun i => ⟨(hUsqB i).1, (hUsqB i).2.1, (hUtgtB i).1, (hUtgtB i).2.1⟩
  exact hG ⟨Ω_fin, n, s33_exI50 ref refBar chartSwap chartSwapBar R R_bar h_to h_to_bar h_from h_from_bar
    J_aff J_aff_bar U_tgt U_tgt_bar U_sq U_sq_bar U_ov U_ov_bar JOp JOpInv JOp_bar JOpInv_bar
    TOp TOp_bar ZOp ZOp_bar jMod jMod_bar comp comp_bar
    (fun j => Metric.ball (q_c j) (r_mod j)) (fun i => Metric.ball (q_c_bar i) (r_mod_bar i))
    (fun j => Metric.ball (q_c j) (r_mid j)) (fun i => Metric.ball (q_c_bar i) (r_mid_bar i))
    (fun j => Metric.ball (q_c j) (r_sq_ang j)) (fun i => Metric.ball (q_c_bar i) (r_sq_ang_bar i))
    (fun j => (q_c j 0, q_c j 1)) (fun i => (q_c_bar i 0, q_c_bar i 1)) rZ rTh
    (fun p j => phi_st_c j p) (fun p i => phi_st_c_bar i p)
    (fun p j => straight_c j p) (fun p i => straight_c_bar i p)
    (fun p j => iso_c j p) (fun p j => isoInv_c j p) (fun p i => iso_c_bar i p) (fun p i => isoInv_c_bar i p)
    τ_J τ_J_bar
    ⟨hΩfin_o, hp₀_fin, hΩfin_sub, hn_pos, fun p hp => hS1_ep p (hΩfin_sub_ep hp), hΩfin_sc, hSC_all,
    hChartF, hChartB, hB8F, hB8B,
    hE1F, hE2F, fun p hp => hE3F p (hΩfin_sub' hp), ⟨Φ, c, hE4F⟩, hE5F, hE6F, hE7F,
    hE1B, hE2B, fun pb hpb => hE3B pb (hΩfin_bar_sub' hpb), ⟨Φ_bar, c_bar, hE4B⟩, hE5B, hE6B, hE7B⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
