module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_supported_module_gluing_on_refined_atlas_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c1c_tau_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private lemma h4c1_p1p1Coord_self (σ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord σ σ q = q := by
  simp [p1p1Coord, p1FactorCoord]

private lemma h4c1_p1p1Coord_comp (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
    (_ : σ.1 ≠ τ.1 → q.1 ≠ 0) (_ : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    p1p1Coord τ γ (p1p1Coord σ τ q) = p1p1Coord σ γ q := by
  ext <;> dsimp only [p1p1Coord, p1FactorCoord]
  · cases hσ : σ.1 <;> cases hτ : τ.1 <;> cases hγ : γ.1 <;> simp [inv_inv]
  · cases hσ : σ.2 <;> cases hτ : τ.2 <;> cases hγ : γ.2 <;> simp [inv_inv]

private lemma h4c1_p1Phase_ne_zero (b : Bool) : h4P1Phase b ≠ 0 := by
  cases b <;> simp [h4P1Phase, Complex.I_ne_zero]

private lemma h4c1_rootTrans_self (σ : P1P1Chart) (q : ℂ × ℂ) :
    h4P1RootTrans σ σ q = 1 := by
  simp [h4P1RootTrans]

private lemma h4c1_rootTrans_ne_zero (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    h4P1RootTrans σ τ q ≠ 0 := by
  unfold h4P1RootTrans
  refine mul_ne_zero ?_ ?_
  · split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (div_ne_zero (h4c1_p1Phase_ne_zero _) (h4c1_p1Phase_ne_zero _)) (inv_ne_zero (h1 h))
  · split_ifs with h
    · exact one_ne_zero
    · exact mul_ne_zero (div_ne_zero (h4c1_p1Phase_ne_zero _) (h4c1_p1Phase_ne_zero _)) (inv_ne_zero (h2 h))

private lemma h4c1_rootTrans_cocycle (σ τ γ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0)
    (h1' : σ.1 ≠ γ.1 → q.1 ≠ 0) (h2' : σ.2 ≠ γ.2 → q.2 ≠ 0) :
    h4P1RootTrans σ τ q * h4P1RootTrans τ γ (p1p1Coord σ τ q) = h4P1RootTrans σ γ q := by
  have h1d : ∀ (a b c : Bool) (z : ℂ), (a ≠ b → z ≠ 0) → (a ≠ c → z ≠ 0) →
      (if a = b then (1 : ℂ) else (h4P1Phase a / h4P1Phase b) * z⁻¹) *
      (if b = c then (1 : ℂ) else (h4P1Phase b / h4P1Phase c) * (if a = b then z else z⁻¹)⁻¹) =
      (if a = c then (1 : ℂ) else (h4P1Phase a / h4P1Phase c) * z⁻¹) := by
    intro a b c z hab hac
    cases a <;> cases b <;> cases c <;> simp [h4P1Phase, inv_inv]
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    · have hz := hab (by decide); field_simp [hz, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  unfold h4P1RootTrans p1p1Coord p1FactorCoord
  have e1 := h1d σ.1 τ.1 γ.1 q.1 h1 h1'
  have e2 := h1d σ.2 τ.2 γ.2 q.2 h2 h2'
  calc _ = ((if σ.1 = τ.1 then (1 : ℂ) else (h4P1Phase σ.1 / h4P1Phase τ.1) * q.1⁻¹) *
            (if τ.1 = γ.1 then (1 : ℂ) else (h4P1Phase τ.1 / h4P1Phase γ.1) * (if σ.1 = τ.1 then q.1 else q.1⁻¹)⁻¹)) *
           ((if σ.2 = τ.2 then (1 : ℂ) else (h4P1Phase σ.2 / h4P1Phase τ.2) * q.2⁻¹) *
            (if τ.2 = γ.2 then (1 : ℂ) else (h4P1Phase τ.2 / h4P1Phase γ.2) * (if σ.2 = τ.2 then q.2 else q.2⁻¹)⁻¹)) := by ring
    _ = _ := by rw [e1, e2]

private lemma h4c1_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c1_atlas_inChart_open {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} {f : E → ι × P9Pt} {y : E} {a : ι}
    (hAt : IsHoloAtlas 5 U O phi)
    (hHol : IsAtlasHolOn O phi D f) (hy : y ∈ D)
    (hIn : AtlasInChart O (f y) a) :
    ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') a := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol y hy
  have hj_ja : atlasCoord phi (f y) j ∈ O j a :=
    (h4c1_atlas_in_overlap hAt hj_in.self_of_nhds hIn).1
  filter_upwards [hj_in, hj_diff.continuousAt.preimage_mem_nhds ((hAt.2.1 j a).1.mem_nhds hj_ja)] with y' hyj hyja
  exact (hAt.2.2.2.2.2.2.1 (f y').1 j a (f y').2 hyj hyja).1

private lemma h4c1_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c1_contactToPhase_in_sector (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactToPhase y t ∈ f1ConicSector := by
  simpa [f1ConicSector, f1ContactToPhase] using ht

private lemma h4c1_phaseToContact_continuousOn :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun q hq => hq)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h4c1_f1ZOne_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by
      dsimp only [f1ZOne, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp only [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity

private lemma h4c1_f1ToDrop_one : f1ToDrop 0 f1ZOne = f1DropOne := by
  ext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]

private lemma h4c1_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hDrop := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) f1DropOne hP.2 hQ.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)).2.2.2
  refine ⟨fun d hd q _ => by dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)], ?_⟩
  have hEq : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  rw [hEq]; exact hDrop

private lemma h4c1_h3Tube_open_conic {V : Set H3ModQ} {rZ rTh : ℝ}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) :
    IsOpen (h3Tube V rZ rTh) ∧ f1IsConic (h3Tube V rZ rTh) ∧ h3Tube V rZ rTh ⊆ f1ConicSector := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := by
    have hcont : Continuous h3BaseQ := continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    exact hOV.preimage hcont
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
  have h4 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 1 / pt.2 0‖ < rTh}) := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      (((continuous_apply 1).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
    exact hcont.isOpen_inter_preimage h1 isOpen_Iio
  have h5 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 2 / pt.2 0‖ < rTh}) := by
    have hcont : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt | pt.2 0 ≠ 0} :=
      (((continuous_apply 2).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
    exact hcont.isOpen_inter_preimage h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 1 / pt.2 0‖ < rTh}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt : F1PhasePt | ‖pt.2 2 / pt.2 0‖ < rTh}) ∩
      ({pt : F1PhasePt | h3BaseQ pt ∈ V} ∩ {pt : F1PhasePt | ‖pt.1 0‖ < rZ}) := by
    ext pt; simp only [h3Tube, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  have _ := hrZ; have _ := hrTh
  refine ⟨by rw [hEq]; exact (h4.inter h5).inter (h2.inter h3), fun pt hpt c hc => ?_, fun _ h => h.1⟩
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

/-- Sheaf locality of `opModIsAnalytic d W v`: if every point of a conic open `W ⊆ {t ≠ 0}` has
a conic open neighborhood `W' ⊆ W` on which `v` is `opModIsAnalytic d W'`, then `opModIsAnalytic d W v`. -/

private lemma h4c1_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW : IsOpen W) (hCW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hLoc : ∀ pt ∈ W, ∃ W' : Set ((ℂ × ℂ) × ℂ), pt ∈ W' ∧ W' ⊆ W ∧ opModIsAnalytic d W' v) :
    opModIsAnalytic d W v := by
  have hCont_to : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hOW3 : IsOpen (opModToH3Set W) := hOW.preimage hCont_to
  refine ⟨fun k hk pt hpt => by
      obtain ⟨W', hpt', _, hA'⟩ := hLoc pt hpt; exact hA'.1 k hk pt hpt',
    hOW3, fun qt hqt c hc => (hCW _ hqt).2 c hc, fun qt hqt => (hCW _ hqt).1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro qt hqt
    obtain ⟨W', hpt', _, hA'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hA'.2.2.2.2.1 r).1 qt hpt'
  · intro qt hqt c hc
    obtain ⟨W', hpt', _, hA'⟩ := hLoc ((qt.1 0, qt.1 1), qt.2) hqt
    exact (hA'.2.2.2.2.1 r).2 qt hpt' c hc
  · intro K hK hKsub
    have hB : ∀ p ∈ K, ∃ r > 0, ∃ W' : Set ((ℂ × ℂ) × ℂ),
        Metric.closedBall p r ⊆ opModToH3Set W' ∧ opModIsAnalytic d W' v := by
      intro p hp
      obtain ⟨W', hp', _, hA'⟩ := hLoc ((p.1 0, p.1 1), p.2) (hKsub hp)
      obtain ⟨r0, hr0_pos, hr0⟩ := Metric.isOpen_iff.mp hA'.2.1 p hp'
      exact ⟨r0 / 2, half_pos hr0_pos, W',
        (Metric.closedBall_subset_ball (half_lt_self hr0_pos)).trans hr0, hA'⟩
    choose rf hrf Wf hWf_sub hWf_ana using hB
    obtain ⟨F, _, hF_cov⟩ := hK.elim_nhds_subcover
      (fun p => if h : p ∈ K then Metric.ball p (rf p h) else ∅)
      (fun p hp => by rw [dite_eq_left hp]; exact Metric.ball_mem_nhds p (hrf p hp))
    let F' : Finset H3ModPt := F.filter (fun p => p ∈ K)
    have hGev_p : ∀ p : {p // p ∈ F'}, ∃ M A : ℝ,
        h3ModHasGevrey (K ∩ Metric.closedBall p.1 (rf p.1 (Finset.mem_filter.mp p.2).2))
          (opModToH3Form d v) M A := by
      intro ⟨p, hp⟩
      have hpK := (Finset.mem_filter.mp hp).2
      exact (hWf_ana p hpK).2.2.2.2.2 _ (hK.inter_right Metric.isClosed_closedBall)
        (Set.inter_subset_right.trans (hWf_sub p hpK))
    choose Mf Af hMAf using hGev_p
    by_cases hF'_ne : F'.Nonempty
    · have hAtt_ne : F'.attach.Nonempty := Finset.attach_nonempty_iff.mpr hF'_ne
      let M : ℝ := max 0 (F'.attach.sup' hAtt_ne fun p => Mf p)
      let A : ℝ := max 1 (F'.attach.sup' hAtt_ne fun p => Af p)
      have hM_nn : 0 ≤ M := le_max_left _ _
      have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨M, A, hM_nn, hA_pos, fun r qt hqt => ?_⟩
      have hmem := hF_cov hqt; simp only [Set.mem_iUnion] at hmem
      obtain ⟨p0, hp0F, hbp0⟩ := hmem
      by_cases hp0K : p0 ∈ K
      · rw [dite_eq_left hp0K] at hbp0
        have hp0F' : p0 ∈ F' := Finset.mem_filter.mpr ⟨hp0F, hp0K⟩
        let p0_sub : {p // p ∈ F'} := ⟨p0, hp0F'⟩
        have hG := hMAf p0_sub
        have hqt_in : qt ∈ K ∩ Metric.closedBall p0 (rf p0 hp0K) := ⟨hqt, Metric.ball_subset_closedBall hbp0⟩
        have hleM : Mf p0_sub ≤ M := (Finset.le_sup' (f := fun p => Mf p) (Finset.mem_attach _ p0_sub)).trans (le_max_right _ _)
        have hleA : Af p0_sub ≤ A := (Finset.le_sup' (f := fun p => Af p) (Finset.mem_attach _ p0_sub)).trans (le_max_right _ _)
        have hPow : (Af p0_sub) ^ r ≤ A ^ r := pow_le_pow_left₀ hG.2.1.le hleA r
        calc ‖opModToH3Form d v r qt.1 qt.2‖
            ≤ Mf p0_sub * (Af p0_sub) ^ r * (r.factorial : ℝ) := hG.2.2 r qt hqt_in
          _ ≤ M * A ^ r * (r.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul hleM hPow (pow_nonneg hG.2.1.le r) hM_nn) (Nat.cast_nonneg _)
      · simp [hp0K] at hbp0
    · refine ⟨0, 1, le_rfl, zero_lt_one, fun r qt hqt => ?_⟩
      have hmem := hF_cov hqt; simp only [Set.mem_iUnion] at hmem
      obtain ⟨p0, hp0F, hbp0⟩ := hmem
      by_cases hp0K : p0 ∈ K
      · exact absurd ⟨p0, Finset.mem_filter.mpr ⟨hp0F, hp0K⟩⟩ hF'_ne
      · simp [hp0K] at hbp0

private lemma h4c1_opModIsAnalytic_mono {d : ℤ} {W W' : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hOW' : IsOpen W') (hCW' : ∀ pt ∈ W', pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W')
    (hSub : W' ⊆ W) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W' v := by
  have hCont_to : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  have hSub3 : opModToH3Set W' ⊆ opModToH3Set W := fun _ h => hSub h
  exact ⟨fun k hk pt hpt => hv.1 k hk pt (hSub hpt),
    hOW'.preimage hCont_to, fun qt hqt c hc => (hCW' _ hqt).2 c hc, fun qt hqt => (hCW' _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSub3, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSub3 hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSub3)⟩

private lemma h4c1_germStdModAct_principal0 (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)} {P : F1ZSym} {v : OpModSec}
    (hOV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hOW : IsOpen W) (hWV : ∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V)
    (hP : f1ZIsAnalytic 0 (h3Tube V rZ rTh) P) (hv : opModIsAnalytic 0 W v) :
    ∀ pt ∈ W,
      opModPrincipal 0 (h4GermStdModAct P v) pt.1 pt.2 =
        f1Principal 0 P (![0, pt.1.1, pt.1.2], ![1, 0, 0]) * opModPrincipal 0 v pt.1 pt.2 := by
  intro pt hpt
  have hEq := h4b2.1.2.2 V rZ rTh W 0 0 P v hOV hrZ hrTh hOW hWV hP hv 0 pt hpt
  dsimp only [opModPrincipal]
  rw [hEq]
  simp [opStdModAct, opModOfH3Form, h3Act, h3SymTaylorCoeff, opModToH3Form, h3ModPiece,
    h3ModIterQ, f1ZPiece, f1Principal]

private lemma h4c1_f1ZAdd_analytic {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => by
      have h1 := (hP.2.2.2.1 r).2 q hq c hc
      have h2 := (hQ.2.2.2.1 r).2 q hq c hc
      dsimp only [f1Piece, f1ToDrop, f1ZAdd] at h1 h2 ⊢
      rw [h1, h2]; ring⟩,
    fun K hK hKsub => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := hP.2.2.2.2 K hK hKsub
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := hQ.2.2.2.2 K hK hKsub
  let A := max A1 A2
  refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r q hq => ?_⟩
  have h1 : ‖f1ToDrop m P r q.1 q.2‖ ≤ M1 * A ^ r * (r.factorial : ℝ) :=
    (hG1 r q hq).trans (by have := pow_le_pow_left₀ hA1.le (le_max_left A1 A2) r; gcongr)
  have h2 : ‖f1ToDrop m Q r q.1 q.2‖ ≤ M2 * A ^ r * (r.factorial : ℝ) :=
    (hG2 r q hq).trans (by have := pow_le_pow_left₀ hA2.le (le_max_right A1 A2) r; gcongr)
  calc ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
      ≤ ‖f1ToDrop m P r q.1 q.2‖ + ‖f1ToDrop m Q r q.1 q.2‖ := norm_add_le _ _
    _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
    _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring

private lemma h4c1_f1ZSmul_analytic {m : ℤ} {U : Set F1PhasePt} {c : ℂ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq lam hlam => by
      have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
      dsimp only [f1Piece, f1ToDrop, f1ZSmul] at h1 ⊢
      rw [h1]; ring⟩,
    fun K hK hKsub => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKsub
  refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r q hq => ?_⟩
  calc ‖c * f1ToDrop m P r q.1 q.2‖ = ‖c‖ * ‖f1ToDrop m P r q.1 q.2‖ := norm_mul _ _
    _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)
    _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring

/-- Helper: `h4GermStdModAct` satisfies all standard module-action laws on `(h3Tube V rZ rTh, W)`
via `T_f_1`, `T_g_1` Part (4), and `T_h_4b2` Part (1.3). -/

private abbrev h4c1_proj (n : ℕ) (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) i
private lemma h4c1_phaseToContact_symplect (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (f1PhaseToContact q) ≠ 0) :
    f1PhaseToContact (f1ContactSymplect phi c q) = phi (f1PhaseToContact q) := by
  have ht : (c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact h4c1_phaseToContact_contactToPhase _ ht

private lemma h4c1_analyticAt_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → Fin n → ℂ} {a : E} (hf : ∀ i : Fin n, AnalyticAt ℂ (fun x => f x i) a) :
    AnalyticAt ℂ f a := by
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → E → (Fin n → ℂ)),
      (∀ i ∈ s, AnalyticAt ℂ (g i) a) → AnalyticAt ℂ (fun x => ∑ i ∈ s, g i x) a := by
    intro s g hg; induction s using Finset.induction_on with
    | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (0 : Fin n → ℂ)) (x := a))
    | insert j s hj ih =>
      have heq : (fun x => ∑ i ∈ insert j s, g i x) = fun x => g j x + ∑ i ∈ s, g i x := by
        funext x; exact Finset.sum_insert hj
      rw [heq]; exact (hg j (Finset.mem_insert_self j s)).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
  have heq : f = fun x => ∑ i : Fin n, f x i • Pi.single i (1 : ℂ) := by
    funext x j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]; exact hsum Finset.univ _ fun i _ => (hf i).smul analyticAt_const


private lemma h4c1_f1ZCoordY_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 0 U (f1ZCoordY i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordY, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun q => q.1 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((h4c1_proj 3 i).analyticAt q.1).comp analyticAt_fst,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_fst)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.1 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity


private lemma h4c1_f1ZCoordP_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (i : Fin 3) : f1ZIsAnalytic 1 U (f1ZCoordP i) := by
  refine ⟨fun d hd q _ => by dsimp only [f1ZCoordP, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) 0 = fun q => q.2 i := by
        ext q; simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨fun q _ => ((h4c1_proj 3 i).analyticAt q.2).comp analyticAt_snd,
        fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 1 (f1ZCoordP i)) r = fun _ => (0 : ℂ) := by
        ext q
        have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
        simp [f1Piece, f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · obtain ⟨M, hM⟩ := (hK.image ((continuous_apply i).comp continuous_snd)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.2 i‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0] using hle.trans (le_max_left M 0)
    · have hle : (1 : ℤ) - (r : ℤ) ≤ 1 := by omega
      have hto : ((1 : ℤ) - ((1 : ℤ) - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, f1ZCoordP, f1OfDrop, f1DropQ0, hle, ↓reduceIte, hto, hr, norm_zero]
      positivity


private lemma h4c1_u1Torsor_analytic_and_cocycle {U : Set F1PhasePt} {V : Set P9Pt}
    {f : P9Pt → ℂ} (hOU : IsOpen U) (hCU : f1IsConic U) (hSec : U ⊆ f1ConicSector)
    (hMapV : Set.MapsTo f1PhaseToContact U V) (hf : AnalyticOnNhd ℂ f V) :
    let g : F1PhasePt → ℂ := fun q => (q.2 0)⁻¹ * f (f1PhaseToContact q)
    f1ZIsAnalytic 0 U (f1UnitOfNeg1 g) ∧
    f1FirstUnitClass U (f1UnitOfNeg1 g) ∧
    f1ZIsAnalytic (-1) U (fun d y p => if d = -1 then g (y, p) else 0) := by
  intro g
  have hp2c_ana : AnalyticOnNhd ℂ f1PhaseToContact U := by
    intro q hq; have hp0 : q.2 0 ≠ 0 := hSec hq
    refine h4c1_analyticAt_pi fun i => ?_
    have hy : ∀ k : Fin 3, AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q := fun k =>
      ((h4c1_proj 3 k).analyticAt q.1).comp analyticAt_fst
    have hp : ∀ k : Fin 3, AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q := fun k =>
      ((h4c1_proj 3 k).analyticAt q.2).comp analyticAt_snd
    fin_cases i
    · exact hy 0
    · exact hy 1
    · exact (hp 1).div (hp 0) hp0
    · exact (hp 2).div (hp 0) hp0
    · exact hy 2
  have hg_ana : AnalyticOnNhd ℂ g U := fun q hq =>
    ((((h4c1_proj 3 0).analyticAt q.2).comp analyticAt_snd).inv (hSec hq)).mul
      ((hf _ (hMapV hq)).comp (hp2c_ana q hq))
  have hg_hom : f1IsHomog (-1) U g := fun q hq c hc => by
    dsimp only [g]
    rw [h4c1_phaseToContact_conic hc]
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv, zpow_neg_one]; ring
  have h1 : f1ZIsAnalytic 0 U (f1UnitOfNeg1 g) := by
    refine ⟨fun d hd q _ => by
        have hne0 : d ≠ 0 := ne_of_gt hd
        have hne1 : d ≠ -1 := by omega
        simp [f1UnitOfNeg1, hne0, hne1],
      hOU, hCU, fun r => ?_, fun K hK hKsub => ?_⟩
    · match r with
      | 0 =>
        have hEq : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 g)) 0 = fun _ => (1 : ℂ) := by
          ext q; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
      | 1 =>
        have hEq : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 g)) 1 = g := by
          ext q; simp [f1Piece, f1ToDrop, f1UnitOfNeg1]
        rw [hEq]; exact ⟨hg_ana, by simpa using hg_hom⟩
      | r + 2 =>
        have hEq : f1Piece (f1ToDrop 0 (f1UnitOfNeg1 g)) (r + 2) = fun _ => (0 : ℂ) := by
          ext q
          have h0 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 := by omega
          have h1 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ -1 := by omega
          dsimp only [f1Piece, f1ToDrop, f1UnitOfNeg1]
          rw [ite_eq_right h0, ite_eq_right h1]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg_ana.continuousOn.mono hKsub)).isBounded.subset_closedBall (0 : ℂ)
      refine ⟨max 1 M, 1, le_trans zero_le_one (le_max_left _ _), zero_lt_one, fun r q hq => ?_⟩
      match r with
      | 0 => simp [f1ToDrop, f1UnitOfNeg1]
      | 1 =>
        have hle : ‖g q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
        simpa [f1ToDrop, f1UnitOfNeg1] using hle.trans (le_max_right (1 : ℝ) M)
      | r + 2 =>
        have h0 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ 0 := by omega
        have h1 : (0 : ℤ) - ((r + 2 : ℕ) : ℤ) ≠ -1 := by omega
        dsimp only [f1ToDrop, f1UnitOfNeg1]
        rw [ite_eq_right h0, ite_eq_right h1, norm_zero]
        have : (0 : ℝ) ≤ max 1 M := le_trans zero_le_one (le_max_left _ _)
        positivity
  have hNeg : f1ZIsAnalytic (-1) U (fun d y p => if d = -1 then g (y, p) else 0) := by
    refine ⟨fun d hd q _ => by simp [ne_of_gt hd], hOU, hCU, fun r => ?_, fun K hK hKsub => ?_⟩
    · match r with
      | 0 =>
        have hEq : f1Piece (f1ToDrop (-1) (fun d y p => if d = -1 then g (y, p) else 0)) 0 = g := by
          ext q; simp [f1Piece, f1ToDrop]
        rw [hEq]; exact ⟨hg_ana, by simpa using hg_hom⟩
      | r + 1 =>
        have hEq : f1Piece (f1ToDrop (-1) (fun d y p => if d = -1 then g (y, p) else 0)) (r + 1) = fun _ => (0 : ℂ) := by
          ext q; have hne : (-1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≠ -1 := by omega
          dsimp only [f1Piece, f1ToDrop]; rw [ite_eq_right hne]
        rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hg_ana.continuousOn.mono hKsub)).isBounded.subset_closedBall (0 : ℂ)
      refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩
      match r with
      | 0 =>
        have hle : ‖g q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM ⟨q, hq, rfl⟩
        simpa [f1ToDrop] using hle.trans (le_max_right (0 : ℝ) M)
      | r + 1 =>
        have hne : (-1 : ℤ) - ((r + 1 : ℕ) : ℤ) ≠ -1 := by omega
        dsimp only [f1ToDrop]; rw [ite_eq_right hne, norm_zero]
        have : (0 : ℝ) ≤ max 0 M := le_max_left _ _
        positivity
  exact ⟨h1, ⟨h1.1, fun q _ => by simp [f1UnitOfNeg1]⟩, hNeg⟩


private lemma h4c1_f1ZProd_firstUnit_modFNeg2 {U : Set F1PhasePt} {P Q : F1ZSym}
    (hOU : IsOpen U) (hP0 : ∀ q ∈ U, P 0 q.1 q.2 = 1) (hQ0 : ∀ q ∈ U, Q 0 q.1 q.2 = 1) :
    (∀ q ∈ U, f1ZProd 0 0 P Q 0 q.1 q.2 = 1) ∧
    (∀ q ∈ U, f1ZProd 0 0 P Q (-1) q.1 q.2 = Q (-1) q.1 q.2 + P (-1) q.1 q.2) := by
  refine ⟨fun q hq => by
      simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
        f1Piece, f1ToDrop, hP0 q hq, hQ0 q hq],
    fun q hq => ?_⟩
  have hDP0 : ∀ i : Fin 3, f1DP i (f1Piece (f1ToDrop 0 P) 0) q = 0 := by
    intro i; dsimp only [f1DP]
    have hEv : f1Piece (f1ToDrop 0 P) 0 =ᶠ[𝓝 q] fun _ => (1 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun x hx => by
        simpa [f1Piece, f1ToDrop] using hP0 x hx⟩
    rw [hEv.fderiv_eq]; simp [fderiv_const_apply]
  have hle : (-1 : ℤ) ≤ 0 + 0 := by omega
  have hto : (0 + 0 - (-1 : ℤ)).toNat = 1 := by decide
  dsimp only [f1ZProd, f1OfDrop]
  rw [ite_eq_left hle, hto]
  simp only [f1DropProd, f1MultiSum,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.add_sub_cancel_left]
  simp only [f1MultiFact, f1IterP, f1IterY, Function.iterate_zero, Function.iterate_one, id_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.factorial_zero, Nat.factorial_one,
    mul_one, one_mul, Nat.cast_one, inv_one, hDP0, zero_mul, add_zero, zero_add]
  have hP0q : f1Piece (f1ToDrop 0 P) 0 q = 1 := by simpa [f1Piece, f1ToDrop] using hP0 q hq
  have hQ0q : f1Piece (f1ToDrop 0 Q) 0 q = 1 := by simpa [f1Piece, f1ToDrop] using hQ0 q hq
  have hP1q : f1Piece (f1ToDrop 0 P) 1 q = P (-1) q.1 q.2 := by simp [f1Piece, f1ToDrop]
  have hQ1q : f1Piece (f1ToDrop 0 Q) 1 q = Q (-1) q.1 q.2 := by simp [f1Piece, f1ToDrop]
  rw [hP0q, hQ0q, hP1q, hQ1q]; ring


theorem S_9_7_supported_module_gluing_on_refined_atlas_v2_v1
    (h4c1c : T_h_4c1c_tau_gluing_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (h4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hOsgood : T_holo_osgood) :
    T_9_7_supported_module_gluing_on_refined_atlas_v2 := by
  intro Lam n1 C1 modPatch W skyFrame V rZ rTh φ_st φInv_st straight straightInv phiOp COp
    hC1 hDarb1 hWN hWO hQ1_hol hSky hCov hAngles hFrame hFrameTrans hRootBounds
    UOp OOp O3Op A O4Op hSQ hPhi_sheaf hPhi_id hCOp_ana hCOp_conj hInv hStraight
  have hAt1 := hC1.1.1
  have hSt_x (x : MPt) (hx : x ∈ W) (a : Fin n1) :=
    let h := hStraight x hx a
    And.intro h.1 h.2.2
  have hDom_in_V (x : MPt) (hx : x ∈ W) (a : Fin n1) :=
    (hSt_x x hx a).2.2.2.1
  have hPhi_inv (a b : Fin n1) (X Y Z : Set F1PhasePt)
      (hXo : IsOpen X) (hXc : f1IsConic X) (hX : X ⊆ UOp b)
      (_hYo : IsOpen Y) (_hYc : f1IsConic Y) (_hY : Y ⊆ OOp a b)
      (hZo : IsOpen Z) (hZc : f1IsConic Z) (hZX : Z ⊆ X) (hZ : Z ⊆ OOp b a)
      (_hF : MapsTo (A a b) Y X) (_hG : MapsTo (A b a) Z Y)
      (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m X P) :
      f1ZEqOn Z (phiOp b a (phiOp a b P)) P :=
    hInv a b X Z hXo hXc hX hZo hZc hZ hZX m P hP
  let u1Torsor := fun a b => f1UnitOfNeg1 (fun q =>
    C1.c a b (f1PhaseToContact q) * (q.2 0)⁻¹ * C1.a a b (f1PhaseToContact q))
  have hUOp_oc : ∀ a, IsOpen (UOp a) ∧ f1IsConic (UOp a) := fun a =>
    ⟨h4c1_phaseToContact_continuousOn.isOpen_inter_preimage
      (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) (hAt1.1 a),
     fun q hq c hc => ⟨mul_ne_zero hc hq.1, by rw [h4c1_phaseToContact_conic hc]; exact hq.2⟩⟩
  let modDom : MPt → Fin n1 → Set ((ℂ × ℂ) × ℂ) := fun x a =>
    {pt | pt.2 ≠ 0 ∧ AtlasInChart C1.O (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a}
  let modAct : MPt → Fin n1 → F1ZSym → OpModSec → OpModSec := fun x a P v =>
    h4GermStdModAct ((straight a) x P) v
  let rootTrans : Fin n1 → Fin n1 → MPt → Bool → Bool → ℂ × ℂ → ℂ := fun a b _ ab1 ab2 p =>
    h4P1RootTrans (modPatch a) (modPatch b) (p1p1Coord (ab1, ab2) (modPatch a) p)
  let rootSquareId : Fin n1 → Fin n1 → MPt → Bool → Bool → ℂ × ℂ → ℂ := fun a b x ab1 ab2 p =>
    (rootTrans a b x ab1 ab2 p) ^ 2
  let O_pre : IndependentOperatorTuple (Fin n1) :=
    { UOp := UOp, OOp := OOp, O3Op := O3Op, O4Op := O4Op,
      phiOp := phiOp, COp := COp,
      UY := C1.U, OY := C1.O, phiY := C1.phi, alphaY := C1.alpha, cY := C1.c,
      u1Torsor := u1Torsor, u1Shift := C1.a, Q := C1.Q, tau := C1.tau, e0 := C1.e0, beta0 := C1.beta0,
      modPatch := modPatch, modDom := modDom, modAct := modAct,
      tauMod := fun _ _ _ _ => opModGen0,
      rootTrans := rootTrans, rootSquareId := rootSquareId,
      baseCanonFactor := fun _ _ _ => 1, totalCanonCocycle := rootSquareId,
      coneLocSys := fun _ => f1TrivialConeLocalSystem, coneFrame := fun _ => 1,
      skyFrame := skyFrame }
  have hOpToCal_pre : opToCalibratedAffine O_pre = C1 := by cases C1; rfl
  have hTau_ex : ∀ x (hx : x ∈ W), ∃ tau_x : Fin n1 → Fin n1 → OpModSec → OpModSec,
      (∀ a b W_src W_tgt, OpModOvPair O_pre x a b W_src W_tgt →
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_src m1 m2 → opModEqOn W_tgt (tau_x a b m1) (tau_x a b m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
          opModEqOn W_tgt (tau_x a b (opModAdd m1 m2)) (opModAdd (tau_x a b m1) (tau_x a b m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (tau_x a b (opModSmul c v)) (opModSmul c (tau_x a b v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (tau_x a b v))) ∧
      (∀ a b, ∃ inv : OpModSec → OpModSec,
        ∀ W_src W_tgt, OpModOvPair O_pre x a b W_src W_tgt → OpModOvPair O_pre x b a W_tgt W_src →
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
            opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
            opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (tau_x a b v)) v) ∧
          (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (tau_x a b (inv v)) v)) ∧
      (∀ a b U_src U_tgt W_src W_tgt,
        OpModOvPair O_pre x a b W_src W_tgt →
        OpModDomLiftsInto O_pre x b U_src W_src →
        OpModDomLiftsInto O_pre x a U_tgt W_tgt →
        U_tgt ⊆ O_pre.OOp a b →
        Set.MapsTo (f1ContactSymplect (O_pre.phiY a b) (O_pre.cY a b)) U_tgt U_src →
        ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
          opModEqOn W_tgt (tau_x a b (O_pre.modAct x b P v)) (O_pre.modAct x a (O_pre.phiOp a b P) (tau_x a b v))) ∧
      (∀ a W d v, OpModOvPair O_pre x a a W W → opModIsAnalytic d W v → opModEqOn W (tau_x a a v) v) ∧
      (∀ a b c W_k W_3,
        IsOpen W_k ∧ (∀ pt ∈ W_k, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_k) →
        W_k ⊆ opModDomOv O_pre x c b ∩ opModDomOv O_pre x c a →
        IsOpen W_3 ∧ (∀ pt ∈ W_3, pt.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (pt.1, c' * pt.2) ∈ W_3) →
        W_3 ⊆ opModDom3 O_pre x a b c →
        (∀ pt ∈ W_3, (p1p1Coord (O_pre.modPatch a) (O_pre.modPatch c) pt.1, pt.2) ∈ W_k) →
        ∀ d v, opModIsAnalytic d W_k v →
          opModEqOn W_3 (tau_x a b (tau_x b c v)) (O_pre.modAct x a (O_pre.COp a b c) (tau_x a c v))) ∧
      (∀ a b (q : ℂ × ℂ) (t : ℂ), (q, t) ∈ opModDomOv O_pre x a b →
        opModPrincipal 0 (tau_x a b opModGen0) q t = O_pre.rootTrans a b x (O_pre.modPatch a).1 (O_pre.modPatch a).2 q) := by
    intro x hx
    refine h4c1c.2 Lam n1 O_pre x W
      (fun a => (V a)) (fun a => (rZ a))
      (fun a => (rTh a)) (fun a => (φ_st a) x)
      (fun a => (φInv_st a) x) (fun a => (straight a) x)
      (fun a => (straightInv a) x)
      (by rw [hOpToCal_pre]; exact hC1) (by rw [hOpToCal_pre]; exact hDarb1)
      hWO hx hQ1_hol (hSky x hx)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl)
      hPhi_sheaf hPhi_id hPhi_inv hCOp_ana hCOp_conj
      (fun _ _ _ => rfl) (fun a b q => by dsimp only [O_pre, rootTrans]; rw [h4c1_p1p1Coord_self]) ?_
    intro a
    have hS := hSt_x x hx a
    refine ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  choose tau_fn hTau_fn using hTau_ex
  let Q_C : IndependentOperatorTuple (Fin n1) :=
    { O_pre with tauMod := fun x => if hx : x ∈ W then tau_fn x hx else fun _ _ _ => opModGen0 }
  have hOpToCal : opToCalibratedAffine Q_C = C1 := hOpToCal_pre
  -- Module family OpIsLocallyStandardModuleV2 Q_C and h4HasOrder0SymbolLaw Q_C on W!
  have hCon1 := hC1.1.2.1
  have hcnz1 : ∀ a b, ∀ y ∈ C1.O a b, C1.c a b y ≠ 0 := by
    intro a b y hy h0
    have h1 := hCon1.1.2.2 a b a y hy (hAt1.2.2.2.2.1 a b hy)
    rw [h0, mul_zero, hCon1.1.2.1 a y ((hAt1.2.1 a b).2 hy)] at h1; exact one_ne_zero h1.symm
  -- Extract canonical star center (ab1_a, ab2_a, z_a, y_a, q_a) for every a : Fin n1
  have hOOp_oc := hSQ.2.1
  have hSym_maps1 : ∀ a b, MapsTo (A a b) (OOp a b) (OOp b a) := fun a b q hq => by
    have hnz := hcnz1 a b _ hq.2
    exact ⟨mul_ne_zero (inv_ne_zero hnz) hq.1, by
      rw [h4c1_phaseToContact_symplect _ _ hq.1 hnz]
      exact hAt1.2.2.2.2.1 a b hq.2⟩
  have hO3_maps : ∀ a b c, MapsTo (A a b) (O3Op a b c) (OOp b c) := fun a b c q hq => by
    have hnz := hcnz1 a b _ hq.2.1
    exact ⟨mul_ne_zero (inv_ne_zero hnz) hq.1, by
      rw [h4c1_phaseToContact_symplect _ _ hq.1 hnz]
      exact hq.2.2.1⟩
  have hO3_oc := hSQ.2.2.1
  have hPhaseCov : ∃ W ∈ 𝓝 (0 : MPt), IsOpen W ∧ ∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ a, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.UOp a) ∧
      (∀ a b, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) b → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.OOp a b) ∧
      (∀ a b c, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) b → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) c → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.O3Op a b c) ∧
      (∀ a b c d, AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) a → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) b → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) c → AtlasInChart Q_C.OY (Q_C.Q x ab1 ab2 z) d → f1ContactToPhase (atlasCoord Q_C.phiY (Q_C.Q x ab1 ab2 z) a) t ∈ Q_C.O4Op a b c d) := by
    refine ⟨W, hWN, hWO, fun x _ ab1 ab2 z t ht => ?_⟩
    have hIn3 : ∀ a b c, AtlasInChart C1.O (C1.Q x ab1 ab2 z) a → AtlasInChart C1.O (C1.Q x ab1 ab2 z) b → AtlasInChart C1.O (C1.Q x ab1 ab2 z) c →
        f1ContactToPhase (atlasCoord C1.phi (C1.Q x ab1 ab2 z) a) t ∈ O3Op a b c := fun a b c ha hb hc => by
      have hab := h4c1_atlas_in_overlap hAt1 ha hb; have hbc := h4c1_atlas_in_overlap hAt1 hb hc; have hac := h4c1_atlas_in_overlap hAt1 ha hc
      exact ⟨h4c1_contactToPhase_in_sector _ ht, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact hab.1,
        by rw [h4c1_phaseToContact_contactToPhase _ ht, hab.2]; exact hbc.1, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact hac.1⟩
    refine ⟨fun a ha => ⟨h4c1_contactToPhase_in_sector _ ht, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ ha)⟩,
      fun a b ha hb => ⟨h4c1_contactToPhase_in_sector _ ht, by rw [h4c1_phaseToContact_contactToPhase _ ht]; exact (h4c1_atlas_in_overlap hAt1 ha hb).1⟩,
      hIn3, fun a b c d ha hb hc hd => ⟨hIn3 a b c ha hb hc, hIn3 a c d ha hc hd, hIn3 a b d ha hb hd, ?_⟩⟩
    have hab := h4c1_atlas_in_overlap hAt1 ha hb
    have hnz := hcnz1 a b _ hab.1
    have hSym_eq : f1ContactSymplect (C1.phi a b) (C1.c a b) (f1ContactToPhase (atlasCoord C1.phi (C1.Q x ab1 ab2 z) a) t) =
        f1ContactToPhase (atlasCoord C1.phi (C1.Q x ab1 ab2 z) b) ((C1.c a b (atlasCoord C1.phi (C1.Q x ab1 ab2 z) a))⁻¹ * t) := by
      dsimp only [f1ContactSymplect]; rw [h4c1_phaseToContact_contactToPhase _ ht, hab.2]; rfl
    change f1ContactSymplect (C1.phi a b) (C1.c a b)
      (f1ContactToPhase (atlasCoord C1.phi (C1.Q x ab1 ab2 z) a) t) ∈ O3Op b c d
    rw [hSym_eq]
    have ht' := mul_ne_zero (inv_ne_zero hnz) ht
    have hbc := h4c1_atlas_in_overlap hAt1 hb hc; have hcd := h4c1_atlas_in_overlap hAt1 hc hd; have hbd := h4c1_atlas_in_overlap hAt1 hb hd
    exact ⟨h4c1_contactToPhase_in_sector _ ht', by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact hbc.1,
      by rw [h4c1_phaseToContact_contactToPhase _ ht', hbc.2]; exact hcd.1, by rw [h4c1_phaseToContact_contactToPhase _ ht']; exact hbd.1⟩
  -- u1Torsor clauses
  have hTor1 := hC1.2.2.2.1
  have hU1_mem : ∀ a b, f1ZIsAnalytic 0 (Q_C.OOp a b) (Q_C.u1Torsor a b) ∧ f1FirstUnitClass (Q_C.OOp a b) (Q_C.u1Torsor a b) ∧
      ∀ q ∈ Q_C.OOp a b, f1UnitLog (Q_C.u1Torsor a b) q = Q_C.cY a b (f1PhaseToContact q) * (q.2 0)⁻¹ * Q_C.u1Shift a b (f1PhaseToContact q) := by
    intro a b
    have hf_ana : AnalyticOnNhd ℂ (fun y => C1.c a b y * C1.a a b y) (C1.O a b) :=
      hOsgood P9Pt _ _ (hAt1.2.1 a b).1 ((hCon1.1.1 a b).mul (hTor1.1 a b))
    have hU := h4c1_u1Torsor_analytic_and_cocycle (hOOp_oc a b).1 (hOOp_oc a b).2.1 (fun _ h => h.1) (fun _ h => h.2) hf_ana
    have hEq_g : u1Torsor a b = f1UnitOfNeg1 (fun q => (q.2 0)⁻¹ * (C1.c a b (f1PhaseToContact q) * C1.a a b (f1PhaseToContact q))) := by
      ext d y p; dsimp only [u1Torsor, f1UnitOfNeg1]; split_ifs <;> ring
    refine ⟨by dsimp only [Q_C, O_pre]; rw [hEq_g]; exact hU.1, by dsimp only [Q_C, O_pre]; rw [hEq_g]; exact hU.2.1, fun q _ => rfl⟩
  have hU1_diag : ∀ a, f1ModFNeg2 (Q_C.OOp a a) (Q_C.u1Torsor a a) f1ZOne := fun a =>
    ⟨fun _ _ => by simp [Q_C, O_pre, u1Torsor, f1UnitOfNeg1, f1ZOne, f1OfDrop, f1DropOne],
     fun q hq => by
       have hyU : f1PhaseToContact q ∈ C1.U a := (hAt1.2.1 a a).2 hq.2
       simp [Q_C, O_pre, u1Torsor, f1UnitOfNeg1, f1ZOne, f1OfDrop, f1DropOne, hTor1.2.1 a _ hyU]⟩
  have hU1_coc : ∀ a b c, f1ModFNeg2 (Q_C.O3Op a b c) (Q_C.u1Torsor a c) (f1ZProd 0 0 (Q_C.phiOp a b (Q_C.u1Torsor b c)) (Q_C.u1Torsor a b)) := by
    intro a b c
    let g_bc : F1PhasePt → ℂ := fun q => (q.2 0)⁻¹ * (C1.c b c (f1PhaseToContact q) * C1.a b c (f1PhaseToContact q))
    let R_bc : F1ZSym := fun d y p => if d = -1 then g_bc (y, p) else 0
    have hf_ana : AnalyticOnNhd ℂ (fun y => C1.c b c y * C1.a b c y) (C1.O b c) :=
      hOsgood P9Pt _ _ (hAt1.2.1 b c).1 ((hCon1.1.1 b c).mul (hTor1.1 b c))
    have hR_ana : f1ZIsAnalytic (-1) (OOp b c) R_bc :=
      (h4c1_u1Torsor_analytic_and_cocycle (hOOp_oc b c).1 (hOOp_oc b c).2.1 (fun _ h => h.1) (fun _ h => h.2) hf_ana).2.2
    have hSplit : f1ZEqOn (OOp b c) (u1Torsor b c) (f1ZAdd f1ZOne R_bc) := fun d q _ => by
      dsimp only [u1Torsor, f1UnitOfNeg1, f1ZAdd, f1ZOne, f1OfDrop, f1DropOne, R_bc, g_bc]
      by_cases h0 : d = 0
      · subst h0; simp
      · by_cases h1 : d = -1
        · subst h1; simp [show ¬ (-1 : ℤ) = 0 by omega]; ring
        · by_cases hle : d ≤ 0
          · simp [h0, h1, hle, show d < 0 by omega]
          · simp [h0, h1, hle]
    have hL_ab := hPhi_sheaf a b (OOp b c) (O3Op a b c) (hOOp_oc b c).1 (hOOp_oc b c).2.1 (hOOp_oc b c).2.2
      (hO3_oc a b c).1 (hO3_oc a b c).2.1 (hO3_oc a b c).2.2.1 (hO3_maps a b c)
    have hPhiR := hL_ab.2.2.2.2.1 (-1) R_bc hR_ana
    have hPhiU_eq : f1ZEqOn (O3Op a b c) (phiOp a b (u1Torsor b c)) (f1ZAdd f1ZOne (phiOp a b R_bc)) := fun d q hq =>
      ((hL_ab.1 _ _ hSplit d q hq).trans (hL_ab.2.2.1 f1ZOne R_bc d q hq)).trans
        (by dsimp only [f1ZAdd]; rw [hL_ab.2.1 d q hq])
    have hP0 : ∀ q ∈ O3Op a b c, phiOp a b (u1Torsor b c) 0 q.1 q.2 = 1 := fun q hq => by
      rw [hPhiU_eq 0 q hq]; dsimp only [f1ZAdd]
      rw [hPhiR.1.1 0 (by omega) q hq]; simp [f1ZOne, f1OfDrop, f1DropOne]
    have hQ0 : ∀ q ∈ O3Op a b c, u1Torsor a b 0 q.1 q.2 = 1 := fun _ _ => by simp [u1Torsor, f1UnitOfNeg1]
    have hProd := h4c1_f1ZProd_firstUnit_modFNeg2 (hO3_oc a b c).1 hP0 hQ0
    refine ⟨fun q hq => by rw [show Q_C.u1Torsor a c 0 q.1 q.2 = 1 from by simp [Q_C, O_pre, u1Torsor, f1UnitOfNeg1], hProd.1 q hq],
      fun q hq => ?_⟩
    rw [hProd.2 q hq]
    have hPhi1 : phiOp a b (u1Torsor b c) (-1) q.1 q.2 = g_bc (f1ContactSymplect (C1.phi a b) (C1.c a b) q) := by
      rw [hPhiU_eq (-1) q hq]; dsimp only [f1ZAdd]
      have h1 : f1ZOne (-1) q.1 q.2 = 0 := by simp [f1ZOne, f1OfDrop, f1DropOne]
      rw [h1, zero_add]
      exact hPhiR.2 q hq
    dsimp only [Q_C, O_pre]; rw [hPhi1]
    have hnz_ab := hcnz1 a b _ hq.2.1; have hnz_bc := hcnz1 b c _ hq.2.2.1
    dsimp only [u1Torsor, f1UnitOfNeg1, g_bc]
    simp only [show (-1 : ℤ) ≠ 0 by omega, ↓reduceIte]
    have hp2c_s : f1PhaseToContact (f1ContactSymplect (C1.phi a b) (C1.c a b) q) = C1.phi a b (f1PhaseToContact q) :=
      h4c1_phaseToContact_symplect _ _ hq.1 hnz_ab
    have hp0_s : (f1ContactSymplect (C1.phi a b) (C1.c a b) q).2 0 = (C1.c a b (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
    rw [hp2c_s, hp0_s, hTor1.2.2 a b c _ hq.2.1 hq.2.2.1, ← hCon1.1.2.2 a b c _ hq.2.1 hq.2.2.1]
    field_simp [hnz_ab, hnz_bc, hq.1]; ring

  have hMod_and_sym : ∀ x (hx : x ∈ W), OpIsLocallyStandardModuleAtV2 Q_C x ∧ h4HasOrder0SymbolLawAt Q_C x ∧
      ∀ i (q : ℂ × ℂ) (D : Set H3ModQ),
        IsOpen D → IsPreconnected D → (![q.1, q.2] : H3ModQ) ∈ D →
        IsCompact (closure D) →
        (∀ z ∈ closure D, ((z 0,z 1),(1 : ℂ)) ∈ Q_C.modDom x i) →
        ∃ r θ, H1ChosenStraighteningV1 Q_C x i q D r θ (φ_st i x) (straight i x) id id := by
    intro x hx
    have hDom_open : ∀ a, IsOpen (Q_C.modDom x a) := fun a => by
      dsimp only [Q_C, O_pre, modDom]; rw [Metric.isOpen_iff]; rintro ⟨q, t⟩ ⟨ht, hIn⟩
      have hCont_q : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (x, p.1)) (q, t) :=
        continuousAt_const.prodMk continuous_fst.continuousAt
      have hIn_ev := hCont_q.eventually (h4c1_atlas_inChart_open hAt1 (hQ1_hol (modPatch a).1 (modPatch a).2) ⟨hx, trivial⟩ hIn)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (Filter.inter_mem ((continuous_snd.continuousAt (x := (q, t))).preimage_mem_nhds (isOpen_ne.mem_nhds ht)) hIn_ev)
      exact ⟨δ, hδ_pos, fun ⟨q', t'⟩ hqt' => hδ (Metric.mem_ball.mp hqt')⟩
    have hShrink_lift : ∀ a U W, OpModDomLiftsInto Q_C x a U W → ∀ pt ∈ W,
        ∃ (V0 : Set H3ModQ) (rZ0 rTh0 : ℝ), IsOpen V0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V0 ∧
          V0 ⊆ (V a) ∧
          0 < rZ0 ∧ rZ0 ≤ (rZ a) ∧
          0 < rTh0 ∧ rTh0 ≤ (rTh a) ∧
          {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0} ⊆ W ∧
          Set.MapsTo ((φ_st a) x) (h3Tube V0 rZ0 rTh0) U := by
      intro a U W hL pt hpt
      have hSa := hSt_x x hx a
      have hpt1 : (pt.1, (1 : ℂ)) ∈ W := by
        have h := (hL.2.2.2.2.1 pt hpt).2 (pt.2)⁻¹ (inv_ne_zero (hL.2.2.2.2.1 pt hpt).1)
        rwa [inv_mul_cancel₀ (hL.2.2.2.2.1 pt hpt).1] at h
      have hIn1 := hL.2.2.2.2.2.2 (pt.1, 1) hpt1
      let q0 : H3ModQ := ![pt.1.1, pt.1.2]
      have hq0V : q0 ∈ (V a) := hDom_in_V x hx a pt.1 hIn1.1
      let pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
      have hpt0_mem : pt0 ∈ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
        ⟨one_ne_zero, by have : h3BaseQ pt0 = q0 := (by ext m; fin_cases m <;> rfl); rw [this]; exact hq0V,
         by simp [pt0, hSa.2.1], by simp [pt0, hSa.2.2.1], by simp [pt0, hSa.2.2.1]⟩
      obtain ⟨t', ht'_ne, hφ0⟩ := hSa.2.2.2.2.2.2.2.2.2.2.2.2.1 pt0
        ⟨hpt0_mem, ⟨by simp [pt0], by simp [pt0], by simp [pt0], by simp [pt0]⟩⟩ (by exact hIn1.1)
      have hφ0_U : (φ_st a) x pt0 ∈ U := by
        rw [hφ0]; have hq2 : (h3BaseQ pt0 0, h3BaseQ pt0 1) = pt.1 := rfl; rw [hq2]
        have h1 := hL.2.1 _ hIn1.2 t' ht'_ne
        have heq : ((f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) 1).1,
            t' • (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) 1).2) =
            f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t' :=
          Prod.ext rfl (by ext m; fin_cases m <;> simp [f1ContactToPhase])
        rwa [heq] at h1
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ((hSa.2.2.2.2.1 pt0 hpt0_mem).continuousAt.preimage_mem_nhds (hL.1.mem_nhds hφ0_U))
      obtain ⟨εW, hεW_pos, hεW⟩ := Metric.isOpen_iff.mp hL.2.2.2.1 (pt.1, 1) hpt1
      obtain ⟨εV, hεV_pos, hεV⟩ := Metric.isOpen_iff.mp hSa.1 q0 hq0V
      let ε := min (min εW εV) (δ / 2); let rZ0 := min ((rZ a)) (δ / 2); let rTh0 := min ((rTh a)) (δ / 2)
      refine ⟨Metric.ball q0 ε, rZ0, rTh0, Metric.isOpen_ball, Metric.mem_ball_self (lt_min (lt_min hεW_pos hεV_pos) (half_pos hδ_pos)),
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hεV,
        lt_min hSa.2.1 (half_pos hδ_pos), min_le_left _ _, lt_min hSa.2.2.1 (half_pos hδ_pos), min_le_left _ _,
        fun p ⟨hpV, hpt0⟩ => by
          have hp1 : (p.1, (1 : ℂ)) ∈ W := by
            apply hεW; rw [Metric.mem_ball, Prod.dist_eq, dist_self]; refine max_lt ?_ hεW_pos
            rw [Prod.dist_eq]; refine max_lt ?_ ?_
            · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) q0 0).trans_lt (Metric.mem_ball.mp hpV)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
            · exact ((dist_le_pi_dist (![p.1.1, p.1.2] : H3ModQ) q0 1).trans_lt (Metric.mem_ball.mp hpV)).trans_le ((min_le_left _ _).trans (min_le_left _ _))
          have h := (hL.2.2.2.2.1 _ hp1).2 p.2 hpt0; rwa [mul_one] at h,
        fun w hw => by
          have hwBig : w ∈ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
            ⟨hw.1, hεV (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw.2.1),
             lt_of_lt_of_le hw.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hw.2.2.2.2 (min_le_left _ _)⟩
          have hp0 := hw.1
          let wn : F1PhasePt := (w.1, (w.2 0)⁻¹ • w.2)
          have hdist : dist wn pt0 < δ := by
            rw [Prod.dist_eq]; refine max_lt ?_ ?_
            · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
              · simpa [wn, pt0, dist_zero_right] using lt_of_lt_of_le hw.2.2.1 ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · exact ((dist_le_pi_dist (h3BaseQ w) q0 0).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · exact ((dist_le_pi_dist (h3BaseQ w) q0 1).trans_lt (Metric.mem_ball.mp hw.2.1)).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
            · rw [dist_pi_lt_iff hδ_pos]; intro m; fin_cases m
              · simp [wn, pt0, inv_mul_cancel₀ hp0, hδ_pos]
              · have h1 : ‖(w.2 0)⁻¹ * w.2 1‖ < rTh0 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.1
                simpa [wn, pt0, dist_zero_right] using h1.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
              · have h2 : ‖(w.2 0)⁻¹ * w.2 2‖ < rTh0 := by rw [mul_comm, ← div_eq_mul_inv]; exact hw.2.2.2.2
                simpa [wn, pt0, dist_zero_right] using h2.trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
          have hMem := hδ hdist
          dsimp only [wn] at hMem; rw [hSa.2.2.2.2.2.2.2.2.2.1 w hwBig (w.2 0)⁻¹ (inv_ne_zero hp0)] at hMem
          have hC := hL.2.1 _ hMem (w.2 0) hp0; simpa only [smul_smul, mul_inv_cancel₀ hp0, one_smul] using hC⟩
    have hSym0_x : h4HasOrder0SymbolLawAt Q_C x := by
      intro a U W P v hL hP hv pt hpt
      obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
      have hSa := hSt_x x hx a
      have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
      have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
        fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
      have hStP := (hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0).2.2.2.2.1 0 P hP
      let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
      have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
        continuous_pi fun m => by fin_cases m; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
      have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
      have hv0 := h4c1_opModIsAnalytic_mono hOW0 (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩) hW0sub hv
      have hpr := h4c1_germStdModAct_principal0 h4b2 hOV0 hrZ0 hrTh0 hOW0 (fun p hp => ⟨hp.2, hp.1⟩) hStP.1 hv0 pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩
      let pt0 : F1PhasePt := (![0, pt.1.1, pt.1.2], ![1, 0, 0])
      have hpt0_mem : pt0 ∈ h3Tube V0 rZ0 rTh0 := ⟨one_ne_zero, hptV0, by simp [pt0, hrZ0], by simp [pt0, hrTh0], by simp [pt0, hrTh0]⟩
      have hSt_pr := hStP.2 pt0 hpt0_mem
      have hIn_pt := (hL.2.2.2.2.2.2 pt hpt).1
      obtain ⟨t', ht'_ne, hφ0⟩ := hSa.2.2.2.2.2.2.2.2.2.2.2.2.1 pt0
        ⟨hT0_st hpt0_mem, ⟨by simp [pt0], by simp [pt0], by simp [pt0], by simp [pt0]⟩⟩ (by exact hIn_pt)
      have hq2 : (h3BaseQ pt0 0, h3BaseQ pt0 1) = pt.1 := rfl
      rw [hq2] at hφ0
      have hHom0 := (hP.2.2.2.1 0).2 (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t')
        (by rw [← hφ0]; exact hMap0 hpt0_mem) (pt.2 / t') (div_ne_zero (hL.2.2.2.2.1 pt hpt).1 ht'_ne)
      have hScale : ((f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t').1,
          (pt.2 / t') • (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t').2) =
          f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) pt.2 :=
        Prod.ext rfl (by ext m; fin_cases m <;> simp [f1ContactToPhase, div_mul_cancel₀ _ ht'_ne] <;> field_simp [ht'_ne])
      rw [hScale, Nat.cast_zero, sub_zero, zpow_zero, one_mul] at hHom0
      dsimp only [Q_C, O_pre, modAct]
      rw [hpr, hSt_pr]; dsimp only; rw [hφ0]
      have hP0_eq : f1Principal 0 P (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) t') =
          f1Principal 0 P (f1ContactToPhase (atlasCoord C1.phi (C1.Q x (modPatch a).1 (modPatch a).2 pt.1) a) pt.2) := by
        simpa [f1Piece, f1ToDrop, f1Principal] using hHom0.symm
      rw [hP0_eq]
    have hTau_x := hTau_fn x hx
    have hCont_q : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
      continuous_pi fun m => by fin_cases m; exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst
    -- Each compact angular closure in the actual chart permits a single
    -- positive pair of transverse radii, with the original forward maps.
    have hWindow (a : Fin n1) (q : ℂ × ℂ) (V' : Set H3ModQ)
        (ho : IsOpen V') (hc : IsPreconnected V') (hq : (![q.1,q.2] : H3ModQ) ∈ V')
        (hk : IsCompact (closure V'))
        (hd : ∀ z ∈ closure V', ((z 0,z 1),(1 : ℂ)) ∈ Q_C.modDom x a) :
        ∃ r θ, H1ChosenStraighteningV1 Q_C x a q V' r θ (φ_st a x) (straight a x) id id := by
        have hL_full : OpModDomLiftsInto Q_C x a (UOp a) (Q_C.modDom x a) :=
          ⟨(hUOp_oc a).1, (hUOp_oc a).2, Subset.rfl, hDom_open a, fun p hp => ⟨hp.1, fun c hc => ⟨mul_ne_zero hc hp.1, hp.2⟩⟩,
           Subset.rfl, fun p hp => ⟨hp.2, ⟨h4c1_contactToPhase_in_sector _ hp.1, by rw [h4c1_phaseToContact_contactToPhase _ hp.1]; exact (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ hp.2)⟩⟩⟩
        let Fits := fun D : Set H3ModQ => ∃ r θ : ℝ, 0 < r ∧ 0 < θ ∧
          h3Tube D r θ ⊆ h3Tube (V a) (rZ a) (rTh a) ∧ MapsTo (φ_st a x) (h3Tube D r θ) (UOp a)
        have hfit : Fits (closure V') := by
          refine hk.induction_on (p := Fits) ?_ ?_ ?_ ?_
          · exact ⟨1,1,one_pos,one_pos,fun _ h => False.elim h.2.1,fun _ h => False.elim h.2.1⟩
          · rintro D E h ⟨r,θ,hr,hθ,hsub,hmap⟩
            exact ⟨r,θ,hr,hθ,fun _ hw => hsub ⟨hw.1,h hw.2.1,hw.2.2⟩,
              fun _ hw => hmap ⟨hw.1,h hw.2.1,hw.2.2⟩⟩
          · rintro D E ⟨r,θ,hr,hθ,hsub,hmap⟩ ⟨u,δ,hu,hδ,hsub',hmap'⟩
            have hIncl : h3Tube (D ∪ E) (min r u) (min θ δ) ⊆ h3Tube D r θ ∪ h3Tube E u δ := by
              intro w hw
              rcases hw.2.1 with h | h
              · exact Or.inl ⟨hw.1,h, (lt_min_iff.mp hw.2.2.1).1, (lt_min_iff.mp hw.2.2.2.1).1,
                  (lt_min_iff.mp hw.2.2.2.2).1⟩
              · exact Or.inr ⟨hw.1,h, (lt_min_iff.mp hw.2.2.1).2, (lt_min_iff.mp hw.2.2.2.1).2,
                  (lt_min_iff.mp hw.2.2.2.2).2⟩
            exact ⟨_,_,lt_min hr hu,lt_min hθ hδ,hIncl.trans (union_subset hsub hsub'),
              fun _ hw => (hIncl hw).elim (fun h => hmap h) (fun h => hmap' h)⟩
          · intro z hz
            obtain ⟨D, r, θ, hD, hzD, hDV, hr, hr', hθ, hθ', _, hm⟩ :=
              hShrink_lift a _ _ hL_full _ (hd z hz)
            have he : (![z 0,z 1] : H3ModQ) = z := by ext m; fin_cases m <;> rfl
            change (![z 0,z 1] : H3ModQ) ∈ D at hzD
            rw [he] at hzD
            exact ⟨D, mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hzD), r,θ,hr,hθ,
              fun _ hw => ⟨hw.1,hDV hw.2.1,hw.2.2.1.trans_le hr',
                hw.2.2.2.1.trans_le hθ',hw.2.2.2.2.trans_le hθ'⟩,hm⟩
        obtain ⟨rZ0, rTh0, hrZ0, hrTh0, hIn, hMap⟩ := hfit
        have hSa := hSt_x x hx a
        have hTube_st : h3Tube V' rZ0 rTh0 ⊆ h3Tube (V a) (rZ a) (rTh a) :=
          fun _ hw => hIn ⟨hw.1,subset_closure hw.2.1,hw.2.2⟩
        refine ⟨rZ0, rTh0, ho, hc, hq, hrZ0, hrTh0,
          fun z hz t ht => ⟨ht,(hd z (subset_closure hz)).2⟩,
          hSa.2.2.2.2.1.mono hTube_st, fun _ hw => hMap ⟨hw.1,subset_closure hw.2.1,hw.2.2⟩,
          fun w hw => hSa.2.2.2.2.2.2.2.2.2.1 w (hTube_st hw), fun w hw => hSa.2.2.2.2.2.2.2.2.2.2.2.1 w (hTube_st hw),
          fun w hw => hSa.2.2.2.2.2.2.2.2.2.2.2.2.1 w ⟨hTube_st hw.1, hw.2⟩ (hd _ (subset_closure hw.1.2.1)).2,
          fun V1 V2 hO1 hC1 hV1 hO2 hC2 hV2 hM => hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hO1 hC1 hV1 hO2 hC2 (hV2.trans hTube_st) hM,
          fun V'' hOV'' hV''sub => ⟨fun _ _ _ _ _ h => ⟨h, h⟩, fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
            fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ h => ⟨h, h⟩, fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
            fun U' rZ1 rTh1 hrZ1 hrZ1' hrTh1 hrTh1' hOU' hCU' hU'sub hM m d P v hP hv => by
              have hT1 := h4c1_h3Tube_open_conic hOV'' hrZ1 hrTh1
              have hT1_st : h3Tube V'' rZ1 rTh1 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
                fun w hw => hTube_st ⟨hw.1, hV''sub hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ1', lt_of_lt_of_le hw.2.2.2.1 hrTh1', lt_of_lt_of_le hw.2.2.2.2 hrTh1'⟩
              have hP_st := (hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U' (h3Tube V'' rZ1 rTh1) hOU' hCU' hU'sub hT1.1 hT1.2.1 hT1_st hM).2.2.2.2.1 m P hP |>.1
              have hOW'' : IsOpen {pt ∈ Q_C.modDom x a | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} :=
                (hDom_open a).inter (hOV''.preimage hCont_q)
              exact h4b2.1.2.2 V'' rZ1 rTh1 _ m d _ v hOV'' hrZ1 hrTh1 hOW'' (fun p hp => ⟨hp.1.1, hp.2⟩) hP_st hv⟩⟩
    refine ⟨⟨fun a => ⟨hDom_open a, fun pt hpt => ⟨hpt.1, fun c hc => ⟨mul_ne_zero hc hpt.1, hpt.2⟩⟩⟩,
      fun _ _ _ => Iff.rfl,
      fun a pt hpt => ⟨h4c1_contactToPhase_in_sector _ hpt.1, by rw [h4c1_phaseToContact_contactToPhase _ hpt.1]; exact (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ hpt.2)⟩,
      hCov x hx,
      -- 9 modAct laws via hShrink_lift + h4c1_germStdModAct_laws + h4c1_opModIsAnalytic_of_local!
      fun a U W m d P1 P2 m1 m2 hL hP1 hP2 hm1 hm2 hPe hme k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        exact (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).1 m d _ _ m1 m2
          (hL_st.2.2.2.2.1 m P1 hP1).1 (hL_st.2.2.2.2.1 m P2 hP2).1
          (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1) (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2)
          (hL_st.1 P1 P2 hPe) (fun k' p hp => hme k' p (hW0sub hp)) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩,
      fun a U W m d P v hL hP hv => h4c1_opModIsAnalytic_of_local hL.2.2.2.1 hL.2.2.2.2.1 fun pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        exact ⟨W0, ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩, hW0sub,
          (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).2.1 m d _ v
            (hL_st.2.2.2.2.1 m P hP).1 (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv)⟩,
      fun a U W d v hL hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 0 d _ f1ZOne v v (hL_st.2.2.2.2.1 0 f1ZOne (h4c1_f1ZOne_analytic hL.1 hL.2.1)).1 (h4c1_f1ZOne_analytic hT0.1 hT0.2.1) hv0 hv0 hL_st.2.1 (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.1 d v hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m1 m2 d P Q v hL hP hQ hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hP0 := (hL_st.2.2.2.2.1 m1 P hP).1; have hQ0 := (hL_st.2.2.2.2.1 m2 Q hQ).1
        have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 (m1 + m2) d _ _ v v (hL_st.2.2.2.2.1 (m1 + m2) _ (h4c1_f1ZProd_analytic hF1 hP hQ)).1
            (h4c1_f1ZProd_analytic hF1 hP0 hQ0) hv0 hv0 (hL_st.2.2.2.2.2.1 m1 m2 P Q hP hQ) (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.2.1 m1 m2 d _ _ v hP0 hQ0 hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m d P1 P2 v hL hP1 hP2 hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hP10 := (hL_st.2.2.2.2.1 m P1 hP1).1; have hP20 := (hL_st.2.2.2.2.1 m P2 hP2).1
        have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 m d _ _ v v (hL_st.2.2.2.2.1 m _ (h4c1_f1ZAdd_analytic hP1 hP2)).1
            (h4c1_f1ZAdd_analytic hP10 hP20) hv0 hv0 (hL_st.2.2.1 P1 P2) (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.2.2.1 m d _ _ v hP10 hP20 hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m d c P v hL hP hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
        have hLaws := h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)
        have hP0 := (hL_st.2.2.2.2.1 m P hP).1; have hv0 := h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv
        exact (hLaws.1 m d _ _ v v (hL_st.2.2.2.2.1 m _ (h4c1_f1ZSmul_analytic hP)).1
            (h4c1_f1ZSmul_analytic hP0) hv0 hv0 (hL_st.2.2.2.1 c P) (fun _ _ _ => rfl) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩).trans
          (hLaws.2.2.2.2.2.1 m d c _ v hP0 hv0 k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩),
      fun a U W m d P m1 m2 hL hP hm1 hm2 k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
        exact (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).2.2.2.2.2.2.1 m d _ m1 m2
          (hL_st.2.2.2.2.1 m P hP).1 (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm1) (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hm2) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩,
      fun a U W m d c P v hL hP hv k pt hpt => by
        obtain ⟨V0, rZ0, rTh0, hOV0, hptV0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a U W hL pt hpt
        have hSa := hSt_x x hx a; have hT0 := h4c1_h3Tube_open_conic hOV0 hrZ0 hrTh0
        have hT0_st : h3Tube V0 rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        have hL_st := hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U (h3Tube V0 rZ0 rTh0) hL.1 hL.2.1 hL.2.2.1 hT0.1 hT0.2.1 hT0_st hMap0
        let W0 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V0 ∧ p.2 ≠ 0}
        have hOW0 : IsOpen W0 := (hOV0.preimage hCont_q).inter (isOpen_ne.preimage continuous_snd)
        have hCW0 : ∀ p ∈ W0, p.2 ≠ 0 ∧ ∀ c' : ℂ, c' ≠ 0 → (p.1, c' * p.2) ∈ W0 := fun p hp => ⟨hp.2, fun c' hc' => ⟨hp.1, mul_ne_zero hc' hp.2⟩⟩
        exact (h4c1c.1 V0 rZ0 rTh0 W0 hOV0 hrZ0 hrTh0 hOW0 hCW0 (fun p hp => ⟨hp.2, hp.1⟩)).2.2.2.2.2.2.2 m d c _ v
          (hL_st.2.2.2.2.1 m P hP).1 (h4c1_opModIsAnalytic_mono hOW0 hCW0 hW0sub hv) k pt ⟨hptV0, (hL.2.2.2.2.1 pt hpt).1⟩,
      fun a U W P v hL hP hFU hv pt hpt => by
        rw [hSym0_x a U W P v hL hP hv pt hpt]; dsimp only [f1Principal]; rw [hFU.2 _ (hL.2.2.2.2.2.2 pt hpt).2, one_mul],
      -- Clause (3): local straightening around every pt0 ∈ Q_C.modDom x a with iso = isoInv = id!
      fun a pt0 hpt0 => by
        have hL_full : OpModDomLiftsInto Q_C x a (UOp a) (Q_C.modDom x a) :=
          ⟨(hUOp_oc a).1, (hUOp_oc a).2, Subset.rfl, hDom_open a, fun p hp => ⟨hp.1, fun c hc => ⟨mul_ne_zero hc hp.1, hp.2⟩⟩,
           Subset.rfl, fun p hp => ⟨hp.2, ⟨h4c1_contactToPhase_in_sector _ hp.1, by rw [h4c1_phaseToContact_contactToPhase _ hp.1]; exact (hAt1.2.1 a _).2 (hAt1.2.2.2.2.1 _ _ hp.2)⟩⟩⟩
        obtain ⟨V0, rZ0, rTh0, hOV0, hpt0V0, hV0st, hrZ0, hrZ0', hrTh0, hrTh0', hW0sub, hMap0⟩ := hShrink_lift a (UOp a) (Q_C.modDom x a) hL_full pt0 hpt0
        obtain ⟨ε0, hε0_pos, hε0⟩ := Metric.isOpen_iff.mp hOV0 ![pt0.1.1, pt0.1.2] hpt0V0
        let V' := Metric.ball ![pt0.1.1, pt0.1.2] ε0
        have hSa := hSt_x x hx a
        have hTube_st : h3Tube V' rZ0 rTh0 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
          fun w hw => ⟨hw.1, hV0st (hε0 hw.2.1), lt_of_lt_of_le hw.2.2.1 hrZ0', lt_of_lt_of_le hw.2.2.2.1 hrTh0', lt_of_lt_of_le hw.2.2.2.2 hrTh0'⟩
        refine ⟨V', rZ0, rTh0, (φ_st a) x, (straight a) x, id, id,
          Metric.isOpen_ball, (convex_ball _ _).isPreconnected, Metric.mem_ball_self hε0_pos, hrZ0, hrTh0,
          fun q hq t ht => hW0sub ⟨by have : (![q 0, q 1] : H3ModQ) = q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hε0 hq, ht⟩,
          hSa.2.2.2.2.1.mono hTube_st, fun w hw => hMap0 ⟨hw.1, hε0 hw.2.1, hw.2.2⟩,
          fun q hq => hSa.2.2.2.2.2.2.2.2.2.1 q (hTube_st hq), fun q hq => hSa.2.2.2.2.2.2.2.2.2.2.2.1 q (hTube_st hq),
          fun q ⟨hq1, hq2⟩ => by
            have hIn_q := (hW0sub (a := ((h3BaseQ q 0, h3BaseQ q 1), 1)) ⟨by have : (![h3BaseQ q 0, h3BaseQ q 1] : H3ModQ) = h3BaseQ q := (by ext m; fin_cases m <;> rfl); rw [this]; exact hε0 hq1.2.1, one_ne_zero⟩).2
            exact hSa.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨hTube_st hq1, hq2⟩ hIn_q,
          fun V1 V2 hO1 hC1 hV1 hO2 hC2 hV2 hM => hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hO1 hC1 hV1 hO2 hC2 (hV2.trans hTube_st) hM,
          fun V'' hOV'' hV''sub => ⟨fun _ _ _ _ _ h => ⟨h, h⟩, fun _ _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
            fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ h => ⟨h, h⟩, fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
            fun U' rZ1 rTh1 hrZ1 hrZ1' hrTh1 hrTh1' hOU' hCU' hU'sub hM m d P v hP hv => by
              have hT1 := h4c1_h3Tube_open_conic hOV'' hrZ1 hrTh1
              have hT1_st : h3Tube V'' rZ1 rTh1 ⊆ h3Tube ((V a)) ((rZ a)) ((rTh a)) :=
                fun w hw => hTube_st ⟨hw.1, hV''sub hw.2.1, lt_of_lt_of_le hw.2.2.1 hrZ1', lt_of_lt_of_le hw.2.2.2.1 hrTh1', lt_of_lt_of_le hw.2.2.2.2 hrTh1'⟩
              have hP_st := (hSa.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U' (h3Tube V'' rZ1 rTh1) hOU' hCU' hU'sub hT1.1 hT1.2.1 hT1_st hM).2.2.2.2.1 m P hP |>.1
              have hOW'' : IsOpen {pt ∈ Q_C.modDom x a | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} :=
                (hDom_open a).inter (hOV''.preimage hCont_q)
              exact h4b2.1.2.2 V'' rZ1 rTh1 _ m d _ v hOV'' hrZ1 hrTh1 hOW'' (fun p hp => ⟨hp.1.1, hp.2⟩) hP_st hv⟩⟩,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.2.2.1,
      by dsimp only [Q_C]; rw [dite_eq_left hx]; exact hTau_x.2.2.2.2.2,
      -- Clause (5): skyFrame0 transition law
      fun a pt hpt => by
        have hf := hFrame a x pt.1 hx hpt.2
        exact ⟨hf.1.comp (analyticAt_const.prod analyticAt_id), hf.2⟩,
      fun a b pt hpt => by
        dsimp only [Q_C, O_pre, rootTrans]
        rw [h4c1_p1p1Coord_self]
        exact hFrameTrans x a b pt.1 hx hpt.2.1 hpt.2.2.1 hpt.2.2.2.1 hpt.2.2.2.2.1⟩, hSym0_x, hWindow⟩
  have hMod : OpIsLocallyStandardModuleV2 Q_C := by
    refine ⟨W, hWN, hWO, fun x hx => (hMod_and_sym x hx).1,
      fun a x hx pt hpt => (hFrame a x pt.1 hx hpt.2).1,
      fun a b ab1 ab2 x hx p ha hb => ?_,
      fun a ab1 ab2 x hx p ha => by dsimp only [Q_C, O_pre, rootTrans, rootSquareId]; rw [h4c1_rootTrans_self]; exact ⟨rfl, one_pow 2⟩,
      fun a b c ab1 ab2 x hx p ha hb hc => ?_,
      fun a b x σ τ p hx h1 h2 ha hb => ?_,
      fun _ _ => ⟨analyticOnNhd_const, fun _ _ => one_ne_zero⟩,
      fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1,
      fun _ _ => ⟨fun _ _ x _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩, fun _ _ _ _ => one_ne_zero, fun _ _ _ => rfl, fun _ _ _ _ _ => one_mul 1⟩,
      fun _ _ _ _ => analyticOnNhd_const, analyticOnNhd_const, fun _ _ => one_ne_zero,
      ⟨fun _ _ _ => 1, fun _ _ => ⟨fun _ x _ => ⟨1, zero_lt_one, fun _ _ _ => rfl⟩, fun _ _ _ => one_ne_zero, fun _ _ _ _ => by simp [Q_C, O_pre, f1TrivialConeLocalSystem]⟩,
       fun _ _ _ => analyticOnNhd_const, fun _ _ => rfl⟩⟩
    · -- Helper: p avoids D_inf(modPatch a) and D_inf(modPatch b)
      have ha_n := hAngles x hx a ab1 ab2 p ha
      have hb_n := hAngles x hx b ab1 ab2 p hb
      have hNz_ab : (ab1 ≠ (modPatch a).1 → p.1 ≠ 0) ∧ (ab2 ≠ (modPatch a).2 → p.2 ≠ 0) ∧
          ((modPatch a).1 ≠ (modPatch b).1 → (p1p1Coord (ab1, ab2) (modPatch a) p).1 ≠ 0) ∧
          ((modPatch a).2 ≠ (modPatch b).2 → (p1p1Coord (ab1, ab2) (modPatch a) p).2 ≠ 0) := by
        refine ⟨ha_n.1, ha_n.2, fun h => ?_, fun h => ?_⟩
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hb_n.1 (he ▸ h); exact inv_ne_zero (ha_n.1 he)
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hb_n.2 (he ▸ h); exact inv_ne_zero (ha_n.2 he)
      have hpc_ana : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => p1p1Coord (ab1, ab2) (modPatch a) xp.2) (x, p) := by
        refine AnalyticAt.prod ?_ ?_
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
          · exact analyticAt_fst.comp analyticAt_snd
          · exact (analyticAt_fst.comp analyticAt_snd).inv (hNz_ab.1 h)
        · dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with h
          · exact analyticAt_snd.comp analyticAt_snd
          · exact (analyticAt_snd.comp analyticAt_snd).inv (hNz_ab.2.1 h)
      have hrt_ana : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => rootTrans a b xp.1 ab1 ab2 xp.2) (x, p) := by
        dsimp only [rootTrans, h4P1RootTrans]
        have hf1 : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => if (modPatch a).1 = (modPatch b).1 then (1 : ℂ) else h4P1Phase (modPatch a).1 / h4P1Phase (modPatch b).1 * (p1p1Coord (ab1, ab2) (modPatch a) xp.2).1⁻¹) (x, p) := by
          split_ifs with h; exact analyticAt_const; exact analyticAt_const.mul ((analyticAt_fst.comp hpc_ana).inv (hNz_ab.2.2.1 h))
        have hf2 : AnalyticAt ℂ (fun xp : MPt × (ℂ × ℂ) => if (modPatch a).2 = (modPatch b).2 then (1 : ℂ) else h4P1Phase (modPatch a).2 / h4P1Phase (modPatch b).2 * (p1p1Coord (ab1, ab2) (modPatch a) xp.2).2⁻¹) (x, p) := by
          split_ifs with h; exact analyticAt_const; exact analyticAt_const.mul ((analyticAt_snd.comp hpc_ana).inv (hNz_ab.2.2.2 h))
        exact hf1.mul hf2
      exact ⟨hrt_ana, h4c1_rootTrans_ne_zero (modPatch a) (modPatch b) _ hNz_ab.2.2.1 hNz_ab.2.2.2, rfl, (mul_one _).symm⟩
    · have ha_n := hAngles x hx a ab1 ab2 p ha
      have hb_n := hAngles x hx b ab1 ab2 p hb
      have hc_n := hAngles x hx c ab1 ab2 p hc
      have hCoc : rootTrans a b x ab1 ab2 p * rootTrans b c x ab1 ab2 p = rootTrans a c x ab1 ab2 p := by
        dsimp only [rootTrans]
        rw [← h4c1_p1p1Coord_comp (ab1, ab2) (modPatch a) (modPatch b) p ha_n.1 ha_n.2]
        exact h4c1_rootTrans_cocycle (modPatch a) (modPatch b) (modPatch c) (p1p1Coord (ab1, ab2) (modPatch a) p)
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hb_n.1 (he ▸ h); exact inv_ne_zero (ha_n.1 he))
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hb_n.2 (he ▸ h); exact inv_ne_zero (ha_n.2 he))
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hc_n.1 (he ▸ h); exact inv_ne_zero (ha_n.1 he))
          (fun h => by dsimp only [p1p1Coord, p1FactorCoord]; split_ifs with he; exact hc_n.2 (he ▸ h); exact inv_ne_zero (ha_n.2 he))
      exact ⟨hCoc, by dsimp only [Q_C, O_pre, rootSquareId]; rw [← mul_pow, hCoc]⟩
    · have hEq_c : p1p1Coord τ (modPatch a) (p1p1Coord σ τ p) = p1p1Coord σ (modPatch a) p :=
        h4c1_p1p1Coord_comp σ τ (modPatch a) p h1 h2
      dsimp only [Q_C, O_pre, rootTrans, rootSquareId]; rw [hEq_c]; exact ⟨rfl, rfl⟩
  have hMargins : OpHasSymbolAndRootMargins Q_C := by
    refine ⟨fun a b K hK hKsub => ?_, ?_⟩
    · have hLocOp := hSQ.2.2.2.2.1
      have hLY : ∀ c : Fin 3, ∃ M A : ℝ, f1DropHasGevrey K (f1ToDrop 0 (Q_C.phiOp a b (f1ZCoordY c))) M A := fun c =>
        ((hLocOp a b).2.2.2.2.1 0 (f1ZCoordY c) (h4c1_f1ZCoordY_analytic (hUOp_oc b).1 (hUOp_oc b).2 c)).1.2.2.2.2 K hK hKsub
      have hLP : ∀ c : Fin 3, ∃ M A : ℝ, f1DropHasGevrey K (f1ToDrop 1 (Q_C.phiOp a b (f1ZCoordP c))) M A := fun c =>
        ((hLocOp a b).2.2.2.2.1 1 (f1ZCoordP c) (h4c1_f1ZCoordP_analytic (hUOp_oc b).1 (hUOp_oc b).2 c)).1.2.2.2.2 K hK hKsub
      choose MY AY hMY using hLY
      choose MP AP hMP using hLP
      let M : ℝ := max (max (MY 0) (max (MY 1) (MY 2))) (max (MP 0) (max (MP 1) (MP 2)))
      let A : ℝ := max (max (AY 0) (max (AY 1) (AY 2))) (max (AP 0) (max (AP 1) (AP 2)))
      have hMY_le : ∀ c : Fin 3, MY c ≤ M := fun c => by fin_cases c <;> simp [M]
      have hMP_le : ∀ c : Fin 3, MP c ≤ M := fun c => by fin_cases c <;> simp [M]
      have hAY_le : ∀ c : Fin 3, AY c ≤ A := fun c => by fin_cases c <;> simp [A]
      have hAP_le : ∀ c : Fin 3, AP c ≤ A := fun c => by fin_cases c <;> simp [A]
      have hM_nn : 0 ≤ M := le_trans (hMY 0).1 (hMY_le 0)
      have hA_pos : 0 < A := lt_of_lt_of_le (hMY 0).2.1 (hAY_le 0)
      refine ⟨M, A, fun c => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩, fun c => ⟨hM_nn, hA_pos, fun r q hq => ?_⟩⟩
      · have hPow := pow_le_pow_left₀ (hMY c).2.1.le (hAY_le c) r
        exact ((hMY c).2.2 r q hq).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul (hMY_le c) hPow (pow_nonneg (hMY c).2.1.le r) hM_nn) (Nat.cast_nonneg _))
      · have hPow := pow_le_pow_left₀ (hMP c).2.1.le (hAP_le c) r
        exact ((hMP c).2.2 r q hq).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul (hMP_le c) hPow (pow_nonneg (hMP c).2.1.le r) hM_nn) (Nat.cast_nonneg _))
    · obtain ⟨Wb, hWb, rLo, rHi, hPos, hOrder, hBnd⟩ := hRootBounds
      refine ⟨Wb, hWb, rLo, rHi, 1, 1, hPos, hOrder, zero_lt_one, le_rfl,
        fun x _ => ?_, ?_⟩
      · change (1 : ℝ) ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
        simp
      · exact hBnd
  have hAdmitted : IsIndependentOperatorObjectV2 Lam Q_C :=
    ⟨hSQ, hPhi_sheaf, hCOp_conj, hDarb1,
     fun a => ⟨fun _ h => h.1, fun _ h => h.2⟩,
     fun a b => ⟨fun _ h => h.2, hSym_maps1 a b⟩,
     fun a b c => (hO3_maps a b c),
     fun _ _ _ _ _ h => h.2.2.2,
     hPhaseCov, hU1_mem, hU1_diag, hU1_coc, hOpToCal.symm ▸ hC1, hMod, hMargins⟩
  exact ⟨Q_C, hOpToCal, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, hAdmitted,
    Filter.mem_of_superset hWN (fun x hx => (hMod_and_sym x hx).2.1),
    rfl, rfl, rfl, rfl, rfl, rfl, hMod_and_sym⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
