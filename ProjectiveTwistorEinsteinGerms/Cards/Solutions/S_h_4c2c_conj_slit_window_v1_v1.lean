module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_conj_slit_window_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Proof of `T_h_4c2c_conj_slit_window_v1` (`S_h_4c2c_conj_slit_window_v1_v1`)

Proves rooted slit-mark compatibility `h4GluedSliceWindowSlitMarkComparisonV1 R c2_C.FMod` on any
rooted slice window `R` of a common-refinement conjugated comparison `c2_C : O1_C → O2_C`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-! ### 1. Compact Atlas, Phase-Space, Conic, and Rooted-Germ Primitives -/

private lemma h4hb_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i

private lemma h4hb_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) :=
  hO.2.2.2.2.2.1 i j

private lemma h4hb_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1

private lemma h4hb_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1

private lemma h4hb_skyAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) :
    IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x :=
  (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).1

private lemma h4hb_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) :
    OpIsLocallyStandardModuleAtV2 O x :=
  (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).2.2

private lemma h4hb_phAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) :
    ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
      (∀ i, AtlasInChart O.OY (O.Q x ab1 ab2 z) i →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.UOp i) ∧
      (∀ i j, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.OOp i j) ∧
      (∀ i j k, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O3Op i j k) ∧
      (∀ i j k l, AtlasInChart O.OY (O.Q x ab1 ab2 z) i → AtlasInChart O.OY (O.Q x ab1 ab2 z) j →
        AtlasInChart O.OY (O.Q x ab1 ab2 z) k → AtlasInChart O.OY (O.Q x ab1 ab2 z) l →
        f1ContactToPhase (atlasCoord O.phiY (O.Q x ab1 ab2 z) i) t ∈ O.O4Op i j k l) :=
  (hSky.choose_spec.2.2.2 x (mem_of_mem_nhds hSky.choose_spec.1)).2.1

private lemma h4hb_ref_cone {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (hRef : IsOpFiniteRefinementV2 O R ref) :
    R.coneLocSys = O.coneLocSys ∧ R.coneFrame = O.coneFrame :=
  ⟨hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma h4hb_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h4hb_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h4hb_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4hb_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4hb_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4hb_mapsTo_congr {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p p' : ι × P9Pt} {q q' : κ × P9Pt}
    (hp : AtlasSame O1 phi1 p p') (hq : AtlasSame O2 phi2 q q')
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hp) hpp0, hp0V, h4hb_same_trans hAt2 hfp0q hq⟩

private lemma h4hb_mapsTo_eval {ι κ : Type}
    {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 →
      AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1)
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h; h4hb_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h4hb_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h4hb_ref_coord_eq {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple α}
    {ref : α → ι} {x : MPt} {ab1 ab2 : Bool} {z : ℂ × ℂ} {a : α}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hNear : h4IsOpRefinementNear O R ref x)
    (hIn : AtlasInChart R.OY (R.Q x ab1 ab2 z) a) :
    AtlasInChart O.OY (O.Q x ab1 ab2 z) (ref a) ∧
    atlasCoord O.phiY (O.Q x ab1 ab2 z) (ref a) = atlasCoord R.phiY (R.Q x ab1 ab2 z) a := by
  have hS := h4hb_same_symm (h4hb_at hO) ((hNear.self_of_nhds.1 ab1 ab2 z).2 a hIn).1
  exact ⟨hS.1, hS.2⟩

private lemma h4hb_ref_transition_coord {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {O_B : IndependentOperatorTuple β} {O_C : IndependentOperatorTuple α}
    {rB : β → ι} {rC : α → ι} {pB : α → β} {x0 : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hNearB : h4IsOpRefinementNear O O_B rB x0) (hNearC : h4IsOpRefinementNear O O_C rC x0)
    {a b : Bool} {z : ℂ × ℂ} {u : α}
    (huC : AtlasInChart O_C.OY (O_C.Q x0 a b z) u) (huB : AtlasInChart O_B.OY (O_B.Q x0 a b z) (pB u)) :
    atlasCoord O_B.phiY (O_B.Q x0 a b z) (pB u) =
      O.phiY (rC u) (rB (pB u)) (atlasCoord O_C.phiY (O_C.Q x0 a b z) u) := by
  have hS1 := ((hNearC.self_of_nhds.1 a b z).2 u huC).1
  have hS2 := ((hNearB.self_of_nhds.1 a b z).2 (pB u) huB).1
  exact (h4hb_same_trans (h4hb_at hO) hS1 (h4hb_same_symm (h4hb_at hO) hS2)).2.symm

private lemma h4hb_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4hb_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> simp [f1ContactToPhase, mul_assoc]

private lemma h4hb_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4hb_c2p_p2c {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  rcases q with ⟨y, p⟩
  ext i <;> fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq0]

private lemma h4hb_symp_p2c {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt}
    (hc : c (f1PhaseToContact q) ≠ 0) (hq : q.2 0 ≠ 0) :
    f1PhaseToContact (f1ContactSymplect Φ c q) = Φ (f1PhaseToContact q) := by
  simpa [f1ContactSymplect] using h4hb_recovers (Φ (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hc) hq)

private lemma h4hb_opCompPhaseMap_p2c {ι κ : Type} {O1 : IndependentOperatorTuple ι}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} {q : F1PhasePt}
    (hq : (opCompPhaseMap O1 h i j q).2 0 ≠ 0) :
    f1PhaseToContact (opCompPhaseMap O1 h i j q) = atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i := by
  have h0 : h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) * q.2 0 ≠ 0 := by
    simpa [opCompPhaseMap, f1ContactToPhase] using hq
  exact h4hb_recovers (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) h0

private lemma h4hb_c2p_symp_mem {U : Set F1PhasePt} (hUc : f1IsConic U)
    {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {y : P9Pt} {t : ℂ}
    (hc : c y ≠ 0) (ht : t ≠ 0) (hMem : f1ContactSymplect Φ c (f1ContactToPhase y t) ∈ U) :
    f1ContactToPhase (Φ y) t ∈ U := by
  have h0 : (f1ContactToPhase y t).2 0 = t := rfl
  have hEq : f1ContactToPhase (Φ y) t =
      ((f1ContactSymplect Φ c (f1ContactToPhase y t)).1, c y • (f1ContactSymplect Φ c (f1ContactToPhase y t)).2) := by
    simp only [f1ContactSymplect, h4hb_recovers y ht, h0]
    rw [← h4hb_c2p_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hEq]; exact hUc _ hMem (c y) hc

private lemma h4hb_conic_c2p_scale {U : Set F1PhasePt} (hUc : f1IsConic U) {y : P9Pt} {t1 t2 : ℂ}
    (ht1 : t1 ≠ 0) (ht2 : t2 ≠ 0) (h : f1ContactToPhase y t1 ∈ U) : f1ContactToPhase y t2 ∈ U := by
  have hEq : f1ContactToPhase y t2 = ((f1ContactToPhase y t1).1, (t2 / t1) • (f1ContactToPhase y t1).2) := by
    rw [← h4hb_c2p_smul, div_mul_cancel₀ _ ht1]
  rw [hEq]; exact hUc _ h (t2 / t1) (div_ne_zero ht2 ht1)

private lemma h4hb_dtgt_conic {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (i : ι) (j : κ) : f1IsConic (opCompDtgt O1 O2 h i j) := fun q hq c hc => by
  have h1 : (q.1, c • q.2) ∈ O2.UOp j := (hO2.1.1 j).2 q hq.1 c hc
  have h2 : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := h4hb_p2c_smul hc
  have h3 : opCompPhaseMap O1 h i j (q.1, c • q.2) =
      ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2) := by
    dsimp only [opCompPhaseMap]; rw [h2]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [show h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) * (c * q.2 0) =
      c * (h.unit i j (atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i) * q.2 0) by ring]
    exact h4hb_c2p_smul _ _ _
  exact ⟨h1, by rw [h2]; exact hq.2.1, by rw [h2]; exact hq.2.2.1, by rw [h3]; exact (hO1.1.1 i).2 _ hq.2.2.2 c hc⟩

private lemma h4hb_fin2_eta (v : H3ModQ) : (![v 0, v 1] : H3ModQ) = v := by
  ext a; fin_cases a <;> rfl

private lemma h4hb_pairC : Continuous (fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ)) :=
  continuous_pi fun | 0 => continuous_fst.comp continuous_fst | 1 => continuous_snd.comp continuous_fst

private lemma h4hb_cone_open {V : Set H3ModQ} (hVo : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hVo.preimage h4hb_pairC).inter (isOpen_ne.preimage continuous_snd)

private lemma h4hb_p2c_contOn : ContinuousOn f1PhaseToContact f1ConicSector := by
  refine continuousOn_pi.mpr fun i => ?_
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h4hb_c2p_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2); exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3); exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4hb_utube_sub {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {y0 : P9Pt} (hy0 : f1ContactToPhase y0 1 ∈ U) :
    ∃ Vy : Set P9Pt, IsOpen Vy ∧ y0 ∈ Vy ∧
      IsOpen {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} ∧
      f1IsConic {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} ∧
      {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} ⊆ U := by
  let Vy : Set P9Pt := {y : P9Pt | f1ContactToPhase y 1 ∈ U}
  have hVyo : IsOpen Vy := hUo.preimage (h4hb_c2p_cont.comp (continuous_id.prodMk continuous_const))
  have hTuo : IsOpen {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} :=
    h4hb_p2c_contOn.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) hVyo
  have hTuc : f1IsConic {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy} := fun z ⟨hz0, hzV⟩ c hc =>
    ⟨by simpa [f1ConicSector] using mul_ne_zero hc hz0, by simpa [h4hb_p2c_smul hc] using hzV⟩
  refine ⟨Vy, hVyo, hy0, hTuo, hTuc, fun z ⟨hz0, hzV⟩ => ?_⟩
  have hEq : z = ((f1ContactToPhase (f1PhaseToContact z) 1).1, z.2 0 • (f1ContactToPhase (f1PhaseToContact z) 1).2) := by
    rw [← h4hb_c2p_smul, mul_one]; exact (h4hb_c2p_p2c hz0).symm
  rw [hEq]; exact hUc _ hzV (z.2 0) hz0

private lemma h4hb_open_atlasIn {ι κ : Type}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
    ContinuousOn (fun y => atlasCoord phi' (f (i, y)) j) {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  have hAux : ∀ y ∈ {y ∈ V i | AtlasInChart O' (f (i, y)) j}, ∃ W, IsOpen W ∧ y ∈ W ∧
      W ⊆ {y ∈ V i | AtlasInChart O' (f (i, y)) j} ∧
      ContinuousOn (fun z => atlasCoord phi' (f (i, z)) j) W := fun y ⟨hyV, hyJ⟩ => by
    rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
    have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
      (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEvIn.self_of_nhds))
        (h4hb_in_same_coord hyJ)).1
    rcases mem_nhds_iff.mp hEvIn with ⟨W0, hW0sub, hW0o, hyW0⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem ((hW0o.inter (hVo i)).mem_nhds ⟨hyW0, hyV⟩)
        (hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk))) with
        ⟨W, hWsub, hWo, hyW⟩
    refine ⟨W, hWo, hyW, fun z hz => ⟨(hWsub hz).1.2,
      (h4hb_same_trans hAt' (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))
        (h4hb_in_same_coord (hWsub hz).2)).1⟩, ?_⟩
    have hContK : ContinuousOn (fun z => atlasCoord phi' (f (i, z)) k) W := fun z hz => by
      rcases hMap.2 (i, z) (hWsub hz).1.2 with ⟨k', hEv', hDiff'⟩
      have hkk : atlasCoord phi' (f (i, z)) k' ∈ O' k' k :=
        (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEv'.self_of_nhds))
          (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))).1
      have hC1 : ContinuousAt (phi' k' k) (atlasCoord phi' (f (i, z)) k') :=
        (hAt'.2.2.2.1 k' k).continuousOn.continuousAt ((hAt'.2.1 k' k).1.mem_nhds hkk)
      have hC2 : ContinuousAt (fun y' => phi' k' k (atlasCoord phi' (f (i, y')) k')) z :=
        ContinuousAt.comp (f := fun y' => atlasCoord phi' (f (i, y')) k') (g := phi' k' k)
          hC1 hDiff'.continuousAt
      refine (hC2.congr ?_).continuousWithinAt
      filter_upwards [hEv', hDiff'.continuousAt.preimage_mem_nhds ((hAt'.2.1 k' k).1.mem_nhds hkk)]
        with w hw' hwO
      exact (h4hb_same_trans hAt' (h4hb_in_same_coord hw') (h4hb_in_same_coord hwO)).2.symm
    exact ((hAt'.2.2.2.1 k j).continuousOn.comp hContK fun z hz => (hWsub hz).2).congr fun z hz =>
      (h4hb_same_trans hAt' (h4hb_in_same_coord (hW0sub (hWsub hz).1.1))
        (h4hb_in_same_coord (hWsub hz).2)).2
  exact ⟨isOpen_iff_mem_nhds.mpr fun y hy =>
      let ⟨W, hWo, hyW, hS, _⟩ := hAux y hy; Filter.mem_of_superset (hWo.mem_nhds hyW) hS,
    fun y hy => let ⟨W, hWo, hyW, _, hC⟩ := hAux y hy
      (hC.continuousAt (hWo.mem_nhds hyW)).continuousWithinAt⟩

private lemma h4hb_p1p1Same_eq_coord {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    (a ≠ s → z.1 ≠ 0) ∧ (b ≠ t → z.2 ≠ 0) ∧ w = p1p1Coord (a, b) (s, t) z :=
  ⟨fun hne => h.1.elim (fun h1 => (hne h1.1).elim) fun h1 => h1.2.1,
   fun hne => h.2.elim (fun h2 => (hne h2.1).elim) fun h2 => h2.2.1,
   Prod.ext (h.1.elim (fun ⟨he, hw⟩ => by simp [p1p1Coord, p1FactorCoord, he, hw])
       fun ⟨hn, _, hw⟩ => by simp [p1p1Coord, p1FactorCoord, hn, hw])
     (h.2.elim (fun ⟨he, hw⟩ => by simp [p1p1Coord, p1FactorCoord, he, hw])
       fun ⟨hn, _, hw⟩ => by simp [p1p1Coord, p1FactorCoord, hn, hw])⟩

private lemma h4hb_p1p1Same_symm {a b s t : Bool} {z w : ℂ × ℂ} (h : P1P1Same a b z s t w) :
    P1P1Same s t w a b z :=
  ⟨h.1.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩),
   h.2.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩) (fun ⟨h1, h2, h3⟩ => Or.inr ⟨h1.symm, h3 ▸ inv_ne_zero h2, by rw [h3, inv_inv]⟩)⟩

private lemma h4hb_p1p1Same_coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) :=
  ⟨if he : σ.1 = τ.1 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h1 he, by simp [p1p1Coord, p1FactorCoord, he]⟩,
   if he : σ.2 = τ.2 then Or.inl ⟨he, by simp [p1p1Coord, p1FactorCoord, he]⟩
    else Or.inr ⟨he, h2 he, by simp [p1p1Coord, p1FactorCoord, he]⟩⟩

private lemma h4hb_p1p1_invol (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord τ σ (p1p1Coord σ τ q) = q := by
  ext <;> simp only [p1p1Coord, p1FactorCoord]
  · by_cases h : σ.1 = τ.1 <;> simp [h, Ne.symm]
  · by_cases h : σ.2 = τ.2 <;> simp [h, Ne.symm]

private lemma h4hb_p1p1_comp (σ τ ρ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord τ ρ (p1p1Coord σ τ q) = p1p1Coord σ ρ q := by
  cases σ; cases τ; cases ρ; rename_i a1 a2 b1 b2 c1 c2
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;>
    simp [p1p1Coord, p1FactorCoord]

private lemma h4hb_p1p1Coord_contAt {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    ContinuousAt (p1p1Coord σ τ) q := by
  refine ContinuousAt.prodMk ?_ ?_
  · simp only [p1FactorCoord]
    by_cases h : σ.1 = τ.1
    · simp only [h, ite_true]; exact continuous_fst.continuousAt
    · simp only [h, ite_false]; exact continuous_fst.continuousAt.inv₀ (h1 h)
  · simp only [p1FactorCoord]
    by_cases h : σ.2 = τ.2
    · simp only [h, ite_true]; exact continuous_snd.continuousAt
    · simp only [h, ite_false]; exact continuous_snd.continuousAt.inv₀ (h2 h)

private lemma h4hb_p1p1H3_contAt {σ τ : P1P1Chart} {q : H3ModQ}
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    ContinuousAt (fun u : H3ModQ =>
      (![(p1p1Coord σ τ (u 0, u 1)).1, (p1p1Coord σ τ (u 0, u 1)).2] : H3ModQ)) q := by
  have hP : ContinuousAt (fun u : H3ModQ => (u 0, u 1)) q :=
    (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
  have hC : ContinuousAt (fun u : H3ModQ => p1p1Coord σ τ (u 0, u 1)) q :=
    ContinuousAt.comp (g := p1p1Coord σ τ) (f := fun u : H3ModQ => (u 0, u 1))
      (h4hb_p1p1Coord_contAt h1 h2) hP
  exact ContinuousAt.comp (g := fun p : (ℂ × ℂ) × ℂ => (![p.1.1, p.1.2] : H3ModQ))
    (f := fun u : H3ModQ => (p1p1Coord σ τ (u 0, u 1), (1 : ℂ)))
    h4hb_pairC.continuousAt (hC.prodMk continuousAt_const)

private lemma h4hb_openPB (σ τ : P1P1Chart) {W0 : Set H3ModQ} (hW0o : IsOpen W0) :
    IsOpen {u : H3ModQ | (σ.1 ≠ τ.1 → u 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord σ τ (u 0, u 1)).1, (p1p1Coord σ τ (u 0, u 1)).2] : H3ModQ) ∈ W0} := by
  let D : Set H3ModQ := (if σ.1 = τ.1 then Set.univ else (fun u : H3ModQ => u 0) ⁻¹' {0}ᶜ) ∩
    (if σ.2 = τ.2 then Set.univ else (fun u : H3ModQ => u 1) ⁻¹' {0}ᶜ)
  have hDo : IsOpen D := IsOpen.inter
    (by split_ifs; exact isOpen_univ; exact (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage (continuous_apply 0))
    (by split_ifs; exact isOpen_univ; exact (isClosed_singleton (x := (0 : ℂ))).isOpen_compl.preimage (continuous_apply 1))
  have hDm : ∀ u ∈ D, (σ.1 ≠ τ.1 → u 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → u 1 ≠ 0) := fun u hu => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hu.1; simp only [h, ↓reduceIte, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at this; exact this
    · have := hu.2; simp only [h, ↓reduceIte, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at this; exact this
  have hC : ContinuousOn (fun u : H3ModQ =>
      (![(p1p1Coord σ τ (u 0, u 1)).1, (p1p1Coord σ τ (u 0, u 1)).2] : H3ModQ)) D :=
    fun u hu => (h4hb_p1p1H3_contAt (hDm u hu).1 (hDm u hu).2).continuousWithinAt
  have hEq : {u : H3ModQ | (σ.1 ≠ τ.1 → u 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → u 1 ≠ 0) ∧
      (![(p1p1Coord σ τ (u 0, u 1)).1, (p1p1Coord σ τ (u 0, u 1)).2] : H3ModQ) ∈ W0} =
      D ∩ (fun u : H3ModQ => (![(p1p1Coord σ τ (u 0, u 1)).1, (p1p1Coord σ τ (u 0, u 1)).2] : H3ModQ)) ⁻¹' W0 :=
    Set.ext fun u => ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨by by_cases h : σ.1 = τ.1 <;> simp [h, h1],
        by by_cases h : σ.2 = τ.2 <;> simp [h, h2]⟩, h3⟩,
      fun ⟨hD, h3⟩ => ⟨(hDm u hD).1, (hDm u hD).2, h3⟩⟩
  rw [hEq]; exact hC.isOpen_inter_preimage hDo hW0o

private lemma h4hb_p1p1_nv_comp {σ τ ρ : P1P1Chart} {q : ℂ × ℂ}
    (h1a : σ.1 ≠ τ.1 → q.1 ≠ 0) (h1b : σ.2 ≠ τ.2 → q.2 ≠ 0)
    (h2a : σ.1 ≠ ρ.1 → q.1 ≠ 0) (h2b : σ.2 ≠ ρ.2 → q.2 ≠ 0) :
    (τ.1 ≠ ρ.1 → (p1p1Coord σ τ q).1 ≠ 0) ∧ (τ.2 ≠ ρ.2 → (p1p1Coord σ τ q).2 ≠ 0) := by
  refine ⟨fun hne => ?_, fun hne => ?_⟩
  · cases hs : σ.1 <;> cases ht : τ.1 <;> cases hr : ρ.1 <;>
      simp_all [p1p1Coord, p1FactorCoord]
  · cases hs : σ.2 <;> cases ht : τ.2 <;> cases hr : ρ.2 <;>
      simp_all [p1p1Coord, p1FactorCoord]

private lemma h4hb_modAn_mono {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {V : Set H3ModQ} {v : OpModSec}
    (hVo : IsOpen (h1SymbolCone V)) (hSub : h1SymbolCone V ⊆ W) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d (h1SymbolCone V) v := by
  have hSubH : opModToH3Set (h1SymbolCone V) ⊆ opModToH3Set W := fun qt hqt => hSub hqt
  have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    ((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun r hr pt hpt => hv.1 r hr pt (hSub hpt),
    hVo.preimage hCont,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hSubH, fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hSubH hqt) c hc⟩,
    fun K hK hKsub => hv.2.2.2.2.2 K hK (hKsub.trans hSubH)⟩

private lemma h4hb_modEq_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 := fun d x hx => (h d x hx).symm

private lemma h4hb_modEq_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h1 : opModEqOn W m1 m2) (h2 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d x hx => (h1 d x hx).trans (h2 d x hx)

private lemma h4hb_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h4hb_opModZero_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W) (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W (fun _ _ _ => (0 : ℂ)) := by
  have hCont : Continuous (fun qt : H3ModPt => ((qt.1 0, qt.1 1), qt.2)) :=
    ((continuous_apply 0).comp continuous_fst |>.prodMk ((continuous_apply 1).comp continuous_fst)).prodMk continuous_snd
  refine ⟨fun _ _ _ _ => rfl, hWo.preimage hCont,
    fun qt hqt c hc => (hWc _ hqt).2 c hc, fun qt hqt => (hWc _ hqt).1,
    fun r => ⟨fun _ _ => analyticAt_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form]⟩,
    fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun _ _ _ => by simp [opModToH3Form]⟩⟩

private lemma h4hb_germ_modAct_firstUnit {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hM : OpIsLocallyStandardModuleAtV2 O x) (hL : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    {P : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hU1 : f1FirstUnitClass U P) (v : H1SymbolSection W) :
    have hv' : opModIsAnalytic 0 W (O.modAct x i P v.val) := by
      simpa using hM.2.2.2.2.2.1 i U W 0 0 P v.val hL hP v.property
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p))
      ⟨U, W, hL, hp, ⟨O.modAct x i P v.val, hv'⟩⟩ : H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U, W, hL, hp, v⟩ := by
  intro hv'
  refine Quot.sound ⟨U, W, hL, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
    ⟨O.modAct x i P v.val, hv'⟩, v, fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound ?_⟩
  have hpr : f1Principal 0 P (h1SymbolSkyLift O x i p) = 1 := hU1.2 _ (hL.2.2.2.2.2.2 p hp).2
  exact H1SymbolFiberRel.balance P hP v
    ⟨fun _ _ _ => 0, h4hb_opModZero_analytic hL.2.2.2.1 hL.2.2.2.2.1⟩
    (fun d q hq => by simp [opModAdd])
    (fun d q hq => by simp [opModAdd, opModSmul, hpr])

private lemma h4hb_germ_restrict {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {U U' : Set F1PhasePt} {W W' : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (hL : OpModDomLiftsInto O x i U W) (hL' : OpModDomLiftsInto O x i U' W')
    (hU : U' ⊆ U) (hW : W' ⊆ W) (hp : p ∈ W) (hp' : p ∈ W')
    (v : H1SymbolSection W) (w : H1SymbolSection W') (hEq : opModEqOn W' v.val w.val) :
    (Quot.mk (H1RootGermRelV1 (O := O) (x := x) (i := i) (p := p)) ⟨U, W, hL, hp, v⟩ :
      H1RootGermV1 O x i p) =
    Quot.mk _ ⟨U', W', hL', hp', w⟩ :=
  Quot.sound ⟨U', W', hL', hp', hU, Subset.rfl, hW, Subset.rfl, w, w, hEq, fun _ _ _ => rfl, rfl⟩

private lemma h4hb_skyFrame_rootTrans {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hM : OpIsLocallyStandardModuleAtV2 O x)
    {i j : ι} {pt : (ℂ × ℂ) × ℂ} (hpt : pt ∈ opModDomOv O x i j) :
    let σ := O.modPatch i; let τ := O.modPatch j
    O.rootTrans i j x σ.1 σ.2 pt.1 =
      O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) * O.skyFrame x i pt.1 /
        O.skyFrame x j (p1p1Coord σ τ pt.1) ∧
    O.rootTrans i j x σ.1 σ.2 pt.1 ≠ 0 := by
  intro σ τ
  have hEq := hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i j pt hpt
  have hsf1 := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i pt hpt.1).2
  have hsf2 := (hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j _ hpt.2.2.2.2.2.2).2
  have hpt2 : pt.2 ≠ 0 := ((hM.1 i).2 pt hpt.1).1
  have hp2c : f1PhaseToContact (f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) pt.2) =
      atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i := h4hb_recovers _ hpt2
  have hcne : O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) ≠ 0 := by
    rw [← hp2c]; exact h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) ((h4hb_oop hO i j).1 hpt.2.2.2.2.2.1)
  have hF : O.rootTrans i j x σ.1 σ.2 pt.1 =
      O.cY i j (atlasCoord O.phiY (O.Q x σ.1 σ.2 pt.1) i) * O.skyFrame x i pt.1 /
        O.skyFrame x j (p1p1Coord σ τ pt.1) :=
    eq_div_of_mul_eq hsf2 hEq.symm
  exact ⟨hF, by rw [hF]; exact div_ne_zero (mul_ne_zero hcne hsf1) hsf2⟩

private lemma h4hb_slitRead_eq_of_angular {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    {q : H3ModQ} {Is It : F1ConeCoverIdx} {zs zt : F1QuadricPt}
    {ps pt : (ℂ × ℂ) × ℂ} (_hps : ps = h1RootOpMarkV1 Is zs) (_hpt : pt = h1RootOpMarkV1 It zt)
    (hps1 : ps.1 = (R.P.angle q 0, R.P.angle q 1)) (hpt1 : pt.1 = (q 0, q 1))
    {angS angT : ℂ}
    (hCF1 : O1.coneFrame 0 ≠ 0) (hSF1 : O1.skyFrame 0 R.P.i ps.1 ≠ 0)
    (hνs : h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs ≠ 0)
    (hAng : angT = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * angS) :
    let νs := h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
    let νt := h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt
    let source := angS * νs
    let target := angT * νt
    let ks := O1.skyFrame 0 R.P.i ps.1
    let kt := O2.skyFrame (h.base 0) R.P.j pt.1
    let y := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch R.P.i).1 (O1.modPatch R.P.i).2 ps.1) R.P.i
    target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt ∧
    (source = (ks * O1.coneFrame 0) * νs →
      target = (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) * νt) := by
  intro νs νt source target ks kt y
  have h1 : target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt := by
    dsimp only [target, source]; rw [hAng]; ring
  refine ⟨h1, fun hSrc => ?_⟩
  have hAngS : angS = ks * O1.coneFrame 0 := mul_right_cancel₀ hνs hSrc
  have hCF : R.contactFactor q = (h.unit R.P.i R.P.j y)⁻¹ * kt / ks := by
    simp only [H4RootedPhysicalSliceWindowV1.contactFactor, ks, kt, y, hps1, hpt1]
  dsimp only [target]
  rw [hAng, hAngS, hCF]
  have hCancel : ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * ((h.unit R.P.i R.P.j y)⁻¹ * kt / ks)) *
      (ks * O1.coneFrame 0) = (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) := by
    rw [show ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * ((h.unit R.P.i R.P.j y)⁻¹ * kt / ks)) *
          (ks * O1.coneFrame 0) =
        (h.unit R.P.i R.P.j y)⁻¹ * (kt * O2.coneFrame (h.base 0)) *
          (ks / ks) * (O1.coneFrame 0 / O1.coneFrame 0) by ring,
      div_self hSF1, div_self hCF1]; ring
  rw [hCancel]

private lemma h4hb_mark_lift (q : ℂ × ℂ) {t : ℂ} (ht : t ≠ 0) :
    ∃ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (q, t) := by
  let z := f1SkyConeChartInv (false, false) (q.1, q.2, t)
  have hzSet : z ∈ f1SkyConeSet := ⟨fun h0 => ht (by simpa [z, f1SkyConeChartInv] using congrArg Prod.fst h0),
    by simp [z, f1SkyConeChartInv]; ring⟩
  have hCoord : f1SkyConeChartCoord (false, false) z = (q.1, q.2, t) := by
    simp [z, f1SkyConeChartInv, f1SkyConeChartCoord, mul_div_cancel_right₀ _ ht]
  have hSlot : f1SkyConeSlot (false, false) z = t := rfl
  by_cases hs : t.im = 0 ∧ t.re ≤ 0
  · refine ⟨((false, false), true), z, ⟨hzSet, ?_⟩, ?_⟩
    · simp only [f1SlitPlane, ite_true, hSlot]; intro ⟨_, hle⟩
      exact ht (Complex.ext (le_antisymm hs.2 hle) hs.1)
    · simp [h1RootOpMarkV1, h1FrameConePointV1, hCoord]
  · refine ⟨((false, false), false), z, ⟨hzSet, ?_⟩, ?_⟩
    · simp only [f1SlitPlane, Bool.false_eq_true, ite_false, hSlot]; exact hs
    · simp [h1RootOpMarkV1, h1FrameConePointV1, hCoord]

private lemma h4hb_flatRead_ne {g : F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ}
    {flat : F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hIso : f1IsConeLocalSystemIso g f1TrivialConeLocalSystem flat)
    {I : F1ConeCoverIdx} {z : F1QuadricPt} (hz : z ∈ f1SkyConeSlitDom I) :
    h1ProjectiveFlatReadV1 flat I z ≠ 0 := by
  have hCal : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h0; have := congrArg Prod.fst h0; simp [f1CalibratedConePt] at this
    · simp [f1CalibratedConePt]
    · simp [f1SlitPlane, f1SkyConeSlot, f1CalibratedConePt]
  exact div_ne_zero (hIso.2.1 I z hz) (hIso.2.1 ((false, false), false) f1CalibratedConePt hCal)

private lemma h4hb_singleLine_ang {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {r : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) r)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
    {p : (ℂ × ℂ) × ℂ} (hp : p ∈ h1SymbolCone (A.V a)) (v : H1RootGermV1 O x i p) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x (Set.mem_singleton x) p hp v =
      h1GermAngularReadV1 (A.line a) x hx p hp (hi.symm ▸ v) := by
  subst hi; rfl

private lemma h4hb_quot_cast_mk {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i1 i2 : ι} {p : (ℂ × ℂ) × ℂ} (h : i1 = i2) (rep : H1RootGermRepV1 O x i1 p) :
    (h ▸ (Quot.mk H1RootGermRelV1 rep : H1RootGermV1 O x i1 p)) =
    (Quot.mk H1RootGermRelV1 (h ▸ rep) : H1RootGermV1 O x i2 p) := by
  subst h; rfl

private lemma h4hb_rep_cast_lift {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i1 i2 : ι} {p : (ℂ × ℂ) × ℂ} (h : i1 = i2)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto O x i1 U W) (hp : p ∈ W) (v : H1SymbolSection W) :
    (h ▸ (⟨U, W, hL, hp, v⟩ : H1RootGermRepV1 O x i1 p)) =
    (⟨U, W, h ▸ hL, hp, v⟩ : H1RootGermRepV1 O x i2 p) := by
  subst h; rfl

private lemma h4hb_germ_eq_cast {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i1 i2 : ι} {p : (ℂ × ℂ) × ℂ} (h : i1 = i2)
    {U1 U2 : Set F1PhasePt} {W1 W2 : Set ((ℂ × ℂ) × ℂ)}
    (hL1 : OpModDomLiftsInto O x i1 U1 W1) (hL2 : OpModDomLiftsInto O x i1 U2 W2)
    (hp1 : p ∈ W1) (hp2 : p ∈ W2) (v1 : H1SymbolSection W1) (v2 : H1SymbolSection W2)
    (hEq : (Quot.mk H1RootGermRelV1 ⟨U1, W1, hL1, hp1, v1⟩ : H1RootGermV1 O x i1 p) =
      Quot.mk H1RootGermRelV1 ⟨U2, W2, hL2, hp2, v2⟩) :
    (Quot.mk H1RootGermRelV1 ⟨U1, W1, h ▸ hL1, hp1, v1⟩ : H1RootGermV1 O x i2 p) =
    Quot.mk H1RootGermRelV1 ⟨U2, W2, h ▸ hL2, hp2, v2⟩ := by
  subst h; exact hEq

private lemma h4hb_skyCoord_contAt {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i : ι} {q : ℂ × ℂ} (hi : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i) :
    ContinuousAt (fun w : ℂ × ℂ => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) i) q := by
  have hAt := h4hb_at hO
  rcases hSky with ⟨W, hWn, _, hQhol, _⟩
  rcases hQhol (O.modPatch i).1 (O.modPatch i).2 (x, q) ⟨mem_of_mem_nhds hWn, Set.mem_univ _⟩ with ⟨k, hkEv, hkD⟩
  have hki := (h4hb_same_trans hAt (h4hb_same_symm hAt (h4hb_in_same_coord hkEv.self_of_nhds)) (h4hb_in_same_coord hi)).1
  have hD1 : ContinuousAt (fun w => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k) q :=
    hkD.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hCphi : ContinuousAt (O.phiY k i) (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) k) :=
    (hAt.2.2.2.1 k i).continuousOn.continuousAt ((hAt.2.1 k i).1.mem_nhds hki)
  have hComp : ContinuousAt (fun w => O.phiY k i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k)) q :=
    ContinuousAt.comp (g := O.phiY k i) (f := fun w => atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k) hCphi hD1
  refine hComp.congr ?_
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hkEv,
    hD1.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki)] with w hw1 hw2
  have hS : AtlasSame O.OY O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w)
      (i, O.phiY k i (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k)) :=
    h4hb_same_trans hAt (h4hb_in_same_coord hw1) ⟨(hw2 : atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 w) k ∈ O.OY k i), rfl⟩
  exact hS.2.symm

private lemma h4hb_opModOv_shrink {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hSky : h4HasLocalSkyModuleDataV1 O x)
    {i j : ι} {q : ℂ × ℂ}
    (hi : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) i)
    (hj : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q) j)
    (h1 : (O.modPatch i).1 ≠ (O.modPatch j).1 → q.1 ≠ 0)
    (h2 : (O.modPatch i).2 ≠ (O.modPatch j).2 → q.2 ≠ 0) :
    ∀ᶠ w in 𝓝 q, (w, (1 : ℂ)) ∈ opModDomOv O x i j := by
  have hAt := h4hb_at hO; have hMod := h4hb_modAt hSky; have hSkyX := h4hb_skyAt hSky
  set σ := O.modPatch i; set τ := O.modPatch j
  have hQsame := hSkyX.1 σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) (h4hb_p1p1Same_coord h1 h2)
  have hjτ : AtlasInChart O.OY (O.Q x τ.1 τ.2 (p1p1Coord σ τ q)) j :=
    (h4hb_same_trans hAt (h4hb_same_symm hAt hQsame) (h4hb_in_same_coord hj)).1
  have hqi : (q, (1 : ℂ)) ∈ O.modDom x i := (hMod.2.1 i q 1).mpr ⟨one_ne_zero, hi⟩
  have hqj : (p1p1Coord σ τ q, (1 : ℂ)) ∈ O.modDom x j := (hMod.2.1 j _ 1).mpr ⟨one_ne_zero, hjτ⟩
  have hOij : f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 q) i) 1 ∈ O.OOp i j :=
    (h4hb_phAt hSky σ.1 σ.2 q 1 one_ne_zero).2.1 i j hi hj
  have hContQ := h4hb_skyCoord_contAt hO hSky hi
  have hContC2P : Continuous (fun y : P9Pt => f1ContactToPhase y (1 : ℂ)) :=
    h4hb_c2p_cont.comp (continuous_id.prodMk continuous_const)
  have hEv1 : ∀ᶠ w in 𝓝 q, (w, (1 : ℂ)) ∈ O.modDom x i :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds ((hMod.1 i).1.mem_nhds hqi)
  have hEv2a : ∀ᶠ w in 𝓝 q, σ.1 ≠ τ.1 → w.1 ≠ 0 := by
    by_cases h : σ.1 = τ.1
    · exact Eventually.of_forall fun _ hc => (hc h).elim
    · exact Filter.Eventually.mono (continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (h1 h))) fun _ hw _ => hw
  have hEv2b : ∀ᶠ w in 𝓝 q, σ.2 ≠ τ.2 → w.2 ≠ 0 := by
    by_cases h : σ.2 = τ.2
    · exact Eventually.of_forall fun _ hc => (hc h).elim
    · exact Filter.Eventually.mono (continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds (h2 h))) fun _ hw _ => hw
  have hEv3 : ∀ᶠ w in 𝓝 q, (p1p1Coord σ τ w, (1 : ℂ)) ∈ O.modDom x j :=
    ((h4hb_p1p1Coord_contAt h1 h2).prodMk continuousAt_const).preimage_mem_nhds ((hMod.1 j).1.mem_nhds hqj)
  have hEv4 : ∀ᶠ w in 𝓝 q, f1ContactToPhase (atlasCoord O.phiY (O.Q x σ.1 σ.2 w) i) 1 ∈ O.OOp i j :=
    (hContC2P.continuousAt.comp hContQ).preimage_mem_nhds ((hO.1.2.1 i j).1.mem_nhds hOij)
  filter_upwards [hEv1, hEv2a.and hEv2b, hEv3, hEv4] with w hwi ⟨hw1, hw2⟩ hwj hwO
  have hIn_i := ((hMod.2.1 i w 1).mp hwi).2
  have hIn_jτ := ((hMod.2.1 j _ 1).mp hwj).2
  have hIn_j : AtlasInChart O.OY (O.Q x σ.1 σ.2 w) j :=
    (h4hb_same_trans hAt (hSkyX.1 σ.1 σ.2 w τ.1 τ.2 (p1p1Coord σ τ w) (h4hb_p1p1Same_coord hw1 hw2))
      (h4hb_in_same_coord hIn_jτ)).1
  exact ⟨hwi, hw1, hw2, hIn_i, hIn_j, hwO, hwj⟩

private lemma h4hb_ov_cone {Lam : ℂ} {κ : Type} {O : IndependentOperatorTuple κ} {x : MPt} {u1 u2 : κ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (hM : OpIsLocallyStandardModuleAtV2 O x)
    {p : (ℂ × ℂ) × ℂ} (hp : (p.1, (1 : ℂ)) ∈ opModDomOv O x u1 u2) (hp2 : p.2 ≠ 0) :
    p ∈ opModDomOv O x u1 u2 :=
  ⟨by simpa using ((hM.1 u1).2 _ hp.1).2 p.2 hp2, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
   by have h1 := (hO.1.2.1 u1 u2).2.1 _ hp.2.2.2.2.2.1 p.2 hp2; rw [← h4hb_c2p_smul, mul_one] at h1; exact h1,
   by simpa using ((hM.1 u2).2 _ hp.2.2.2.2.2.2).2 p.2 hp2⟩

/-! ### 2. Conjugation Domain Transfer Helpers (`C` → `B`) -/

private lemma h4hb_y2B_same {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)} {AB AC : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi hB AB)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C AC)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ hB.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q))
    {i : Fin m} {j : Fin n} {y1 : P9Pt} {t0 : ℂ}
    (hy1U : y1 ∈ O1_C.UY i) (hy1V : y1 ∈ h2C.Vsrc i)
    (hfIn : AtlasInChart O2_C.OY (h2C.f (i, y1)) j) (ht0 : t0 ≠ 0)
    (hDtgtC : f1ContactToPhase (atlasCoord O2_C.phiY (h2C.f (i, y1)) j) t0 ∈ opCompDtgt O1_C O2_C h2C i j) :
    AtlasSame O2_B.OY O2_B.phiY
      (hB.f (p1B i, O1.phiY (r1C i) (r1B (p1B i)) y1))
      (p2B j, O2.phiY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (h2C.f (i, y1)) j)) := by
  have hAt1 := h4hb_at hO1; have hLb1 := h4hb_lb hO1
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  have hAt2B := h4hb_at hO2B
  set y2 := atlasCoord O2_C.phiY (h2C.f (i, y1)) j
  have hU2C : y2 ∈ O2_C.UY j := (h4hb_in_mem (h4hb_at hO2C) hfIn).2
  have hqB := (hPhase3 i j).1 hDtgtC
  have hPh := (hPhase3 i j).2 _ hDtgtC
  have hc_uv := h4hb_c_ne hAt2 hLb2 ((hO2C_sub j).1 hU2C)
  have hP2cB : f1PhaseToContact (f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j)))
      (f1ContactToPhase y2 t0)) = O2.phiY (r2C j) (r2B (p2B j)) y2 := by
    rw [h4hb_symp_p2c (Φ := O2.phiY (r2C j) (r2B (p2B j))) (by rw [h4hb_recovers _ ht0]; exact hc_uv) ht0,
      h4hb_recovers _ ht0]
  have hPhC_p2c : f1PhaseToContact (opCompPhaseMap O1_C h2C i j (f1ContactToPhase y2 t0)) = y1 := by
    have hMpF : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f (i, y1) (j, y2) :=
      ⟨_, h4hb_same_refl (h4hb_at hO1C) hy1U, hy1V, h4hb_in_same_coord hfIn⟩
    have hInv := h4hb_mapsTo_eval (h4hb_at hO1C) hArr2C.2.2.2.2.2.2.2.1.1
      (by have := hDtgtC.2.1; rwa [h4hb_recovers y2 ht0] at this) (hArr2C.2.2.2.2.2.2.2.2.1 _ _ hMpF)
    rw [h4hb_opCompPhaseMap_p2c ((h4hb_uop hO1C i).1 hDtgtC.2.2.2), h4hb_recovers y2 ht0]
    exact hInv.2
  have hY1_rec : atlasCoord O1_B.phiY (hB.fInv (p2B j, O2.phiY (r2C j) (r2B (p2B j)) y2)) (p1B i) =
      O1.phiY (r1C i) (r1B (p1B i)) y1 := by
    have h1 := h4hb_opCompPhaseMap_p2c ((h4hb_uop hO1B (p1B i)).1 hqB.2.2.2)
    have h2 : f1PhaseToContact (opCompPhaseMap O1_B hB (p1B i) (p2B j)
        (f1ContactSymplect (O2.phiY (r2C j) (r2B (p2B j))) (O2.cY (r2C j) (r2B (p2B j))) (f1ContactToPhase y2 t0))) =
        O1.phiY (r1C i) (r1B (p1B i)) y1 := by
      rw [hPh, h4hb_symp_p2c (Φ := O1.phiY (r1C i) (r1B (p1B i)))
        (by rw [hPhC_p2c]; exact h4hb_c_ne hAt1 hLb1 ((hO1C_sub i).1 hy1U))
        ((h4hb_uop hO1C i).1 hDtgtC.2.2.2), hPhC_p2c]
    rw [h2, hP2cB] at h1; exact h1.symm
  have hMpB_inv : AtlasMapsTo O2_B.OY O2_B.phiY O1_B.OY O1_B.phiY hB.Vtgt hB.fInv
      (p2B j, O2.phiY (r2C j) (r2B (p2B j)) y2) (p1B i, O1.phiY (r1C i) (r1B (p1B i)) y1) :=
    ⟨_, h4hb_same_refl hAt2B ((hO2C_sub j).2 hU2C), by rw [← hP2cB]; exact hqB.2.1,
     ⟨by rw [← hP2cB]; exact hqB.2.2.1, hY1_rec⟩⟩
  exact h4hb_mapsTo_eval hAt2B hArrB.2.2.2.2.2.2.1.1 ((hO1C_sub i).2 hy1U).2
    (hArrB.2.2.2.2.2.2.2.2.2.1 _ _ hMpB_inv)

private lemma h4hb_map_CtoB {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)} {AB AC : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (hB.base 0))
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (hB.base 0))
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi hB AB)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C AC)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ hB.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (hB.base 0) a b z) (p2B v))
    (i : Fin m) (j : Fin n) (a1 b1 a2 b2 : Bool) (q1 q2 : ℂ × ℂ) (t0 : ℂ) (ht0 : t0 ≠ 0)
    (hiC : AtlasInChart O1_C.OY (O1_C.Q 0 a1 b1 q1) i)
    (hyV : atlasCoord O1_C.phiY (O1_C.Q 0 a1 b1 q1) i ∈ h2C.Vsrc i)
    (hjC : AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) a2 b2 q2) j)
    (hDtgt : f1ContactToPhase (atlasCoord O2_C.phiY (O2_C.Q (hB.base 0) a2 b2 q2) j) t0 ∈ opCompDtgt O1_C O2_C h2C i j)
    (hMp : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
      (O1_C.Q 0 a1 b1 q1) (O2_C.Q (hB.base 0) a2 b2 q2)) :
    AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY hB.Vsrc hB.f
      (O1_B.Q 0 a1 b1 q1) (O2_B.Q (hB.base 0) a2 b2 q2) := by
  have hAt2B := h4hb_at hO2B
  have hiB := hO1C_toB a1 b1 q1 i hiC
  have hjB := hO2C_toB a2 b2 q2 j hjC
  have hSf := h4hb_mapsTo_eval (h4hb_at hO2C) hArr2C.2.2.2.2.2.2.1.1 hyV
    (h4hb_mapsTo_congr (h4hb_at hO1C) (h4hb_at hO2C) (h4hb_in_same_coord hiC)
      (h4hb_in_same_coord hjC) hMp)
  have hSf2 : atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 a1 b1 q1) i)) j =
      atlasCoord O2_C.phiY (O2_C.Q (hB.base 0) a2 b2 q2) j := hSf.2
  have hSameB := h4hb_y2B_same hO1 hO2 hO1B hO2B hO1C hO2C hArrB hArr2C hO1C_sub hO2C_sub hPhase3
    (h4hb_in_mem (h4hb_at hO1C) hiC).2 hyV hSf.1 ht0 (by rw [hSf2]; exact hDtgt)
  have hEq1 := h4hb_ref_transition_coord hO1 hNear1B hNear1C hiC hiB
  have hEq2 := h4hb_ref_transition_coord hO2 hNear2B hNear2C hjC hjB
  refine ⟨(p1B i, atlasCoord O1_B.phiY (O1_B.Q 0 a1 b1 q1) (p1B i)),
    h4hb_in_same_coord hiB, by rw [hEq1]; exact ((hO1C_sub i).2 (h4hb_in_mem (h4hb_at hO1C) hiC).2).2,
    h4hb_same_trans hAt2B (by rw [hEq1, hEq2, ← hSf2]; exact hSameB)
      (h4hb_same_symm hAt2B (h4hb_in_same_coord hjB))⟩

private lemma h4hb_dsrc_B {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)} {AB AC : FullSpinGroup.Spin}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C)
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0)
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0)
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi hB AB)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C AC)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ hB.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0))
    (i : Fin m) (j : Fin n) {pt : (ℂ × ℂ) × ℂ} (hD : pt ∈ opCompModDsrc O1_C O2_C h2C i j) :
    (p1p1Coord (O1.modPatch (r1C i)) (O1.modPatch (r1B (p1B i))) pt.1, pt.2) ∈
      opCompModDsrc O1_B O2_B hB (p1B i) (p2B j) := by
  have hAt1B := h4hb_at hO1B; have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  have hMod1B := h4hb_modAt hSky1B; have hMod1C := h4hb_modAt hSky1C
  have hPs := (hRef1C.1 i).1; have hPt := (hRef1B.1 (p1B i)).1
  have hNV := hMod1NV i pt hD.1; rw [hPs, hPt] at hNV
  have hiC : AtlasInChart O1_C.OY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i := by
    rw [← hPs]; exact hD.2.1
  have hiB0 := hO1C_toB _ _ _ i hiC
  have hSame1B := (h4hb_skyAt hSky1B).1 _ _ _ _ _ _ (h4hb_p1p1Same_coord hNV.1 hNV.2)
  have hiB := (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B) (h4hb_in_same_coord hiB0)).1
  have hCoord1B : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch (r1B (p1B i))).1 (O1.modPatch (r1B (p1B i))).2
      (p1p1Coord (O1.modPatch (r1C i)) (O1.modPatch (r1B (p1B i))) pt.1)) (p1B i) =
      O1.phiY (r1C i) (r1B (p1B i)) (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i) := by
    rw [← h4hb_ref_transition_coord hO1 hNear1B hNear1C hiC hiB0]
    exact (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B) (h4hb_in_same_coord hiB0)).2
  have hy1V : atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i ∈ h2C.Vsrc i := by
    simpa [hPs] using hD.2.2.1
  have hfIn : AtlasInChart O2_C.OY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j := by
    simpa [hPs] using hD.2.2.2.1
  have ht0 : pt.2 ≠ 0 := ((hMod1C.1 i).2 pt hD.1).1
  have huC : h2C.unit i j (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i) ≠ 0 :=
    (hArr2C.2.2.2.2.2.2.2.2.2.2.2.1 i _ j hy1V hfIn).1
  have hDtgtC_sc : f1ContactToPhase (atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j)
      ((h2C.unit i j (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i))⁻¹ * pt.2) ∈
      opCompDtgt O1_C O2_C h2C i j := by simpa [hPs] using hD.2.2.2.2
  have hDtgtC : f1ContactToPhase (atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j) pt.2 ∈
      opCompDtgt O1_C O2_C h2C i j :=
    h4hb_conic_c2p_scale (h4hb_dtgt_conic hO1C hO2C i j) (mul_ne_zero (inv_ne_zero huC) ht0) ht0 hDtgtC_sc
  have hSameB := h4hb_y2B_same hO1 hO2 hO1B hO2B hO1C hO2C hArrB hArr2C hO1C_sub hO2C_sub hPhase3
    (h4hb_in_mem (h4hb_at hO1C) hiC).2 hy1V hfIn ht0 hDtgtC
  have hSameB2 : atlasCoord O2_B.phiY (hB.f (p1B i, O1.phiY (r1C i) (r1B (p1B i))
      (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i))) (p2B j) =
      O2.phiY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (h2C.f (i, atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) j) :=
    hSameB.2
  have huB : hB.unit (p1B i) (p2B j) (O1.phiY (r1C i) (r1B (p1B i))
      (atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C i)).1 (O1.modPatch (r1C i)).2 pt.1) i)) ≠ 0 :=
    (hArrB.2.2.2.2.2.2.2.2.2.2.2.1 (p1B i) _ (p2B j) ((hO1C_sub i).2 (h4hb_in_mem (h4hb_at hO1C) hiC).2).2 hSameB.1).1
  refine ⟨(hMod1B.2.1 (p1B i) _ _).mpr ⟨ht0, by rw [hPt]; exact hiB⟩, by rw [hPt]; exact hiB,
    by rw [hPt, hCoord1B]; exact ((hO1C_sub i).2 (h4hb_in_mem (h4hb_at hO1C) hiC).2).2,
    by rw [hPt, hCoord1B]; exact hSameB.1, ?_⟩
  rw [hPt, hCoord1B, hSameB2]
  exact h4hb_conic_c2p_scale (h4hb_dtgt_conic hO1B hO2B (p1B i) (p2B j)) ht0
    (mul_ne_zero (inv_ne_zero huB) ht0)
    (h4hb_c2p_symp_mem (h4hb_dtgt_conic hO1B hO2B (p1B i) (p2B j))
      (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j).1 (h4hb_in_mem (h4hb_at hO2C) hfIn).2)) ht0 ((hPhase3 i j).1 hDtgtC))

private lemma h4hb_dtgt_B {Lam : ℂ} {κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r2B : δ → κ} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (hB.base 0)) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (hB.base 0))
    (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (hB.base 0)) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (hB.base 0))
    (hB2C : h2C.base = hB.base)
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (hB.base 0) a b z) (p2B v))
    (hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom (hB.base 0) v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0))
    (i : Fin m) (j : Fin n) {pt' : (ℂ × ℂ) × ℂ} (hD : pt' ∈ opCompModDtgt O1_C O2_C h2C i j) :
    (p1p1Coord (O2.modPatch (r2C j)) (O2.modPatch (r2B (p2B j))) pt'.1, pt'.2) ∈
      opCompModDtgt O1_B O2_B hB (p1B i) (p2B j) := by
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2; have hAt2B := h4hb_at hO2B
  have hMod2B := h4hb_modAt hSky2B; have hMod2C := h4hb_modAt hSky2C
  dsimp only [opCompModDtgt] at hD; rw [hB2C] at hD
  have hPu := (hRef2C.1 j).1; have hPv := (hRef2B.1 (p2B j)).1
  have hNV := hMod2NV j pt' hD.1; rw [hPu, hPv] at hNV
  have hjC : AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) (O2.modPatch (r2C j)).1 (O2.modPatch (r2C j)).2 pt'.1) j := by
    rw [← hPu]; exact hD.2.1
  have hjB0 := hO2C_toB _ _ _ j hjC
  have hSame2B := (h4hb_skyAt hSky2B).1 _ _ _ _ _ _ (h4hb_p1p1Same_coord hNV.1 hNV.2)
  have hjB := (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B) (h4hb_in_same_coord hjB0)).1
  have hCoord2B : atlasCoord O2_B.phiY (O2_B.Q (hB.base 0) (O2.modPatch (r2B (p2B j))).1 (O2.modPatch (r2B (p2B j))).2
      (p1p1Coord (O2.modPatch (r2C j)) (O2.modPatch (r2B (p2B j))) pt'.1)) (p2B j) =
      O2.phiY (r2C j) (r2B (p2B j)) (atlasCoord O2_C.phiY (O2_C.Q (hB.base 0) (O2.modPatch (r2C j)).1 (O2.modPatch (r2C j)).2 pt'.1) j) := by
    rw [← h4hb_ref_transition_coord hO2 hNear2B hNear2C hjC hjB0]
    exact (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B) (h4hb_in_same_coord hjB0)).2
  have ht0 : pt'.2 ≠ 0 := ((hMod2C.1 j).2 pt' hD.1).1
  refine ⟨(hMod2B.2.1 (p2B j) _ _).mpr ⟨ht0, by rw [hPv]; exact hjB⟩, by rw [hPv]; exact hjB, ?_⟩
  rw [hPv, hCoord2B]
  exact h4hb_c2p_symp_mem (h4hb_dtgt_conic hO1B hO2B (p1B i) (p2B j))
    (h4hb_c_ne hAt2 hLb2 ((hO2C_sub j).1 (h4hb_in_mem (h4hb_at hO2C) hjC).2)) ht0
    (hPhase3 i j (by simpa [hPu] using hD.2.2))

/-! ### 3. Modular Helpers for Conjugated Slit-Window Transfer -/

private lemma h4hb_conj_slit_clause1 {Lam : ℂ} {γC δC : Type} {m n : ℕ} [Fintype γC] [Fintype δC]
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {h2C : CalibratedAffineHom (Fin m) (Fin n)} {kOp2C : Fin m → Fin n → F1ZSym → F1ZSym}
    {keep1C : MPt → Fin m → H3ModQ → Prop} {keep2C : MPt → Fin n → H3ModQ → Prop}
    {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) keep1C}
    {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => h2C.base 0) keep2C}
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (h2C.base 0))
    (R : H4RootedPhysicalSliceWindowV1 (h := h2C) (k := kOp2C) Cs_C Ct_C) :
    ∀ q ∈ R.window,
      ∃ (Vs Vt : Set H3ModQ) (Us Ut : Set F1PhasePt),
        IsOpen Vs ∧ IsOpen Vt ∧ R.P.angle q ∈ Vs ∧ q ∈ Vt ∧
        Vs ⊆ R.P.source ∩ Cs_C.V R.s ∧ Vt ⊆ R.window ∧
        Set.MapsTo R.P.angle Vt Vs ∧ Set.MapsTo R.P.angleInv Vs Vt ∧
        OpModDomLiftsInto O1_C 0 R.P.i Us (h1SymbolCone Vs) ∧
        OpModDomLiftsInto O2_C (h2C.base 0) R.P.j Ut (h1SymbolCone Vt) := fun q hq => by
  have hMod1C := h4hb_modAt hSky1C; have hMod2C := h4hb_modAt hSky2C
  let Vs : Set H3ModQ := {p ∈ R.P.source ∩ Cs_C.V R.s | R.P.angleInv p ∈ R.window}
  have hVso : IsOpen Vs :=
    (R.P.spec.2.2.2.2.2.2.1.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
      (R.P.spec.2.1.inter (Cs_C.open_angle R.s)) Metric.isOpen_ball
  refine ⟨Vs, R.window, O1_C.UOp R.P.i, O2_C.UOp R.P.j, hVso, Metric.isOpen_ball,
    ⟨⟨(R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)).1, R.in_source hq⟩,
     by rw [(R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)).2.1]; exact hq⟩,
    hq, fun _ hp => hp.1, Subset.rfl,
    fun u hu => ⟨⟨(R.P.spec.2.2.2.2.2.2.2.1 u (R.in_parent hu)).1, R.in_source hu⟩,
      by rw [(R.P.spec.2.2.2.2.2.2.2.1 u (R.in_parent hu)).2.1]; exact hu⟩,
    fun _ hp => hp.2,
    ⟨(hO1C.1.1 R.P.i).1, (hO1C.1.1 R.P.i).2, Subset.rfl, h4hb_cone_open hVso,
      fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => (R.P.spec.2.2.2.1 ⟨hp.1.1.1, hp.2⟩).1.1,
      fun p hp => let hm := (R.P.spec.2.2.2.1 ⟨hp.1.1.1, hp.2⟩).1.1
        ⟨((hMod1C.2.1 R.P.i p.1 p.2).mp hm).2, hMod1C.2.2.1 R.P.i p hm⟩⟩,
    ⟨(hO2C.1.1 R.P.j).1, (hO2C.1.1 R.P.j).2, Subset.rfl, h4hb_cone_open Metric.isOpen_ball,
      fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => (R.P.spec.2.2.2.2.1 ⟨R.in_parent hp.1, hp.2⟩).1.1,
      fun p hp => let hm := (R.P.spec.2.2.2.2.1 ⟨R.in_parent hp.1, hp.2⟩).1.1
        ⟨((hMod2C.2.1 R.P.j p.1 p.2).mp hm).2, hMod2C.2.2.1 R.P.j p hm⟩⟩⟩

private lemma h4hb_conj_slit_phase_tubes {Lam : ℂ} {ι κ γ δ α₂ β₂ : Type}
    [Fintype γ] [Fintype δ] [Fintype α₂] [Fintype β₂]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {r1B : γ → ι} {r2B : δ → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0))
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0))
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (s1 : ι) (u1 : κ) (i1 i2 : γ) (j1 j2 : δ)
    (ps_t1 ps2 pt1 pt_v1 w2 : ℂ × ℂ)
    (Ut_c : Set F1PhasePt) (Vt_c : Set H3ModQ)
    (hqcIn : (![w2.1, w2.2] : H3ModQ) ∈ Vt_c)
    (Lt_c : OpModDomLiftsInto O2_B (c2.affHom.base 0) j2 Ut_c (h1SymbolCone Vt_c))
    (hIn_t1B_t1 : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch (r1B i1)).1 (O1.modPatch (r1B i1)).2 ps_t1) i1)
    (hIn_t2B : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch (r1B i2)).1 (O1.modPatch (r1B i2)).2 ps2) i2)
    (hIn_v1B_v1 : AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j1)).1 (O2.modPatch (r2B j1)).2 pt_v1) j1)
    (hIn_v2B : AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2) j2)
    (hIn_t1O_t1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (r1B i1)).1 (O1.modPatch (r1B i1)).2 ps_t1) (r1B i1))
    (hIn_t2O_t1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (r1B i1)).1 (O1.modPatch (r1B i1)).2 ps_t1) (r1B i2))
    (hIn_s1O_t1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (r1B i1)).1 (O1.modPatch (r1B i1)).2 ps_t1) s1)
    (hIn_u1O : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 pt1) u1)
    (hIn_v1O_u1 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 pt1) (r2B j1))
    (hIn_v2O_u1 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 pt1) (r2B j2))
    (hIn_v1O_v1 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j1)).1 (O2.modPatch (r2B j1)).2 pt_v1) (r2B j1))
    (hIn_u1O_v1 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j1)).1 (O2.modPatch (r2B j1)).2 pt_v1) u1)
    (hIn_v2O_v2 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2) (r2B j2))
    (hIn_u1O_v2 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2) u1)
    (hIn_t2B_t1 : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch (r1B i1)).1 (O1.modPatch (r1B i1)).2 ps_t1) i2)
    (hIn_v2B_v1 : AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j1)).1 (O2.modPatch (r2B j1)).2 pt_v1) j2)
    (hSame2_u1v1 : AtlasSame O2.OY O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 pt1)
      (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j1)).1 (O2.modPatch (r2B j1)).2 pt_v1))
    (hSame2_u1v2 : AtlasSame O2.OY O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 pt1)
      (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2))
    (hSame2B_u1v1 : AtlasSame O2_B.OY O2_B.phiY (O2_B.Q (c2.affHom.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 pt1)
      (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j1)).1 (O2.modPatch (r2B j1)).2 pt_v1))
    (hSame2B_u1v2 : AtlasSame O2_B.OY O2_B.phiY (O2_B.Q (c2.affHom.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 pt1)
      (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2))
    (hMp_RB_v1 : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
      (O1_B.Q 0 (O1.modPatch (r1B i1)).1 (O1.modPatch (r1B i1)).2 ps_t1)
      (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j1)).1 (O2.modPatch (r2B j1)).2 pt_v1))
    (hMp_Rc : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
      (O1_B.Q 0 (O1.modPatch (r1B i2)).1 (O1.modPatch (r1B i2)).2 ps2)
      (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2)) :
    let x2 := c2.affHom.base 0
    let t1 := r1B i1; let t2 := r1B i2; let v1 := r2B j1; let v2 := r2B j2
    let y1_t1 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) t1
    let y1_t2 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) t2
    let y2_u1 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 pt1) u1
    let y2_v1 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) v1
    let y2_v2 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) v2
    ∃ (Vy_t1 Vy_v1 Vy_u1 Vy_v2 : Set P9Pt),
      let Ut1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_t1}
      let Uv1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_v1}
      let Uu1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_u1}
      let Uv2 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_v2}
      IsOpen Vy_t1 ∧ y1_t1 ∈ Vy_t1 ∧ IsOpen Ut1 ∧ f1IsConic Ut1 ∧ Ut1 ⊆ O1_B.UOp i1 ∩ O1.O3Op t1 t2 s1 ∧
      IsOpen Vy_v1 ∧ y2_v1 ∈ Vy_v1 ∧ IsOpen Uv1 ∧ f1IsConic Uv1 ∧
        Uv1 ⊆ opCompDov O1_B O2_B c2.affHom i1 i2 j1 j2 ∩ O2.OOp v1 u1 ∧
        Set.MapsTo (opCompPhaseMap O1_B c2.affHom i1 j1) Uv1 Ut1 ∧
      IsOpen Vy_u1 ∧ y2_u1 ∈ Vy_u1 ∧ IsOpen Uu1 ∧ f1IsConic Uu1 ∧
        Uu1 ⊆ O2.O3Op u1 v1 v2 ∩ O2.OOp u1 v1 ∧
        Set.MapsTo (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1)) Uu1 Uv1 ∧
      IsOpen Vy_v2 ∧ y2_v2 ∈ Vy_v2 ∧ IsOpen Uv2 ∧ f1IsConic Uv2 ∧
        Uv2 ⊆ Ut_c ∩ O2.O3Op v2 u1 v2 ∧
        Set.MapsTo (f1ContactSymplect (O2.phiY v2 u1) (O2.cY v2 u1)) Uv2 Uu1 ∧
      AtlasSame O2_B.OY O2_B.phiY (c2.affHom.f (i1, y1_t1)) (j1, y2_v1) ∧
      AtlasSame O2_B.OY O2_B.phiY (c2.affHom.f (i2, y1_t2)) (j2, y2_v2) ∧
      c2.affHom.unit i2 j2 y1_t2 ≠ 0 := by
  intro x2 t1 t2 v1 v2 y1_t1 y1_t2 y2_u1 y2_v1 y2_v2
  have hAt2 := h4hb_at hO2; have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B; have hLb2 := h4hb_lb hO2
  have hPv2 : O2_B.modPatch j2 = O2.modPatch v2 := (hRef2B.1 j2).1
  have hy1_t1_eq : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) i1 = y1_t1 :=
    (h4hb_ref_coord_eq hO1 hNear1B hIn_t1B_t1).2.symm
  have hy1_t2_eq : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) i2 = y1_t2 :=
    (h4hb_ref_coord_eq hO1 hNear1B hIn_t2B).2.symm
  have hy2_v1_eq : atlasCoord O2_B.phiY (O2_B.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) j1 = y2_v1 :=
    (h4hb_ref_coord_eq hO2 hNear2B hIn_v1B_v1).2.symm
  have hy2_v2_eq : atlasCoord O2_B.phiY (O2_B.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) j2 = y2_v2 :=
    (h4hb_ref_coord_eq hO2 hNear2B hIn_v2B).2.symm
  have hy1_t1_mem : f1ContactToPhase y1_t1 1 ∈ O1_B.UOp i1 ∩ O1.O3Op t1 t2 s1 :=
    ⟨by rw [← hy1_t1_eq]; exact (h4hb_phAt hSky1B _ _ ps_t1 1 one_ne_zero).1 i1 hIn_t1B_t1,
     (h4hb_phAt hSky1 _ _ ps_t1 1 one_ne_zero).2.2.1 t1 t2 s1 hIn_t1O_t1 hIn_t2O_t1 hIn_s1O_t1⟩
  rcases h4hb_utube_sub ((hO1B.1.1 i1).1.inter (hO1.1.2.2.1 t1 t2 s1).1)
    (fun z ⟨hz1, hz2⟩ c0 hc0 => ⟨(hO1B.1.1 i1).2 z hz1 c0 hc0, (hO1.1.2.2.1 t1 t2 s1).2.1 z hz2 c0 hc0⟩) hy1_t1_mem with
    ⟨Vy_t1, hVyt1o, hy1t1Vy, hUt1o, hUt1c, hUt1Sub⟩
  let Ut1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_t1}
  have hS_v1B_12 : O2_B.phiY j1 j2 y2_v1 = y2_v2 := by
    rw [← hy2_v1_eq, ← hy2_v2_eq]
    exact (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B (h4hb_in_same_coord hIn_v1B_v1))
      (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B_u1v1)
        (h4hb_same_trans hAt2B hSame2B_u1v2 (h4hb_in_same_coord hIn_v2B)))).2
  have hInv_v1 : AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (j1, y2_v1)) (i1, y1_t1) := by
    rw [← hy2_v1_eq, ← hy1_t1_eq]
    exact h4hb_mapsTo_eval hAt1B hc2.1.2.2.2.2.2.2.2.1.1 (hc2.2.2.2.1 _ _ pt_v1 j1 hIn_v1B_v1).1
      (h4hb_mapsTo_congr hAt2B hAt1B (h4hb_in_same_coord hIn_v1B_v1) (h4hb_in_same_coord hIn_t1B_t1)
        (hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMp_RB_v1))
  have hInv_v2 : AtlasSame O1_B.OY O1_B.phiY (c2.affHom.fInv (j2, y2_v2)) (i2, y1_t2) := by
    rw [← hy2_v2_eq, ← hy1_t2_eq]
    exact h4hb_mapsTo_eval hAt1B hc2.1.2.2.2.2.2.2.2.1.1 (hc2.2.2.2.1 _ _ w2 j2 hIn_v2B).1
      (h4hb_mapsTo_congr hAt2B hAt1B (h4hb_in_same_coord hIn_v2B) (h4hb_in_same_coord hIn_t2B)
        (hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMp_Rc))
  have hF_t1 : AtlasSame O2_B.OY O2_B.phiY (c2.affHom.f (i1, y1_t1)) (j1, y2_v1) := by
    rw [← hy1_t1_eq, ← hy2_v1_eq]
    exact h4hb_mapsTo_eval hAt2B hc2.1.2.2.2.2.2.2.1.1 (hc2.2.2.1 _ _ ps_t1 i1 hIn_t1B_t1)
      (h4hb_mapsTo_congr hAt1B hAt2B (h4hb_in_same_coord hIn_t1B_t1) (h4hb_in_same_coord hIn_v1B_v1) hMp_RB_v1)
  have hF_t2 : AtlasSame O2_B.OY O2_B.phiY (c2.affHom.f (i2, y1_t2)) (j2, y2_v2) := by
    rw [← hy1_t2_eq, ← hy2_v2_eq]
    exact h4hb_mapsTo_eval hAt2B hc2.1.2.2.2.2.2.2.1.1 (hc2.2.2.1 _ _ ps2 i2 hIn_t2B)
      (h4hb_mapsTo_congr hAt1B hAt2B (h4hb_in_same_coord hIn_t2B) (h4hb_in_same_coord hIn_v2B) hMp_Rc)
  have huB1_ne : c2.affHom.unit i1 j1 y1_t1 ≠ 0 :=
    (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i1 y1_t1 j1 (by rw [← hy1_t1_eq]; exact hc2.2.2.1 _ _ ps_t1 i1 hIn_t1B_t1) hF_t1.1).1
  have huB2_ne : c2.affHom.unit i2 j2 y1_t2 ≠ 0 :=
    (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i2 y1_t2 j2 (by rw [← hy1_t2_eq]; exact hc2.2.2.1 _ _ ps2 i2 hIn_t2B) hF_t2.1).1
  have hy2v1_dov : f1ContactToPhase y2_v1 1 ∈ opCompDov O1_B O2_B c2.affHom i1 i2 j1 j2 ∩ O2.OOp v1 u1 := by
    have hO2B_12 : f1ContactToPhase y2_v1 1 ∈ O2_B.OOp j1 j2 := by
      rw [← hy2_v1_eq]; exact (h4hb_phAt hSky2B _ _ pt_v1 1 one_ne_zero).2.1 j1 j2 hIn_v1B_v1 hIn_v2B_v1
    have hV1 : y2_v1 ∈ c2.affHom.Vtgt j1 := by rw [← hy2_v1_eq]; exact (hc2.2.2.2.1 _ _ pt_v1 j1 hIn_v1B_v1).1
    have hV2 : O2_B.phiY j1 j2 y2_v1 ∈ c2.affHom.Vtgt j2 := by rw [hS_v1B_12, ← hy2_v2_eq]; exact (hc2.2.2.2.1 _ _ w2 j2 hIn_v2B).1
    have hPh1 : opCompPhaseMap O1_B c2.affHom i1 j1 (f1ContactToPhase y2_v1 1) ∈ O1_B.OOp i1 i2 := by
      rw [opCompPhaseMap, h4hb_recovers y2_v1 one_ne_zero]
      have h10 : (f1ContactToPhase y2_v1 1).2 0 = 1 := rfl
      have hEq1 : atlasCoord O1_B.phiY (c2.affHom.fInv (j1, y2_v1)) i1 = y1_t1 := hInv_v1.2
      rw [hEq1, h10, mul_one]
      have h := (h4hb_phAt hSky1B _ _ ps_t1 (c2.affHom.unit i1 j1 y1_t1) huB1_ne).2.1 i1 i2 hIn_t1B_t1 hIn_t2B_t1
      rwa [hy1_t1_eq] at h
    have hPh2 : opCompPhaseMap O1_B c2.affHom i2 j2
        (f1ContactSymplect (O2_B.phiY j1 j2) (O2_B.cY j1 j2) (f1ContactToPhase y2_v1 1)) ∈ O1_B.UOp i2 := by
      have hc2B_ne := h4hb_c_ne hAt2B (h4hb_lb hO2B) ((h4hb_oop hO2B j1 j2).1 hO2B_12)
      have hsp : f1PhaseToContact (f1ContactSymplect (O2_B.phiY j1 j2) (O2_B.cY j1 j2) (f1ContactToPhase y2_v1 1)) = y2_v2 := by
        rw [h4hb_symp_p2c (by simpa [h4hb_recovers y2_v1 one_ne_zero] using hc2B_ne) (by simp [f1ContactToPhase]),
          h4hb_recovers y2_v1 one_ne_zero, hS_v1B_12]
      have hsc : c2.affHom.unit i2 j2 y1_t2 * ((O2_B.cY j1 j2 y2_v1)⁻¹ * 1) ≠ 0 :=
        mul_ne_zero huB2_ne (mul_ne_zero (inv_ne_zero (by simpa [h4hb_recovers y2_v1 one_ne_zero] using hc2B_ne)) one_ne_zero)
      rw [opCompPhaseMap, hsp]
      have hEq2 : atlasCoord O1_B.phiY (c2.affHom.fInv (j2, y2_v2)) i2 = y1_t2 := hInv_v2.2
      have hSym0 : (f1ContactSymplect (O2_B.phiY j1 j2) (O2_B.cY j1 j2) (f1ContactToPhase y2_v1 1)).2 0 =
          (O2_B.cY j1 j2 y2_v1)⁻¹ * 1 := by
        rw [f1ContactSymplect, h4hb_recovers y2_v1 one_ne_zero]; rfl
      rw [hEq2, hSym0]
      have h := (h4hb_phAt hSky1B _ _ ps2 _ hsc).1 i2 hIn_t2B
      rwa [hy1_t2_eq] at h
    exact ⟨⟨hO2B_12, by rw [h4hb_recovers y2_v1 one_ne_zero]; exact hV1,
        by rw [h4hb_recovers y2_v1 one_ne_zero]; exact hV2,
        by rw [h4hb_recovers y2_v1 one_ne_zero]; exact hInv_v1.1,
        by rw [h4hb_recovers y2_v1 one_ne_zero, hS_v1B_12]; exact hInv_v2.1, hPh1, hPh2⟩,
      (h4hb_phAt hSky2 _ _ pt_v1 1 one_ne_zero).2.1 v1 u1 hIn_v1O_v1 hIn_u1O_v1⟩
  have hDovB_o := (hc2.2.2.2.2.2.1 i1 i2 j1 j2).1.2.1
  have hDovB_c := (hc2.2.2.2.2.2.1 i1 i2 j1 j2).1.2.2.1
  rcases h4hb_utube_sub (hDovB_o.inter (hO2.1.2.1 v1 u1).1)
    (fun z ⟨hz1, hz2⟩ c0 hc0 => ⟨hDovB_c z hz1 c0 hc0, (hO2.1.2.1 v1 u1).2.1 z hz2 c0 hc0⟩) hy2v1_dov with
    ⟨Vy_v1_0, hVyv10o, hy2v1_0, _, _, hVyv10Sub⟩
  have hAg1B := h4hb_open_atlasIn hAt1B (fun j => (hc2.1.2.2.2.2.2.1.1 j).1) hc2.1.2.2.2.2.2.2.2.1 j1 i1
  let Vy_v1 : Set P9Pt := {y ∈ Vy_v1_0 | y ∈ c2.affHom.Vtgt j1 ∧ AtlasInChart O1_B.OY (c2.affHom.fInv (j1, y)) i1 ∧
    atlasCoord O1_B.phiY (c2.affHom.fInv (j1, y)) i1 ∈ Vy_t1}
  have hVyv1o : IsOpen Vy_v1 := by
    have h1 := hAg1B.2.isOpen_inter_preimage hAg1B.1 hVyt1o
    have hEq : Vy_v1 = Vy_v1_0 ∩ ({y ∈ c2.affHom.Vtgt j1 | AtlasInChart O1_B.OY (c2.affHom.fInv (j1, y)) i1} ∩
        (fun y => atlasCoord O1_B.phiY (c2.affHom.fInv (j1, y)) i1) ⁻¹' Vy_t1) :=
      Set.ext fun _ => ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, ⟨h2, h3⟩, h4⟩, fun ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
    rw [hEq]; exact hVyv10o.inter h1
  have hy2v1_Vy : y2_v1 ∈ Vy_v1 :=
    ⟨hy2v1_0, by rw [← hy2_v1_eq]; exact (hc2.2.2.2.1 _ _ pt_v1 j1 hIn_v1B_v1).1,
     hInv_v1.1, by rw [show atlasCoord O1_B.phiY (c2.affHom.fInv (j1, y2_v1)) i1 = y1_t1 from hInv_v1.2]; exact hy1t1Vy⟩
  let Uv1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_v1}
  have hUv1o : IsOpen Uv1 :=
    h4hb_p2c_contOn.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) hVyv1o
  have hUv1c : f1IsConic Uv1 := fun z ⟨hz0, hzV⟩ c0 hc0 =>
    ⟨by simpa [f1ConicSector] using mul_ne_zero hc0 hz0, by simpa [h4hb_p2c_smul hc0] using hzV⟩
  have hUv1Sub : Uv1 ⊆ opCompDov O1_B O2_B c2.affHom i1 i2 j1 j2 ∩ O2.OOp v1 u1 :=
    fun z ⟨hz0, hzV⟩ => hVyv10Sub ⟨hz0, hzV.1⟩
  have hUv1Map : Set.MapsTo (opCompPhaseMap O1_B c2.affHom i1 j1) Uv1 Ut1 := fun z ⟨hz0, hzV⟩ => by
    have hD := (hUv1Sub ⟨hz0, hzV⟩).1
    have hProdNe : c2.affHom.unit i1 j1 (atlasCoord O1_B.phiY (c2.affHom.fInv (j1, f1PhaseToContact z)) i1) * z.2 0 ≠ 0 :=
      (h4hb_uop hO1B i1).1 ((hO1B.1.2.1 i1 i2).2.2 hD.2.2.2.2.2.1)
    exact ⟨hProdNe, by rw [opCompPhaseMap, h4hb_recovers _ hProdNe]; exact hzV.2.2.2⟩
  have hy2u1_mem : f1ContactToPhase y2_u1 1 ∈ O2.O3Op u1 v1 v2 ∩ O2.OOp u1 v1 :=
    ⟨(h4hb_phAt hSky2 _ _ pt1 1 one_ne_zero).2.2.1 u1 v1 v2 hIn_u1O hIn_v1O_u1 hIn_v2O_u1,
     (h4hb_phAt hSky2 _ _ pt1 1 one_ne_zero).2.1 u1 v1 hIn_u1O hIn_v1O_u1⟩
  rcases h4hb_utube_sub ((hO2.1.2.2.1 u1 v1 v2).1.inter (hO2.1.2.1 u1 v1).1)
    (fun z ⟨hz1, hz2⟩ c0 hc0 => ⟨(hO2.1.2.2.1 u1 v1 v2).2.1 z hz1 c0 hc0, (hO2.1.2.1 u1 v1).2.1 z hz2 c0 hc0⟩) hy2u1_mem with
    ⟨Vy_u1_0, hVyu10o, hy2u1_0, _, _, hVyu10Sub⟩
  let Vy_u1 : Set P9Pt := {y ∈ Vy_u1_0 | y ∈ O2.OY u1 v1 ∧ O2.phiY u1 v1 y ∈ Vy_v1}
  have hVyu1o : IsOpen Vy_u1 := by
    have h1 := (hAt2.2.2.2.1 u1 v1).continuousOn.isOpen_inter_preimage (hAt2.2.1 u1 v1).1 hVyv1o
    have hEq : Vy_u1 = Vy_u1_0 ∩ (O2.OY u1 v1 ∩ O2.phiY u1 v1 ⁻¹' Vy_v1) :=
      Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]; exact hVyu10o.inter h1
  have hy2u1_phi : O2.phiY u1 v1 y2_u1 = y2_v1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn_u1O))
      (h4hb_same_trans hAt2 hSame2_u1v1 (h4hb_in_same_coord hIn_v1O_v1))).2
  have hy2u1_Vy : y2_u1 ∈ Vy_u1 :=
    ⟨hy2u1_0, (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn_u1O))
      (h4hb_same_trans hAt2 hSame2_u1v1 (h4hb_in_same_coord hIn_v1O_v1))).1, by rw [hy2u1_phi]; exact hy2v1_Vy⟩
  let Uu1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_u1}
  have hUu1o : IsOpen Uu1 :=
    h4hb_p2c_contOn.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) hVyu1o
  have hUu1c : f1IsConic Uu1 := fun z ⟨hz0, hzV⟩ c0 hc0 =>
    ⟨by simpa [f1ConicSector] using mul_ne_zero hc0 hz0, by simpa [h4hb_p2c_smul hc0] using hzV⟩
  have hUu1Sub : Uu1 ⊆ O2.O3Op u1 v1 v2 ∩ O2.OOp u1 v1 := fun z ⟨hz0, hzV⟩ => hVyu10Sub ⟨hz0, hzV.1⟩
  have hUu1Map : Set.MapsTo (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1)) Uu1 Uv1 := fun z ⟨hz0, hzV⟩ => by
    have hc := h4hb_c_ne hAt2 hLb2 hzV.2.1
    exact ⟨mul_ne_zero (inv_ne_zero hc) hz0, by rw [h4hb_symp_p2c hc hz0]; exact hzV.2.2⟩
  have hy2v2_mem : f1ContactToPhase y2_v2 1 ∈ Ut_c ∩ O2.O3Op v2 u1 v2 := by
    have h1 : f1ContactToPhase y2_v2 1 ∈ Ut_c := by
      have h := (Lt_c.2.2.2.2.2.2 (w2, 1) ⟨hqcIn, one_ne_zero⟩).2
      simpa [hPv2, hy2_v2_eq, x2] using h
    exact ⟨h1, (h4hb_phAt hSky2 _ _ w2 1 one_ne_zero).2.2.1 v2 u1 v2 hIn_v2O_v2 hIn_u1O_v2 hIn_v2O_v2⟩
  rcases h4hb_utube_sub (Lt_c.1.inter (hO2.1.2.2.1 v2 u1 v2).1)
    (fun z ⟨hz1, hz2⟩ c0 hc0 => ⟨Lt_c.2.1 z hz1 c0 hc0, (hO2.1.2.2.1 v2 u1 v2).2.1 z hz2 c0 hc0⟩) hy2v2_mem with
    ⟨Vy_v2_0, hVyv20o, hy2v2_0, _, _, hVyv20Sub⟩
  let Vy_v2 : Set P9Pt := {y ∈ Vy_v2_0 | y ∈ O2.OY v2 u1 ∧ O2.phiY v2 u1 y ∈ Vy_u1}
  have hVyv2o : IsOpen Vy_v2 := by
    have h1 := (hAt2.2.2.2.1 v2 u1).continuousOn.isOpen_inter_preimage (hAt2.2.1 v2 u1).1 hVyu1o
    have hEq : Vy_v2 = Vy_v2_0 ∩ (O2.OY v2 u1 ∩ O2.phiY v2 u1 ⁻¹' Vy_u1) :=
      Set.ext fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hEq]; exact hVyv20o.inter h1
  have hy2v2_phi : O2.phiY v2 u1 y2_v2 = y2_u1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn_v2O_v2))
      (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v2) (h4hb_in_same_coord hIn_u1O))).2
  have hy2v2_Vy : y2_v2 ∈ Vy_v2 :=
    ⟨hy2v2_0, (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn_v2O_v2))
      (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v2) (h4hb_in_same_coord hIn_u1O))).1,
     by rw [hy2v2_phi]; exact hy2u1_Vy⟩
  let Uv2 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_v2}
  have hUv2o : IsOpen Uv2 :=
    h4hb_p2c_contOn.isOpen_inter_preimage (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)) hVyv2o
  have hUv2c : f1IsConic Uv2 := fun z ⟨hz0, hzV⟩ c0 hc0 =>
    ⟨by simpa [f1ConicSector] using mul_ne_zero hc0 hz0, by simpa [h4hb_p2c_smul hc0] using hzV⟩
  have hUv2Sub : Uv2 ⊆ Ut_c ∩ O2.O3Op v2 u1 v2 := fun z ⟨hz0, hzV⟩ => hVyv20Sub ⟨hz0, hzV.1⟩
  have hUv2Map : Set.MapsTo (f1ContactSymplect (O2.phiY v2 u1) (O2.cY v2 u1)) Uv2 Uu1 := fun z ⟨hz0, hzV⟩ => by
    have hc := h4hb_c_ne hAt2 hLb2 hzV.2.1
    exact ⟨mul_ne_zero (inv_ne_zero hc) hz0, by rw [h4hb_symp_p2c hc hz0]; exact hzV.2.2⟩
  exact ⟨Vy_t1, Vy_v1, Vy_u1, Vy_v2, hVyt1o, hy1t1Vy, hUt1o, hUt1c, hUt1Sub,
    hVyv1o, hy2v1_Vy, hUv1o, hUv1c, hUv1Sub, hUv1Map,
    hVyu1o, hy2u1_Vy, hUu1o, hUu1c, hUu1Sub, hUu1Map,
    hVyv2o, hy2v2_Vy, hUv2o, hUv2c, hUv2Sub, hUv2Map, hF_t1, hF_t2, huB2_ne⟩

private lemma h4hb_conj_slit_pairB1 {Lam : ℂ} {ι κ γ δ γC δC : Type} {m n : ℕ}
    [Fintype γ] [Fintype δ] [Fintype γC] [Fintype δC]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {hB : CalibratedAffineHom γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    {AB AC : FullSpinGroup.Spin} {kOp2C : Fin m → Fin n → F1ZSym → F1ZSym}
    {keep1C : MPt → Fin m → H3ModQ → Prop} {keep2C : MPt → Fin n → H3ModQ → Prop}
    {Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) keep1C}
    {Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => h2C.base 0) keep2C}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (hB.base 0))
    (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (hB.base 0))
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (hB.base 0))
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (hB.base 0))
    (hArrB : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B) rho E phi psi hB AB)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C AC)
    (hB2C : h2C.base = hB.base)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ hB.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u → AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (hB.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (hB.base 0) a b z) (p2B v))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B hB (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B hB (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q))
    (hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0))
    (hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom (hB.base 0) v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0))
    (R : H4RootedPhysicalSliceWindowV1 (h := h2C) (k := kOp2C) Cs_C Ct_C)
    (Vs Vt Vt0 : Set H3ModQ)
    (hVs : Vs ⊆ R.P.source ∩ Cs_C.V R.s) (hVt : Vt ⊆ R.window)
    (hAngM : Set.MapsTo R.P.angle Vt Vs) (hVt0_vt : Vt0 ⊆ Vt)
    (hPairR : OpCompModPair O1_C O2_C h2C R.P.i R.P.j (h1SymbolCone Vs) (h1SymbolCone Vt))
    (hVt1o : IsOpen {u : H3ModQ | ((O1.modPatch (r1B (p1B R.P.i))).1 ≠ (O1.modPatch (r1C R.P.i)).1 → u 0 ≠ 0) ∧
      ((O1.modPatch (r1B (p1B R.P.i))).2 ≠ (O1.modPatch (r1C R.P.i)).2 → u 1 ≠ 0) ∧
      (![(p1p1Coord (O1.modPatch (r1B (p1B R.P.i))) (O1.modPatch (r1C R.P.i)) (u 0, u 1)).1,
        (p1p1Coord (O1.modPatch (r1B (p1B R.P.i))) (O1.modPatch (r1C R.P.i)) (u 0, u 1)).2] : H3ModQ) ∈
          {u ∈ Vs | R.P.angleInv u ∈ Vt0}})
    (hVv1o : IsOpen {u : H3ModQ | ((O2.modPatch (r2B (p2B R.P.j))).1 ≠ (O2.modPatch (r2C R.P.j)).1 → u 0 ≠ 0) ∧
      ((O2.modPatch (r2B (p2B R.P.j))).2 ≠ (O2.modPatch (r2C R.P.j)).2 → u 1 ≠ 0) ∧
      (![(p1p1Coord (O2.modPatch (r2B (p2B R.P.j))) (O2.modPatch (r2C R.P.j)) (u 0, u 1)).1,
        (p1p1Coord (O2.modPatch (r2B (p2B R.P.j))) (O2.modPatch (r2C R.P.j)) (u 0, u 1)).2] : H3ModQ) ∈ Vt0}) :
    let a1 := R.P.i; let b1 := R.P.j
    let s1 := r1C a1; let u1 := r2C b1
    let t1 := r1B (p1B a1); let v1 := r2B (p2B b1)
    let Vs0 : Set H3ModQ := {u ∈ Vs | R.P.angleInv u ∈ Vt0}
    let Vt1 : Set H3ModQ := {u | ((O1.modPatch t1).1 ≠ (O1.modPatch s1).1 → u 0 ≠ 0) ∧
      ((O1.modPatch t1).2 ≠ (O1.modPatch s1).2 → u 1 ≠ 0) ∧
      (![(p1p1Coord (O1.modPatch t1) (O1.modPatch s1) (u 0, u 1)).1,
        (p1p1Coord (O1.modPatch t1) (O1.modPatch s1) (u 0, u 1)).2] : H3ModQ) ∈ Vs0}
    let Vv1 : Set H3ModQ := {u | ((O2.modPatch v1).1 ≠ (O2.modPatch u1).1 → u 0 ≠ 0) ∧
      ((O2.modPatch v1).2 ≠ (O2.modPatch u1).2 → u 1 ≠ 0) ∧
      (![(p1p1Coord (O2.modPatch v1) (O2.modPatch u1) (u 0, u 1)).1,
        (p1p1Coord (O2.modPatch v1) (O2.modPatch u1) (u 0, u 1)).2] : H3ModQ) ∈ Vt0}
    OpCompModPair O1_B O2_B hB (p1B a1) (p2B b1) (h1SymbolCone Vt1) (h1SymbolCone Vv1) := by
  intro a1 b1 s1 u1 t1 v1 Vs0 Vt1 Vv1
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hSky1BAt := h4hb_skyAt hSky1B; have hSky2BAt := h4hb_skyAt hSky2B
  have hPs1 : O1_C.modPatch a1 = O1.modPatch s1 := (hRef1C.1 a1).1
  have hPu1 : O2_C.modPatch b1 = O2.modPatch u1 := (hRef2C.1 b1).1
  have hPt1 : O1_B.modPatch (p1B a1) = O1.modPatch t1 := (hRef1B.1 (p1B a1)).1
  have hPv1 : O2_B.modPatch (p2B b1) = O2.modPatch v1 := (hRef2B.1 (p2B b1)).1
  have hB2C0 : h2C.base 0 = hB.base 0 := congrFun hB2C 0
  have hRev : ∀ p ∈ h1SymbolCone Vv1,
      let uT : H3ModQ := ![(p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).1,
        (p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).2]
      let pS : ℂ × ℂ := (R.P.angle uT 0, R.P.angle uT 1)
      (pS, p.2) ∈ opCompModDsrc O1_C O2_C h2C a1 b1 ∧
      ((uT 0, uT 1), p.2) ∈ opCompModDtgt O1_C O2_C h2C a1 b1 ∧
      AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY hB.Vsrc hB.f
        (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) pS))
        (O2_B.Q (hB.base 0) (O2.modPatch v1).1 (O2.modPatch v1).2 p.1) ∧
      ((O1.modPatch s1).1 ≠ (O1.modPatch t1).1 → pS.1 ≠ 0) ∧
      ((O1.modPatch s1).2 ≠ (O1.modPatch t1).2 → pS.2 ≠ 0) := fun p hp => by
    let uT : H3ModQ := ![(p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).1,
      (p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).2]
    have huT_in : uT ∈ Vt0 := hp.1.2.2
    have huT_cone : ((uT 0, uT 1), p.2) ∈ h1SymbolCone Vt :=
      ⟨by simpa [h4hb_fin2_eta] using hVt0_vt huT_in, hp.2⟩
    have hT_C := hPairR.2.2.2.2.2.1 huT_cone
    let pS : ℂ × ℂ := (R.P.angle uT 0, R.P.angle uT 1)
    have hS_in : (pS, p.2) ∈ h1SymbolCone Vs := ⟨by simpa [pS, h4hb_fin2_eta] using hAngM (hVt0_vt huT_in), hp.2⟩
    have hS_C := hPairR.2.2.1 hS_in
    have hMp_C : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
        (O1_C.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 pS)
        (O2_C.Q (hB.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 (uT 0, uT 1)) := by
      have hM := (R.P.spec.2.2.2.2.2.2.2.1 uT (R.in_parent (hVt (hVt0_vt huT_in)))).2.2
      rw [hB2C0] at hM
      simpa [hPs1, hPu1, pS, a1, b1] using hM
    have hMp_B0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hArrB hArr2C
      hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB a1 b1 _ _ _ _ pS (uT 0, uT 1) p.2 hp.2
      (by simpa [hPs1, a1] using hS_C.1.2.1) (by simpa [hPs1, a1] using hS_C.1.2.2.1)
      (by have h := hT_C.1.2.1; rw [hB2C0] at h; simpa [hPu1, b1] using h)
      (by have h := hT_C.1.2.2; rw [hB2C0] at h; simpa [hPu1, a1, b1] using h) hMp_C
    have hNV1 := hMod1NV a1 (pS, p.2) hS_C.1.1; rw [hPs1, hPt1] at hNV1
    have hNV2 := hMod2NV b1 ((uT 0, uT 1), p.2) (by have h := hT_C.1.1; rwa [hB2C0] at h); rw [hPu1, hPv1] at hNV2
    have hEq_p : p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (uT 0, uT 1) = p.1 := h4hb_p1p1_invol _ _ p.1
    refine ⟨hS_C.1, hT_C.1, h4hb_mapsTo_congr hAt1B hAt2B
      (hSky1BAt.1 _ _ pS _ _ _ (h4hb_p1p1Same_coord hNV1.1 hNV1.2))
      (hSky2BAt.1 _ _ (uT 0, uT 1) _ _ p.1 (by simpa only [hEq_p] using h4hb_p1p1Same_coord hNV2.1 hNV2.2)) hMp_B0,
      hNV1.1, hNV1.2⟩
  refine ⟨h4hb_cone_open hVt1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
    fun p hp => by
      let pS : (ℂ × ℂ) × ℂ := (p1p1Coord (O1.modPatch t1) (O1.modPatch s1) p.1, p.2)
      have hpS_in : pS ∈ h1SymbolCone Vs0 := ⟨hp.1.2.2, hp.2⟩
      have hS_C := hPairR.2.2.1 ⟨hpS_in.1.1, hp.2⟩
      let uT : H3ModQ := R.P.angleInv ![pS.1.1, pS.1.2]
      have huT_in : uT ∈ Vt0 := hpS_in.1.2
      have huT_cone : ((uT 0, uT 1), p.2) ∈ h1SymbolCone Vt :=
        ⟨by simpa [h4hb_fin2_eta] using hVt0_vt huT_in, hp.2⟩
      have hT_C := hPairR.2.2.2.2.2.1 huT_cone
      have hAng_eq : R.P.angle uT = ![pS.1.1, pS.1.2] := (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hpS_in.1.1).1).2
      have hMp_C : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
          (O1_C.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 pS.1)
          (O2_C.Q (hB.base 0) (O2.modPatch u1).1 (O2.modPatch u1).2 (uT 0, uT 1)) := by
        have hM := (R.P.spec.2.2.2.2.2.2.2.1 uT (R.in_parent (hVt (hVt0_vt huT_in)))).2.2
        rw [hB2C0] at hM
        simpa [hPs1, hPu1, hAng_eq, a1, b1] using hM
      have hMp_B0 := h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hArrB hArr2C
        hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB a1 b1 _ _ _ _ pS.1 (uT 0, uT 1) p.2 hp.2
        (by simpa [hPs1, a1] using hS_C.1.2.1) (by simpa [hPs1, a1] using hS_C.1.2.2.1)
        (by have h := hT_C.1.2.1; rw [hB2C0] at h; simpa [hPu1, b1] using h)
        (by have h := hT_C.1.2.2; rw [hB2C0] at h; simpa [hPu1, a1, b1] using h) hMp_C
      have hNV1 := hMod1NV a1 pS hS_C.1.1; rw [hPs1, hPt1] at hNV1
      have hNV2 := hMod2NV b1 ((uT 0, uT 1), p.2) (by have h := hT_C.1.1; rwa [hB2C0] at h); rw [hPu1, hPv1] at hNV2
      have hD1 := h4hb_dsrc_B hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef1C hSky1B hSky1C hNear1B hNear1C
        hArrB hArr2C hO1C_sub hO2C_sub hPhase3 hO1C_toB hMod1NV a1 b1 hS_C.1
      rw [show p1p1Coord (O1.modPatch (r1C a1)) (O1.modPatch (r1B (p1B a1))) pS.1 = p.1 from h4hb_p1p1_invol _ _ p.1] at hD1
      have hD2 := h4hb_dtgt_B hO2 hO1B hO2B hO2C hRef2B hRef2C hSky2B hSky2C hNear2B hNear2C
        hB2C hO2C_sub (fun u v => (hPhase3 u v).1) hO2C_toB hMod2NV a1 b1 hT_C.1
      refine ⟨hD1, p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (uT 0, uT 1), hD2, ?_⟩
      rw [hPt1, hPv1]
      exact h4hb_mapsTo_congr hAt1B hAt2B
        (hSky1BAt.1 _ _ pS.1 _ _ p.1 (by simpa only [pS, h4hb_p1p1_invol] using h4hb_p1p1Same_coord hNV1.1 hNV1.2))
        (hSky2BAt.1 _ _ (uT 0, uT 1) _ _ _ (h4hb_p1p1Same_coord hNV2.1 hNV2.2)) hMp_B0,
    h4hb_cone_open hVv1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
    fun p hp => by
      rcases hRev p hp with ⟨hS_C, hT_C, hMp, _, _⟩
      let uT : H3ModQ := ![(p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).1,
        (p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).2]
      let pS : ℂ × ℂ := (R.P.angle uT 0, R.P.angle uT 1)
      have hD1 := h4hb_dsrc_B hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef1C hSky1B hSky1C hNear1B hNear1C
        hArrB hArr2C hO1C_sub hO2C_sub hPhase3 hO1C_toB hMod1NV a1 b1 hS_C
      have hD2 := h4hb_dtgt_B hO2 hO1B hO2B hO2C hRef2B hRef2C hSky2B hSky2C hNear2B hNear2C
        hB2C hO2C_sub (fun u v => (hPhase3 u v).1) hO2C_toB hMod2NV a1 b1 hT_C
      have hEq_p : p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (uT 0, uT 1) = p.1 := h4hb_p1p1_invol _ _ p.1
      rw [show p1p1Coord (O2.modPatch (r2C b1)) (O2.modPatch (r2B (p2B b1))) (uT 0, uT 1) = p.1 from hEq_p] at hD2
      refine ⟨hD2, p1p1Coord (O1.modPatch s1) (O1.modPatch t1) pS, hD1, ?_⟩
      rw [hPt1, hPv1]; exact hMp,
    fun p hp => by
      rcases hRev p hp with ⟨_, _, hMp, hNV1a, hNV1b⟩
      let uT : H3ModQ := ![(p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).1,
        (p1p1Coord (O2.modPatch v1) (O2.modPatch u1) p.1).2]
      have huT_in : uT ∈ Vt0 := hp.1.2.2
      let pS : ℂ × ℂ := (R.P.angle uT 0, R.P.angle uT 1)
      refine ⟨p1p1Coord (O1.modPatch s1) (O1.modPatch t1) pS, ⟨⟨fun hne => by
          have hnz := hNV1a hne.symm
          dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
        fun hne => by
          have hnz := hNV1b hne.symm
          dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
        by
          have hInvS : p1p1Coord (O1.modPatch t1) (O1.modPatch s1) (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) pS) = pS :=
            h4hb_p1p1_invol _ _ pS
          change (![(p1p1Coord (O1.modPatch t1) (O1.modPatch s1) (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) pS)).1,
            (p1p1Coord (O1.modPatch t1) (O1.modPatch s1) (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) pS)).2] : H3ModQ) ∈ Vs0
          rw [hInvS]
          exact ⟨by simpa [pS, h4hb_fin2_eta] using hAngM (hVt0_vt huT_in), by
            have hA := (R.P.spec.2.2.2.2.2.2.2.1 uT (R.in_parent (hVt (hVt0_vt huT_in)))).2.1
            simpa [pS, h4hb_fin2_eta, hA] using huT_in⟩⟩, hp.2⟩, ?_⟩
      rw [hPt1, hPv1]; exact hMp⟩

private lemma h4hb_conj_slit_step4_germ {Lam : ℂ} {ι κ γ δ α₂ β₂ : Type}
    [Fintype γ] [Fintype δ] [Fintype α₂] [Fintype β₂]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {r1B : γ → ι} {r2B : δ → κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0))
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0))
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (s1 : ι) (u1 : κ) (i1 i2 : γ) (j1 j2 : δ)
    (fMod2C_ab : OpModSec → OpModSec)
    (hFMod2_pt : fMod2C_ab = O2.tauMod (c2.affHom.base 0) u1 (r2B j1) ∘ c2.FMod i1 j1 ∘ O1.tauMod 0 (r1B i1) s1)
    (Vs0 Vt1 Vv1 Vt0 Vs_c0 Vt_c1 Vt_c0 : Set H3ModQ)
    (Ut1 Uv1 Uu1 Uv2 Ut_c : Set F1PhasePt)
    (hVv1o : IsOpen Vv1) (hVsc0o : IsOpen Vs_c0) (hVtc0o : IsOpen Vt_c0)
    (hUt1o : IsOpen Ut1) (hUt1c : f1IsConic Ut1) (hUt1Sub : Ut1 ⊆ O1_B.UOp i1 ∩ O1.O3Op (r1B i1) (r1B i2) s1)
    (hUv1o : IsOpen Uv1) (hUv1c : f1IsConic Uv1)
    (hUv1Sub : Uv1 ⊆ opCompDov O1_B O2_B c2.affHom i1 i2 j1 j2 ∩ O2.OOp (r2B j1) u1)
    (hUv1Map : Set.MapsTo (opCompPhaseMap O1_B c2.affHom i1 j1) Uv1 Ut1)
    (hUu1o : IsOpen Uu1) (hUu1c : f1IsConic Uu1)
    (hUu1Sub : Uu1 ⊆ O2.O3Op u1 (r2B j1) (r2B j2) ∩ O2.OOp u1 (r2B j1))
    (hUu1Map : Set.MapsTo (f1ContactSymplect (O2.phiY u1 (r2B j1)) (O2.cY u1 (r2B j1))) Uu1 Uv1)
    (hUv2o : IsOpen Uv2) (hUv2c : f1IsConic Uv2)
    (hUv2Sub : Uv2 ⊆ Ut_c ∩ O2.O3Op (r2B j2) u1 (r2B j2))
    (hUv2Map : Set.MapsTo (f1ContactSymplect (O2.phiY (r2B j2) u1) (O2.cY (r2B j2) u1)) Uv2 Uu1)
    (hLt1_B : OpModDomLiftsInto O1_B 0 i1 Ut1 (h1SymbolCone Vt1))
    (hLv1_O2 : OpModDomLiftsInto O2 (c2.affHom.base 0) (r2B j1) Uv1 (h1SymbolCone Vv1))
    (hLv1_B : OpModDomLiftsInto O2_B (c2.affHom.base 0) j1 Uv1 (h1SymbolCone Vv1))
    (hLu1_O2 : OpModDomLiftsInto O2 (c2.affHom.base 0) u1 Uu1 (h1SymbolCone Vt0))
    (hLv2_O2 : OpModDomLiftsInto O2 (c2.affHom.base 0) (r2B j2) Uv2 (h1SymbolCone Vt_c0))
    (hLv2_B : OpModDomLiftsInto O2_B (c2.affHom.base 0) j2 Uv2 (h1SymbolCone Vt_c0))
    (hLt_c1 : OpModDomLiftsInto O2_B (c2.affHom.base 0) j2 Ut_c (h1SymbolCone Vt_c1))
    (hOv_O1_t1s1 : OpModOvPair O1 0 (r1B i1) s1 (h1SymbolCone Vs0) (h1SymbolCone Vt1))
    (hOv_O1B_12 : OpModOvPair O1_B 0 i1 i2 (h1SymbolCone Vs_c0) (h1SymbolCone Vt1))
    (hOv_O2_u1v1 : OpModOvPair O2 (c2.affHom.base 0) u1 (r2B j1) (h1SymbolCone Vv1) (h1SymbolCone Vt0))
    (hOv_O2_v1v2 : OpModOvPair O2 (c2.affHom.base 0) (r2B j1) (r2B j2) (h1SymbolCone Vt_c1) (h1SymbolCone Vv1))
    (hOv_O2B_12 : OpModOvPair O2_B (c2.affHom.base 0) j1 j2 (h1SymbolCone Vt_c1) (h1SymbolCone Vv1))
    (hOv_O2_u1v2 : OpModOvPair O2 (c2.affHom.base 0) u1 (r2B j2) (h1SymbolCone Vt_c1) (h1SymbolCone Vt0))
    (hOv_O2_v2u1 : OpModOvPair O2 (c2.affHom.base 0) (r2B j2) u1 (h1SymbolCone Vt0) (h1SymbolCone Vt_c0))
    (hPairB1 : OpCompModPair O1_B O2_B c2.affHom i1 j1 (h1SymbolCone Vt1) (h1SymbolCone Vv1))
    (hWsrc_hc2_5 : h1SymbolCone Vs_c0 ⊆ opCompModDsrcV2 O1_B O2_B c2.affHom i2 j2 ∩ opModDomOv O1_B 0 i2 i1)
    (hWov_hc2_5 : h1SymbolCone Vv1 ⊆ opCompModDovV2 O1_B O2_B c2.affHom i1 i2 j1 j2)
    (hMap_hc2_5 : ∀ p ∈ h1SymbolCone Vv1, ∀ q1 : ℂ × ℂ,
      AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
        (O1_B.Q 0 (O1_B.modPatch i1).1 (O1_B.modPatch i1).2 q1)
        (O2_B.Q (c2.affHom.base 0) (O2_B.modPatch j1).1 (O2_B.modPatch j1).2 p.1) →
      (p1p1Coord (O1_B.modPatch i1) (O1_B.modPatch i2) q1, p.2) ∈ h1SymbolCone Vs_c0)
    (v_val : OpModSec)
    (hv_s0 : opModIsAnalytic 0 (h1SymbolCone Vs0) v_val)
    (hu_an : opModIsAnalytic 0 (h1SymbolCone Vs_c0) (O1.tauMod 0 (r1B i2) s1 v_val))
    (hFu_an : opModIsAnalytic 0 (h1SymbolCone Vt_c1) (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val)))
    (hf0 : opModIsAnalytic 0 (h1SymbolCone Vt0) (fMod2C_ab v_val))
    (hTau_v2u1_an : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (O2.tauMod (c2.affHom.base 0) (r2B j2) u1 (fMod2C_ab v_val)))
    (hVtc0_sub : h1SymbolCone Vt_c0 ⊆ h1SymbolCone Vt_c1)
    (hCoc1 : opModEqOn (h1SymbolCone Vt1)
      (O1.tauMod 0 (r1B i1) (r1B i2) (O1.tauMod 0 (r1B i2) s1 v_val))
      (O1.modAct 0 (r1B i1) (O1.COp (r1B i1) (r1B i2) s1) (O1.tauMod 0 (r1B i1) s1 v_val)))
    (hCoc2 : opModEqOn (h1SymbolCone Vt0)
      (O2.tauMod (c2.affHom.base 0) u1 (r2B j1) (O2.tauMod (c2.affHom.base 0) (r2B j1) (r2B j2) (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val))))
      (O2.modAct (c2.affHom.base 0) u1 (O2.COp u1 (r2B j1) (r2B j2)) (O2.tauMod (c2.affHom.base 0) u1 (r2B j2) (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val)))))
    (hCoc3 : opModEqOn (h1SymbolCone Vt_c0)
      (O2.tauMod (c2.affHom.base 0) (r2B j2) u1 (O2.tauMod (c2.affHom.base 0) u1 (r2B j2) (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val))))
      (O2.modAct (c2.affHom.base 0) (r2B j2) (O2.COp (r2B j2) u1 (r2B j2)) (O2.tauMod (c2.affHom.base 0) (r2B j2) (r2B j2) (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val)))))
    (hId_v2 : opModEqOn (h1SymbolCone Vt_c0)
      (O2.tauMod (c2.affHom.base 0) (r2B j2) (r2B j2) (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val)))
      (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val)))
    (hTau_v2v2_an : opModIsAnalytic 0 (h1SymbolCone Vt_c0)
      (O2.tauMod (c2.affHom.base 0) (r2B j2) (r2B j2) (c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val))))
    (pt2 : (ℂ × ℂ) × ℂ) (hpt2_in_Vtc0 : pt2 ∈ h1SymbolCone Vt_c0) (hpt2_in_Vtc1 : pt2 ∈ h1SymbolCone Vt_c1) :
    (Quot.mk (H1RootGermRelV1 (O := O2_B) (x := c2.affHom.base 0) (i := j2) (p := pt2))
      ⟨Uv2, h1SymbolCone Vt_c0, hLv2_B, hpt2_in_Vtc0,
        ⟨O2.tauMod (c2.affHom.base 0) (r2B j2) u1 (fMod2C_ab v_val), hTau_v2u1_an⟩⟩ :
      H1RootGermV1 O2_B (c2.affHom.base 0) j2 pt2) =
    Quot.mk _ ⟨Ut_c, h1SymbolCone Vt_c1, hLt_c1, hpt2_in_Vtc1,
      ⟨c2.FMod i2 j2 (O1.tauMod 0 (r1B i2) s1 v_val), hFu_an⟩⟩ := by
  let x2 := c2.affHom.base 0
  let t1 := r1B i1; let t2 := r1B i2; let v1 := r2B j1; let v2 := r2B j2
  have hMod1 := h4hb_modAt hSky1; have hMod2 := h4hb_modAt hSky2
  have hMod1B := h4hb_modAt hSky1B; have hMod2B := h4hb_modAt hSky2B
  have hCOp1_an : f1ZIsAnalytic 0 Ut1 (O1.COp t1 t2 s1) :=
    h4hb_zAn_mono hUt1o hUt1c (fun _ hz => (hUt1Sub hz).2) (hO1.1.2.2.2.2.2.2.2.1 t1 t2 s1).1
  have hCOp1_u1 : f1FirstUnitClass Ut1 (O1.COp t1 t2 s1) :=
    ⟨hCOp1_an.1, fun q hq => (hO1.1.2.2.2.2.2.2.2.1 t1 t2 s1).2.1.2 q (hUt1Sub hq).2⟩
  have hUv1_dtgt : Uv1 ⊆ opCompDtgt O1_B O2_B c2.affHom i1 j1 := fun q hq =>
    let h := (hUv1Sub hq).1
    ⟨(hO2B.1.2.1 j1 j2).2.2 h.1, h.2.1, h.2.2.2.1, (hO1B.1.2.1 i1 i2).2.2 h.2.2.2.2.2.1⟩
  have hKCOp1_spec := (hc2.2.2.2.2.1 i1 j1 Ut1 Uv1 hUt1o hUt1c (fun _ hz => (hUt1Sub hz).1)
    hUv1o hUv1c hUv1_dtgt hUv1Map).2.2.2.2.1 0 (O1.COp t1 t2 s1) hCOp1_an
  have hKCOp1_an : f1ZIsAnalytic 0 Uv1 (c2.kOp i1 j1 (O1.COp t1 t2 s1)) := hKCOp1_spec.1
  have hKCOp1_u1 : f1FirstUnitClass Uv1 (c2.kOp i1 j1 (O1.COp t1 t2 s1)) :=
    ⟨hKCOp1_an.1, fun q hq => (hKCOp1_spec.2 q hq).trans (hCOp1_u1.2 _ (hUv1Map hq))⟩
  have hTOpB_an : f1ZIsAnalytic 0 Uv1 (c2.TOp i1 i2 j1 j2) :=
    h4hb_zAn_mono hUv1o hUv1c (fun _ hz => (hUv1Sub hz).1) (hc2.2.2.2.2.2.1 i1 i2 j1 j2).1
  have hTOpB_u1 : f1FirstUnitClass Uv1 (c2.TOp i1 i2 j1 j2) :=
    ⟨hTOpB_an.1, fun q hq => (hc2.2.2.2.2.2.1 i1 i2 j1 j2).2.1.2 q (hUv1Sub hq).1⟩
  have hPhi_u1v1 := hO2.2.1 u1 v1 Uv1 Uu1 hUv1o hUv1c
    (fun _ hz => (hRef2B.1 j1).2.2 ((hO2B.1.2.1 j1 j2).2.2 (hUv1Sub hz).1.1))
    hUu1o hUu1c (fun _ hz => (hUu1Sub hz).2) hUu1Map
  let Q1 := O2.phiOp u1 v1 (c2.kOp i1 j1 (O1.COp t1 t2 s1))
  let Q2 := O2.phiOp u1 v1 (c2.TOp i1 i2 j1 j2)
  let Q3 := O2.COp u1 v1 v2
  have hQ1_spec := hPhi_u1v1.2.2.2.2.1 0 _ hKCOp1_an
  have hQ1_an : f1ZIsAnalytic 0 Uu1 Q1 := hQ1_spec.1
  have hQ1_u1 : f1FirstUnitClass Uu1 Q1 :=
    ⟨hQ1_an.1, fun q hq => (hQ1_spec.2 q hq).trans (hKCOp1_u1.2 _ (hUu1Map hq))⟩
  have hQ2_spec := hPhi_u1v1.2.2.2.2.1 0 _ hTOpB_an
  have hQ2_an : f1ZIsAnalytic 0 Uu1 Q2 := hQ2_spec.1
  have hQ2_u1 : f1FirstUnitClass Uu1 Q2 :=
    ⟨hQ2_an.1, fun q hq => (hQ2_spec.2 q hq).trans (hTOpB_u1.2 _ (hUu1Map hq))⟩
  have hQ3_an : f1ZIsAnalytic 0 Uu1 Q3 :=
    h4hb_zAn_mono hUu1o hUu1c (fun _ hz => (hUu1Sub hz).1) (hO2.1.2.2.2.2.2.2.2.1 u1 v1 v2).1
  have hQ3_u1 : f1FirstUnitClass Uu1 Q3 :=
    ⟨hQ3_an.1, fun q hq => (hO2.1.2.2.2.2.2.2.2.1 u1 v1 v2).2.1.2 q (hUu1Sub hq).1⟩
  have hPhi_v2u1 := hO2.2.1 v2 u1 Uu1 Uv2 hUu1o hUu1c (fun _ hz => (hO2.1.2.1 u1 v1).2.2 (hUu1Sub hz).2)
    hUv2o hUv2c (fun _ hz => (hO2.1.2.2.1 v2 u1 v2).2.2.1 (hUv2Sub hz).2) hUv2Map
  let P1 := O2.phiOp v2 u1 Q1
  let P2 := O2.phiOp v2 u1 Q2
  let P3 := O2.phiOp v2 u1 Q3
  let P4 := O2.COp v2 u1 v2
  have hP1_spec := hPhi_v2u1.2.2.2.2.1 0 Q1 hQ1_an
  have hP1_an : f1ZIsAnalytic 0 Uv2 P1 := hP1_spec.1
  have hP1_u1 : f1FirstUnitClass Uv2 P1 :=
    ⟨hP1_an.1, fun q hq => (hP1_spec.2 q hq).trans (hQ1_u1.2 _ (hUv2Map hq))⟩
  have hP2_spec := hPhi_v2u1.2.2.2.2.1 0 Q2 hQ2_an
  have hP2_an : f1ZIsAnalytic 0 Uv2 P2 := hP2_spec.1
  have hP2_u1 : f1FirstUnitClass Uv2 P2 :=
    ⟨hP2_an.1, fun q hq => (hP2_spec.2 q hq).trans (hQ2_u1.2 _ (hUv2Map hq))⟩
  have hP3_spec := hPhi_v2u1.2.2.2.2.1 0 Q3 hQ3_an
  have hP3_an : f1ZIsAnalytic 0 Uv2 P3 := hP3_spec.1
  have hP3_u1 : f1FirstUnitClass Uv2 P3 :=
    ⟨hP3_an.1, fun q hq => (hP3_spec.2 q hq).trans (hQ3_u1.2 _ (hUv2Map hq))⟩
  have hP4_an : f1ZIsAnalytic 0 Uv2 P4 :=
    h4hb_zAn_mono hUv2o hUv2c (fun _ hz => (hUv2Sub hz).2) (hO2.1.2.2.2.2.2.2.2.1 v2 u1 v2).1
  have hP4_u1 : f1FirstUnitClass Uv2 P4 :=
    ⟨hP4_an.1, fun q hq => (hO2.1.2.2.2.2.2.2.2.1 v2 u1 v2).2.1.2 q (hUv2Sub hq).2⟩
  have hv_t1s1 : opModIsAnalytic 0 (h1SymbolCone Vt1) (O1.tauMod 0 t1 s1 v_val) :=
    (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 s1 _ _ hOv_O1_t1s1).2.2.2 0 v_val hv_s0
  have hv_t1t2B : opModIsAnalytic 0 (h1SymbolCone Vt1) (O1_B.tauMod 0 i1 i2 (O1.tauMod 0 t2 s1 v_val)) :=
    (hMod1B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 _ _ hOv_O1B_12).2.2.2 0 _ hu_an
  have hv_v1_F1 : opModIsAnalytic 0 (h1SymbolCone Vv1) (c2.FMod i1 j1 (O1.tauMod 0 t1 s1 v_val)) :=
    ((hc2.2.2.2.2.2.2.2.1 i1 j1).1 _ _ hPairB1).2.2.2 0 _ hv_t1s1
  have hv_v1_tau2O : opModIsAnalytic 0 (h1SymbolCone Vv1) (O2.tauMod x2 v1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))) :=
    (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v1 v2 _ _ hOv_O2_v1v2).2.2.2 0 _ hFu_an
  have hv_v1_tau2B : opModIsAnalytic 0 (h1SymbolCone Vv1) (O2_B.tauMod x2 j1 j2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))) :=
    (hMod2B.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j1 j2 _ _ hOv_O2B_12).2.2.2 0 _ hFu_an
  have hv_u1_tau2 : opModIsAnalytic 0 (h1SymbolCone Vt0) (O2.tauMod x2 u1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))) :=
    (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v2 _ _ hOv_O2_u1v2).2.2.2 0 _ hFu_an
  have hv_u1_Q3 : opModIsAnalytic 0 (h1SymbolCone Vt0) (O2.modAct x2 u1 Q3 (O2.tauMod x2 u1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val)))) := by
    simpa using hMod2.2.2.2.2.2.1 u1 Uu1 _ 0 0 Q3 _ hLu1_O2 hQ3_an hv_u1_tau2
  have hv_v2_F2 : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val)) :=
    h4hb_modAn_mono (W := h1SymbolCone Vt_c1) (h4hb_cone_open hVtc0o) hVtc0_sub hFu_an
  have hv_v2_P4 : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (O2.modAct x2 v2 P4 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))) := by
    simpa using hMod2.2.2.2.2.2.1 v2 Uv2 _ 0 0 P4 _ hLv2_O2 hP4_an hv_v2_F2
  have hv_v2_P4B : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (O2_B.modAct x2 j2 P4 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))) := by
    simpa using hMod2B.2.2.2.2.2.1 j2 Uv2 _ 0 0 P4 _ hLv2_B hP4_an hv_v2_F2
  have hv_v2_P3 : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (O2.modAct x2 v2 P3 (O2.modAct x2 v2 P4 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val)))) := by
    simpa using hMod2.2.2.2.2.2.1 v2 Uv2 _ 0 0 P3 _ hLv2_O2 hP3_an hv_v2_P4
  have hv_v2_P3B : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (O2_B.modAct x2 j2 P3 (O2_B.modAct x2 j2 P4 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val)))) := by
    simpa using hMod2B.2.2.2.2.2.1 j2 Uv2 _ 0 0 P3 _ hLv2_B hP3_an hv_v2_P4B
  have hEq_t1 : opModEqOn (h1SymbolCone Vt1)
      (O1_B.modAct 0 i1 (O1.COp t1 t2 s1) (O1.tauMod 0 t1 s1 v_val))
      (O1_B.tauMod 0 i1 i2 (O1.tauMod 0 t2 s1 v_val)) :=
    h4hb_modEq_trans
      (hNear1B.self_of_nhds.2.2.2.1 i1 Ut1 (h1SymbolCone Vt1) 0 0 _ _ hLt1_B hCOp1_an hv_t1s1)
      (h4hb_modEq_trans (h4hb_modEq_symm hCoc1)
        (h4hb_modEq_symm (hNear1B.self_of_nhds.2.2.2.2.1 i1 i2 _ _ 0 _ hOv_O1B_12 hu_an)))
  have hEq_v1 : opModEqOn (h1SymbolCone Vv1)
      (O2.modAct x2 v1 (c2.kOp i1 j1 (O1.COp t1 t2 s1)) (c2.FMod i1 j1 (O1.tauMod 0 t1 s1 v_val)))
      (O2.modAct x2 v1 (c2.TOp i1 i2 j1 j2) (O2.tauMod x2 v1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val)))) := by
    have hAct1B_an : opModIsAnalytic 0 (h1SymbolCone Vt1) (O1_B.modAct 0 i1 (O1.COp t1 t2 s1) (O1.tauMod 0 t1 s1 v_val)) := by
      simpa using hMod1B.2.2.2.2.2.1 i1 Ut1 _ 0 0 _ _ hLt1_B hCOp1_an hv_t1s1
    have hA := h4hb_modEq_symm (hNear2B.self_of_nhds.2.2.2.1 j1 Uv1 _ 0 0 _ _ hLv1_B hKCOp1_an hv_v1_F1)
    have hB := h4hb_modEq_symm ((hc2.2.2.2.2.2.2.2.1 i1 j1).2.2 Ut1 Uv1 _ _ hPairB1
      hLt1_B hLv1_B hUv1_dtgt hUv1Map 0 0 _ _ hCOp1_an hv_t1s1)
    have hC := ((hc2.2.2.2.2.2.2.2.1 i1 j1).1 _ _ hPairB1).1 0 _ _ hAct1B_an hv_t1t2B hEq_t1
    have hD := hc2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 (h1SymbolCone Vs_c0) (h1SymbolCone Vv1)
      ⟨h4hb_cone_open hVsc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩ hWsrc_hc2_5
      ⟨h4hb_cone_open hVv1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩ hWov_hc2_5
      hMap_hc2_5 0 _ hu_an
    have hE := hMod2B.2.2.2.2.1 j1 Uv1 _ 0 0 _ _ _ _ hLv1_B hTOpB_an hTOpB_an hv_v1_tau2B hv_v1_tau2O
      (fun _ _ _ => rfl) (hNear2B.self_of_nhds.2.2.2.2.1 j1 j2 _ _ 0 _ hOv_O2B_12 hFu_an)
    have hF := hNear2B.self_of_nhds.2.2.2.1 j1 Uv1 _ 0 0 _ _ hLv1_B hTOpB_an hv_v1_tau2O
    exact h4hb_modEq_trans hA (h4hb_modEq_trans hB (h4hb_modEq_trans hC (h4hb_modEq_trans hD (h4hb_modEq_trans hE hF))))
  have hEq_u1 : opModEqOn (h1SymbolCone Vt0)
      (O2.modAct x2 u1 Q1 (fMod2C_ab v_val))
      (O2.modAct x2 u1 Q2 (O2.modAct x2 u1 Q3 (O2.tauMod x2 u1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))))) := by
    have hL_an : opModIsAnalytic 0 (h1SymbolCone Vv1)
        (O2.modAct x2 v1 (c2.kOp i1 j1 (O1.COp t1 t2 s1)) (c2.FMod i1 j1 (O1.tauMod 0 t1 s1 v_val))) := by
      simpa using hMod2.2.2.2.2.2.1 v1 Uv1 _ 0 0 _ _ hLv1_O2 hKCOp1_an hv_v1_F1
    have hR_an : opModIsAnalytic 0 (h1SymbolCone Vv1)
        (O2.modAct x2 v1 (c2.TOp i1 i2 j1 j2) (O2.tauMod x2 v1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val)))) := by
      simpa using hMod2.2.2.2.2.2.1 v1 Uv1 _ 0 0 _ _ hLv1_O2 hTOpB_an hv_v1_tau2O
    have hA : opModEqOn (h1SymbolCone Vt0) (O2.modAct x2 u1 Q1 (fMod2C_ab v_val))
        (O2.tauMod x2 u1 v1 (O2.modAct x2 v1 (c2.kOp i1 j1 (O1.COp t1 t2 s1))
          (c2.FMod i1 j1 (O1.tauMod 0 t1 s1 v_val)))) := by
      rw [hFMod2_pt]
      exact h4hb_modEq_symm (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 Uv1 Uu1 _ _ hOv_O2_u1v1
        hLv1_O2 hLu1_O2 (fun _ hz => (hUu1Sub hz).2) hUu1Map 0 0 _ _ hKCOp1_an hv_v1_F1)
    have hB := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 _ _ hOv_O2_u1v1).1 0 _ _ hL_an hR_an hEq_v1
    have hC := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 Uv1 Uu1 _ _ hOv_O2_u1v1
      hLv1_O2 hLu1_O2 (fun _ hz => (hUu1Sub hz).2) hUu1Map 0 0 _ _ hTOpB_an hv_v1_tau2O
    have hD := hMod2.2.2.2.2.1 u1 Uu1 _ 0 0 Q2 Q2 _ _ hLu1_O2 hQ2_an hQ2_an
      ((hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 _ _ hOv_O2_u1v1).2.2.2 0 _ hv_v1_tau2O) hv_u1_Q3
      (fun _ _ _ => rfl) hCoc2
    exact h4hb_modEq_trans hA (h4hb_modEq_trans hB (h4hb_modEq_trans hC hD))
  have hEq_v2 : opModEqOn (h1SymbolCone Vt_c0)
      (O2_B.modAct x2 j2 P1 (O2.tauMod x2 v2 u1 (fMod2C_ab v_val)))
      (O2_B.modAct x2 j2 P2 (O2_B.modAct x2 j2 P3 (O2_B.modAct x2 j2 P4 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))))) := by
    have hL_an : opModIsAnalytic 0 (h1SymbolCone Vt0) (O2.modAct x2 u1 Q1 (fMod2C_ab v_val)) := by
      simpa using hMod2.2.2.2.2.2.1 u1 Uu1 _ 0 0 Q1 _ hLu1_O2 hQ1_an hf0
    have hR_an : opModIsAnalytic 0 (h1SymbolCone Vt0)
        (O2.modAct x2 u1 Q2 (O2.modAct x2 u1 Q3 (O2.tauMod x2 u1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))))) := by
      simpa using hMod2.2.2.2.2.2.1 u1 Uu1 _ 0 0 Q2 _ hLu1_O2 hQ2_an hv_u1_Q3
    have hA := hNear2B.self_of_nhds.2.2.2.1 j2 Uv2 _ 0 0 P1 _ hLv2_B hP1_an hTau_v2u1_an
    have hB := h4hb_modEq_symm (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 Uu1 Uv2 _ _ hOv_O2_v2u1
      hLu1_O2 hLv2_O2 (fun _ hz => (hO2.1.2.2.1 v2 u1 v2).2.2.1 (hUv2Sub hz).2) hUv2Map 0 0 Q1 _ hQ1_an hf0)
    have hC := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 _ _ hOv_O2_v2u1).1 0 _ _ hL_an hR_an hEq_u1
    have hD := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 Uu1 Uv2 _ _ hOv_O2_v2u1
      hLu1_O2 hLv2_O2 (fun _ hz => (hO2.1.2.2.1 v2 u1 v2).2.2.1 (hUv2Sub hz).2) hUv2Map 0 0 Q2 _ hQ2_an hv_u1_Q3
    have hE0 := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 Uu1 Uv2 _ _ hOv_O2_v2u1
      hLu1_O2 hLv2_O2 (fun _ hz => (hO2.1.2.2.1 v2 u1 v2).2.2.1 (hUv2Sub hz).2) hUv2Map 0 0 Q3 _ hQ3_an hv_u1_tau2
    have hE1 : opModEqOn (h1SymbolCone Vt_c0)
        (O2.tauMod x2 v2 u1 (O2.tauMod x2 u1 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))))
        (O2.modAct x2 v2 P4 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val))) :=
      h4hb_modEq_trans hCoc3 (hMod2.2.2.2.2.1 v2 Uv2 _ 0 0 P4 P4 _ _ hLv2_O2 hP4_an hP4_an hTau_v2v2_an hv_v2_F2 (fun _ _ _ => rfl) hId_v2)
    have hE2 := hMod2.2.2.2.2.1 v2 Uv2 _ 0 0 P3 P3 _ _ hLv2_O2 hP3_an hP3_an
      ((hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 _ _ hOv_O2_v2u1).2.2.2 0 _ hv_u1_tau2) hv_v2_P4 (fun _ _ _ => rfl) hE1
    have hE3 := hMod2.2.2.2.2.1 v2 Uv2 _ 0 0 P2 P2 _ _ hLv2_O2 hP2_an hP2_an
      ((hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 _ _ hOv_O2_v2u1).2.2.2 0 _ hv_u1_Q3) hv_v2_P3
      (fun _ _ _ => rfl) (h4hb_modEq_trans hE0 hE2)
    have hF4 := h4hb_modEq_symm (hNear2B.self_of_nhds.2.2.2.1 j2 Uv2 _ 0 0 P4 _ hLv2_B hP4_an hv_v2_F2)
    have hF3 := h4hb_modEq_trans
      (hMod2.2.2.2.2.1 v2 Uv2 _ 0 0 P3 P3 _ _ hLv2_O2 hP3_an hP3_an hv_v2_P4 hv_v2_P4B (fun _ _ _ => rfl) hF4)
      (h4hb_modEq_symm (hNear2B.self_of_nhds.2.2.2.1 j2 Uv2 _ 0 0 P3 _ hLv2_B hP3_an hv_v2_P4B))
    have hF2 := h4hb_modEq_trans
      (hMod2.2.2.2.2.1 v2 Uv2 _ 0 0 P2 P2 _ _ hLv2_O2 hP2_an hP2_an hv_v2_P3 hv_v2_P3B (fun _ _ _ => rfl) hF3)
      (h4hb_modEq_symm (hNear2B.self_of_nhds.2.2.2.1 j2 Uv2 _ 0 0 P2 _ hLv2_B hP2_an hv_v2_P3B))
    exact h4hb_modEq_trans hA (h4hb_modEq_trans hB (h4hb_modEq_trans hC (h4hb_modEq_trans hD (h4hb_modEq_trans hE3 hF2))))
  have hG1 := (h4hb_germ_modAct_firstUnit hMod2B hLv2_B hpt2_in_Vtc0 hP1_an hP1_u1
    ⟨O2.tauMod x2 v2 u1 (fMod2C_ab v_val), hTau_v2u1_an⟩).symm
  have hG2 := h4hb_germ_restrict hLv2_B hLv2_B Subset.rfl Subset.rfl hpt2_in_Vtc0 hpt2_in_Vtc0
    ⟨O2_B.modAct x2 j2 P1 (O2.tauMod x2 v2 u1 (fMod2C_ab v_val)),
      by simpa using hMod2B.2.2.2.2.2.1 j2 Uv2 _ 0 0 P1 _ hLv2_B hP1_an hTau_v2u1_an⟩
    ⟨O2_B.modAct x2 j2 P2 (O2_B.modAct x2 j2 P3 (O2_B.modAct x2 j2 P4 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v_val)))),
      by simpa using hMod2B.2.2.2.2.2.1 j2 Uv2 _ 0 0 P2 _ hLv2_B hP2_an hv_v2_P3B⟩ hEq_v2
  have hG3 := h4hb_germ_modAct_firstUnit hMod2B hLv2_B hpt2_in_Vtc0 hP2_an hP2_u1 ⟨_, hv_v2_P3B⟩
  have hG4 := h4hb_germ_modAct_firstUnit hMod2B hLv2_B hpt2_in_Vtc0 hP3_an hP3_u1 ⟨_, hv_v2_P4B⟩
  have hG5 := h4hb_germ_modAct_firstUnit hMod2B hLv2_B hpt2_in_Vtc0 hP4_an hP4_u1 ⟨_, hv_v2_F2⟩
  have hG6 := (h4hb_germ_restrict hLt_c1 hLv2_B (fun _ hz => (hUv2Sub hz).1)
    hVtc0_sub hpt2_in_Vtc1 hpt2_in_Vtc0 ⟨_, hFu_an⟩ ⟨_, hv_v2_F2⟩ (fun _ _ _ => rfl)).symm
  exact hG1.trans (hG2.trans (hG3.trans (hG4.trans (hG5.trans hG6))))

private lemma h4hb_conj_slit_unit_rel {Lam : ℂ} {ι κ γ δ α₂ β₂ : Type} {m n : ℕ}
    [Fintype γ] [Fintype δ] [Fintype α₂] [Fintype β₂]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)} {AC : FullSpinGroup.Spin}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C AC)
    (hUnit2C : ∀ u v y, y ∈ h2C.Vsrc u → AtlasInChart O2_C.OY (h2C.f (u, y)) v →
      let y1B := O1.phiY (r1C u) (r1B (p1B u)) y
      AtlasInChart O2_B.OY (c2.affHom.f (p1B u, y1B)) (p2B v) ∧
      let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
      atlasCoord O2_C.phiY (h2C.f (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) y2B ∧
      h2C.unit u v y =
        O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B *
          O1.cY (r1C u) (r1B (p1B u)) y)
    (a1 : Fin m) (b1 : Fin n) (i2 : γ) (j2 : δ)
    (ps1 ps_t1 ps2 pt1 pt_v1 w2 : ℂ × ℂ)
    (hIn_s1C : AtlasInChart O1_C.OY (O1_C.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1) a1)
    (hIn_u1C : AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base 0) (O2.modPatch (r2C b1)).1 (O2.modPatch (r2C b1)).2 pt1) b1)
    (hIn_s1O : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1) (r1C a1))
    (hIn_t1O_t1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (r1B (p1B a1))).1 (O1.modPatch (r1B (p1B a1))).2 ps_t1) (r1B (p1B a1)))
    (hIn_t2O_t2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch (r1B i2)).1 (O1.modPatch (r1B i2)).2 ps2) (r1B i2))
    (hIn_t1B_t1 : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch (r1B (p1B a1))).1 (O1.modPatch (r1B (p1B a1))).2 ps_t1) (p1B a1))
    (hIn_t2B : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch (r1B i2)).1 (O1.modPatch (r1B i2)).2 ps2) i2)
    (hIn_u1O : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2C b1)).1 (O2.modPatch (r2C b1)).2 pt1) (r2C b1))
    (hIn_v1O_v1 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B (p2B b1))).1 (O2.modPatch (r2B (p2B b1))).2 pt_v1) (r2B (p2B b1)))
    (hIn_v2O_v2 : AtlasInChart O2.OY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2) (r2B j2))
    (hIn_v1B_v1 : AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B (p2B b1))).1 (O2.modPatch (r2B (p2B b1))).2 pt_v1) (p2B b1))
    (hIn_v2B : AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2) j2)
    (hSame1_s1t1 : AtlasSame O1.OY O1.phiY (O1.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1)
      (O1.Q 0 (O1.modPatch (r1B (p1B a1))).1 (O1.modPatch (r1B (p1B a1))).2 ps_t1))
    (hSame1_s1t2 : AtlasSame O1.OY O1.phiY (O1.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1)
      (O1.Q 0 (O1.modPatch (r1B i2)).1 (O1.modPatch (r1B i2)).2 ps2))
    (hSame1B_s1t1 : AtlasSame O1_B.OY O1_B.phiY (O1_B.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1)
      (O1_B.Q 0 (O1.modPatch (r1B (p1B a1))).1 (O1.modPatch (r1B (p1B a1))).2 ps_t1))
    (hSame1B_s1t2 : AtlasSame O1_B.OY O1_B.phiY (O1_B.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1)
      (O1_B.Q 0 (O1.modPatch (r1B i2)).1 (O1.modPatch (r1B i2)).2 ps2))
    (hSame2_u1v1 : AtlasSame O2.OY O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2C b1)).1 (O2.modPatch (r2C b1)).2 pt1)
      (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B (p2B b1))).1 (O2.modPatch (r2B (p2B b1))).2 pt_v1))
    (hSame2_u1v2 : AtlasSame O2.OY O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2C b1)).1 (O2.modPatch (r2C b1)).2 pt1)
      (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2))
    (hSame2B_u1v1 : AtlasSame O2_B.OY O2_B.phiY (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2C b1)).1 (O2.modPatch (r2C b1)).2 pt1)
      (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B (p2B b1))).1 (O2.modPatch (r2B (p2B b1))).2 pt_v1))
    (hSame2B_u1v2 : AtlasSame O2_B.OY O2_B.phiY (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2C b1)).1 (O2.modPatch (r2C b1)).2 pt1)
      (O2_B.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2))
    (hy1_s1_V : atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1) a1 ∈ h2C.Vsrc a1)
    (hMp_RC : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
      (O1_C.Q 0 (O1.modPatch (r1C a1)).1 (O1.modPatch (r1C a1)).2 ps1)
      (O2_C.Q (c2.affHom.base 0) (O2.modPatch (r2C b1)).1 (O2.modPatch (r2C b1)).2 pt1))
    (hF_t1 : AtlasSame O2_B.OY O2_B.phiY
      (c2.affHom.f (p1B a1, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (r1B (p1B a1))).1 (O1.modPatch (r1B (p1B a1))).2 ps_t1) (r1B (p1B a1))))
      (p2B b1, atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B (p2B b1))).1 (O2.modPatch (r2B (p2B b1))).2 pt_v1) (r2B (p2B b1))))
    (hF_t2 : AtlasSame O2_B.OY O2_B.phiY
      (c2.affHom.f (i2, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch (r1B i2)).1 (O1.modPatch (r1B i2)).2 ps2) (r1B i2)))
      (j2, atlasCoord O2.phiY (O2.Q (c2.affHom.base 0) (O2.modPatch (r2B j2)).1 (O2.modPatch (r2B j2)).2 w2) (r2B j2))) :
    let x2 := c2.affHom.base 0
    let s1 := r1C a1; let u1 := r2C b1; let t2 := r1B i2; let v2 := r2B j2
    let y1_s1 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps1) s1
    let y1_t2 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) t2
    let y2_v2 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) v2
    h2C.unit a1 b1 y1_s1 * O1.cY t2 s1 y1_t2 = O2.cY v2 u1 y2_v2 * c2.affHom.unit i2 j2 y1_t2 ∧
    h2C.unit a1 b1 y1_s1 ≠ 0 := by
  intro x2 s1 u1 t2 v2 y1_s1 y1_t2 y2_v2
  let t1 := r1B (p1B a1); let v1 := r2B (p2B b1)
  let y1_t1 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) t1
  let y2_v1 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) v1
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hAt1C := h4hb_at hO1C; have hAt2C := h4hb_at hO2C
  have hLb1 := h4hb_lb hO1; have hLb2 := h4hb_lb hO2
  have hy1_s1_eq : atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps1) a1 = y1_s1 :=
    (h4hb_ref_coord_eq hO1 hNear1C hIn_s1C).2.symm
  have hy1_t1_eq : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) (p1B a1) = y1_t1 :=
    (h4hb_ref_coord_eq hO1 hNear1B hIn_t1B_t1).2.symm
  have hy1_t2_eq : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) i2 = y1_t2 :=
    (h4hb_ref_coord_eq hO1 hNear1B hIn_t2B).2.symm
  have hy2_v2_eq : atlasCoord O2_B.phiY (O2_B.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) j2 = y2_v2 :=
    (h4hb_ref_coord_eq hO2 hNear2B hIn_v2B).2.symm
  have hy1_s1_V' : y1_s1 ∈ h2C.Vsrc a1 := by rwa [← hy1_s1_eq]
  have hF_s1C := h4hb_mapsTo_eval hAt2C hArr2C.2.2.2.2.2.2.1.1 (by rw [hy1_s1_eq]; exact hy1_s1_V')
    (h4hb_mapsTo_congr hAt1C hAt2C (h4hb_in_same_coord hIn_s1C) (h4hb_in_same_coord hIn_u1C) hMp_RC)
  rw [hy1_s1_eq] at hF_s1C
  have hU2C_pt := hUnit2C a1 b1 y1_s1 hy1_s1_V' hF_s1C.1
  have hPhi1_s1t1 : O1.phiY s1 t1 y1_s1 = y1_t1 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hIn_s1O))
      (h4hb_same_trans hAt1 hSame1_s1t1 (h4hb_in_same_coord hIn_t1O_t1))).2
  have hPhi1_t2s1 : O1.phiY t2 s1 y1_t2 = y1_s1 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hIn_t2O_t2))
      (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1_s1t2) (h4hb_in_same_coord hIn_s1O))).2
  have hPhi2_v2v1 : O2.phiY v2 v1 y2_v2 = y2_v1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn_v2O_v2))
      (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v2)
        (h4hb_same_trans hAt2 hSame2_u1v1 (h4hb_in_same_coord hIn_v1O_v1)))).2
  have hS1B_21 : AtlasSame O1_B.OY O1_B.phiY (i2, y1_t2) (p1B a1, y1_t1) := by
    rw [← hy1_t2_eq, ← hy1_t1_eq]
    exact h4hb_same_trans hAt1B (h4hb_same_symm hAt1B (h4hb_in_same_coord hIn_t2B))
      (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B_s1t2)
        (h4hb_same_trans hAt1B hSame1B_s1t1 (h4hb_in_same_coord hIn_t1B_t1)))
  have hS2B_21 : y2_v2 ∈ O2_B.OY j2 (p2B b1) := by
    rw [← hy2_v2_eq]
    exact (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B (h4hb_in_same_coord hIn_v2B))
      (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B_u1v2)
        (h4hb_same_trans hAt2B hSame2B_u1v1 (h4hb_in_same_coord hIn_v1B_v1)))).1
  have hCocB := (hc2.1.2.2.2.2.2.2.2.2.2.2.2.2.1 i2 (p1B a1) j2 (p2B b1) y1_t2 y1_t1
    (by rw [← hy1_t2_eq]; exact hc2.2.2.1 _ _ ps2 i2 hIn_t2B)
    (by rw [← hy1_t1_eq]; exact hc2.2.2.1 _ _ ps_t1 (p1B a1) hIn_t1B_t1) hS1B_21 hF_t2.1 hF_t1.1).1
  dsimp only [opToCalibratedAffine] at hCocB
  rw [show atlasCoord O2_B.phiY (c2.affHom.f (i2, y1_t2)) j2 = y2_v2 from hF_t2.2,
    (hRef1B.2.2.2.2.2.2.1 i2 (p1B a1) y1_t2 hS1B_21.1).2.1,
    (hRef2B.2.2.2.2.2.2.1 j2 (p2B b1) y2_v2 hS2B_21).2.1] at hCocB
  have hC1_coc : O1.cY t2 t1 y1_t2 = O1.cY s1 t1 y1_s1 * O1.cY t2 s1 y1_t2 := by
    have h := hLb1.2.2 t2 s1 t1 y1_t2
      (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hIn_t2O_t2))
        (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1_s1t2) (h4hb_in_same_coord hIn_s1O))).1
      (by rw [hPhi1_t2s1]; exact (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 (h4hb_in_same_coord hIn_s1O))
        (h4hb_same_trans hAt1 hSame1_s1t1 (h4hb_in_same_coord hIn_t1O_t1))).1)
    rw [hPhi1_t2s1] at h; exact h.symm
  have hC2_coc : O2.cY v2 u1 y2_v2 = O2.cY v1 u1 y2_v1 * O2.cY v2 v1 y2_v2 := by
    have h := hLb2.2.2 v2 v1 u1 y2_v2
      (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn_v2O_v2))
        (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v2)
          (h4hb_same_trans hAt2 hSame2_u1v1 (h4hb_in_same_coord hIn_v1O_v1)))).1
      (by rw [hPhi2_v2v1]; exact (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 (h4hb_in_same_coord hIn_v1O_v1))
        (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v1) (h4hb_in_same_coord hIn_u1O))).1)
    rw [hPhi2_v2v1] at h; exact h.symm
  have hU : h2C.unit a1 b1 y1_s1 =
      O2.cY v1 u1 y2_v1 * c2.affHom.unit (p1B a1) (p2B b1) y1_t1 * O1.cY s1 t1 y1_s1 := by
    have h := hU2C_pt.2.2
    rw [show O1.phiY (r1C a1) (r1B (p1B a1)) y1_s1 = y1_t1 from hPhi1_s1t1,
      show atlasCoord O2_B.phiY (c2.affHom.f (p1B a1, y1_t1)) (p2B b1) = y2_v1 from hF_t1.2] at h
    exact h
  refine ⟨?_, (hArr2C.2.2.2.2.2.2.2.2.2.2.2.1 a1 y1_s1 b1 hy1_s1_V' hF_s1C.1).1⟩
  calc h2C.unit a1 b1 y1_s1 * O1.cY t2 s1 y1_t2
      = O2.cY v1 u1 y2_v1 * c2.affHom.unit (p1B a1) (p2B b1) y1_t1 * (O1.cY s1 t1 y1_s1 * O1.cY t2 s1 y1_t2) := by
        rw [hU]; ring
    _ = O2.cY v1 u1 y2_v1 * (c2.affHom.unit (p1B a1) (p2B b1) y1_t1 * O1.cY t2 t1 y1_t2) := by
        rw [← hC1_coc]; ring
    _ = (O2.cY v1 u1 y2_v1 * O2.cY v2 v1 y2_v2) * c2.affHom.unit i2 j2 y1_t2 := by
        rw [hCocB]; ring
    _ = O2.cY v2 u1 y2_v2 * c2.affHom.unit i2 j2 y1_t2 := by rw [← hC2_coc]

private lemma h4hb_conj_slit_scalar_cancel
    {c1 c2_cf sf_s1 sf_t2 sf_u1 sf_v2 uB uC cY1 cY2 : ℂ}
    (hc1 : c1 ≠ 0) (hs1 : sf_s1 ≠ 0) (ht2 : sf_t2 ≠ 0) (hu1 : sf_u1 ≠ 0)
    (huB : uB ≠ 0) (huC : uC ≠ 0)
    (hUnitRel : uC * cY1 = cY2 * uB) :
    ((c2_cf / c1) * (uB⁻¹ * sf_v2 / sf_t2)) * (cY1 * sf_t2 / sf_s1) =
      (cY2 * sf_v2 / sf_u1) * ((c2_cf / c1) * (uC⁻¹ * sf_u1 / sf_s1)) := by
  calc ((c2_cf / c1) * (uB⁻¹ * sf_v2 / sf_t2)) * (cY1 * sf_t2 / sf_s1)
      = (c2_cf * sf_v2 / (c1 * sf_s1)) * (cY1 / uB) := by
          field_simp [huB, ht2, hs1, hc1]
    _ = (c2_cf * sf_v2 / (c1 * sf_s1)) * (cY2 / uC) := by
          congr 1; rw [div_eq_div_iff huB huC, mul_comm]; exact hUnitRel
    _ = (cY2 * sf_v2 / sf_u1) * ((c2_cf / c1) * (uC⁻¹ * sf_u1 / sf_s1)) := by
          field_simp [huC, hu1, hs1, hc1]

/-! ### 4. Main Conjugated Slit-Window Transfer Theorem (`S_h_4c2c_conj_slit_window_v1_v1`) -/

private lemma h4hb_conj_slit_window_core {Lam : ℂ} {ι κ α β γ δ α₀ β₀ α₂ β₂ γC δC : Type} {m n : ℕ}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype α₀] [Fintype β₀] [Fintype α₂] [Fintype β₂] [Fintype γC] [Fintype δC]
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1A : α → ι} {r2A : β → κ} {r1B : γ → ι} {r2B : δ → κ}
    {r1C : Fin m → ι} {r2C : Fin n → κ} {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {c2_C : OpPhysicalComparison (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {keep1C : MPt → Fin m → H3ModQ → Prop} {keep2C : MPt → Fin n → H3ModQ → Prop}
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (c2.affHom.base 0))
    (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := α × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β × β₀) (fun _ => O2)
      (fun _ => c2.affHom.base 0)
      (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (c2.affHom.base 0) j))
    (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
      (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
    (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δ × β₀) (fun _ => O2)
      (fun _ => c2.affHom.base 0)
      (fun _ j q => (∃ b, r2B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (c2.affHom.base 0) j))
    (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
    (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B)
      (fun _ => c2.affHom.base 0) btgt)
    (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt)) keep1C)
    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C)
      (fun _ => c2.affHom.base 0) keep2C)
    (oldCS : γC → α × α₀) (oldCT : δC → β × β₀)
    (oldBS : α₂ → γ × α₀) (oldBT : β₂ → δ × β₀)
    (h2C0 : c2_C.affHom.base 0 = c2.affHom.base 0)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hSky1 : h4HasLocalSkyModuleDataV1 O1 0) (hSky2 : h4HasLocalSkyModuleDataV1 O2 (c2.affHom.base 0))
    (hSky1B : h4HasLocalSkyModuleDataV1 O1_B 0) (hSky2B : h4HasLocalSkyModuleDataV1 O2_B (c2.affHom.base 0))
    (hSky1C : h4HasLocalSkyModuleDataV1 O1_C 0) (hSky2C : h4HasLocalSkyModuleDataV1 O2_C (c2.affHom.base 0))
    (hNear1B : h4IsOpRefinementNear O1 O1_B r1B 0) (hNear2B : h4IsOpRefinementNear O2 O2_B r2B (c2.affHom.base 0))
    (hNear1C : h4IsOpRefinementNear O1 O1_C r1C 0) (hNear2C : h4IsOpRefinementNear O2 O2_C r2C (c2.affHom.base 0))
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (hc2C_arr : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
      rho E phi psi c2_C.affHom c2_C.spin)
    (hc2C_an : ∀ i j W_src W_tgt, OpCompModPair O1_C O2_C c2_C.affHom i j W_src W_tgt →
      ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2_C.FMod i j v))
    (hB2C : c2_C.affHom.base = c2.affHom.base)
    (hFMod2 : ∀ a b, c2_C.FMod a b =
      O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
        O1.tauMod 0 (r1B (p1B a)) (r1C a))
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a)
        (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO2C_sub : ∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b)))
    (hO1C_toB : ∀ a b z u, AtlasInChart O1_C.OY (O1_C.Q 0 a b z) u →
      AtlasInChart O1_B.OY (O1_B.Q 0 a b z) (p1B u))
    (hO2C_toB : ∀ a b z v, AtlasInChart O2_C.OY (O2_C.Q (c2.affHom.base 0) a b z) v →
      AtlasInChart O2_B.OY (O2_B.Q (c2.affHom.base 0) a b z) (p2B v))
    (hUnit2C : ∀ u v y, y ∈ c2_C.affHom.Vsrc u → AtlasInChart O2_C.OY (c2_C.affHom.f (u, y)) v →
      let y1B := O1.phiY (r1C u) (r1B (p1B u)) y
      AtlasInChart O2_B.OY (c2.affHom.f (p1B u, y1B)) (p2B v) ∧
      let y2B := atlasCoord O2_B.phiY (c2.affHom.f (p1B u, y1B)) (p2B v)
      atlasCoord O2_C.phiY (c2_C.affHom.f (u, y)) v = O2.phiY (r2B (p2B v)) (r2C v) y2B ∧
      c2_C.affHom.unit u v y =
        O2.cY (r2B (p2B v)) (r2C v) y2B * c2.affHom.unit (p1B u) (p2B v) y1B *
          O1.cY (r1C u) (r1B (p1B u)) y)
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C c2_C.affHom u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C c2_C.affHom u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C c2_C.affHom u v q))
    (hMod1NV : ∀ u, ∀ pt ∈ O1_C.modDom 0 u,
      ((O1_C.modPatch u).1 ≠ (O1_B.modPatch (p1B u)).1 → pt.1.1 ≠ 0) ∧
      ((O1_C.modPatch u).2 ≠ (O1_B.modPatch (p1B u)).2 → pt.1.2 ≠ 0))
    (hMod2NV : ∀ v, ∀ pt ∈ O2_C.modDom (c2.affHom.base 0) v,
      ((O2_C.modPatch v).1 ≠ (O2_B.modPatch (p2B v)).1 → pt.1.1 ≠ 0) ∧
      ((O2_C.modPatch v).2 ≠ (O2_B.modPatch (p2B v)).2 → pt.1.2 ≠ 0))
    (hAnchSA : h4AnchoredEndpointRootV1 (C := oldS) r1A CsA)
    (hAnchTA : h4AnchoredEndpointRootV1 (C := oldT) r2A CtA)
    (hAnchSB : h4AnchoredEndpointRootV1 (C := oldS) r1B CsB)
    (hAnchTB : h4AnchoredEndpointRootV1 (C := oldT) r2B CtB)
    (hSameCS : h4SameOriginalRootSliceV1 CsA Cs_C oldCS)
    (hSameCT : h4SameOriginalRootSliceV1 CtA Ct_C oldCT)
    (hIdxCS : ∀ a, CsA.index (oldCS a) = r1C (Cs_C.index a))
    (hIdxCT : ∀ b, CtA.index (oldCT b) = r2C (Ct_C.index b))
    (hSameBS : h4SameOriginalRootSliceV1 CsB B1 oldBS)
    (hSameBT : h4SameOriginalRootSliceV1 CtB B2 oldBT)
    (hIdxBS : ∀ a, CsB.index (oldBS a) = r1B (B1.index a))
    (hIdxBT : ∀ b, CtB.index (oldBT b) = r2B (B2.index b))
    (R : H4RootedPhysicalSliceWindowV1 (h := c2_C.affHom) (k := c2_C.kOp) Cs_C (h2C0.symm ▸ Ct_C)) :
    h4GluedSliceWindowSlitMarkComparisonV1 R c2_C.FMod := by
  rcases c2_C with ⟨h2C, spin2C, kOp2C, TOp2C, FMod2C⟩
  rcases h2C with ⟨hBase, hVsrc, hVtgt, hfMap, hfInvMap, hUnit, hShift⟩
  dsimp only at h2C0 hB2C hc2C_arr hc2C_an hFMod2 hUnit2C hPhase3 R ⊢
  subst hB2C
  let h2C : CalibratedAffineHom (Fin m) (Fin n) := ⟨c2.affHom.base, hVsrc, hVtgt, hfMap, hfInvMap, hUnit, hShift⟩
  let x2 : MPt := c2.affHom.base 0
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2
  have hAt1B := h4hb_at hO1B; have hAt2B := h4hb_at hO2B
  have hMod1 := h4hb_modAt hSky1; have hMod2 := h4hb_modAt hSky2
  have hMod1B := h4hb_modAt hSky1B; have hMod2B := h4hb_modAt hSky2B
  have hMod1C := h4hb_modAt hSky1C
  have hSky1At := h4hb_skyAt hSky1; have hSky2At := h4hb_skyAt hSky2
  have hSky1BAt := h4hb_skyAt hSky1B; have hSky2BAt := h4hb_skyAt hSky2B
  rcases hc2.2.2.2.2.2.2.2.2.2.2 with ⟨cover_B, hCov_B, hMark_B⟩
  -- Clause (1): Existence of shrinking open sets on R.
  refine ⟨h4hb_conj_slit_clause1 hO1C hO2C hSky1C hSky2C R, ?_⟩
  -- Clause (2): Rooted slit-mark read transfer!
  intro q hq Vs Vt hVso hVs hVto hVt hAngM hAngInvM Us Ut Ls Lt Is It zs zt hzs hzt ps pt hps1 hpt1 hs ht v
  let a1 := R.P.i; let b1 := R.P.j
  let s1 := r1C a1; let u1 := r2C b1
  let t1 := r1B (p1B a1); let v1 := r2B (p2B b1)
  have hPs1 : O1_C.modPatch a1 = O1.modPatch s1 := (hRef1C.1 a1).1
  have hPu1 : O2_C.modPatch b1 = O2.modPatch u1 := (hRef2C.1 b1).1
  have hPt1 : O1_B.modPatch (p1B a1) = O1.modPatch t1 := (hRef1B.1 (p1B a1)).1
  have hPv1 : O2_B.modPatch (p2B b1) = O2.modPatch v1 := (hRef2B.1 (p2B b1)).1
  have hPairR : OpCompModPair O1_C O2_C h2C a1 b1 (h1SymbolCone Vs) (h1SymbolCone Vt) :=
    ⟨h4hb_cone_open hVso, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => R.P.spec.2.2.2.1 ⟨(hVs hp.1).1, hp.2⟩,
     h4hb_cone_open hVto, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => R.P.spec.2.2.2.2.1 ⟨R.in_parent (hVt hp.1), hp.2⟩,
     fun p hp => ⟨(R.P.angle ![p.1.1, p.1.2] 0, R.P.angle ![p.1.1, p.1.2] 1),
       ⟨by simpa [h4hb_fin2_eta] using hAngM hp.1, hp.2⟩,
       (R.P.spec.2.2.2.2.2.2.2.1 ![p.1.1, p.1.2] (R.in_parent (hVt hp.1))).2.2⟩⟩
  have hf : opModIsAnalytic 0 (h1SymbolCone Vt) (FMod2C a1 b1 v.val) :=
    hc2C_an a1 b1 _ _ hPairR 0 v.val v.property
  refine ⟨hf, ?_⟩
  have hCF1 : O1_C.coneFrame 0 ≠ 0 := by
    rw [(h4hb_ref_cone hRef1C).2, ← (h4hb_ref_cone hRef1B).2]
    exact hc2.2.2.2.2.2.2.2.2.2.1.choose_spec.self_of_nhds.1
  have hSF1 : O1_C.skyFrame 0 a1 ps.1 ≠ 0 :=
    (hMod1C.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 ps (Ls.2.2.2.2.2.1 hs)).2
  have hνs : h1ProjectiveFlatReadV1 (Cs_C.flat 0) Is zs ≠ 0 :=
    h4hb_flatRead_ne (Cs_C.flat_iso 0 ⟨R.s, R.source_base⟩) hzs
  refine h4hb_slitRead_eq_of_angular R rfl rfl hps1 hpt1 hCF1 hSF1 hνs ?_
  have hs' : ps ∈ h1SymbolCone (Cs_C.V R.s) := ⟨(hVs hs.1).2, hs.2⟩
  have ht' : pt ∈ h1SymbolCone (Ct_C.V R.t) := ⟨R.in_target (hVt ht.1), ht.2⟩
  rw [h4hb_singleLine_ang Cs_C R.source_base R.source_index hs',
    h4hb_quot_cast_mk R.source_index.symm, h4hb_rep_cast_lift R.source_index.symm,
    h4hb_singleLine_ang Ct_C R.target_base R.target_index ht',
    h4hb_quot_cast_mk R.target_index.symm, h4hb_rep_cast_lift R.target_index.symm]
  -- Pick covering window Rc ∈ cover_B on O2_B for pt.1!
  rcases hCov_B (O2.modPatch u1).1 (O2.modPatch u1).2 pt.1 with ⟨Rc, hRc, w2, hSameW2, hw2Win⟩
  let i2 := Rc.P.i; let j2 := Rc.P.j
  let t2 := r1B i2; let v2 := r2B j2
  have hPt2 : O1_B.modPatch i2 = O1.modPatch t2 := (hRef1B.1 i2).1
  have hPv2 : O2_B.modPatch j2 = O2.modPatch v2 := (hRef2B.1 j2).1
  rw [hPv2] at hSameW2
  let qc : H3ModQ := ![w2.1, w2.2]
  let ps2 : ℂ × ℂ := (Rc.P.angle qc 0, Rc.P.angle qc 1)
  have hSameW2_symm := h4hb_p1p1Same_symm hSameW2
  have hw2Eq : p1p1Coord (O2.modPatch u1) (O2.modPatch v2) pt.1 = w2 := (h4hb_p1p1Same_eq_coord hSameW2).2.2.symm
  have hpt1Eq : p1p1Coord (O2.modPatch v2) (O2.modPatch u1) w2 = pt.1 := (h4hb_p1p1Same_eq_coord hSameW2_symm).2.2.symm
  -- Map R's (ps.1, pt.1) from O1_C/O2_C to O1_B/O2_B and compare with Rc's (ps2, w2)!
  have hS_ps : ps ∈ opCompModDsrc O1_C O2_C h2C a1 b1 := (hPairR.2.2.1 hs).1
  have hT_pt : pt ∈ opCompModDtgt O1_C O2_C h2C a1 b1 := (hPairR.2.2.2.2.2.1 ht).1
  have hMp_RC : AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY h2C.Vsrc h2C.f
      (O1_C.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps.1)
      (O2_C.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 pt.1) := by
    simpa [hps1, hpt1, hPs1, hPu1, h2C, x2, a1, b1] using (R.P.spec.2.2.2.2.2.2.2.1 q (R.in_parent hq)).2.2
  have hMp_RB : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
      (O1_B.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps.1)
      (O2_B.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 pt.1) :=
    h4hb_map_CtoB hO1 hO2 hO1B hO2B hO1C hO2C hNear1B hNear2B hNear1C hNear2C hc2.1 hc2C_arr
      hO1C_sub hO2C_sub hPhase3 hO1C_toB hO2C_toB a1 b1 _ _ _ _ ps.1 pt.1 pt.2 ht.2
      (by simpa [hPs1] using hS_ps.2.1) (by simpa [hPs1] using hS_ps.2.2.1)
      (by simpa [hPu1] using hT_pt.2.1) (by simpa [hPu1] using hT_pt.2.2) hMp_RC
  have hMp_Rc : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
      (O1_B.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2)
      (O2_B.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) := by
    simpa [ps2, qc, hPt2, hPv2, i2, j2, x2] using (Rc.P.spec.2.2.2.2.2.2.2.1 qc (Rc.in_parent hw2Win)).2.2
  have hSamePs : P1P1Same (O1.modPatch s1).1 (O1.modPatch s1).2 ps.1 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2 := by
    have hInv1 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMp_RB
    have hInv2 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ (h4hb_mapsTo_congr hAt1B hAt2B
      (h4hb_same_refl hAt1B ((hAt1B.2.1 _ _).2 hMp_Rc.choose_spec.1.1))
      (h4hb_same_symm hAt2B (hSky2BAt.1 _ _ pt.1 _ _ w2 hSameW2)) hMp_Rc)
    rcases hInv1 with ⟨p0, hp0s, hp0V, hp0f⟩
    rcases hInv2 with ⟨p2, hp2s, hp2V, hp2f⟩
    exact hSky1BAt.2.1.1 _ _ ps.1 _ _ ps2 (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hp0f)
      (h4hb_same_trans hAt1B (hc2.1.2.2.2.2.2.2.2.1.1 p0 p2 hp0V hp2V
        (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hp0s) hp2s)) hp2f))
  have hSamePs_symm := h4hb_p1p1Same_symm hSamePs
  have hps2Eq : p1p1Coord (O1.modPatch s1) (O1.modPatch t2) ps.1 = ps2 := (h4hb_p1p1Same_eq_coord hSamePs).2.2.symm
  have hps1Eq : p1p1Coord (O1.modPatch t2) (O1.modPatch s1) ps2 = ps.1 := (h4hb_p1p1Same_eq_coord hSamePs_symm).2.2.symm
  rcases (hMark_B Rc hRc).1 qc hw2Win with
    ⟨Vs_c, Vt_c, Us_c, Ut_c, hVsco, hVtco, hRcAngIn, hqcIn, hVscSub, hVtcSub, hRcM, hRcMi, Ls_c, Lt_c⟩
  -- Chart memberships and nonvanishing coordinates at ps.1, ps1_t1, ps2 and pt.1, pt1_v1, w2!
  have hNV1_s1t1 := hMod1NV a1 ps hS_ps.1; rw [hPs1, hPt1] at hNV1_s1t1
  have hNV2_u1v1 := hMod2NV b1 pt hT_pt.1; rw [hPu1, hPv1] at hNV2_u1v1
  have hNV1_s1t2 := h4hb_p1p1Same_eq_coord hSamePs
  have hNV1_t2s1 := h4hb_p1p1Same_eq_coord hSamePs_symm
  have hNV2_u1v2 := h4hb_p1p1Same_eq_coord hSameW2
  have hNV2_v2u1 := h4hb_p1p1Same_eq_coord hSameW2_symm
  let ps_t1 := p1p1Coord (O1.modPatch s1) (O1.modPatch t1) ps.1
  let pt_v1 := p1p1Coord (O2.modPatch u1) (O2.modPatch v1) pt.1
  have hNV1_t1s1 := h4hb_p1p1_nv_comp hNV1_s1t1.1 hNV1_s1t1.2 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have hNV1_t1t2 := h4hb_p1p1_nv_comp hNV1_s1t1.1 hNV1_s1t1.2 hNV1_s1t2.1 hNV1_s1t2.2.1
  have hNV1_t2t1 : ((O1.modPatch t2).1 ≠ (O1.modPatch t1).1 → ps2.1 ≠ 0) ∧ ((O1.modPatch t2).2 ≠ (O1.modPatch t1).2 → ps2.2 ≠ 0) := by
    have h := h4hb_p1p1_nv_comp hNV1_s1t2.1 hNV1_s1t2.2.1 hNV1_s1t1.1 hNV1_s1t1.2; rwa [hps2Eq] at h
  have hNV2_v1u1 := h4hb_p1p1_nv_comp hNV2_u1v1.1 hNV2_u1v1.2 (fun h => (h rfl).elim) (fun h => (h rfl).elim)
  have hNV2_v1v2 := h4hb_p1p1_nv_comp hNV2_u1v1.1 hNV2_u1v1.2 hNV2_u1v2.1 hNV2_u1v2.2.1
  have hNV2_v2v1 : ((O2.modPatch v2).1 ≠ (O2.modPatch v1).1 → w2.1 ≠ 0) ∧ ((O2.modPatch v2).2 ≠ (O2.modPatch v1).2 → w2.2 ≠ 0) := by
    have h := h4hb_p1p1_nv_comp hNV2_u1v2.1 hNV2_u1v2.2.1 hNV2_u1v1.1 hNV2_u1v1.2; rwa [hw2Eq] at h
  -- AtlasInChart facts on O1, O1_B, O2, O2_B at the 6 chart points!
  have hIn_s1C : AtlasInChart O1_C.OY (O1_C.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps.1) a1 := by
    simpa [hPs1] using hS_ps.2.1
  have hIn_u1C : AtlasInChart O2_C.OY (O2_C.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 pt.1) b1 := by
    simpa [hPu1] using hT_pt.2.1
  have hIn_t2B : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) i2 := by
    have h := ((hMod1B.2.1 i2 ps2 1).mp (Ls_c.2.2.2.2.2.1 ⟨by simpa [ps2, h4hb_fin2_eta] using hRcAngIn, one_ne_zero⟩)).2
    rwa [hPt2] at h
  have hIn_v2B : AtlasInChart O2_B.OY (O2_B.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) j2 := by
    have h := ((hMod2B.2.1 j2 w2 1).mp (Lt_c.2.2.2.2.2.1 ⟨hqcIn, one_ne_zero⟩)).2
    rwa [hPv2] at h
  have hIn_t1B_s1 := hO1C_toB _ _ ps.1 a1 hIn_s1C
  have hIn_v1B_u1 := hO2C_toB _ _ pt.1 b1 hIn_u1C
  have hSame1_s1t1 := hSky1At.1 _ _ ps.1 _ _ ps_t1 (h4hb_p1p1Same_coord hNV1_s1t1.1 hNV1_s1t1.2)
  have hSame1B_s1t1 := hSky1BAt.1 _ _ ps.1 _ _ ps_t1 (h4hb_p1p1Same_coord hNV1_s1t1.1 hNV1_s1t1.2)
  have hSame1_s1t2 := hSky1At.1 _ _ ps.1 _ _ ps2 hSamePs
  have hSame1B_s1t2 := hSky1BAt.1 _ _ ps.1 _ _ ps2 hSamePs
  have hSame2_u1v1 := hSky2At.1 _ _ pt.1 _ _ pt_v1 (h4hb_p1p1Same_coord hNV2_u1v1.1 hNV2_u1v1.2)
  have hSame2B_u1v1 := hSky2BAt.1 _ _ pt.1 _ _ pt_v1 (h4hb_p1p1Same_coord hNV2_u1v1.1 hNV2_u1v1.2)
  have hSame2_u1v2 := hSky2At.1 _ _ pt.1 _ _ w2 hSameW2
  have hSame2B_u1v2 := hSky2BAt.1 _ _ pt.1 _ _ w2 hSameW2
  have hIn_s1O := (h4hb_ref_coord_eq hO1 hNear1C hIn_s1C).1
  have hIn_t1O_s1 := (h4hb_ref_coord_eq hO1 hNear1B hIn_t1B_s1).1
  have hIn_t2O_t2 := (h4hb_ref_coord_eq hO1 hNear1B hIn_t2B).1
  have hIn_u1O := (h4hb_ref_coord_eq hO2 hNear2C hIn_u1C).1
  have hIn_v1O_u1 := (h4hb_ref_coord_eq hO2 hNear2B hIn_v1B_u1).1
  have hIn_v2O_v2 := (h4hb_ref_coord_eq hO2 hNear2B hIn_v2B).1
  have hIn_t2O_s1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps.1) t2 :=
    (h4hb_same_trans hAt1 hSame1_s1t2 (h4hb_in_same_coord hIn_t2O_t2)).1
  have hIn_s1O_t2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) s1 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1_s1t2) (h4hb_in_same_coord hIn_s1O)).1
  have hIn_t1O_t2 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) t1 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1_s1t2) (h4hb_in_same_coord hIn_t1O_s1)).1
  have hIn_t1B_t2 : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) (p1B a1) :=
    (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B_s1t2) (h4hb_in_same_coord hIn_t1B_s1)).1
  have hIn_t1O_t1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) t1 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1_s1t1) (h4hb_in_same_coord hIn_t1O_s1)).1
  have hIn_s1O_t1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) s1 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1_s1t1) (h4hb_in_same_coord hIn_s1O)).1
  have hIn_t2O_t1 : AtlasInChart O1.OY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) t2 :=
    (h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hSame1_s1t1) (h4hb_in_same_coord hIn_t2O_s1)).1
  have hIn_t1B_t1 : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) (p1B a1) :=
    (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B_s1t1) (h4hb_in_same_coord hIn_t1B_s1)).1
  have hIn_t2B_t1 : AtlasInChart O1_B.OY (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) i2 :=
    (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hSame1B_s1t1) (h4hb_same_trans hAt1B hSame1B_s1t2 (h4hb_in_same_coord hIn_t2B))).1
  have hIn_v2O_u1 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 pt.1) v2 :=
    (h4hb_same_trans hAt2 hSame2_u1v2 (h4hb_in_same_coord hIn_v2O_v2)).1
  have hIn_u1O_v2 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) u1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v2) (h4hb_in_same_coord hIn_u1O)).1
  have hIn_v1O_v2 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) v1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v2) (h4hb_in_same_coord hIn_v1O_u1)).1
  have hIn_v1B_v2 : AtlasInChart O2_B.OY (O2_B.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) (p2B b1) :=
    (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B_u1v2) (h4hb_in_same_coord hIn_v1B_u1)).1
  have hIn_v1O_v1 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) v1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v1) (h4hb_in_same_coord hIn_v1O_u1)).1
  have hIn_u1O_v1 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) u1 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v1) (h4hb_in_same_coord hIn_u1O)).1
  have hIn_v2O_v1 : AtlasInChart O2.OY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) v2 :=
    (h4hb_same_trans hAt2 (h4hb_same_symm hAt2 hSame2_u1v1) (h4hb_in_same_coord hIn_v2O_u1)).1
  have hIn_v1B_v1 : AtlasInChart O2_B.OY (O2_B.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) (p2B b1) :=
    (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B_u1v1) (h4hb_in_same_coord hIn_v1B_u1)).1
  have hIn_v2B_v1 : AtlasInChart O2_B.OY (O2_B.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) j2 :=
    (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hSame2B_u1v1) (h4hb_same_trans hAt2B hSame2B_u1v2 (h4hb_in_same_coord hIn_v2B))).1
  -- Phase tubes: Ut1 (around y1_t1), Uv1 (around y2_v1), Uu1 (around y2_u1), Uv2 (around y2_v2)!
  let y1_s1 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps.1) s1
  let y1_t1 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) t1
  let y1_t2 := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) t2
  let y2_u1 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 pt.1) u1
  let y2_v1 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) v1
  let y2_v2 := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2) v2
  have hy1_t2_eq : atlasCoord O1_B.phiY (O1_B.Q 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) i2 = y1_t2 :=
    (h4hb_ref_coord_eq hO1 hNear1B hIn_t2B).2.symm
  have hMp_RB_v1 : AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
      (O1_B.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 ps_t1) (O2_B.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 pt_v1) :=
    h4hb_mapsTo_congr hAt1B hAt2B hSame1B_s1t1 hSame2B_u1v1 hMp_RB
  rcases h4hb_conj_slit_phase_tubes hO1 hO2 hO1B hO2B hRef2B hSky1 hSky2 hSky1B hSky2B
    hNear1B hNear2B hc2 s1 u1 (p1B a1) i2 (p2B b1) j2 ps_t1 ps2 pt.1 pt_v1 w2 Ut_c Vt_c hqcIn Lt_c
    hIn_t1B_t1 hIn_t2B hIn_v1B_v1 hIn_v2B hIn_t1O_t1 hIn_t2O_t1 hIn_s1O_t1 hIn_u1O hIn_v1O_u1 hIn_v2O_u1
    hIn_v1O_v1 hIn_u1O_v1 hIn_v2O_v2 hIn_u1O_v2 hIn_t2B_t1 hIn_v2B_v1
    hSame2_u1v1 hSame2_u1v2 hSame2B_u1v1 hSame2B_u1v2 hMp_RB_v1 hMp_Rc with
    ⟨Vy_t1, Vy_v1, Vy_u1, Vy_v2, hVyt1o, hy1t1Vy, hUt1o, hUt1c, hUt1Sub,
      hVyv1o, hy2v1_Vy, hUv1o, hUv1c, hUv1Sub, hUv1Map,
      hVyu1o, hy2u1_Vy, hUu1o, hUu1c, hUu1Sub, hUu1Map,
      hVyv2o, hy2v2_Vy, hUv2o, hUv2c, hUv2Sub, hUv2Map, hF_t1, hF_t2, huB2_ne⟩
  let Ut1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_t1}
  let Uv1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_v1}
  let Uu1 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_u1}
  let Uv2 : Set F1PhasePt := {z ∈ f1ConicSector | f1PhaseToContact z ∈ Vy_v2}
  -- Shrink angular windows Vt_c0, Vs_c0, Vt0, Vs0, Vt1, Vv1!
  have hContR := R.P.spec.2.2.2.2.2.1.continuousOn; have hContRi := R.P.spec.2.2.2.2.2.2.1.continuousOn
  have hContRc := Rc.P.spec.2.2.2.2.2.1.continuousOn; have hContRci := Rc.P.spec.2.2.2.2.2.2.1.continuousOn
  have hOv1_s1t2 := h4hb_opModOv_shrink hO1 hSky1 hIn_s1O hIn_t2O_s1 hNV1_s1t2.1 hNV1_s1t2.2.1
  have hOv1_s1t1 := h4hb_opModOv_shrink hO1 hSky1 hIn_s1O hIn_t1O_s1 hNV1_s1t1.1 hNV1_s1t1.2
  have hOv1_t2s1 := h4hb_opModOv_shrink hO1 hSky1 hIn_t2O_t2 hIn_s1O_t2 hNV1_t2s1.1 hNV1_t2s1.2.1
  have hOv1_t2t1 := h4hb_opModOv_shrink hO1 hSky1 hIn_t2O_t2 hIn_t1O_t2 hNV1_t2t1.1 hNV1_t2t1.2
  have hOv1B_21 := h4hb_opModOv_shrink hO1B hSky1B (by rwa [hPt2]) (by rwa [hPt2]) (by rw [hPt2, hPt1]; exact hNV1_t2t1.1) (by rw [hPt2, hPt1]; exact hNV1_t2t1.2)
  have hOv1_t1s1 := h4hb_opModOv_shrink hO1 hSky1 hIn_t1O_t1 hIn_s1O_t1 hNV1_t1s1.1 hNV1_t1s1.2
  have hOv1_t1t2 := h4hb_opModOv_shrink hO1 hSky1 hIn_t1O_t1 hIn_t2O_t1 hNV1_t1t2.1 hNV1_t1t2.2
  have hOv1B_12 := h4hb_opModOv_shrink hO1B hSky1B (by rwa [hPt1]) (by rwa [hPt1]) (by rw [hPt1, hPt2]; exact hNV1_t1t2.1) (by rw [hPt1, hPt2]; exact hNV1_t1t2.2)
  have hOv2_u1v1 := h4hb_opModOv_shrink hO2 hSky2 hIn_u1O hIn_v1O_u1 hNV2_u1v1.1 hNV2_u1v1.2
  have hOv2_u1v2 := h4hb_opModOv_shrink hO2 hSky2 hIn_u1O hIn_v2O_u1 hNV2_u1v2.1 hNV2_u1v2.2.1
  have hOv2_v2u1 := h4hb_opModOv_shrink hO2 hSky2 hIn_v2O_v2 hIn_u1O_v2 hNV2_v2u1.1 hNV2_v2u1.2.1
  have hOv2_v2v1 := h4hb_opModOv_shrink hO2 hSky2 hIn_v2O_v2 hIn_v1O_v2 hNV2_v2v1.1 hNV2_v2v1.2
  have hOv2B_21 := h4hb_opModOv_shrink hO2B hSky2B (by rwa [hPv2]) (by rwa [hPv2]) (by rw [hPv2, hPv1]; exact hNV2_v2v1.1) (by rw [hPv2, hPv1]; exact hNV2_v2v1.2)
  have hOv2_v1u1 := h4hb_opModOv_shrink hO2 hSky2 hIn_v1O_v1 hIn_u1O_v1 hNV2_v1u1.1 hNV2_v1u1.2
  have hOv2_v1v2 := h4hb_opModOv_shrink hO2 hSky2 hIn_v1O_v1 hIn_v2O_v1 hNV2_v1v2.1 hNV2_v1v2.2
  have hOv2B_12 := h4hb_opModOv_shrink hO2B hSky2B (by rwa [hPv1]) (by rwa [hPv1]) (by rw [hPv1, hPv2]; exact hNV2_v1v2.1) (by rw [hPv1, hPv2]; exact hNV2_v1v2.2)
  -- Continuous coordinate helpers on H3ModQ
  have hPairAt : ∀ z0 : H3ModQ, ContinuousAt (fun u : H3ModQ => (u 0, u 1)) z0 := fun _ =>
    (continuous_apply 0).continuousAt.prodMk (continuous_apply 1).continuousAt
  have hQ1_t1 : ContinuousAt (fun w : ℂ × ℂ => atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 w) t1) ps_t1 :=
    h4hb_skyCoord_contAt hO1 hSky1 hIn_t1O_t1
  have hQ2_u1 : ContinuousAt (fun w : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 w) u1) pt.1 :=
    h4hb_skyCoord_contAt hO2 hSky2 hIn_u1O
  have hQ2_v1 : ContinuousAt (fun w : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 w) v1) pt_v1 :=
    h4hb_skyCoord_contAt hO2 hSky2 hIn_v1O_v1
  have hQ2_v2 : ContinuousAt (fun w : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w) v2) w2 :=
    h4hb_skyCoord_contAt hO2 hSky2 hIn_v2O_v2
  -- Shrink Vs1 around R.P.angle q
  have hVs1_ev : ∀ᶠ u : H3ModQ in 𝓝 (R.P.angle q),
      u ∈ Vs ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 s1 t1 ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 s1 t2 := by
    filter_upwards [hVso.mem_nhds (by simpa [hps1, h4hb_fin2_eta] using hs.1),
      (hPairAt _).eventually (by simpa [hps1] using hOv1_s1t1),
      (hPairAt _).eventually (by simpa [hps1] using hOv1_s1t2)] with u h1 h2 h3; exact ⟨h1, h2, h3⟩
  rcases mem_nhds_iff.mp hVs1_ev with ⟨Vs1, hVs1Sub, hVs1o, hqVs1⟩
  -- Shrink Vs_c1 around Rc.P.angle qc
  have hVsc1_ev : ∀ᶠ u : H3ModQ in 𝓝 (Rc.P.angle qc),
      u ∈ Vs_c ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 t2 s1 ∧
      ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1 0 t2 t1 ∧
      ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O1_B 0 i2 (p1B a1) ∧
      (![(p1p1Coord (O1.modPatch t2) (O1.modPatch s1) (u 0, u 1)).1,
        (p1p1Coord (O1.modPatch t2) (O1.modPatch s1) (u 0, u 1)).2] : H3ModQ) ∈ Vs1 := by
    have hCp := h4hb_p1p1H3_contAt (q := Rc.P.angle qc) hNV1_t2s1.1 hNV1_t2s1.2.1
    have hEq_ps : (![(p1p1Coord (O1.modPatch t2) (O1.modPatch s1) (Rc.P.angle qc 0, Rc.P.angle qc 1)).1,
        (p1p1Coord (O1.modPatch t2) (O1.modPatch s1) (Rc.P.angle qc 0, Rc.P.angle qc 1)).2] : H3ModQ) = R.P.angle q := by
      change (![(p1p1Coord (O1.modPatch t2) (O1.modPatch s1) ps2).1, (p1p1Coord (O1.modPatch t2) (O1.modPatch s1) ps2).2] : H3ModQ) = R.P.angle q
      rw [hps1Eq, hps1]; exact h4hb_fin2_eta _
    filter_upwards [hVsco.mem_nhds hRcAngIn, (hPairAt _).eventually hOv1_t2s1,
      (hPairAt _).eventually hOv1_t2t1, (hPairAt _).eventually hOv1B_21,
      hCp.preimage_mem_nhds (hEq_ps.symm ▸ hVs1o.mem_nhds hqVs1)] with u h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩
  rcases mem_nhds_iff.mp hVsc1_ev with ⟨Vs_c1, hVsc1Sub, hVsc1o, hRcAng1⟩
  -- Shrink Vt_c1 around qc
  have hVtc1_ev : ∀ᶠ u : H3ModQ in 𝓝 qc,
      u ∈ Vt_c ∧ Rc.P.angle u ∈ Vs_c1 ∧
      ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 v2 u1 ∧
      ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 v2 v1 ∧
      ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2_B x2 j2 (p2B b1) ∧
      atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v2).1 (O2.modPatch v2).2 (u 0, u 1)) v2 ∈ Vy_v2 ∧
      (![(p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (u 0, u 1)).1,
        (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (u 0, u 1)).2] : H3ModQ) ∈ Vt := by
    have hCp := h4hb_p1p1H3_contAt (q := qc) (by simpa [qc] using hNV2_v2u1.1) (by simpa [qc] using hNV2_v2u1.2.1)
    have hEq_pt : (![(p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (qc 0, qc 1)).1,
        (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (qc 0, qc 1)).2] : H3ModQ) = q := by
      change (![(p1p1Coord (O2.modPatch v2) (O2.modPatch u1) w2).1, (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) w2).2] : H3ModQ) = q
      rw [hpt1Eq, hpt1]; exact h4hb_fin2_eta _
    have hCa : ContinuousAt Rc.P.angle qc := hContRc.continuousAt (Metric.isOpen_ball.mem_nhds (Rc.in_parent hw2Win))
    filter_upwards [hVtco.mem_nhds hqcIn, hCa.preimage_mem_nhds (hVsc1o.mem_nhds hRcAng1),
      (hPairAt _).eventually (by simpa [qc] using hOv2_v2u1),
      (hPairAt _).eventually (by simpa [qc] using hOv2_v2v1),
      (hPairAt _).eventually (by simpa [qc] using hOv2B_21),
      (hQ2_v2.comp (hPairAt qc)).preimage_mem_nhds (by simpa [qc, y2_v2] using hVyv2o.mem_nhds hy2v2_Vy),
      hCp.preimage_mem_nhds (by rw [hEq_pt]; exact hVto.mem_nhds (by simpa [hpt1, h4hb_fin2_eta] using ht.1))]
      with u h1 h2 h3 h4 h5 h6 h7; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rcases mem_nhds_iff.mp hVtc1_ev with ⟨Vt_c1, hVtc1Sub, hVtc1o, hqc1⟩
  let Vs_c0 : Set H3ModQ := {u ∈ Vs_c1 | Rc.P.angleInv u ∈ Vt_c1}
  have hVsc0o : IsOpen Vs_c0 :=
    (hContRci.mono (fun u hu => (hVscSub (hVsc1Sub hu).1).1)).isOpen_inter_preimage hVsc1o hVtc1o
  have hRcAng0 : Rc.P.angle qc ∈ Vs_c0 :=
    ⟨hRcAng1, by rw [(Rc.P.spec.2.2.2.2.2.2.2.1 qc (Rc.in_parent hw2Win)).2.1]; exact hqc1⟩
  -- Shrink Vt0 around q with ALL 10 geometric & phase-tube inclusions!
  have hVt0_ev : ∀ᶠ u : H3ModQ in 𝓝 q,
      u ∈ Vt ∧
      ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 u1 v1 ∧
      ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 u1 v2 ∧
      (![(p1p1Coord (O2.modPatch u1) (O2.modPatch v2) (u 0, u 1)).1,
        (p1p1Coord (O2.modPatch u1) (O2.modPatch v2) (u 0, u 1)).2] : H3ModQ) ∈ Vt_c1 ∧
      atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 (u 0, u 1)) u1 ∈ Vy_u1 ∧
      (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 v1 u1 ∧
      (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 v1 v2 ∧
      (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2_B x2 (p2B b1) j2 ∧
      atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1))) v1 ∈ Vy_v1 ∧
      R.P.angle u ∈ Vs1 ∧
      (![(p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle u 0, R.P.angle u 1)).1,
        (p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle u 0, R.P.angle u 1)).2] : H3ModQ) ∈ Vs_c0 ∧
      (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1), (1 : ℂ)) ∈ opModDomOv O1 0 t1 s1 ∧
      (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1), (1 : ℂ)) ∈ opModDomOv O1 0 t1 t2 ∧
      (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1), (1 : ℂ)) ∈ opModDomOv O1_B 0 (p1B a1) i2 ∧
      atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1))) t1 ∈ Vy_t1 := by
    have hCa : ContinuousAt R.P.angle q := hContR.continuousAt (Metric.isOpen_ball.mem_nhds (R.in_parent hq))
    have hPa : ContinuousAt (fun u : H3ModQ => (R.P.angle u 0, R.P.angle u 1)) q := (hPairAt _).comp hCa
    have hCp2_v2 := h4hb_p1p1H3_contAt (q := q) (by simpa [hpt1] using hNV2_u1v2.1) (by simpa [hpt1] using hNV2_u1v2.2.1)
    have hCp2_v1 : ContinuousAt (fun u : H3ModQ => p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1)) q :=
      (h4hb_p1p1Coord_contAt (by simpa [hpt1] using hNV2_u1v1.1) (by simpa [hpt1] using hNV2_u1v1.2)).comp (hPairAt q)
    have hCp1_t2 : ContinuousAt (fun u : H3ModQ =>
        (![(p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle u 0, R.P.angle u 1)).1,
          (p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle u 0, R.P.angle u 1)).2] : H3ModQ)) q :=
      (h4hb_p1p1H3_contAt (q := R.P.angle q) (by simpa [hps1] using hNV1_s1t2.1) (by simpa [hps1] using hNV1_s1t2.2.1)).comp hCa
    have hCp1_t1 : ContinuousAt (fun u : H3ModQ => p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1)) q :=
      (h4hb_p1p1Coord_contAt (by simpa [hps1] using hNV1_s1t1.1) (by simpa [hps1] using hNV1_s1t1.2)).comp hPa
    have hEq_qc : (![(p1p1Coord (O2.modPatch u1) (O2.modPatch v2) (q 0, q 1)).1,
        (p1p1Coord (O2.modPatch u1) (O2.modPatch v2) (q 0, q 1)).2] : H3ModQ) = qc := by rw [← hpt1, hw2Eq]
    have hEq_rc : (![(p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle q 0, R.P.angle q 1)).1,
        (p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle q 0, R.P.angle q 1)).2] : H3ModQ) = Rc.P.angle qc := by
      rw [← hps1, hps2Eq]; exact h4hb_fin2_eta _
    have hA1 : ∀ᶠ u in 𝓝 q, u ∈ Vt ∧ ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 u1 v1 ∧
        ((u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 u1 v2 ∧
        (![(p1p1Coord (O2.modPatch u1) (O2.modPatch v2) (u 0, u 1)).1,
          (p1p1Coord (O2.modPatch u1) (O2.modPatch v2) (u 0, u 1)).2] : H3ModQ) ∈ Vt_c1 ∧
        atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 (u 0, u 1)) u1 ∈ Vy_u1 := by
      filter_upwards [hVto.mem_nhds (by simpa [hpt1, h4hb_fin2_eta] using ht.1),
        (hPairAt q).eventually (by simpa [hpt1] using hOv2_u1v1),
        (hPairAt q).eventually (by simpa [hpt1] using hOv2_u1v2),
        hCp2_v2.preimage_mem_nhds (by rw [hEq_qc]; exact hVtc1o.mem_nhds hqc1),
        (ContinuousAt.comp (g := fun w => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 w) u1)
          (by rw [← hpt1]; exact hQ2_u1) (hPairAt q)).preimage_mem_nhds
          (by change Vy_u1 ∈ 𝓝 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch u1).1 (O2.modPatch u1).2 (q 0, q 1)) u1); rw [← hpt1]; exact hVyu1o.mem_nhds hy2u1_Vy)]
        with u a1 a2 a3 a4 a5; exact ⟨a1, a2, a3, a4, a5⟩
    have hA2 : ∀ᶠ u in 𝓝 q,
        (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 v1 u1 ∧
        (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2 x2 v1 v2 ∧
        (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1), (1 : ℂ)) ∈ opModDomOv O2_B x2 (p2B b1) j2 ∧
        atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (u 0, u 1))) v1 ∈ Vy_v1 := by
      filter_upwards [hCp2_v1.eventually (by simpa [hpt1, pt_v1] using hOv2_v1u1),
        hCp2_v1.eventually (by simpa [hpt1, pt_v1] using hOv2_v1v2),
        hCp2_v1.eventually (by simpa [hpt1, pt_v1] using hOv2B_12),
        (ContinuousAt.comp (g := fun w => atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 w) v1)
          (by rw [← hpt1]; exact hQ2_v1) hCp2_v1).preimage_mem_nhds
          (by change Vy_v1 ∈ 𝓝 (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch v1).1 (O2.modPatch v1).2 (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) (q 0, q 1))) v1); rw [← hpt1]; exact hVyv1o.mem_nhds hy2v1_Vy)]
        with u a1 a2 a3 a4; exact ⟨a1, a2, a3, a4⟩
    have hA3 : ∀ᶠ u in 𝓝 q, R.P.angle u ∈ Vs1 ∧
        (![(p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle u 0, R.P.angle u 1)).1,
          (p1p1Coord (O1.modPatch s1) (O1.modPatch t2) (R.P.angle u 0, R.P.angle u 1)).2] : H3ModQ) ∈ Vs_c0 ∧
        (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1), (1 : ℂ)) ∈ opModDomOv O1 0 t1 s1 ∧
        (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1), (1 : ℂ)) ∈ opModDomOv O1 0 t1 t2 ∧
        (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1), (1 : ℂ)) ∈ opModDomOv O1_B 0 (p1B a1) i2 ∧
        atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle u 0, R.P.angle u 1))) t1 ∈ Vy_t1 := by
      filter_upwards [hCa.preimage_mem_nhds (hVs1o.mem_nhds hqVs1),
        hCp1_t2.preimage_mem_nhds (by rw [hEq_rc]; exact hVsc0o.mem_nhds hRcAng0),
        hCp1_t1.eventually (by simpa [hps1, ps_t1] using hOv1_t1s1),
        hCp1_t1.eventually (by simpa [hps1, ps_t1] using hOv1_t1t2),
        hCp1_t1.eventually (by simpa [hps1, ps_t1] using hOv1B_12),
        (ContinuousAt.comp (g := fun w => atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 w) t1)
          (by rw [← hps1]; exact hQ1_t1) hCp1_t1).preimage_mem_nhds
          (by change Vy_t1 ∈ 𝓝 (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch t1).1 (O1.modPatch t1).2 (p1p1Coord (O1.modPatch s1) (O1.modPatch t1) (R.P.angle q 0, R.P.angle q 1))) t1); rw [← hps1]; exact hVyt1o.mem_nhds hy1t1Vy)]
        with u a1 a2 a3 a4 a5 a6; exact ⟨a1, a2, a3, a4, a5, a6⟩
    filter_upwards [hA1, hA2, hA3] with u ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4, c5, c6⟩
    exact ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, c4, c5, c6⟩
  rcases mem_nhds_iff.mp hVt0_ev with ⟨Vt0, hVt0Sub, hVt0o, hq0⟩
  -- Pullback open domains Vt_c0 (around qc), Vs0 (around R.P.angle q), Vt1 (around ps_t1), Vv1 (around pt_v1)!
  let Vt_c0 : Set H3ModQ := {u ∈ Vt_c1 |
    (![(p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (u 0, u 1)).1,
      (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (u 0, u 1)).2] : H3ModQ) ∈ Vt0}
  have hVtc0o : IsOpen Vt_c0 := by
    have hC : ContinuousOn (fun u : H3ModQ =>
        (![(p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (u 0, u 1)).1,
          (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) (u 0, u 1)).2] : H3ModQ)) Vt_c1 := fun u hu =>
      (h4hb_p1p1H3_contAt (hVtc1Sub hu).2.2.1.2.1 (hVtc1Sub hu).2.2.1.2.2.1).continuousWithinAt
    exact hC.isOpen_inter_preimage hVtc1o hVt0o
  have hqc0 : qc ∈ Vt_c0 := ⟨hqc1, by
    change (![(p1p1Coord (O2.modPatch v2) (O2.modPatch u1) w2).1, (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) w2).2] : H3ModQ) ∈ Vt0
    rw [hpt1Eq, hpt1, h4hb_fin2_eta]; exact hq0⟩
  let Vs0 : Set H3ModQ := {u ∈ Vs | R.P.angleInv u ∈ Vt0}
  have hVs0o : IsOpen Vs0 := (hContRi.mono (fun u hu => (hVs hu).1)).isOpen_inter_preimage hVso hVt0o
  let Vt1 : Set H3ModQ := {u | ((O1.modPatch t1).1 ≠ (O1.modPatch s1).1 → u 0 ≠ 0) ∧
    ((O1.modPatch t1).2 ≠ (O1.modPatch s1).2 → u 1 ≠ 0) ∧
    (![(p1p1Coord (O1.modPatch t1) (O1.modPatch s1) (u 0, u 1)).1,
      (p1p1Coord (O1.modPatch t1) (O1.modPatch s1) (u 0, u 1)).2] : H3ModQ) ∈ Vs0}
  let Vv1 : Set H3ModQ := {u | ((O2.modPatch v1).1 ≠ (O2.modPatch u1).1 → u 0 ≠ 0) ∧
    ((O2.modPatch v1).2 ≠ (O2.modPatch u1).2 → u 1 ≠ 0) ∧
    (![(p1p1Coord (O2.modPatch v1) (O2.modPatch u1) (u 0, u 1)).1,
      (p1p1Coord (O2.modPatch v1) (O2.modPatch u1) (u 0, u 1)).2] : H3ModQ) ∈ Vt0}
  have hVt1o : IsOpen Vt1 := h4hb_openPB _ _ hVs0o
  have hVv1o : IsOpen Vv1 := h4hb_openPB _ _ hVt0o
  -- Helper lifts & overlap pairs on the shrunk conic domains!
  have hLt1_O1 : OpModDomLiftsInto O1 0 t1 Ut1 (h1SymbolCone Vt1) :=
    ⟨hUt1o, hUt1c, fun _ hz => (hRef1B.1 (p1B a1)).2.2 (hUt1Sub hz).1,
     h4hb_cone_open hVt1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.1
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
       simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] using ((hMod1.1 t1).2 _ h.1).2 p.2 hp.2,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.1
       have hV := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2.2.2
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h hV
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h hV
       exact ⟨h.2.2.2.1, hp.2, by rw [h4hb_recovers _ hp.2]; exact hV⟩⟩
  have hLt1_B : OpModDomLiftsInto O1_B 0 (p1B a1) Ut1 (h1SymbolCone Vt1) :=
    ⟨hUt1o, hUt1c, fun _ hz => (hUt1Sub hz).1,
     h4hb_cone_open hVt1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
       simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] using ((hMod1B.1 (p1B a1)).2 _ h.1).2 p.2 hp.2,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       have hInB := h.2.2.2.1; rw [hPt1] at hInB
       exact ⟨h.2.2.2.1, by rw [hPt1, ← (h4hb_ref_coord_eq hO1 hNear1B hInB).2]; exact (hLt1_O1.2.2.2.2.2.2 p hp).2⟩⟩
  have hLv1_O2 : OpModDomLiftsInto O2 x2 v1 Uv1 (h1SymbolCone Vv1) :=
    ⟨hUv1o, hUv1c, fun _ hz => (hRef2B.1 (p2B b1)).2.2 ((hO2B.1.2.1 (p2B b1) j2).2.2 (hUv1Sub hz).1.1),
     h4hb_cone_open hVv1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.2.2.1
       simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] using ((hMod2.1 v1).2 _ h.1).2 p.2 hp.2,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.2.2.1
       have hV := (hVt0Sub hp.1.2.2).2.2.2.2.2.2.2.2.1
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h hV
       exact ⟨h.2.2.2.1, hp.2, by rw [h4hb_recovers _ hp.2]; exact hV⟩⟩
  have hLv1_B : OpModDomLiftsInto O2_B x2 (p2B b1) Uv1 (h1SymbolCone Vv1) :=
    ⟨hUv1o, hUv1c, fun _ hz => (hO2B.1.2.1 (p2B b1) j2).2.2 (hUv1Sub hz).1.1,
     h4hb_cone_open hVv1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.2.2.2.2.1
       simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] using ((hMod2B.1 (p2B b1)).2 _ h.1).2 p.2 hp.2,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.2.2.2.2.1
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       have hInB := h.2.2.2.1; rw [hPv1] at hInB
       exact ⟨h.2.2.2.1, by rw [hPv1, ← (h4hb_ref_coord_eq hO2 hNear2B hInB).2]; exact (hLv1_O2.2.2.2.2.2.2 p hp).2⟩⟩
  have hLu1_O2 : OpModDomLiftsInto O2 x2 u1 Uu1 (h1SymbolCone Vt0) :=
    ⟨hUu1o, hUu1c, fun _ hz => (hO2.1.2.1 u1 v1).2.2 (hUu1Sub hz).2,
     h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by simpa using ((hMod2.1 u1).2 _ (hVt0Sub hp.1).2.1.1).2 p.2 hp.2,
     fun p hp => ⟨(hVt0Sub hp.1).2.1.2.2.2.1, hp.2, by rw [h4hb_recovers _ hp.2]; exact (hVt0Sub hp.1).2.2.2.2.1⟩⟩
  have hLv2_O2 : OpModDomLiftsInto O2 x2 v2 Uv2 (h1SymbolCone Vt_c0) :=
    ⟨hUv2o, hUv2c, fun _ hz => (hRef2B.1 j2).2.2 (Lt_c.2.2.1 (hUv2Sub hz).1),
     h4hb_cone_open hVtc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by simpa using ((hMod2.1 v2).2 _ (hVtc1Sub hp.1.1).2.2.1.1).2 p.2 hp.2,
     fun p hp => ⟨(hVtc1Sub hp.1.1).2.2.1.2.2.2.1, hp.2, by rw [h4hb_recovers _ hp.2]; exact (hVtc1Sub hp.1.1).2.2.2.2.2.1⟩⟩
  have hLv2_B : OpModDomLiftsInto O2_B x2 j2 Uv2 (h1SymbolCone Vt_c0) :=
    ⟨hUv2o, hUv2c, fun _ hz => Lt_c.2.2.1 (hUv2Sub hz).1,
     h4hb_cone_open hVtc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by simpa using ((hMod2B.1 j2).2 _ (hVtc1Sub hp.1.1).2.2.2.2.1.1).2 p.2 hp.2,
     fun p hp => by
       have hInB := (hVtc1Sub hp.1.1).2.2.2.2.1.2.2.2.1
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, hPv2] at hInB
       exact ⟨by simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta] using (hVtc1Sub hp.1.1).2.2.2.2.1.2.2.2.1,
         by rw [hPv2, ← (h4hb_ref_coord_eq hO2 hNear2B hInB).2]; exact (hLv2_O2.2.2.2.2.2.2 p hp).2⟩⟩
  -- Overlap pairs:
  have hOv_O1_t2s1 : OpModOvPair O1 0 t2 s1 (h1SymbolCone Vs1) (h1SymbolCone Vs_c0) :=
    ⟨h4hb_cone_open hVs1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO1 hMod1 (hVs1Sub hp.1).2.2 hp.2,
     h4hb_cone_open hVsc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO1 hMod1 (hVsc1Sub hp.1.1).2.1 hp.2,
     fun p hp => ⟨(hVsc1Sub hp.1.1).2.2.2.2, hp.2⟩⟩
  have hOv_O1_t1s1 : OpModOvPair O1 0 t1 s1 (h1SymbolCone Vs0) (h1SymbolCone Vt1) :=
    ⟨h4hb_cone_open hVs0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVs1Sub (hVt0Sub hp.1.2).2.2.2.2.2.2.2.2.2.1).2.1
       rw [(R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.1).1).2] at h
       exact h4hb_ov_cone hO1 hMod1 h hp.2,
     h4hb_cone_open hVt1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.1
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       exact h4hb_ov_cone hO1 hMod1 h hp.2,
     fun p hp => ⟨hp.1.2.2, hp.2⟩⟩
  have hOv_O1_t1t2 : OpModOvPair O1 0 t1 t2 (h1SymbolCone Vs_c0) (h1SymbolCone Vt1) :=
    ⟨h4hb_cone_open hVsc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO1 hMod1 (hVsc1Sub hp.1.1).2.2.1 hp.2,
     h4hb_cone_open hVt1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2.1
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       exact h4hb_ov_cone hO1 hMod1 h hp.2,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.1
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_comp] at h
       exact ⟨h, hp.2⟩⟩
  have hOv_O1B_12 : OpModOvPair O1_B 0 (p1B a1) i2 (h1SymbolCone Vs_c0) (h1SymbolCone Vt1) :=
    ⟨h4hb_cone_open hVsc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO1B hMod1B (hVsc1Sub hp.1.1).2.2.2.1 hp.2,
     h4hb_cone_open hVt1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2.2.1
       rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       exact h4hb_ov_cone hO1B hMod1B h hp.2,
     fun p hp => by rw [hPt1, hPt2]; exact hOv_O1_t1t2.2.2.2.2.2.2 p hp⟩
  have hOv_O2_u1v1 : OpModOvPair O2 x2 u1 v1 (h1SymbolCone Vv1) (h1SymbolCone Vt0) :=
    ⟨h4hb_cone_open hVv1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.2.2.1
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       exact h4hb_ov_cone hO2 hMod2 h hp.2,
     h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO2 hMod2 (hVt0Sub hp.1).2.1 hp.2,
     fun p hp => ⟨⟨fun hne => by
         have hnz := (hVt0Sub hp.1).2.1.2.1 hne.symm
         dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
       fun hne => by
         have hnz := (hVt0Sub hp.1).2.1.2.2.1 hne.symm
         dsimp only [p1p1Coord, p1FactorCoord]; simp only [hne.symm, ↓reduceIte]; exact inv_ne_zero hnz,
       by simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol, h4hb_fin2_eta] using hp.1⟩, hp.2⟩⟩
  have hOv_O2_v1v2 : OpModOvPair O2 x2 v1 v2 (h1SymbolCone Vt_c1) (h1SymbolCone Vv1) :=
    ⟨h4hb_cone_open hVtc1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1).2.2.2.1 hp.2,
     h4hb_cone_open hVv1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.2.2.2.1
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       exact h4hb_ov_cone hO2 hMod2 h hp.2,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.1
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_comp] at h
       exact ⟨h, hp.2⟩⟩
  have hOv_O2B_12 : OpModOvPair O2_B x2 (p2B b1) j2 (h1SymbolCone Vt_c1) (h1SymbolCone Vv1) :=
    ⟨h4hb_cone_open hVtc1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO2B hMod2B (hVtc1Sub hp.1).2.2.2.2.1 hp.2,
     h4hb_cone_open hVv1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => by
       have h := (hVt0Sub hp.1.2.2).2.2.2.2.2.2.2.1
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.eta, h4hb_p1p1_invol] at h
       exact h4hb_ov_cone hO2B hMod2B h hp.2,
     fun p hp => by rw [hPv1, hPv2]; exact hOv_O2_v1v2.2.2.2.2.2.2 p hp⟩
  have hOv_O2_u1v2 : OpModOvPair O2 x2 u1 v2 (h1SymbolCone Vt_c1) (h1SymbolCone Vt0) :=
    ⟨h4hb_cone_open hVtc1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1).2.2.1 hp.2,
     h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO2 hMod2 (hVt0Sub hp.1).2.2.1 hp.2,
     fun p hp => ⟨(hVt0Sub hp.1).2.2.2.1, hp.2⟩⟩
  have hOv_O2_v2u1 : OpModOvPair O2 x2 v2 u1 (h1SymbolCone Vt0) (h1SymbolCone Vt_c0) :=
    ⟨h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO2 hMod2 (hVt0Sub hp.1).2.2.1 hp.2,
     h4hb_cone_open hVtc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1.1).2.2.1 hp.2,
     fun p hp => ⟨hp.1.2, hp.2⟩⟩
  -- Define u := O1.tauMod 0 t2 s1 v.val on h1SymbolCone Vs_c0 and apply (hMark_B Rc hRc).2!
  have hv1 : opModIsAnalytic 0 (h1SymbolCone Vs1) v.val :=
    h4hb_modAn_mono (W := h1SymbolCone Vs) (h4hb_cone_open hVs1o) (fun p hp => ⟨(hVs1Sub hp.1).1, hp.2⟩) v.property
  have hu_an : opModIsAnalytic 0 (h1SymbolCone Vs_c0) (O1.tauMod 0 t2 s1 v.val) :=
    (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t2 s1 _ _ hOv_O1_t2s1).2.2.2 0 v.val hv1
  have hLs_c0 : OpModDomLiftsInto O1_B 0 i2 Us_c (h1SymbolCone Vs_c0) :=
    ⟨Ls_c.1, Ls_c.2.1, Ls_c.2.2.1, h4hb_cone_open hVsc0o,
     fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => Ls_c.2.2.2.2.2.1 ⟨(hVsc1Sub hp.1.1).1, hp.2⟩,
     fun p hp => Ls_c.2.2.2.2.2.2 p ⟨(hVsc1Sub hp.1.1).1, hp.2⟩⟩
  have hLt_c1 : OpModDomLiftsInto O2_B x2 j2 Ut_c (h1SymbolCone Vt_c1) :=
    ⟨Lt_c.1, Lt_c.2.1, Lt_c.2.2.1, h4hb_cone_open hVtc1o,
     fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
     fun p hp => Lt_c.2.2.2.2.2.1 ⟨(hVtc1Sub hp.1).1, hp.2⟩,
     fun p hp => Lt_c.2.2.2.2.2.2 p ⟨(hVtc1Sub hp.1).1, hp.2⟩⟩
  rcases h4hb_mark_lift ps2 hs.2 with ⟨Is2, zs2, hzs2, hps2M⟩
  rcases h4hb_mark_lift w2 ht.2 with ⟨It2, zt2, hzt2, hpt2M⟩
  have hps2_in_Vsc0 : h1RootOpMarkV1 Is2 zs2 ∈ h1SymbolCone Vs_c0 :=
    ⟨by rw [hps2M]; simpa [ps2, h4hb_fin2_eta] using hRcAng0, by rw [hps2M]; exact hs.2⟩
  have hpt2_in_Vtc1 : h1RootOpMarkV1 It2 zt2 ∈ h1SymbolCone Vt_c1 :=
    ⟨by rw [hpt2M]; exact hqc1, by rw [hpt2M]; exact ht.2⟩
  have hpt2_in_Vtc0 : h1RootOpMarkV1 It2 zt2 ∈ h1SymbolCone Vt_c0 :=
    ⟨by rw [hpt2M]; exact hqc0, by rw [hpt2M]; exact ht.2⟩
  have hps2_in_B1 : h1RootOpMarkV1 Is2 zs2 ∈ h1SymbolCone (B1.V Rc.s) :=
    ⟨(hVscSub (hVsc1Sub hps2_in_Vsc0.1.1).1).2, hps2_in_Vsc0.2⟩
  have hpt2_in_B2 : h1RootOpMarkV1 It2 zt2 ∈ h1SymbolCone (B2.V Rc.t) :=
    ⟨Rc.in_target (hVtcSub (hVtc1Sub hpt2_in_Vtc1.1).1), hpt2_in_Vtc1.2⟩
  have hMarkRc := (hMark_B Rc hRc).2 qc hw2Win Vs_c0 Vt_c1 hVsc0o
    (fun u hu => hVscSub (hVsc1Sub hu.1).1) hVtc1o (fun u hu => hVtcSub (hVtc1Sub hu).1)
    (fun u hu => ⟨(hVtc1Sub hu).2.1, by rw [(Rc.P.spec.2.2.2.2.2.2.2.1 u (Rc.in_parent (hVtcSub (hVtc1Sub hu).1))).2.1]; exact hu⟩)
    (fun _ hu => hu.2) Us_c Ut_c hLs_c0 hLt_c1 Is2 It2 zs2 zt2 hzs2 hzt2
    (by simp [hps2M, ps2]) (by simp [hpt2M, qc]) hps2_in_Vsc0 hpt2_in_Vtc1
    ⟨O1.tauMod 0 t2 s1 v.val, hu_an⟩
  rcases hMarkRc with ⟨hFu_an, hMarkEq, _⟩
  -- Step 1: Extract angular read relation of c2 on Rc!
  have hνs2 : h1ProjectiveFlatReadV1 (B1.flat 0) Is2 zs2 ≠ 0 :=
    h4hb_flatRead_ne (B1.flat_iso 0 ⟨Rc.s, Rc.source_base⟩) hzs2
  have hνt2 : h1ProjectiveFlatReadV1 (B2.flat x2) It2 zt2 ≠ 0 :=
    h4hb_flatRead_ne (B2.flat_iso x2 ⟨Rc.t, Rc.target_base⟩) hzt2
  have hAngRc : h1GermAngularReadV1 (B2.line Rc.t) x2 Rc.target_base (h1RootOpMarkV1 It2 zt2) hpt2_in_B2
        (Quot.mk _ ⟨Ut_c, h1SymbolCone Vt_c1, Rc.target_index.symm ▸ hLt_c1, hpt2_in_Vtc1,
          ⟨c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v.val), hFu_an⟩⟩) =
      ((O2_B.coneFrame x2 / O1_B.coneFrame 0) * Rc.contactFactor qc) *
      h1GermAngularReadV1 (B1.line Rc.s) 0 Rc.source_base (h1RootOpMarkV1 Is2 zs2) hps2_in_B1
        (Quot.mk _ ⟨Us_c, h1SymbolCone Vs_c0, Rc.source_index.symm ▸ hLs_c0, hps2_in_Vsc0,
          ⟨O1.tauMod 0 t2 s1 v.val, hu_an⟩⟩) := by
    simp only [h1GermSlitReadV1] at hMarkEq
    rw [h4hb_singleLine_ang B2 Rc.target_base Rc.target_index hpt2_in_B2,
      h4hb_quot_cast_mk Rc.target_index.symm, h4hb_rep_cast_lift Rc.target_index.symm,
      h4hb_singleLine_ang B1 Rc.source_base Rc.source_index hps2_in_B1,
      h4hb_quot_cast_mk Rc.source_index.symm, h4hb_rep_cast_lift Rc.source_index.symm] at hMarkEq
    apply mul_right_cancel₀ (mul_ne_zero hνt2 hνs2)
    linear_combination hMarkEq
  -- Step 2: Source anchored angular ratio via hB1.2.2.2.2.2 (Cs_C → B1)!
  have hAngSrc : h1GermAngularReadV1 (B1.line Rc.s) 0 Rc.source_base (h1RootOpMarkV1 Is2 zs2) hps2_in_B1
        (Quot.mk _ ⟨Us_c, h1SymbolCone Vs_c0, Rc.source_index.symm ▸ hLs_c0, hps2_in_Vsc0,
          ⟨O1.tauMod 0 t2 s1 v.val, hu_an⟩⟩) =
      O1.rootTrans t2 s1 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2 *
      h1GermAngularReadV1 (Cs_C.line R.s) 0 R.source_base ps hs'
        (Quot.mk _ ⟨Us, h1SymbolCone Vs, R.source_index.symm ▸ Ls, hs, v⟩) := by
    have hRes := hB1.2.2.2.2.2.2.2 hO1 hSky1 oldS hAnchSA hSameCS hIdxCS hAnchSB hSameBS hIdxBS
      R.source_base Rc.source_base hs' hps2_in_B1
      ⟨by rw [R.source_index, Rc.source_index, hps2M]; exact hps1Eq, by rw [hps2M]⟩
      ⟨Us, h1SymbolCone Vs, R.source_index.symm ▸ Ls, hs, v⟩
      ⟨Us_c, h1SymbolCone Vs_c0, Rc.source_index.symm ▸ hLs_c0, hps2_in_Vsc0, ⟨O1.tauMod 0 t2 s1 v.val, hu_an⟩⟩
      ⟨h1SymbolCone Vs_c0, h4hb_cone_open hVsc0o,
        fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩, hps2_in_Vsc0, Subset.rfl,
        by rw [R.source_index, Rc.source_index]; exact hOv_O1_t2s1.2.2.2.2.2.1,
        fun p hp => by dsimp only; rw [R.source_index, Rc.source_index]; exact ⟨(hVs1Sub (hVsc1Sub hp.1.1).2.2.2.2).1, hp.2⟩,
        by dsimp only; rw [R.source_index, Rc.source_index]; exact fun _ _ _ => rfl⟩
    simpa [R.source_index, Rc.source_index, hps2M, s1, t2] using hRes
  -- Step 3: Target anchored angular ratio via hB1.2.2.2.2.2 (Ct_C → B2)!
  have hf0 : opModIsAnalytic 0 (h1SymbolCone Vt0) (FMod2C a1 b1 v.val) :=
    h4hb_modAn_mono (W := h1SymbolCone Vt) (h4hb_cone_open hVt0o) (fun p hp => ⟨(hVt0Sub hp.1).1, hp.2⟩) hf
  have hTau_v2u1_an : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (O2.tauMod x2 v2 u1 (FMod2C a1 b1 v.val)) :=
    (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 _ _ hOv_O2_v2u1).2.2.2 0 _ hf0
  have hAngTgt : h1GermAngularReadV1 (B2.line Rc.t) x2 Rc.target_base (h1RootOpMarkV1 It2 zt2) hpt2_in_B2
        (Quot.mk _ ⟨Uv2, h1SymbolCone Vt_c0, Rc.target_index.symm ▸ hLv2_B, hpt2_in_Vtc0,
          ⟨O2.tauMod x2 v2 u1 (FMod2C a1 b1 v.val), hTau_v2u1_an⟩⟩) =
      O2.rootTrans v2 u1 x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2 *
      h1GermAngularReadV1 (Ct_C.line R.t) x2 R.target_base pt ht'
        (Quot.mk _ ⟨Ut, h1SymbolCone Vt, R.target_index.symm ▸ Lt, ht, ⟨FMod2C a1 b1 v.val, hf⟩⟩) := by
    have hRes := hB1.2.2.2.2.2.2.2 hO2 hSky2 oldT hAnchTA hSameCT hIdxCT hAnchTB hSameBT hIdxBT
      R.target_base Rc.target_base ht' hpt2_in_B2
      ⟨by rw [R.target_index, Rc.target_index, hpt2M]; exact hpt1Eq, by rw [hpt2M]⟩
      ⟨Ut, h1SymbolCone Vt, R.target_index.symm ▸ Lt, ht, ⟨FMod2C a1 b1 v.val, hf⟩⟩
      ⟨Uv2, h1SymbolCone Vt_c0, Rc.target_index.symm ▸ hLv2_B, hpt2_in_Vtc0,
        ⟨O2.tauMod x2 v2 u1 (FMod2C a1 b1 v.val), hTau_v2u1_an⟩⟩
      ⟨h1SymbolCone Vt_c0, h4hb_cone_open hVtc0o,
        fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩, hpt2_in_Vtc0, Subset.rfl,
        by rw [R.target_index, Rc.target_index]; exact hOv_O2_v2u1.2.2.2.2.2.1,
        fun p hp => by dsimp only; rw [R.target_index, Rc.target_index]; exact ⟨(hVt0Sub hp.1.2).1, hp.2⟩,
        by dsimp only; rw [R.target_index, Rc.target_index]; exact fun _ _ _ => rfl⟩
    simpa [R.target_index, Rc.target_index, hpt2M, u1, v2] using hRes
  -- Step 4: Germ equality on O2_B chart j2 at (w2, pt.2) via 4 first-unit cancellations!
  have hPairB1 : OpCompModPair O1_B O2_B c2.affHom (p1B a1) (p2B b1) (h1SymbolCone Vt1) (h1SymbolCone Vv1) :=
    h4hb_conj_slit_pairB1 hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
      hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C hc2.1 hc2C_arr rfl
      hO1C_sub hO2C_sub hO1C_toB hO2C_toB hPhase3 hMod1NV hMod2NV
      R Vs Vt Vt0 hVs hVt hAngM (fun _ h => (hVt0Sub h).1) hPairR hVt1o hVv1o
  have hWsrc_hc2_5 : h1SymbolCone Vs_c0 ⊆ opCompModDsrcV2 O1_B O2_B c2.affHom i2 j2 ∩ opModDomOv O1_B 0 i2 (p1B a1) :=
    fun p hp => ⟨Rc.P.spec.2.2.2.1 ⟨(hVscSub (hVsc1Sub hp.1.1).1).1, hp.2⟩, hOv_O1B_12.2.2.1 hp⟩
  have hWov_hc2_5 : h1SymbolCone Vv1 ⊆ opCompModDovV2 O1_B O2_B c2.affHom (p1B a1) i2 (p2B b1) j2 := fun p hp => by
    have h1 := hPairB1.2.2.2.2.2.1 hp
    have h2 : (p1p1Coord (O2_B.modPatch (p2B b1)) (O2_B.modPatch j2) p.1, p.2) ∈
        opCompModDtgtV2 O1_B O2_B c2.affHom i2 j2 := by
      have hp2 := hOv_O2B_12.2.2.2.2.2.2 p hp
      exact Rc.P.spec.2.2.2.2.1 ⟨Rc.in_parent (hVtcSub (hVtc1Sub hp2.1).1), hp2.2⟩
    have hOvB := hOv_O2B_12.2.2.2.2.2.1 hp
    exact ⟨⟨h1.1, hOvB.2.1, hOvB.2.2.1, hOvB.2.2.2.2.1, h2.1, (hUv1Sub (hLv1_B.2.2.2.2.2.2 p hp).2).1⟩, h1, h2⟩
  have hMap_hc2_5 : ∀ p ∈ h1SymbolCone Vv1, ∀ q1 : ℂ × ℂ,
      AtlasMapsTo O1_B.OY O1_B.phiY O2_B.OY O2_B.phiY c2.affHom.Vsrc c2.affHom.f
        (O1_B.Q 0 (O1_B.modPatch (p1B a1)).1 (O1_B.modPatch (p1B a1)).2 q1)
        (O2_B.Q x2 (O2_B.modPatch (p2B b1)).1 (O2_B.modPatch (p2B b1)).2 p.1) →
      (p1p1Coord (O1_B.modPatch (p1B a1)) (O1_B.modPatch i2) q1, p.2) ∈ h1SymbolCone Vs_c0 := fun p hp q1 hMp1 => by
    rcases hPairB1.2.2.2.2.2.2 p hp with ⟨q0, hq0, hMp0⟩
    have hInv1 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMp1
    have hInv0 := hc2.1.2.2.2.2.2.2.2.2.1 _ _ hMp0
    rcases hInv1 with ⟨p1, hp1s, hp1V, hp1f⟩; rcases hInv0 with ⟨p0, hp0s, hp0V, hp0f⟩
    have hSameQ := hSky1BAt.2.1.1 _ _ q1 _ _ q0 (h4hb_same_trans hAt1B (h4hb_same_symm hAt1B hp1f)
      (h4hb_same_trans hAt1B (hc2.1.2.2.2.2.2.2.2.1.1 p1 p0 hp1V hp0V
        (h4hb_same_trans hAt2B (h4hb_same_symm hAt2B hp1s) hp0s)) hp0f))
    have hq1_eq : q1 = q0 := by
      have h := (h4hb_p1p1Same_eq_coord hSameQ).2.2
      simpa [p1p1Coord, p1FactorCoord] using h.symm
    rw [hq1_eq, hPt1, hPt2]
    exact hOv_O1_t1t2.2.2.2.2.2.2 (q0, p.2) hq0
  have hv_s0 : opModIsAnalytic 0 (h1SymbolCone Vs0) v.val :=
    h4hb_modAn_mono (W := h1SymbolCone Vs) (h4hb_cone_open hVs0o) (fun p hp => ⟨hp.1.1, hp.2⟩) v.property
  have hCoc1 := hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t1 t2 s1 (h1SymbolCone Vs1) (h1SymbolCone Vt1)
    ⟨h4hb_cone_open hVs1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
    (fun p hp => ⟨h4hb_ov_cone hO1 hMod1 (hVs1Sub hp.1).2.2 hp.2, h4hb_ov_cone hO1 hMod1 (hVs1Sub hp.1).2.1 hp.2⟩)
    ⟨h4hb_cone_open hVt1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
    (fun p hp =>
      let h12 := hOv_O1_t1t2.2.2.2.2.2.1 hp
      let h13 := hOv_O1_t1s1.2.2.2.2.2.1 hp
      let h23 := hOv_O1_t2s1.2.2.2.2.2.1 (hOv_O1_t1t2.2.2.2.2.2.2 p hp)
      ⟨⟨h12, h13⟩, h13.2.1, h13.2.2.1, h23.2.1, h23.2.2.1, h13.2.2.2.2.1,
        (hUt1Sub (hLt1_O1.2.2.2.2.2.2 p hp).2).2, h23⟩)
    (fun p hp => by
      have h := (hVt0Sub hp.1.2.2.2).2.2.2.2.2.2.2.2.2.1
      rw [show R.P.angle (R.P.angleInv _) = _ from (R.P.spec.2.2.2.2.2.2.2.2.1 _ (hVs hp.1.2.2.1).1).2] at h
      exact ⟨h, hp.2⟩) 0 v.val hv1
  have hCoc2 := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 v1 v2 (h1SymbolCone Vt_c1) (h1SymbolCone Vt0)
    ⟨h4hb_cone_open hVtc1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
    (fun p hp => ⟨h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1).2.2.2.1 hp.2, h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1).2.2.1 hp.2⟩)
    ⟨h4hb_cone_open hVt0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
    (fun p hp =>
      let h12 := h4hb_ov_cone hO2 hMod2 (hVt0Sub hp.1).2.1 hp.2
      let h13 := h4hb_ov_cone hO2 hMod2 (hVt0Sub hp.1).2.2.1 hp.2
      let h23 := h4hb_ov_cone hO2 hMod2 (p := (p1p1Coord (O2.modPatch u1) (O2.modPatch v1) p.1, p.2))
        (hVt0Sub hp.1).2.2.2.2.2.2.1 hp.2
      ⟨⟨h12, h13⟩, h13.2.1, h13.2.2.1, h23.2.1, h23.2.2.1, h13.2.2.2.2.1,
        (hUu1Sub (hLu1_O2.2.2.2.2.2.2 p hp).2).1, h23⟩)
    (fun p hp => ⟨(hVt0Sub hp.1).2.2.2.1, hp.2⟩) 0 _ hFu_an
  have hOvSelf_v2 : ∀ p ∈ h1SymbolCone Vt_c1, p ∈ opModDomOv O2 x2 v2 v2 := fun p hp =>
    let h := h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1).2.2.1 hp.2
    ⟨h.1, fun hc => (hc rfl).elim, fun hc => (hc rfl).elim, h.2.2.2.1, h.2.2.2.1,
      (h4hb_phAt hSky2 _ _ p.1 p.2 hp.2).2.1 v2 v2 h.2.2.2.1 h.2.2.2.1,
      by simpa [p1p1Coord, p1FactorCoord] using h.1⟩
  have hCoc3 := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 u1 v2 (h1SymbolCone Vt_c1) (h1SymbolCone Vt_c0)
    ⟨h4hb_cone_open hVtc1o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
    (fun p hp => ⟨h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1).2.2.1 hp.2, hOvSelf_v2 p hp⟩)
    ⟨h4hb_cone_open hVtc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩⟩
    (fun p hp =>
      let h12 := h4hb_ov_cone hO2 hMod2 (hVtc1Sub hp.1.1).2.2.1 hp.2
      let h13 := hOvSelf_v2 p ⟨hp.1.1, hp.2⟩
      let h23 := h4hb_ov_cone hO2 hMod2 (p := (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) p.1, p.2))
        (hVt0Sub hp.1.2).2.2.1 hp.2
      ⟨⟨h12, h13⟩, fun hc => (hc rfl).elim, fun hc => (hc rfl).elim, h23.2.1, h23.2.2.1, h13.2.2.2.1,
        (hUv2Sub (hLv2_O2.2.2.2.2.2.2 p hp).2).2, h23⟩)
    (fun p hp => by
      have h : p1p1Coord (O2.modPatch v2) (O2.modPatch v2) p.1 = p.1 := by
        ext <;> simp [p1p1Coord, p1FactorCoord]
      rw [h]; exact ⟨hp.1.1, hp.2⟩) 0 _ hFu_an
  have hOvPairSelf : OpModOvPair O2 x2 v2 v2 (h1SymbolCone Vt_c0) (h1SymbolCone Vt_c0) :=
    ⟨h4hb_cone_open hVtc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => hOvSelf_v2 p ⟨hp.1.1, hp.2⟩,
      h4hb_cone_open hVtc0o, fun p hp => ⟨hp.2, fun c0 hc0 => ⟨hp.1, mul_ne_zero hc0 hp.2⟩⟩,
      fun p hp => hOvSelf_v2 p ⟨hp.1.1, hp.2⟩,
      fun p hp => by simpa [p1p1Coord, p1FactorCoord] using hp⟩
  have hv_v2_F2 : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v.val)) :=
    h4hb_modAn_mono (W := h1SymbolCone Vt_c1) (h4hb_cone_open hVtc0o) (fun p hp => ⟨hp.1.1, hp.2⟩) hFu_an
  have hId_v2 := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 (h1SymbolCone Vt_c0) 0 _ hOvPairSelf hv_v2_F2
  have hTau_v2v2_an : opModIsAnalytic 0 (h1SymbolCone Vt_c0) (O2.tauMod x2 v2 v2 (c2.FMod i2 j2 (O1.tauMod 0 t2 s1 v.val))) :=
    (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v2 v2 _ _ hOvPairSelf).2.2.2 0 _ hv_v2_F2
  have hGermEq0 := h4hb_conj_slit_step4_germ hO1 hO2 hO1B hO2B hRef2B hSky1 hSky2 hSky1B hSky2B
    hNear1B hNear2B hc2 s1 u1 (p1B a1) i2 (p2B b1) j2 (FMod2C a1 b1) (hFMod2 a1 b1)
    Vs0 Vt1 Vv1 Vt0 Vs_c0 Vt_c1 Vt_c0 Ut1 Uv1 Uu1 Uv2 Ut_c hVv1o hVsc0o hVtc0o
    hUt1o hUt1c hUt1Sub hUv1o hUv1c hUv1Sub hUv1Map hUu1o hUu1c hUu1Sub hUu1Map hUv2o hUv2c hUv2Sub hUv2Map
    hLt1_B hLv1_O2 hLv1_B hLu1_O2 hLv2_O2 hLv2_B hLt_c1
    hOv_O1_t1s1 hOv_O1B_12 hOv_O2_u1v1 hOv_O2_v1v2 hOv_O2B_12 hOv_O2_u1v2 hOv_O2_v2u1
    hPairB1 hWsrc_hc2_5 hWov_hc2_5 hMap_hc2_5 v.val hv_s0 hu_an hFu_an hf0 hTau_v2u1_an
    (fun p hp => ⟨hp.1.1, hp.2⟩) hCoc1 hCoc2 hCoc3 hId_v2 hTau_v2v2_an
    (h1RootOpMarkV1 It2 zt2) hpt2_in_Vtc0 hpt2_in_Vtc1
  have hGermEq := h4hb_germ_eq_cast Rc.target_index.symm hLv2_B hLt_c1 hpt2_in_Vtc0 hpt2_in_Vtc1 _ _ hGermEq0
  -- Step 5: Exact scalar cancellation!
  have hRT1 := h4hb_skyFrame_rootTrans hO1 hMod1 (hVsc1Sub hRcAng1).2.1
  have hRT2 := h4hb_skyFrame_rootTrans hO2 hMod2 (hVtc1Sub hqc1).2.2.1
  have hRT1_eq : O1.rootTrans t2 s1 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2 =
      O1.cY t2 s1 y1_t2 * O1.skyFrame 0 t2 ps2 / O1.skyFrame 0 s1 ps.1 := by
    have h := hRT1.1
    change O1.rootTrans t2 s1 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2 =
      O1.cY t2 s1 y1_t2 * O1.skyFrame 0 t2 ps2 / O1.skyFrame 0 s1 (p1p1Coord (O1.modPatch t2) (O1.modPatch s1) ps2) at h
    rwa [hps1Eq] at h
  have hRT2_eq : O2.rootTrans v2 u1 x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2 =
      O2.cY v2 u1 y2_v2 * O2.skyFrame x2 v2 w2 / O2.skyFrame x2 u1 pt.1 := by
    have h := hRT2.1
    change O2.rootTrans v2 u1 x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2 =
      O2.cY v2 u1 y2_v2 * O2.skyFrame x2 v2 w2 / O2.skyFrame x2 u1 (p1p1Coord (O2.modPatch v2) (O2.modPatch u1) w2) at h
    rwa [hpt1Eq] at h
  have hRT2_ne : O2.rootTrans v2 u1 x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2 ≠ 0 := by
    exact hRT2.2
  have hSF1_s1 : O1_C.skyFrame 0 a1 ps.1 = O1.skyFrame 0 s1 ps.1 := hNear1C.self_of_nhds.2.2.2.2.2 a1 ps.1
  have hSF1_t2 : O1_B.skyFrame 0 i2 ps2 = O1.skyFrame 0 t2 ps2 := hNear1B.self_of_nhds.2.2.2.2.2 i2 ps2
  have hSF2_u1 : O2_C.skyFrame x2 b1 pt.1 = O2.skyFrame x2 u1 pt.1 := hNear2C.self_of_nhds.2.2.2.2.2 b1 pt.1
  have hSF2_v2 : O2_B.skyFrame x2 j2 w2 = O2.skyFrame x2 v2 w2 := hNear2B.self_of_nhds.2.2.2.2.2 j2 w2
  have hSF1_t2_ne : O1.skyFrame 0 t2 ps2 ≠ 0 :=
    (hMod1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t2 _ (hVsc1Sub hRcAng1).2.1.1).2
  have hSF2_u1_ne : O2.skyFrame x2 u1 pt.1 ≠ 0 := by
    have h := (hMod2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u1 _ (hVtc1Sub hqc1).2.2.1.2.2.2.2.2.2).2
    simpa [qc, hpt1Eq] using h
  have hCF1_eq : O1_B.coneFrame 0 = O1_C.coneFrame 0 := by
    rw [(h4hb_ref_cone hRef1B).2, (h4hb_ref_cone hRef1C).2]
  have hCF2_eq : O2_B.coneFrame x2 = O2_C.coneFrame x2 := by
    rw [(h4hb_ref_cone hRef2B).2, (h4hb_ref_cone hRef2C).2]
  have hy1_s1_eq : atlasCoord O1_C.phiY (O1_C.Q 0 (O1.modPatch s1).1 (O1.modPatch s1).2 ps.1) a1 = y1_s1 :=
    (h4hb_ref_coord_eq hO1 hNear1C hIn_s1C).2.symm
  have hUnitPair := h4hb_conj_slit_unit_rel (h2C := h2C) hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B
    hNear1B hNear2B hNear1C hc2 hc2C_arr hUnit2C a1 b1 i2 j2 ps.1 ps_t1 ps2 pt.1 pt_v1 w2
    hIn_s1C hIn_u1C hIn_s1O hIn_t1O_t1 hIn_t2O_t2 hIn_t1B_t1 hIn_t2B hIn_u1O hIn_v1O_v1 hIn_v2O_v2
    hIn_v1B_v1 hIn_v2B hSame1_s1t1 hSame1_s1t2 hSame1B_s1t1 hSame1B_s1t2 hSame2_u1v1 hSame2_u1v2
    hSame2B_u1v1 hSame2B_u1v2 (by simpa [hPs1] using hS_ps.2.2.1) hMp_RC hF_t1 hF_t2
  have hScalar : ((O2_B.coneFrame x2 / O1_B.coneFrame 0) * Rc.contactFactor qc) *
        O1.rootTrans t2 s1 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2 =
      O2.rootTrans v2 u1 x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2 *
        ((O2_C.coneFrame x2 / O1_C.coneFrame 0) * R.contactFactor q) := by
    have hCF_Rc : Rc.contactFactor qc =
        (c2.affHom.unit i2 j2 y1_t2)⁻¹ * O2.skyFrame x2 v2 w2 / O1.skyFrame 0 t2 ps2 := by
      dsimp only [H4RootedPhysicalSliceWindowV1.contactFactor]
      change (c2.affHom.unit i2 j2 (atlasCoord O1_B.phiY (O1_B.Q 0 (O1_B.modPatch i2).1 (O1_B.modPatch i2).2 ps2) i2))⁻¹ *
          O2_B.skyFrame x2 j2 w2 / O1_B.skyFrame 0 i2 ps2 = _
      rw [hPt2, hy1_t2_eq, hSF1_t2, hSF2_v2]
    have hCF_R : R.contactFactor q =
        (h2C.unit a1 b1 y1_s1)⁻¹ * O2.skyFrame x2 u1 pt.1 / O1.skyFrame 0 s1 ps.1 := by
      dsimp only [H4RootedPhysicalSliceWindowV1.contactFactor]
      change (h2C.unit a1 b1 (atlasCoord O1_C.phiY (O1_C.Q 0 (O1_C.modPatch a1).1 (O1_C.modPatch a1).2 (R.P.angle q 0, R.P.angle q 1)) a1))⁻¹ *
          O2_C.skyFrame x2 b1 (q 0, q 1) / O1_C.skyFrame 0 a1 (R.P.angle q 0, R.P.angle q 1) = _
      rw [← hps1, ← hpt1, hPs1, hy1_s1_eq, hSF1_s1, hSF2_u1]
    rw [hCF_Rc, hCF_R, hRT1_eq, hRT2_eq, hCF1_eq, hCF2_eq]
    have hSF1_s1_ne : O1.skyFrame 0 s1 ps.1 ≠ 0 := by rwa [← hSF1_s1]
    exact h4hb_conj_slit_scalar_cancel hCF1 hSF1_s1_ne hSF1_t2_ne hSF2_u1_ne huB2_ne hUnitPair.2 hUnitPair.1
  apply mul_left_cancel₀ hRT2_ne
  rw [← hAngTgt, hGermEq, hAngRc, hAngSrc]
  calc ((O2_B.coneFrame x2 / O1_B.coneFrame 0) * Rc.contactFactor qc) *
        (O1.rootTrans t2 s1 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2 *
          h1GermAngularReadV1 (Cs_C.line R.s) 0 R.source_base ps hs'
            (Quot.mk _ ⟨Us, h1SymbolCone Vs, R.source_index.symm ▸ Ls, hs, v⟩))
      = (((O2_B.coneFrame x2 / O1_B.coneFrame 0) * Rc.contactFactor qc) *
          O1.rootTrans t2 s1 0 (O1.modPatch t2).1 (O1.modPatch t2).2 ps2) *
        h1GermAngularReadV1 (Cs_C.line R.s) 0 R.source_base ps hs'
          (Quot.mk _ ⟨Us, h1SymbolCone Vs, R.source_index.symm ▸ Ls, hs, v⟩) := by ring
    _ = O2.rootTrans v2 u1 x2 (O2.modPatch v2).1 (O2.modPatch v2).2 w2 *
        (((O2_C.coneFrame x2 / O1_C.coneFrame 0) * R.contactFactor q) *
          h1GermAngularReadV1 (Cs_C.line R.s) 0 R.source_base ps hs'
            (Quot.mk _ ⟨Us, h1SymbolCone Vs, R.source_index.symm ▸ Ls, hs, v⟩)) := by rw [hScalar]; ring

theorem S_h_4c2c_conj_slit_window_v1_v1
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1) :
    T_h_4c2c_conj_slit_window_v1 := by
  intro Lam ι κ α β γ δ α₀ β₀ α₂ β₂ γC δC m n _ _ _ _ _ _ _ _ _ _
    O1 O2 O1_B O2_B O1_C O2_C r1A r2A r1B r2B r1C r2C p1B p2B rho E phi psi c2 c2_C
    bsrc btgt keep1C keep2C oldS oldT CsA CtA CsB CtB B1 B2 Cs_C Ct_C oldCS oldCT oldBS oldBT h2C0 _
    hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hSky1 hSky2 hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C
    hc2 hc2C_arr hc2C_an hB2C hFMod2 hO1C_sub hO2C_sub hO1C_toB hO2C_toB hUnit2C hPhase3 hMod1NV hMod2NV
    hAnchSA hAnchTA hAnchSB hAnchTB hSameCS hSameCT hIdxCS hIdxCT hSameBS hSameBT hIdxBS hIdxBT R
  exact h4hb_conj_slit_window_core hB1 oldS oldT CsA CtA CsB CtB B1 B2 Cs_C Ct_C oldCS oldCT oldBS oldBT h2C0
    hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hSky1 hSky2 hSky1B hSky2B hSky1C hSky2C hNear1B hNear2B hNear1C hNear2C
    hc2 hc2C_arr hc2C_an hB2C hFMod2 hO1C_sub hO2C_sub hO1C_toB hO2C_toB hUnit2C hPhase3 hMod1NV hMod2NV
    hAnchSA hAnchTA hAnchSB hAnchTB hSameCS hSameCT hIdxCS hIdxCT hSameBS hSameBT hIdxBS hIdxBT R

end ProjectiveTwistorEinsteinGerms.Cards

end
