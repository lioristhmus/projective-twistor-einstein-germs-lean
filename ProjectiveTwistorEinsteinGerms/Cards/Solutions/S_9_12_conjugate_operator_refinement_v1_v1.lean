module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_conjugate_operator_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- Local domain calculations adapted from S_h_4c2d_conj_op_and_root_atlas_v1_v1.
-- In particular both module domain tests are pulled back at the moving point.
private abbrev refBarConjModPt (pt : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (conjAngular pt.1, star pt.2)
private lemma refBar_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by funext k; exact star_star (v k)
private lemma refBar_conjPhase_invol (q : F1PhasePt) : g5ConjPhasePt (g5ConjPhasePt q) = q :=
  Prod.ext (refBar_conjVec_invol q.1) (refBar_conjVec_invol q.2)
private lemma refBar_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by funext k; simp [LorentzWavePair.sigma]
private lemma refBar_opConjModDom_invol (W : Set ((ℂ × ℂ) × ℂ)) : opConjModDom (opConjModDom W) = W := by
  ext pt; simp [opConjModDom, conjAngular]
private lemma refBar_cont_conjVec {n : ℕ} : Continuous (conjVec (N := n)) :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)
private lemma refBar_cont_conjPhase : Continuous g5ConjPhasePt :=
  (refBar_cont_conjVec.comp continuous_fst).prodMk (refBar_cont_conjVec.comp continuous_snd)
private lemma refBar_cont_sigma : Continuous LorentzWavePair.sigma :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k.swap)
private lemma refBar_cont_conjModPt : Continuous refBarConjModPt :=
  ((Complex.continuous_conj.comp (continuous_snd.comp continuous_fst)).prodMk
    (Complex.continuous_conj.comp (continuous_fst.comp continuous_fst))).prodMk
    (Complex.continuous_conj.comp continuous_snd)
private lemma refBar_conjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (f1ConjPhaseSet U) :=
  hU.preimage refBar_cont_conjPhase
private lemma refBar_conjPhaseSet_conic {U : Set F1PhasePt} (hU : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) :=
  fun q hq c hc => by
    have hEq : conjVec (c • q.2) = star c • conjVec q.2 := funext fun k => by simp [conjVec, Pi.smul_apply, smul_eq_mul]
    simpa [f1ConjPhaseSet, hEq] using hU _ hq (star c) (star_ne_zero.mpr hc)
private lemma refBar_opConjModDom_open {W : Set ((ℂ × ℂ) × ℂ)} (hW : IsOpen W) : IsOpen (opConjModDom W) :=
  hW.preimage refBar_cont_conjModPt
private lemma refBar_opConjModDom_conic {W : Set ((ℂ × ℂ) × ℂ)}
    (hW : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    ∀ pt ∈ opConjModDom W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ opConjModDom W :=
  fun pt hpt => ⟨star_ne_zero.mp (hW _ hpt).1, fun c hc => by
    simpa [opConjModDom, star_mul'] using (hW _ hpt).2 (star c) (star_ne_zero.mpr hc)⟩
private lemma refBar_f1ZConj_eqOn {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj P) (f1ZConj Q) := fun d q hq => congrArg star (h d (g5ConjPhasePt q) hq)
private lemma refBar_opModSecConj_eqOn {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) :
    opModEqOn (opConjModDom W) (opModSecConj u) (opModSecConj v) := fun d p hp => congrArg star (h d (refBarConjModPt p) hp)
private lemma refBar_contactToPhase_conj (y : P9Pt) (t : ℂ) :
    f1ContactToPhase (conjVec y) (star t) = g5ConjPhasePt (f1ContactToPhase y t) := by
  refine Prod.ext ?_ ?_ <;> (funext a; fin_cases a <;> simp [f1ContactToPhase, g5ConjPhasePt, conjVec, star_mul'])
private lemma refBar_p1p1Coord_conj (σ τ : P1P1Chart) (q : ℂ × ℂ) :
    p1p1Coord (σ.2, σ.1) (τ.2, τ.1) q = conjAngular (p1p1Coord σ τ (conjAngular q)) := by
  rcases σ with ⟨a, b⟩; rcases τ with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [p1p1Coord, p1FactorCoord, conjAngular, star_inv₀]

private lemma refBar_conj_domOv {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {a b : ι} {pt : (ℂ × ℂ) × ℂ}
    (hpt : pt ∈ opModDomOv (conjOpTuple O) x a b) :
    refBarConjModPt pt ∈ opModDomOv O (LorentzWavePair.sigma x) a b := by
  have hQ : (conjOpTuple O).Q x ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 pt.1 =
      conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch a).1 (O.modPatch a).2 (conjAngular pt.1)) := by
    simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine]
  have hC : atlasCoord (conjOpTuple O).phiY ((conjOpTuple O).Q x ((conjOpTuple O).modPatch a).1 ((conjOpTuple O).modPatch a).2 pt.1) a =
      conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch a).1 (O.modPatch a).2 (conjAngular pt.1)) a) := by
    rw [hQ]; simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, refBar_conjVec_invol]
  refine ⟨hpt.1, fun h => star_ne_zero.mpr (hpt.2.2.1 h), fun h => star_ne_zero.mpr (hpt.2.1 h),
    by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, refBar_conjVec_invol] using hpt.2.2.2.1,
    by simpa [hQ, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, refBar_conjVec_invol] using hpt.2.2.2.2.1,
    by have h2 := hpt.2.2.2.2.2.1; rw [hC, ← star_star pt.2, refBar_contactToPhase_conj] at h2
       simpa [conjOpTuple, f1ConjPhaseSet, g5ConjPhasePt, refBar_conjVec_invol] using h2,
    by simpa [conjOpTuple, opConjModDom, refBar_p1p1Coord_conj, conjAngular] using hpt.2.2.2.2.2.2⟩

private lemma refBar_conj_lift {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hL : OpModDomLiftsInto (conjOpTuple O) x i U W) :
    OpModDomLiftsInto O (LorentzWavePair.sigma x) i (f1ConjPhaseSet U) (opConjModDom W) :=
  ⟨refBar_conjPhaseSet_open hL.1, refBar_conjPhaseSet_conic hL.2.1,
    fun q hq => by simpa [conjOpTuple, f1ConjPhaseSet, refBar_conjVec_invol] using hL.2.2.1 hq,
    refBar_opConjModDom_open hL.2.2.2.1, refBar_opConjModDom_conic hL.2.2.2.2.1,
    fun pt hpt => by simpa [conjOpTuple, opConjModDom, conjAngular] using hL.2.2.2.2.2.1 hpt,
    fun pt hpt => by
      have h := hL.2.2.2.2.2.2 (refBarConjModPt pt) hpt
      have hQ : (conjOpTuple O).Q x ((conjOpTuple O).modPatch i).1 ((conjOpTuple O).modPatch i).2 (conjAngular pt.1) =
          conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAngular]
      rw [hQ] at h
      have hC : atlasCoord (conjOpTuple O).phiY (conjAtlasPt (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1)) i =
          conjVec (atlasCoord O.phiY (O.Q (LorentzWavePair.sigma x) (O.modPatch i).1 (O.modPatch i).2 pt.1) i) := by
        simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, atlasCoord, conjAtlasPt, refBar_conjVec_invol]
      rw [hC] at h
      refine ⟨by simpa [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart, conjAtlasPt, refBar_conjVec_invol] using h.1, ?_⟩
      change g5ConjPhasePt (f1ContactToPhase _ pt.2) ∈ U; rw [← refBar_contactToPhase_conj]; exact h.2⟩

private lemma refBar_conj_ovPair {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i j : ι}
    {W_s W_t : Set ((ℂ × ℂ) × ℂ)} (hOv : OpModOvPair (conjOpTuple O) x i j W_s W_t) :
    OpModOvPair O (LorentzWavePair.sigma x) i j (opConjModDom W_s) (opConjModDom W_t) :=
  ⟨refBar_opConjModDom_open hOv.1, refBar_opConjModDom_conic hOv.2.1,
    fun pt hpt => by simpa [refBarConjModPt, conjAngular] using refBar_conj_domOv (hOv.2.2.1 hpt),
   refBar_opConjModDom_open hOv.2.2.2.1, refBar_opConjModDom_conic hOv.2.2.2.2.1,
    fun pt hpt => by simpa [refBarConjModPt, conjAngular] using refBar_conj_domOv (hOv.2.2.2.2.2.1 hpt),
   fun pt hpt => by simpa [opConjModDom, conjOpTuple, refBar_p1p1Coord_conj, conjAngular] using hOv.2.2.2.2.2.2 (refBarConjModPt pt) hpt⟩

private lemma refBar_in_chart {ι : Type} (R : IndependentOperatorTuple ι)
    (x : MPt) (u v : Bool) (z : ℂ × ℂ) (a : ι) :
    AtlasInChart (conjOpTuple R).OY ((conjOpTuple R).Q x u v z) a ↔
    AtlasInChart R.OY (R.Q (LorentzWavePair.sigma x) v u (conjAngular z)) a := by
  simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, AtlasInChart,
    conjAtlasPt, refBar_conjVec_invol]

private lemma refBar_same {ι κ : Type} (O : IndependentOperatorTuple ι)
    (R : IndependentOperatorTuple κ) (ref : κ → ι) (x : MPt) (u v : Bool)
    (z : ℂ × ℂ) (a : κ)
    (h : AtlasSame O.OY O.phiY
      (ref a, atlasCoord R.phiY (R.Q (LorentzWavePair.sigma x) v u (conjAngular z)) a)
      (O.Q (LorentzWavePair.sigma x) v u (conjAngular z))) :
    AtlasSame (conjOpTuple O).OY (conjOpTuple O).phiY
      (ref a, atlasCoord (conjOpTuple R).phiY ((conjOpTuple R).Q x u v z) a)
      ((conjOpTuple O).Q x u v z) := by
  refine ⟨?_, ?_⟩
  · dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
    rw [Set.mem_preimage, refBar_conjVec_invol, refBar_conjVec_invol]
    exact h.1
  · dsimp only [conjOpTuple, conjCalibratedAffineTuple, conjAtlasPt, atlasCoord]
    rw [refBar_conjVec_invol, refBar_conjVec_invol]
    exact congrArg conjVec h.2

/-- Pull all three neighborhood conditions back along the same continuous base
involution. Use the fixed operator comparison only for the base-independent
data, and transport both analytic module tests at the actual moving point. -/
theorem S_9_12_conjugate_operator_refinement_v1_v1
    (hQuant : T_h_4c2a_local_quant_and_unitary_v1)
    (hTr : T_h_4c2d_real_structure_transport_v1)
    (hTools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1) :
    T_9_12_conjugate_operator_refinement_v1 := by
  intro Λ ι κ _ O R ref hO hR href
  have hB := hTools.2.2.1 O R ref hO hR href
  have hσ : Tendsto LorentzWavePair.sigma (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [refBar_sigma_zero] using refBar_cont_sigma.tendsto (0 : MPt)
  obtain ⟨hU, hOv, _, hFour, hQ, hCov, hY, hAlpha, hTor, _, _, hMod,
    hRoot, hSq, hBase, hTot, he, hb, hLoc, hFr⟩ := href
  refine ⟨fun a => ⟨(hB.1 a).1, fun _ hy => (hU a).2.1 hy, (hB.1 a).2.1⟩,
    fun a b => ⟨fun _ hy => (hOv a b).1 hy, hB.2.1 a b⟩,
    fun a b c => (hB.2.2.1 a b c).1,
    fun a b c d _ hq => hFour a b c d hq, ?_, ?_, ?_,
    fun a y hy => congrArg conjCLM (hAlpha a (conjVec y) hy),
    fun a b => refBar_f1ZConj_eqOn (hTor a b), hB.2.2.2.1,
    fun a b c => (hB.2.2.1 a b c).2, ?_,
    fun a b x u v z => congrArg star (hRoot a b (LorentzWavePair.sigma x) v u (conjAngular z)),
    fun a b x u v z => congrArg star (hSq a b (LorentzWavePair.sigma x) v u (conjAngular z)),
    fun a b x => congrArg star (hBase a b (LorentzWavePair.sigma x)),
    fun a b x u v z => congrArg star (hTot a b (LorentzWavePair.sigma x) v u (conjAngular z)),
    congrArg star he, congrArg star hb, ?_, ?_⟩
  · filter_upwards [hσ.eventually hQ] with x hx
    intro u v z
    obtain ⟨⟨a, ha, hs⟩, hall⟩ := hx v u (conjAngular z)
    refine ⟨⟨a, (refBar_in_chart R x u v z a).mpr ha, refBar_same O R ref x u v z a hs⟩, ?_⟩
    intro b h
    have H := hall b ((refBar_in_chart R x u v z b).mp h)
    exact ⟨refBar_same O R ref x u v z b H.1, congrArg star H.2⟩
  · filter_upwards [hσ.eventually hCov] with x hx
    intro u v z t ht
    have H := hx v u (conjAngular z) (star t) (star_ne_zero.mpr ht)
    have hc : ∀ a, atlasCoord (conjOpTuple R).phiY ((conjOpTuple R).Q x u v z) a =
        conjVec (atlasCoord R.phiY (R.Q (LorentzWavePair.sigma x) v u (conjAngular z)) a) :=
      fun _ => by simp [conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine,
        atlasCoord, conjAtlasPt, refBar_conjVec_invol]
    constructor
    · intro a ha
      change g5ConjPhasePt (f1ContactToPhase _ t) ∈ R.UOp a
      rw [hc a, ← star_star t, refBar_contactToPhase_conj, refBar_conjPhase_invol]
      exact H.1 a ((refBar_in_chart R x u v z a).mp ha)
    · intro a b ha hb'
      change g5ConjPhasePt (f1ContactToPhase _ t) ∈ R.OOp a b
      rw [hc a, ← star_star t, refBar_contactToPhase_conj, refBar_conjPhase_invol]
      exact H.2 a b ((refBar_in_chart R x u v z a).mp ha) ((refBar_in_chart R x u v z b).mp hb')
  · intro a b y hy
    have H := hY a b (conjVec y) hy
    exact ⟨congrArg conjVec H.1, congrArg star H.2.1, congrArg star H.2.2⟩
  · filter_upwards [hσ.eventually hMod] with x hx
    refine ⟨fun a _ hp => hx.1 a hp, ?_, ?_,
      fun a q => congrArg star (hx.2.2.2 a (conjAngular q))⟩
    · intro a U W m d P w hL hP hw
      simpa only [conjOpTuple, refBar_opConjModDom_invol] using
        refBar_opModSecConj_eqOn (hx.2.1 a _ _ m d _ _ (refBar_conj_lift hL)
          (hQuant.2.1.1 m _ _ hP) (hTr.1.2.2.1 d _ _ hw))
    · intro a b Ws Wt d w hPair hw
      simpa only [conjOpTuple, refBar_opConjModDom_invol] using
        refBar_opModSecConj_eqOn (hx.2.2.1 a b _ _ d _ (refBar_conj_ovPair hPair)
          (hTr.1.2.2.1 d _ _ hw))
  · dsimp only [conjOpTuple]
    rw [hLoc]
  · dsimp only [conjOpTuple]
    rw [hFr]

end ProjectiveTwistorEinsteinGerms.Cards
end
