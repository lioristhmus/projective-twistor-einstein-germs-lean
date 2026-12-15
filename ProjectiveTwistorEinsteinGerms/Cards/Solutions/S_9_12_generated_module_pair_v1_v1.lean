module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_pair_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix

-- Use matched ruling charts on the domain where inversion is holomorphic.
private theorem angle_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext i
  fin_cases i <;> rfl

private def angleDomain (σ τ : P1P1Chart) : Set H3ModQ :=
  {q | (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)}

private theorem angle_open (σ τ : P1P1Chart) : IsOpen (angleDomain σ τ) := by
  have h (a b : Bool) (i : Fin 2) : IsOpen {q : H3ModQ | a ≠ b → q i ≠ 0} := by
    by_cases he : a = b
    · simp [he]
    · simpa [he] using (isOpen_ne.preimage (continuous_apply i) :
        IsOpen {q : H3ModQ | q i ≠ 0})
  exact (h σ.1 τ.1 0).inter (h σ.2 τ.2 1)

private theorem angle_an (σ τ : P1P1Chart) :
    AnalyticOnNhd ℂ (h912OldAngleV1 σ τ) (angleDomain σ τ) := by
  intro q hq
  have h (a b : Bool) (i : Fin 2) (hi : a ≠ b → q i ≠ 0) :
      AnalyticAt ℂ (fun v : H3ModQ => p1FactorCoord a b (v i)) q := by
    have hp : AnalyticAt ℂ (fun v : H3ModQ => v i) q :=
      (ContinuousLinearMap.proj (R := ℂ) i).analyticAt q
    by_cases he : a = b
    · simp only [p1FactorCoord, ite_eq_left he]
      exact hp
    · simp only [p1FactorCoord, ite_eq_right he]
      exact hp.inv (hi he)
  apply analyticAt_pi_iff.mpr
  intro l
  fin_cases l
  · exact h _ _ 0 hq.1
  · exact h _ _ 1 hq.2

private theorem angle_maps (σ τ : P1P1Chart) :
    MapsTo (h912OldAngleV1 σ τ) (angleDomain σ τ) (angleDomain τ σ) := by
  intro q hq
  constructor
  · intro h
    change p1FactorCoord σ.1 τ.1 (q 0) ≠ 0
    simpa [p1FactorCoord, Ne.symm h] using hq.1 (Ne.symm h)
  · intro h
    change p1FactorCoord σ.2 τ.2 (q 1) ≠ 0
    simpa [p1FactorCoord, Ne.symm h] using hq.2 (Ne.symm h)

private theorem angle_cancel (σ τ : P1P1Chart) (q : H3ModQ) :
    h912OldAngleV1 τ σ (h912OldAngleV1 σ τ q) = q := by
  have e (a b : Bool) (z : ℂ) : p1FactorCoord b a (p1FactorCoord a b z) = z := by
    by_cases h : a = b
    · simp [p1FactorCoord, h]
    · simp [p1FactorCoord, h, Ne.symm h]
  funext i
  fin_cases i
  · exact e _ _ _
  · exact e _ _ _

private lemma imageOpen {E : Type} [TopologicalSpace E] {χ χ' : E → E} {W Z X : Set E}
    (hZ : IsOpen Z) (hc : ContinuousOn χ' Z) (hm : MapsTo χ W Z)
    (hL : LeftInvOn χ' χ W) (hR : LeftInvOn χ χ' Z) (hx : X ⊆ W)
    (ho : IsOpen X) : IsOpen (χ '' X) := by
  have e : χ '' X = Z ∩ χ' ⁻¹' X := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨hm (hx hq),show χ' (χ q) ∈ X by rw [hL (hx hq)]; exact hq⟩
    · intro hz
      exact ⟨χ' z,hz.2,hR hz.1⟩
  rw [e]
  exact hc.isOpen_inter_preimage hZ ho

private lemma contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

-- The section domains of the old object and the chosen frame agree.
private lemma gaCone {ι : Type} {O : IndependentOperatorTuple ι} {i : ι} {w : ℂ × ℂ}
    {V : Set H3ModQ} {a b : ℝ} {φ : F1PhasePt → F1PhasePt} {A : F1ZSym → F1ZSym}
    {F G : OpModSec → OpModSec} (ho : OpIsLocallyStandardModuleAtV2 O 0)
    (hc : H1ChosenStraighteningV1 O 0 i w V a b φ A F G)
    {Z : Set H3ModQ} (hz : Z ⊆ V) :
    {pt ∈ O.modDom 0 i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ Z} = h1SymbolCone Z := by
  ext pt
  constructor
  · rintro ⟨hm,hv⟩
    exact ⟨hv,((ho.1 _).2 pt hm).1⟩
  · rintro ⟨hv,hn⟩
    exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hz hv) pt.2 hn,hv⟩

private theorem tagCone {q : H3ModQ} {W : Set H3ModQ} (hq : q ∈ W) {t : ℂ}
    (ht : t ≠ 0) : ((q 0,q 1),t) ∈ h1SymbolCone W := by
  have he : (![q 0,q 1] : H3ModQ) = q := by
    funext l
    fin_cases l <;> rfl
  exact ⟨by change (![q 0,q 1] : H3ModQ) ∈ W; rwa [he],ht⟩

private theorem tagProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l
  fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

-- Work on the actual module overlap. The angular change preserves the
-- projective point, while the contact lift changes the momentum scale.
private theorem tagPhase {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    {x : MPt} {i j : ι} {σ τ : P1P1Chart} {q : H3ModQ} {t : ℂ}
    (obj : IsIndependentOperatorObjectV2 Λ Q)
    (sky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x)
    (mi : Q.modPatch i = σ) (mj : Q.modPatch j = τ)
    (ht : t ≠ 0) (hov : ((q 0,q 1),t) ∈ opModDomOv Q x i j)
    (hj : AtlasInChart Q.OY (Q.Q x τ.1 τ.2
      (h912OldAngleV1 σ τ q 0,h912OldAngleV1 σ τ q 1)) j) :
    let χ := h912OldAngleV1 σ τ
    let u := Q.Q x σ.1 σ.2 (q 0,q 1)
    let v := Q.Q x τ.1 τ.2 (χ q 0,χ q 1)
    let y := atlasCoord Q.phiY u i
    let z := atlasCoord Q.phiY v j
    let r := (Q.cY i j y)⁻¹ * t
    AtlasInChart Q.OY u i ∧ AtlasInChart Q.OY u j ∧ AtlasSame Q.OY Q.phiY u v ∧
    Q.phiY i j y = z ∧ r ≠ 0 ∧
    f1ContactSymplect (Q.phiY i j) (Q.cY i j) (f1ContactToPhase y t) =
      f1ContactToPhase z r := by
  subst σ τ
  intro χ u v y z r
  let σ := Q.modPatch i
  let τ := Q.modPatch j
  have h0 : σ.1 ≠ τ.1 → q 0 ≠ 0 := hov.2.1
  have h1 : σ.2 ≠ τ.2 → q 1 ≠ 0 := hov.2.2.1
  have hSame : P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (p1p1Coord σ τ (q 0,q 1)) := by
    constructor
    · by_cases h : σ.1 = τ.1
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h,h0 h,by simp [p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : σ.2 = τ.2
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h,h1 h,by simp [p1p1Coord, p1FactorCoord, h]⟩
  have he : AtlasSame Q.OY Q.phiY u v := sky.1 _ _ _ _ _ _ hSame
  have hi : AtlasInChart Q.OY u i := hov.2.2.2.1
  have hu : AtlasInChart Q.OY u j := hov.2.2.2.2.1
  have hat : IsHoloAtlas 5 Q.UY Q.OY Q.phiY := obj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hy : y ∈ Q.OY i j := by
    have hin : y ∈ Q.OY i u.1 := hat.2.2.2.2.1 u.1 i hi
    exact (hat.2.2.2.2.2.2.1 i u.1 j y hin
      (by change Q.phiY i u.1 (Q.phiY u.1 i u.2) ∈ Q.OY u.1 j; rw [hat.2.2.2.2.2.1 u.1 i _ hi]; exact hu)).1
  have hcoord : Q.phiY i j y = z := by
    have h₁ := (hat.2.2.2.2.2.2.1 u.1 i j _ hi hy).2
    have h₂ := (hat.2.2.2.2.2.2.1 u.1 v.1 j _ he.1 (by rw [he.2]; exact hj)).2
    rw [he.2] at h₂
    exact h₁.trans h₂.symm
  have hphase : f1ContactSymplect (Q.phiY i j) (Q.cY i j) (f1ContactToPhase y t) =
      f1ContactToPhase z r := by
    rw [f1ContactSymplect, tagProject _ ht]
    exact congrArg (fun w => f1ContactToPhase w r) hcoord
  have hop : f1ContactToPhase y t ∈ Q.OOp i j := hov.2.2.2.2.2.1
  have hjop := (obj.2.2.2.2.2.1 i j).2 hop
  rw [hphase] at hjop
  exact ⟨hi,hu,he,hcoord,(obj.2.2.2.2.1 j).1 ((obj.1.2.1 j i).2.2 hjop),hphase⟩

private theorem mtag_lift_scale (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  apply Prod.ext
  · rfl
  · funext i
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem mtag_project_scale (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem mtag_project_an (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem phaseContinuous {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 Λ O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hp : ContinuousOn f1PhaseToContact (O.OOp i j) :=
    fun q hq => (mtag_project_an q ((h.2.2.2.2.1 i).1 ((h.1.2.1 i j).2.2 hq))).continuousAt.continuousWithinAt
  have hc := (hC.1.1 i j).continuousOn.comp hp (h.2.2.2.2.2.1 i j).1
  have hf := (hA.2.2.2.1 i j).continuousOn.comp hp (h.2.2.2.2.2.1 i j).1
  have hn (q) (hq : q ∈ O.OOp i j) : (O.cY i j ∘ f1PhaseToContact) q ≠ 0 := by
    have ht : (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
      (h.2.2.2.2.1 j).1 ((h.1.2.1 j i).2.2 ((h.2.2.2.2.2.1 i j).2 hq))
    intro hz
    exact ht (by simp [show O.cY i j (f1PhaseToContact q) = 0 from hz])
  have ht := (hc.inv₀ hn).mul (((continuous_apply (0 : Fin 3)).comp
    (continuous_snd : Continuous (Prod.snd : F1PhasePt → F1Coord))).continuousOn)
  have he : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro k
      fin_cases k
      · exact (continuous_apply (0 : Fin 5)).comp
          (continuous_fst : Continuous (Prod.fst : P9Pt × ℂ → P9Pt))
      · exact (continuous_apply (1 : Fin 5)).comp
          (continuous_fst : Continuous (Prod.fst : P9Pt × ℂ → P9Pt))
      · exact (continuous_apply (4 : Fin 5)).comp
          (continuous_fst : Continuous (Prod.fst : P9Pt × ℂ → P9Pt))
    · apply continuous_pi
      intro k
      fin_cases k
      · exact continuous_snd
      · exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
      · exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)
  exact he.comp_continuousOn (hf.prodMk ht)

private theorem phaseScale (φ : P9Pt → P9Pt) (d : P9Pt → ℂ)
    (q : F1PhasePt) (c : ℂ) (hc : c ≠ 0) :
    f1ContactSymplect φ d (q.1,c • q.2) =
      ((f1ContactSymplect φ d q).1,c • (f1ContactSymplect φ d q).2) := by
  unfold f1ContactSymplect
  rw [mtag_project_scale q c hc,mtag_lift_scale]
  exact congrArg (f1ContactToPhase (φ (f1PhaseToContact q))) (mul_left_comm _ c (q.2 0))

-- A positive transverse radius is obtained at the retained axis, not
-- from an arbitrary pair of conic opens with an empty intersection.
private lemma smallTube {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set F1PhasePt}
    {q₀ : H3ModQ} (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hq₀ : q₀ ∈ V) (oW : IsOpen W) (cW : f1IsConic W)
    (hW : h1ChosenStraighteningAxisV1 q₀ 1 ∈ W) :
    ∃ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z ∧ IsPreconnected Z ∧ q₀ ∈ Z ∧ Z ⊆ V ∧
      0 < a ∧ a ≤ rZ ∧ 0 < b ∧ b ≤ rTh ∧ h3Tube Z a b ⊆ W := by
  let pt₀ : F1PhasePt := (![0, q₀ 0, q₀ 1], ![1, 0, 0])
  obtain ⟨ε, hε, hBε⟩ := Metric.isOpen_iff.mp oW pt₀ hW
  obtain ⟨ρV, hρV, hBV⟩ := Metric.isOpen_iff.mp hVo q₀ hq₀
  let ρ : ℝ := min (ε / 2) ρV
  let rZ' : ℝ := min (ε / 2) rZ
  let rTh' : ℝ := min (ε / 2) rTh
  refine ⟨ball q₀ ρ, rZ', rTh', isOpen_ball, (convex_ball q₀ ρ).isPreconnected,
    mem_ball_self (lt_min (by linarith) hρV),
    (Metric.ball_subset_ball (min_le_right _ _)).trans hBV,
    lt_min (by linarith) hrZ, min_le_right _ _, lt_min (by linarith) hrTh, min_le_right _ _,
    fun pt hpt => ?_⟩
  have h1 : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ Metric.ball pt₀ ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀] using lt_trans (lt_of_lt_of_le hpt.2.2.1 (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 0) hq) (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 1) hq) (min_le_left _ _)) (by linarith)
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀, inv_mul_cancel₀ hpt.1] using hε
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.1 (min_le_left _ _)) (by linarith)
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.2 (min_le_left _ _)) (by linarith)
  have h2 := cW _ (hBε h1) (pt.2 0) hpt.1
  have hEq : pt.2 0 • (pt.2 0)⁻¹ • pt.2 = pt.2 := funext fun j => by
    simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpt.1]
  change (pt.1,pt.2 0 • (pt.2 0)⁻¹ • pt.2) ∈ W at h2
  simpa only [hEq] using h2

-- The physical image of any smaller open tube is an open cone,
-- lifting the full smaller symbol cone at every nonzero height.
private lemma tubeImage {ι : Type} {O : IndependentOperatorTuple ι} {i : ι} {w : ℂ × ℂ}
    {V : Set H3ModQ} {a b : ℝ} {φ : F1PhasePt → F1PhasePt} {A : F1ZSym → F1ZSym}
    {F G : OpModSec → OpModSec} (ho : OpIsLocallyStandardModuleAtV2 O 0)
    (hc : H1ChosenStraighteningV1 O 0 i w V a b φ A F G)
    (K : H1ChosenStraighteningPhaseInverseV1 V a b φ)
    {Z : Set H3ModQ} {s r : ℝ} (oz : IsOpen Z) (zs : Z ⊆ V)
    (hs : 0 < s) (ls : s ≤ a) (hr : 0 < r) (lr : r ≤ b) :
    OpModDomLiftsInto O 0 i (φ '' h3Tube Z s r) (h1SymbolCone Z) ∧
      φ '' h3Tube Z s r ⊆ K.U ∧ MapsTo K.inv (φ '' h3Tube Z s r) (h3Tube Z s r) := by
  let U := φ '' h3Tube Z s r
  have tt := tubeMono zs ls lr
  have im : U ⊆ K.U := image_subset_iff.mpr (K.into_U.mono_left tt)
  have back : MapsTo K.inv U (h3Tube Z s r) := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [K.left_inv x (tt hx)]
  have op : IsOpen U := imageOpen K.open_U K.analytic.continuousOn K.into_U
    (fun _ h => K.left_inv _ h) (fun _ h => K.right_inv _ h) tt (h3Tube_open oz s r)
  have co : f1IsConic U := by
    rintro _ ⟨x,hx,rfl⟩ c hn
    exact ⟨_,h3Tube_conic Z s r x hx c hn,hc.2.2.2.2.2.2.2.2.1 x (tt hx) c hn⟩
  have mem : h1SymbolCone Z ⊆ O.modDom 0 i := by
    rw [← gaCone ho hc zs]
    exact fun _ h => h.1
  refine ⟨⟨op,co,image_subset_iff.mpr (hc.2.2.2.2.2.2.2.1.mono_left tt),
    h1SymbolCone_open oz,h1SymbolCone_conic,mem,?_⟩,im,back⟩
  intro pt hp
  have axis : h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1 ∈ h3Tube Z s r :=
    h3Tube_lam0_mem hp.1 hs hr one_ne_zero
  obtain ⟨t,ht,he⟩ := hc.2.2.2.2.2.2.2.2.2.2.1 _ ⟨tt axis,rfl,rfl,rfl,one_ne_zero⟩
  have hx : φ (h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1) ∈ U := mem_image_of_mem φ axis
  rw [he] at hx
  have hy := co _ hx (pt.2 / t) (div_ne_zero hp.2 ht)
  rw [contactToPhase_scale _ _ _ ht] at hy
  exact ⟨((ho.2.1 _ _ _).mp (mem hp)).2,hy⟩

private theorem coneOverlap {ι : Type} {Q : IndependentOperatorTuple ι} {Λ : ℂ}
    {i j : ι} {σ τ : P1P1Chart} {U U' : Set F1PhasePt} {W Z : Set H3ModQ}
    (obj : IsIndependentOperatorObjectV2 Λ Q)
    (hi : Q.modPatch i = σ) (hj : Q.modPatch j = τ)
    (hL : OpModDomLiftsInto Q 0 i U (h1SymbolCone W))
    (hR : OpModDomLiftsInto Q 0 j U' (h1SymbolCone Z))
    (hd : W ⊆ angleDomain σ τ) (hm : MapsTo (h912OldAngleV1 σ τ) W Z) :
    h1SymbolCone W ⊆ opModDomOv Q 0 i j ∧
    ∀ p ∈ h1SymbolCone W, (p1p1Coord (Q.modPatch i) (Q.modPatch j) p.1,p.2) ∈ h1SymbolCone Z := by
  have hAt : IsHoloAtlas 5 Q.UY Q.OY Q.phiY := obj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q 0 :=
    obj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  obtain ⟨W₀,hW₀,_,cov⟩ := obj.2.2.2.2.2.2.2.2.1
  subst σ τ
  have hmap : ∀ p ∈ h1SymbolCone W,
      (p1p1Coord (Q.modPatch i) (Q.modPatch j) p.1,p.2) ∈ h1SymbolCone Z :=
    fun p hp => ⟨hm hp.1,hp.2⟩
  refine ⟨?_,hmap⟩
  intro p hp
  let σ := Q.modPatch i
  let τ := Q.modPatch j
  let v := p1p1Coord σ τ p.1
  have hD := hd hp.1
  have hSame : P1P1Same σ.1 σ.2 p.1 τ.1 τ.2 v := by
    constructor
    · by_cases h : σ.1 = τ.1
      · exact Or.inl ⟨h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hD.1 h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : σ.2 = τ.2
      · exact Or.inl ⟨h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hD.2 h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
  have hEq := hSky.1 _ _ _ _ _ _ hSame
  have hj' := (hR.2.2.2.2.2.2 _ (hmap p hp)).1
  have hl := hL.2.2.2.2.2.2 p hp
  have hj := (hAt.2.2.2.2.2.2.1 _ _ j _ hEq.1 (by rw [hEq.2]; exact hj')).1
  have hop := (cov 0 (mem_of_mem_nhds hW₀) σ.1 σ.2 p.1 p.2 hp.2).2.1 i j hl.1 hj
  exact ⟨hL.2.2.2.2.2.1 hp,hD.1,hD.2,hl.1,hj,hop,hR.2.2.2.2.2.1 (hmap p hp)⟩

private lemma pointedTube {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι}
    {w : ℂ × ℂ} {Λ : ℂ} {V : Set H3ModQ} {a b : ℝ} {φ : F1PhasePt → F1PhasePt}
    {A : F1ZSym → F1ZSym} {F G : OpModSec → OpModSec}
    {W X : Set H3ModQ} {Ui Uj : Set F1PhasePt}
    (obj : IsIndependentOperatorObjectV2 Λ O)
    (hc : H1ChosenStraighteningV1 O 0 i w V a b φ A F G)
    (hL : OpModDomLiftsInto O 0 i Ui (h1SymbolCone W))
    (hR : OpModDomLiftsInto O 0 j Uj (h1SymbolCone X))
    (hd : W ⊆ angleDomain (O.modPatch i) (O.modPatch j))
    (hm : MapsTo (h912OldAngleV1 (O.modPatch i) (O.modPatch j)) W X)
    (ow : IsOpen W) (sub : W ⊆ V) (q : H3ModQ) (hq : q ∈ W) :
    let f := f1ContactSymplect (O.phiY i j) (O.cY i j)
    ∃ (Z : Set H3ModQ) (s r : ℝ), IsOpen Z ∧ IsPreconnected Z ∧ q ∈ Z ∧ Z ⊆ W ∧
      0 < s ∧ s ≤ a ∧ 0 < r ∧ r ≤ b ∧ MapsTo φ (h3Tube Z s r) (O.OOp i j) ∧
      MapsTo (fun x => f (φ x)) (h3Tube Z s r) Uj := by
  intro f
  have sky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q 0 :=
    obj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have ov := coneOverlap obj rfl rfl hL hR hd hm
  have axis : h1ChosenStraighteningAxisV1 q 1 ∈ h3Tube V a b :=
    h3Tube_lam0_mem (sub hq) hc.2.2.2.1 hc.2.2.2.2.1 one_ne_zero
  obtain ⟨t,ht,he⟩ := hc.2.2.2.2.2.2.2.2.2.2.1 _ ⟨axis,rfl,rfl,rfl,one_ne_zero⟩
  have hop := ov.1 (tagCone hq ht)
  have hy := (hR.2.2.2.2.2.2 _ (tagCone (hm hq) ht)).1
  obtain ⟨_,_,_,_,hn,hf⟩ := tagPhase obj sky rfl rfl ht hop hy
  let D := O.OOp i j ∩ f ⁻¹' Uj
  have oD : IsOpen D := (phaseContinuous obj i j).isOpen_inter_preimage
    (obj.1.2.1 i j).1 hR.1
  have cD : f1IsConic D := by
    intro p hp c hc'
    refine ⟨(obj.1.2.1 i j).2.1 p hp.1 c hc',?_⟩
    change f1ContactSymplect _ _ (p.1,c • p.2) ∈ Uj
    rw [phaseScale _ _ _ _ hc']
    exact hR.2.1 _ hp.2 c hc'
  let T := h3Tube V a b ∩ φ ⁻¹' D
  have oT : IsOpen T := hc.2.2.2.2.2.2.1.continuousOn.isOpen_inter_preimage
    (h3Tube_open hc.1 a b) oD
  have cT : f1IsConic T := by
    intro p hp c hc'
    refine ⟨h3Tube_conic V a b p hp.1 c hc',?_⟩
    change φ (p.1,c • p.2) ∈ D
    rw [hc.2.2.2.2.2.2.2.2.1 p hp.1 c hc']
    exact cD _ hp.2 c hc'
  have hit : h1ChosenStraighteningAxisV1 q 1 ∈ T := by
    refine ⟨axis,?_⟩
    change φ (h1ChosenStraighteningAxisV1 q 1) ∈ D
    rw [he]
    refine ⟨hop.2.2.2.2.2.1,?_⟩
    change f1ContactSymplect (O.phiY i j) (O.cY i j)
      (f1ContactToPhase (atlasCoord O.phiY (O.Q 0 (O.modPatch i).1
        (O.modPatch i).2 (q 0,q 1)) i) t) ∈ Uj
    rw [hf]
    exact (hR.2.2.2.2.2.2 _ (tagCone (hm hq) hn)).2
  obtain ⟨Z,s,r,oz,cz,hz,sz,hs,ls,hr,lr,ss⟩ :=
    smallTube ow hc.2.2.2.1 hc.2.2.2.2.1 hq oT cT hit
  exact ⟨Z,s,r,oz,cz,hz,sz,hs,ls,hr,lr,fun _ h => (ss h).2.1,fun _ h => (ss h).2.2⟩

-- Analyticity under the linear operations used to compose the three maps.
private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma chain {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (a : opModEqOn W u v) (b : opModEqOn W v w) : opModEqOn W u w :=
  fun n p h => (a n p h).trans (b n p h)

private lemma flipEq {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (a : opModEqOn W u v) : opModEqOn W v u :=
  fun n p h => (a n p h).symm

private lemma cutSheaf {V W V' W' : Set F1PhasePt} {φ : F1PhasePt → F1PhasePt}
    {A : F1ZSym → F1ZSym} (h : f1IsSheafLocalOpMap V W A φ) (sv : V' ⊆ V) (sw : W' ⊆ W) :
    f1IsSheafLocalOpMap V' W' A φ :=
  fun X Y ox cx sx oy cy sy => h X Y ox cx (sx.trans sv) oy cy (sy.trans sw)

-- Read a standard source symbol by the actual inverse quantization.
-- Its return through the forward quantization agrees on the source
-- tube. This avoids asking the inverse phase to map the target tube.
private theorem readSemi
    (alg : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι} {i j : ι}
    {w z : ℂ × ℂ} {Vi Vj : Set H3ModQ} {ai bi aj bj : ℝ}
    {φi φj : F1PhasePt → F1PhasePt} {Ai Aj : F1ZSym → F1ZSym}
    {Fi Gi Fj Gj : OpModSec → OpModSec}
    {Kj : H1ChosenStraighteningPhaseInverseV1 Vj aj bj φj}
    (J : H1ChosenStraighteningOperatorInverseV1 Kj Aj)
    (obj : IsIndependentOperatorObjectV2 Λ O) (ho : OpIsLocallyStandardModuleAtV2 O 0)
    (ci : H1ChosenStraighteningV1 O 0 i w Vi ai bi φi Ai Fi Gi)
    (cj : H1ChosenStraighteningV1 O 0 j z Vj aj bj φj Aj Fj Gj)
    {Z X : Set H3ModQ} {a b s r : ℝ} {Ui Uj : Set F1PhasePt}
    (oz : IsOpen Z) (sz : Z ⊆ Vi) (ha : 0 < a) (la : a ≤ ai) (hb : 0 < b) (lb : b ≤ bi)
    (ox : IsOpen X) (sx : X ⊆ Vj) (hs : 0 < s) (ls : s ≤ aj) (hr : 0 < r) (lr : r ≤ bj)
    (pair : OpModOvPair O 0 i j (h1SymbolCone X) (h1SymbolCone Z))
    (li : OpModDomLiftsInto O 0 i Ui (h1SymbolCone Z))
    (lj : OpModDomLiftsInto O 0 j Uj (h1SymbolCone X))
    (old : Ui ⊆ O.OOp i j)
    (map : MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) Ui Uj)
    (mi : MapsTo φi (h3Tube Z a b) Ui) (mj : MapsTo φj (h3Tube X s r) Uj)
    (sub : Uj ⊆ Kj.U) (back : MapsTo Kj.inv Uj (h3Tube X s r)) :
    let ψ := fun P => Ai (O.phiOp i j (J.inv P))
    let B := fun v => Fi (O.tauMod 0 i j (Gj v))
    let Φ := fun x => Kj.inv (f1ContactSymplect (O.phiY i j) (O.cY i j) (φi x))
    h4IsOpModSemiOn (h3Tube X s r) (h1SymbolCone X) (h1SymbolCone Z)
      h4GermStdModAct h4GermStdModAct ψ B ∧
    f1IsSheafLocalOpMap (h3Tube X s r) (h3Tube Z a b) ψ Φ := by
  intro ψ B Φ
  let WX := h1SymbolCone X
  let WZ := h1SymbolCone Z
  let TX := h3Tube X s r
  let TZ := h3Tube Z a b
  have ix := cj.2.2.2.2.2.2.2.2.2.2.2.2 X ox sx
  have iz := ci.2.2.2.2.2.2.2.2.2.2.2.2 Z oz sz
  rw [gaCone ho cj sx] at ix
  rw [gaCone ho ci sz] at iz
  have desc := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨te,tadd,tsmul,ta⟩ := desc.1 i j WX WZ pair
  have oe := desc.2.2.1 i j Uj Ui WX WZ pair lj li old map
  have tz := tubeMono sz la lb
  have tx := tubeMono sx ls lr
  have otx := h3Tube_open ox s r
  have ctx := h3Tube_conic X s r
  have otz := h3Tube_open oz a b
  have ctz := h3Tube_conic Z a b
  have hj := cutSheaf J.backward tx sub
  have hij := cutSheaf (obj.2.1 i j) lj.2.2.1 old
  have hi := cutSheaf ci.2.2.2.2.2.2.2.2.2.2.2.1 li.2.2.1 tz
  have merge := alg.2.2.2.2.1
  have hmid := merge TX Uj Ui _ _ _ _ lj.1 lj.2.1 (Kj.analytic.continuousOn.mono sub)
    (fun p hp => Kj.homogeneous p (sub hp)) map hj hij
  have hfull := merge TX Ui TZ _ _
    (fun y => Kj.inv (f1ContactSymplect (O.phiY i j) (O.cY i j) y)) φi li.1 li.2.1
    ((Kj.analytic.continuousOn.mono sub).comp ((phaseContinuous obj i j).mono old) map)
    (fun p hp c hn => by
      rw [phaseScale _ _ _ _ hn,Kj.homogeneous _ (sub (map hp)) c hn]) mi hmid hi
  have gx d v (h : opModIsAnalytic d WX v) := (ix.2.2.2.1 d v h).2
  have fz d v (h : opModIsAnalytic d WZ v) := (iz.2.2.2.1 d v h).1
  have tl d v (h : opModIsAnalytic d WX v) := ta d _ (gx d v h)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,hfull⟩
  · intro d p q hp hq e
    exact (iz.1 _ _ _ (tl _ _ hp) (tl _ _ hq)
      (te _ _ _ (gx _ _ hp) (gx _ _ hq) (ix.1 _ _ _ hp hq e).2)).1
  · intro d p q hp hq
    have ep := gx _ _ hp
    have eq := gx _ _ hq
    have e := chain (te _ _ _ (gx _ _ (h4c2_opModIsAnalytic_add hp hq))
      (h4c2_opModIsAnalytic_add ep eq) (ix.2.1 _ _ _ hp hq).2) (tadd d _ _ ep eq)
    exact chain (iz.1 _ _ _ (tl _ _ (h4c2_opModIsAnalytic_add hp hq))
      (h4c2_opModIsAnalytic_add (ta d _ ep) (ta d _ eq)) e).1
      (iz.2.1 d _ _ (ta d _ ep) (ta d _ eq)).1
  · intro d c p hp
    have ep := gx _ _ hp
    have e := chain (te _ _ _ (gx _ _ (h4c2_opModIsAnalytic_smul c hp))
      (h4c2_opModIsAnalytic_smul c ep) (ix.2.2.1 d c _ hp).2) (tsmul d c _ ep)
    exact chain (iz.1 _ _ _ (tl _ _ (h4c2_opModIsAnalytic_smul c hp))
      (h4c2_opModIsAnalytic_smul c (ta d _ ep)) e).1 (iz.2.2.1 d c _ (ta d _ ep)).1
  · intro d v hv
    exact fz _ _ (tl _ _ hv)
  intro n d P v hp hv
  have hjp := ((hj TX Uj otx ctx Subset.rfl lj.1 lj.2.1 Subset.rfl back).2.2.2.2.1 n P hp).1
  have hip := ((hij Uj Ui lj.1 lj.2.1 Subset.rfl li.1 li.2.1 Subset.rfl map).2.2.2.2.1 n _ hjp).1
  have hψ := ((hi Ui TZ li.1 li.2.1 Subset.rfl otz ctz Subset.rfl mi).2.2.2.2.1 n _ hip).1
  have hp' := ((J.forward Uj TX lj.1 lj.2.1 sub otx ctx tx mj).2.2.2.2.1 n _ hjp).1
  have law := alg.2.2.1 TX WX otx ctx (h1SymbolCone_open ox) h1SymbolCone_conic
    (fun _ hx => ⟨hx.2,hx.1,by simpa using hs,by simpa using hr,by simpa using hr⟩)
  have hPv := law.2.1 n d P v hp hv
  have gv := gx _ _ hv
  have gh := ho.2.2.2.2.2.1 j Uj WX n d _ _ lj hjp gv
  have eg := ix.2.2.2.2.2 Uj s r hs ls hr lr lj.1 lj.2.1 lj.2.2.1 mj n d _ _ hjp gv
  have fgv := (ix.2.2.2.1 d _ gv).1
  have ee := alg.1.2.2 X s r WX n d _ _ ox hs hr (h1SymbolCone_open ox)
    (fun _ h => ⟨h.2,h.1⟩) hp' fgv
  have e₁ := chain (chain eg (flipEq ee))
    (law.1 n d _ _ _ _ hp' hp fgv hv (J.right_inv _ otx ctx tx n P hp) (ix.2.2.2.2.1 d v hv).2)
  have e₂ := chain (flipEq (ix.1 _ _ _ (ix.2.2.2.1 _ _ gh).1 hPv e₁).2)
    (ix.2.2.2.2.1 _ _ gh).1
  have e₃ := chain (te _ _ _ (gx _ _ hPv) gh e₂) (oe n d _ _ hjp gv)
  have tg := ta _ _ gv
  have eh := ho.2.2.2.2.2.1 i Ui WZ n d _ _ li hip tg
  have e₄ := (iz.1 _ _ _ (tl _ _ hPv) eh e₃).1
  have e₅ := iz.2.2.2.2.2 Ui a b ha la hb lb li.1 li.2.1 li.2.2.1 mi n d _ _ hip tg
  exact chain (chain e₄ e₅) (flipEq (alg.1.2.2 Z a b WZ n d _ _ oz ha hb
    (h1SymbolCone_open oz) (fun _ h => ⟨h.2,h.1⟩) hψ (fz _ _ tg)))

private lemma firstCoord {a b : Bool} {x z : ℂ} (h : P1Same a x b z) :
    (a ≠ b → x ≠ 0) ∧ p1FactorCoord a b x = z := by
  rcases h with ⟨rfl,rfl⟩|⟨h,n,rfl⟩
  · simp [p1FactorCoord]
  · simp [p1FactorCoord,h,n]

private lemma signedNe {σ τ : P1P1Chart} {q : H3ModQ} (hq : q ∈ angleDomain σ τ) :
    h4P1RootTrans σ τ (q 0,q 1) ≠ 0 := by
  have ne (a : Bool) : h4P1Phase a ≠ 0 := by cases a <;> simp [h4P1Phase,Complex.I_ne_zero]
  have factor (a b : Bool) (t : ℂ) (h : a ≠ b → t ≠ 0) :
      (if a = b then 1 else (h4P1Phase a / h4P1Phase b) * t⁻¹) ≠ 0 := by
    split
    · exact one_ne_zero
    · rename_i e
      exact mul_ne_zero (div_ne_zero (ne _) (ne _)) (inv_ne_zero (h e))
  exact mul_ne_zero (factor _ _ _ hq.1) (factor _ _ _ hq.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
/-- Shrink at the marked pair before imposing the one-way mapping
condition. Use the old module inverse on the matched angles and
compute the mark by applying the inverse frame on the target. -/
theorem S_9_12_generated_module_pair_v1_v1 (alg : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_9_12_generated_module_pair_v1 := by
  intro ι Λ O i j w z Vi Vj ai bi aj bj φi φj Ai Aj Fi Gi Fj Gj Ki Kj J hi hj
    σ τ q₀ χ f Φ ψ B m coeff obj same ci cj gi gj principal
  obtain ⟨_,hW,_,hLaw,_⟩ := obj.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ho : OpIsLocallyStandardModuleAtV2 O 0 := hLaw 0 (mem_of_mem_nhds hW)
  have desc := ho.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨R,hR⟩ := desc.2.1 i j
  have h0 := firstCoord same.1
  have h1 := firstCoord same.2
  have he : χ q₀ = ![z.1,z.2] := by
    funext l
    fin_cases l
    · exact h0.2
    · exact h1.2
  have hd : q₀ ∈ angleDomain σ τ := ⟨h0.1,h1.1⟩
  have hq : χ q₀ ∈ Vj := he.symm ▸ cj.2.2.1
  refine ⟨he,R,?_⟩
  intro BInv Y₀ hy₀ X₀ hx₀
  have hNear : Y₀ ∩ Vi ∩ angleDomain σ τ ∩ χ ⁻¹' (X₀ ∩ Vj) ∈ 𝓝 q₀ :=
    inter_mem (inter_mem (inter_mem hy₀ (ci.1.mem_nhds ci.2.2.1))
      ((angle_open σ τ).mem_nhds hd))
      (((angle_an σ τ) _ hd).continuousAt.preimage_mem_nhds (inter_mem hx₀ (cj.1.mem_nhds hq)))
  obtain ⟨W,sw,ow,qw⟩ := _root_.mem_nhds_iff.mp hNear
  have wi : W ⊆ Vi := fun _ h => (sw h).1.1.2
  have wd : W ⊆ angleDomain σ τ := fun _ h => (sw h).1.2
  have wj : MapsTo χ W Vj := fun _ h => (sw h).2.2
  have li := (tubeImage ho ci Ki ow wi ci.2.2.2.1 le_rfl ci.2.2.2.2.1 le_rfl).1
  have lj := tubeImage ho cj Kj cj.1 Subset.rfl cj.2.2.2.1 le_rfl cj.2.2.2.2.1 le_rfl
  obtain ⟨Y,u,v,oy,cy,qy,yw,hu,lu,hv,lv,mu,mv⟩ :=
    pointedTube obj ci li lj.1 wd wj ow wi q₀ qw
  refine ⟨Y,u,v,?_⟩
  intro X WY WX
  have yi := yw.trans wi
  have yd := yw.trans wd
  have xy : MapsTo χ Y X := fun q h => ⟨q,h,rfl⟩
  have yx : MapsTo (h912OldAngleV1 τ σ) X Y := by
    rintro _ ⟨q,hq,rfl⟩
    change h912OldAngleV1 τ σ (h912OldAngleV1 σ τ q) ∈ Y
    rwa [angle_cancel]
  have xd : X ⊆ angleDomain τ σ := ((angle_maps σ τ).mono_left yd).image_subset
  have xj : X ⊆ Vj := (wj.mono_left yw).image_subset
  have ox : IsOpen X := imageOpen (angle_open τ σ) (angle_an τ σ).continuousOn
    (angle_maps σ τ) (fun q _ => angle_cancel σ τ q) (fun q _ => angle_cancel τ σ q) yd oy
  have cx : IsPreconnected X := cy.image χ ((angle_an σ τ).continuousOn.mono yd)
  have iy := (tubeImage ho ci Ki oy yi hu lu hv lv).1
  have jx := (tubeImage ho cj Kj ox xj cj.2.2.2.1 le_rfl cj.2.2.2.2.1 le_rfl).1
  have ov := coneOverlap obj rfl rfl iy jx yd xy
  have vo := coneOverlap obj rfl rfl jx iy xd yx
  have pair : OpModOvPair O 0 i j WX WY :=
    ⟨h1SymbolCone_open ox,h1SymbolCone_conic,vo.1,h1SymbolCone_open oy,h1SymbolCone_conic,ov⟩
  have rev : OpModOvPair O 0 j i WY WX :=
    ⟨h1SymbolCone_open oy,h1SymbolCone_conic,ov.1,h1SymbolCone_open ox,h1SymbolCone_conic,vo⟩
  have ix := cj.2.2.2.2.2.2.2.2.2.2.2.2 X ox xj
  have iz := ci.2.2.2.2.2.2.2.2.2.2.2.2 Y oy yi
  rw [gaCone ho cj xj] at ix
  rw [gaCone ho ci yi] at iz
  obtain ⟨te,_,_,ta⟩ := desc.1 i j WX WY pair
  obtain ⟨re,_,_,ra,rt,tr⟩ := hR WX WY pair rev
  refine ⟨oy,cy,qy,fun _ h => (sw (yw h)).1.1.1,yi,ox,cx,xy qy,?_,xj,pair,rev,
    hu,lu,hv,lv,mu,fun _ h => lj.2.1 (mv h),?_,?_,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact (sw (yw hq)).2.1
  · intro q hq'
    have hn := gi.1 q (yi hq')
    refine ⟨div_ne_zero (mul_ne_zero (signedNe (yd hq')) (gj.1 _ (xj (xy hq')))) hn,?_⟩
    intro t ht
    have pt := tagCone hq' ht
    have gen := alg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 WX (h1SymbolCone_open ox) h1SymbolCone_conic
    have ag := (ix.2.2.2.1 0 _ gen).2
    have atg := ta 0 _ ag
    have et := principal WX WY pair _ ag _ pt
    have ea := gj.2 X ox xj _ gen _ (ov.2 _ pt)
    have eb := gi.2 Y oy yi _ (iz.2.2.2.1 0 _ atg).1 _ pt
    have ec := (iz.2.2.2.2.1 0 _ atg).1 0 _ pt
    have e : hi q * opModPrincipal 0 (B opModGen0) (q 0,q 1) t =
        h4P1RootTrans σ τ (q 0,q 1) * hj (χ q) := by
      rw [← show hi ![q 0,q 1] = hi q from congrArg hi (angle_eta q)]
      refine eb.symm.trans (ec.trans (et.trans ?_))
      exact congrArg (fun c => h4P1RootTrans σ τ (q 0,q 1) * c)
        (ea.trans (mul_one (hj (χ q))))
    exact (eq_div_iff hn).mpr ((mul_comm _ _).trans e)
  · intro d p hp
    have gp := (iz.2.2.2.1 d _ hp).2
    have rp := ra d _ gp
    have fp := (ix.2.2.2.1 d _ rp).1
    have eq := chain (te d _ _ (ix.2.2.2.1 d _ fp).2 rp
      (ix.2.2.2.2.1 d _ rp).1) (tr d _ gp)
    exact ⟨ra d p hp,tr d p hp,fp,chain (iz.1 d _ _ (ta d _ (ix.2.2.2.1 d _ fp).2)
      gp eq).1 (iz.2.2.2.2.1 d p hp).2⟩
  · intro d p hp
    have gp := (ix.2.2.2.1 d _ hp).2
    have tp := ta d _ gp
    have fp := (iz.2.2.2.1 d _ tp).1
    have eq := chain (re d _ _ (iz.2.2.2.1 d _ fp).2 tp
      (iz.2.2.2.2.1 d _ tp).1) (rt d _ gp)
    exact ⟨fp,chain (ix.1 d _ _ (ra d _ (iz.2.2.2.1 d _ fp).2)
      gp eq).1 (ix.2.2.2.2.1 d p hp).2⟩
  intro s r hs ls hr lr
  let Uj := φj '' h3Tube X s r
  obtain ⟨js,jsu,bk⟩ := tubeImage ho cj Kj ox xj hs ls hr lr
  constructor
  · intro q hq'
    obtain ⟨Z,a,b,oz,_,qz,zy,ha,_,hb,_,_,mz⟩ := pointedTube obj ci iy js yd xy oy yi q hq'
    exact ⟨Z,min a u,min b v,oz,qz,zy,lt_min ha hu,min_le_right _ _,lt_min hb hv,min_le_right _ _,
      fun _ h => bk (mz (tubeMono Subset.rfl (min_le_left _ _) (min_le_left _ _) h))⟩
  intro Z a b oz zy ha la hb lb maps
  let Ui := φi '' h3Tube Z a b
  have small := tubeMono zy la lb
  have sub : Ui ⊆ O.OOp i j := (mu.mono_left small).image_subset
  have ij : MapsTo f Ui Uj := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨Φ x,maps hx,Kj.right_inv _ (lj.2.1 (mv (small hx)))⟩
  obtain ⟨ic,isu,_⟩ := tubeImage ho ci Ki oz (zy.trans yi) ha (la.trans lu) hb (lb.trans lv)
  have pz : OpModOvPair O 0 i j WX (h1SymbolCone Z) :=
    ⟨pair.1,pair.2.1,vo.1,h1SymbolCone_open oz,h1SymbolCone_conic,
      fun _ h => ov.1 ⟨zy h.1,h.2⟩,fun _ h => ov.2 _ ⟨zy h.1,h.2⟩⟩
  have out := readSemi alg J obj ho ci cj oz (zy.trans yi) ha (la.trans lu) hb (lb.trans lv)
    ox xj hs ls hr lr pz ic js sub ij (mapsTo_image _ _) (mapsTo_image _ _) jsu bk
  exact ⟨out.1,Uj,Ui,js,ic,sub,ij,isu,jsu,rfl,rfl,out.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
