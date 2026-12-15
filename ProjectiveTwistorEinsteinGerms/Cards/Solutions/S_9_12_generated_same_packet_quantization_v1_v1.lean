module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_same_packet_quantization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_joint_order_zero_adjoint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_sheaf_triples_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_sheaf_inverses_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped BigOperators

private lemma h4c1_phaseToContact_conic {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4c1_symplect_conic (phi : P9Pt → P9Pt) (c : P9Pt → ℂ)
    {q : F1PhasePt} {lam : ℂ} (hlam : lam ≠ 0) :
    f1ContactSymplect phi c (q.1, lam • q.2) =
      ((f1ContactSymplect phi c q).1, lam • (f1ContactSymplect phi c q).2) := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_conic hlam]
  ext i
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [f1ContactToPhase] <;> ring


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


private lemma h4c1_symplect_continuousOn {U : Set F1PhasePt} {V : Set P9Pt}
    {phi : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hU : U ⊆ f1ConicSector) (hMap : Set.MapsTo f1PhaseToContact U V)
    (hphi : ContinuousOn phi V) (hc : ContinuousOn c V)
    (hcnz : ∀ y ∈ V, c y ≠ 0) :
    ContinuousOn (f1ContactSymplect phi c) U := by
  have hP : ContinuousOn f1PhaseToContact U := h4c1_phaseToContact_continuousOn.mono hU
  have hPhiU : ContinuousOn (fun q => phi (f1PhaseToContact q)) U := hphi.comp hP hMap
  have hcU : ContinuousOn (fun q => (c (f1PhaseToContact q))⁻¹ * q.2 0) U :=
    ((hc.comp hP hMap).inv₀ fun q hq => hcnz _ (hMap hq)).mul
      ((continuous_apply 0).comp continuous_snd).continuousOn
  refine ContinuousOn.prodMk ?_ ?_
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact ((continuous_apply (0 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (1 : Fin 5)).comp_continuousOn hPhiU)
    · exact ((continuous_apply (4 : Fin 5)).comp_continuousOn hPhiU)
  · rw [continuousOn_pi]; intro i; fin_cases i
    · exact hcU
    · exact hcU.mul ((continuous_apply (2 : Fin 5)).comp_continuousOn hPhiU)
    · exact hcU.mul ((continuous_apply (3 : Fin 5)).comp_continuousOn hPhiU)

private lemma h4s_f1ZIsAnalytic_zero {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) (m : ℤ) :
    f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOU, hCU,
   fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
   fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private lemma h4s_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q :=
  ⟨fun d hd q hq => (hEq d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1,
   fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
       (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, fun w hw => hEq (m - r) w hw⟩),
     fun q hq c hc => by
       have h1 := (hP.2.2.2.1 r).2 q hq c hc
       simp only [f1Piece, f1ToDrop] at h1 ⊢
       rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]; exact h1⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
     exact ⟨M, A, hM, hA, fun r q hq => by
       simpa only [f1ToDrop, ← hEq (m - r) q (hKU hq)] using hG r q hq⟩⟩

private lemma edge_maps_to_from_symbol_action
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : ℝ} {Ω : Set E}
    {X Y : Set F1PhasePt} {r : F1ZSym → F1ZSym} {phi : ℂ → E → ℤ → F1ZSym → F1ZSym}
    {B : ℂ → E → F1ZSym} {Ecl : ℂ → E → (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {A : F1PhasePt → F1PhasePt} {μ : E}
    (h : f4IsEdgeTransportMap R Ω X Y r phi B Ecl)
    (h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R) (hμ : μ ∈ Ω)
    (hXo : IsOpen X) (hXc : f1IsConic X)
    (hA : ∀ q ∈ Y, ∀ f : F1PhasePt → ℂ, Ecl 1 μ f q = f (A q)) : MapsTo A Y X := by
  classical
  intro q hq
  by_contra hn
  let P : F1ZSym := fun _ y p => if (y, p) = A q then 1 else 0
  have hEq : f1ZEqOn X P f1ZZero := by
    intro d w hw
    have hne : w ≠ A q := fun he => hn (he ▸ hw)
    simp [P, f1ZZero, hne]
  have h0 := h4s_f1ZIsAnalytic_zero hXo hXc 0
  have hP := h4s_f1ZIsAnalytic_congr h0 (fun d w hw => (hEq d w hw).symm)
  have hLoc := h.2.2 1 μ h1 hμ
  have hOne := hLoc.2.2.2.2.2.2.1 0 P hP q hq
  have hZero := hLoc.2.2.2.2.2.2.1 0 f1ZZero h0 q hq
  rw [hA q hq] at hOne hZero
  simp [P, f1Principal] at hOne
  change phi 1 μ 0 f1ZZero 0 q.1 q.2 = 0 at hZero
  have he := hLoc.1 0 P f1ZZero hEq 0 q hq
  rw [hOne, hZero] at he
  exact one_ne_zero he

private lemma stored_actual_phase_continuous {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
    (hNorm : IsLaunchAnalyticNormalization P a W B)
    {p : GenerationParam k} (hp : p ∈ B.nearby) {u : ℂ} (hu : u ∈ Metric.closedBall 0 B.Tc)
    (i j : K5Chart) {O : Set F1PhasePt} (hSec : O ⊆ f1ConicSector)
    (hActual : MapsTo f1PhaseToContact O ((B.ray p u).2.1 i j)) :
    ContinuousOn (f1ContactSymplect (storedPoint (B.Y p u) i j) (B.Y p u (.multiplier i j false))) O := by
  have hGeom : IsStoredRayGeometry B.D (B.Y p u) (B.ray p u) :=
    (hNorm.2.2.2.2.2.2.2.2 p hp u hu).2.2.2.2.1
  have hAnalytic := hNorm.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCore⟩ := hNorm.2.1
  rcases hRay : B.ray p u with ⟨D, I, X, α, c, Q, G, h, S, Y, T⟩
  rw [hRay] at hGeom hActual
  obtain ⟨_, hPointCore, _, hMulCore, _, _, _, _, _, hEq⟩ := hGeom
  have hPointCont : ContinuousOn (storedPoint (B.Y p u) i j) (I i j) := by
    rw [continuousOn_pi]
    intro r z hz
    have ha := hAnalytic (.contact i j r) (p, u, z)
      ⟨hp, hu, (hCore (.contact i j r)).2.2.1 ((hPointCore i j r hz).1)⟩
    exact (ha.comp (f := fun w : P9Pt => (p, u, w))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
  have hMulCont : ContinuousOn (B.Y p u (.multiplier i j false)) (I i j) := by
    intro z hz
    have ha := hAnalytic (.multiplier i j false) (p, u, z)
      ⟨hp, hu, (hCore (.multiplier i j false)).2.2.1 (hMulCore i j false hz)⟩
    exact (ha.comp (f := fun w : P9Pt => (p, u, w))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
  exact h4c1_symplect_continuousOn hSec hActual hPointCont hMulCont
    (fun z hz => left_ne_zero_of_mul (by rw [(hEq i j z hz).2.2.1]; exact one_ne_zero))

-- Compact estimates survive replacing the oriented representative by the
-- chosen sheaf operator. The passive parameters here are ordered as (ε,p).
private theorem gen912_f4_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A B : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) (hEq : ∀ p ∈ Ω, f1ZEqOn U (A p) (B p)) :
    f4FamilyIsAnalytic m Ω U B := by
  rcases hA with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩

private theorem gen912_f4_at_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private theorem gen912_parent
    (hPull : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Set E} {R : ℝ} {U V : Set F1PhasePt}
    {φ₀ : F1ZSym → F1ZSym} {φ : ℂ → E → ℤ → F1ZSym → F1ZSym}
    {b : ℂ → E → F1ZSym} {A : ℂ → E → (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    {op : E → F1ZSym → F1ZSym}
    (hOne : (1 : ℂ) ∈ Metric.ball 0 R)
    (hTr : f4IsEdgeTransportMap R M U V φ₀ φ b A)
    (hEq : ∀ μ ∈ M, ∀ m Q, f1ZIsAnalytic m U Q → f1ZEqOn V (op μ Q) (φ 1 μ m Q))
    (m : ℤ) (F : E → F1ZSym) (hF : f4FamilyIsAnalytic m M U F) :
    f4FamilyIsAnalytic m M V (fun μ => op μ (F μ)) := by
  let W := Metric.ball (0 : ℂ) R ×ˢ M
  have hW : IsOpen W := Metric.isOpen_ball.prod hF.1.1
  have hUp := hPull.1 Prod.snd W M U m F hW (fun _ _ => analyticAt_snd) (fun _ hx => hx.2) hF
  have hFwd := hTr.1 m _ hUp
  have hDown := hPull.1 (fun μ : E => ((1 : ℂ), μ)) M W V m _ hF.1.1
    (fun _ _ => analyticAt_const.prod analyticAt_id) (fun _ hμ => ⟨hOne, hμ⟩) hFwd
  exact gen912_f4_congr hDown fun μ hμ d q hq =>
    (hEq μ hμ m (F μ) (gen912_f4_at_param hF hμ) d q hq).symm

-- Recover the triple and inverse domains directly from the supplied
-- transport. In particular we never select a new system of edges.
theorem S_9_12_generated_same_packet_quantization_v1_v1
    (hPull : T_9_12_coordinate_to_family_transport_v1)
    (hPhase : T_9_7_stored_phase_cocycle_v1)
    (hAdj : T_f_8_joint_order_zero_adjoint_v1)
    (hTriples : T_9_7_stored_sheaf_triples_v1)
    (hInverse : T_9_7_stored_sheaf_inverses_v1) :
    T_9_12_generated_same_packet_quantization_v1 := by
  intro k P a u v B D ha hNorm hTc hSpec Ω E M tube U A Φ Ψ H b φ G C O O3 O4 op
  obtain ⟨_, _, hΩB, _, _, _, hFam, hAnalytic, hActual, _, _, hLoc, hEq, _⟩ := hSpec
  let T := Metric.ball (0 : ℂ) v.Rs
  let W := u.W
  let Rs := v.Rs
  let Re := v.Re
  have hRs : 1 < Rs := v.s_lt
  have hRe : 1 < Re := v.e_lt
  have hR : Rs * Re < B.Tc := by rw [hTc]; exact v.prod_lt
  let isFwd := v.isFwd
  let O_par := D.O_par
  let O3_par := D.O3_par
  let A0 := fun i j : K5Chart => f1ContactSymplect (k5Transition i j) (k5Multiplier i j)
  let E0 := fun (i j : K5Chart) (f : F1PhasePt → ℂ) q => f (A0 i j q)
  let A1 := fun (i j : K5Chart) (μ : E) => A i j μ.2 μ.1
  let Ecl := fun (i j : K5Chart) s (μ : E) => f4OrientedClassicalAction isFwd E0
    (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
  have hAct : ∀ i j, ∀ μ ∈ M, ∀ q ∈ O_par i j, ∀ f : F1PhasePt → ℂ,
      Ecl i j 1 μ f q = f (A1 i j μ q) := by
    intro i j μ hμ q hq f
    simpa only [Ecl, A1, one_mul] using (hActual i j 1 hAnalytic.1 μ hμ q hq).2.2 f
  have hAtlas := hFam.2.2.2.2.1
  have hSec := hFam.2.2.2.2.2.1
  have hOpen := hFam.2.2.2.2.2.2.1
  have hPar (i j : K5Chart) : O i j ⊆ O_par i j := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub⟩ := hOpen i j
    exact hSub
  have hO3 (i j l : K5Chart) : O3 i j l ⊆ O_par i j := (hAtlas.2.2.1 i j l).2.2.1.trans (hPar i j)
  have hO4 (i j l m : K5Chart) : O4 i j l m ⊆ O_par i j := (hAtlas.2.2.2.1 i j l m).2.2.1.trans (hO3 i j l)
  have hAmp (μ : E) (hμ : μ ∈ M) : μ.1 ∈ Metric.closedBall 0 B.Tc := by
    have hRe' : Re ≤ B.Tc := le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_left (zero_lt_one.trans hRe).le hRs.le) hR)
    exact Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hRe') hμ.1
  have hOne : (1 : ℂ) ∈ T := hAnalytic.1
  have hDes := hAnalytic.2
  refine ⟨hAmp,hPar,?_,?_,?_⟩
  · intro i j m F hF
    refine gen912_parent hPull hOne (hDes.2.2.1 i j) ?_ m F hF
    intro μ hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ho, hc, _, _⟩ := hFam.2.2.2.2.2.2.1 i j
    refine hEq i j μ hm (U j) (D.O_par i j) hF.1.2.1 hF.1.2.2.1 (Subset.refl _)
      ho hc (Subset.refl _) ?_
    intro q hq
    have hq' := (hActual i j 1 hOne μ hm q hq).2.1
    rw [one_mul] at hq'
    exact hq'
  · intro i j l
    have hC := (hDes.2.2.2.2.2.2.2.2.2.1 i j l).1
    have h1 := hPull.1 (fun μ : E => ((1 : ℂ), μ)) M (T ×ˢ M) (D.O3 i j l) 0 _
      hDes.2.1 (fun _ _ => analyticAt_const.prod analyticAt_id) (fun _ hm => ⟨hOne, hm⟩) hC
    exact ⟨h1, hAdj _ _ _ h1⟩
  have hRayMap (i j : K5Chart) (μ : E) (hμ : μ ∈ M) :
      MapsTo f1PhaseToContact (O_par i j) ((B.ray μ.2 μ.1).2.1 i j) := by
    intro q hq
    simpa only [one_mul] using (hActual i j 1 hAnalytic.1 μ hμ q hq).1
  have hPairData : ∀ i j, ∀ μ ∈ M, MapsTo (A1 i j μ) (O i j) (U j) ∧
      ContinuousOn (A1 i j μ) (O i j) ∧ ∀ q ∈ O i j, ∀ c : ℂ, c ≠ 0 →
        A1 i j μ (q.1, c • q.2) = ((A1 i j μ q).1, c • (A1 i j μ q).2) := by
    intro i j μ hμ
    refine ⟨?_, ?_, fun q _ c hc => h4c1_symplect_conic _ _ hc⟩
    · intro q hq
      simpa only [A1, one_mul] using (hActual i j 1 hAnalytic.1 μ hμ q (hPar i j hq)).2.1
    · exact stored_actual_phase_continuous P a W B hNorm (hΩB hμ.2) (hAmp μ hμ) i j
        ((hAtlas.2.1 i j).2.2.trans (hSec i)) (fun q hq => hRayMap i j μ hμ (hPar i j hq))
  have hTripleData : ∀ i j l, ∀ μ ∈ M, MapsTo (A1 i j μ) (O3 i j l) (O j l) ∧
      ∀ q ∈ O3 i j l, A1 j l μ (A1 i j μ q) = A1 i l μ q := by
    intro i j l μ hμ
    have ho := hAtlas.2.1 j l
    have hOpMap := edge_maps_to_from_symbol_action (hAnalytic.2.2.2.2.2.2.1 i j l)
      hAnalytic.1 hμ ho.1 ho.2.1
      (fun q hq f => hAct i j μ hμ q ((hFam.2.2.2.2.2.2.2.1 i j l).2.2.1 hq) f)
    have hmap : MapsTo (A1 i j μ) (O3 i j l) (O j l) :=
      fun q hq => hOpMap ((hFam.2.2.2.2.2.2.2.1 i j l).2.2.2.2 hq)
    have hC := (hPhase P a W B ha hNorm μ.2 (hΩB hμ.2) μ.1 (hAmp μ hμ)).2.2
    refine ⟨hmap, fun q hq => ?_⟩
    have hqO := (hAtlas.2.2.1 i j l).2.2.1 hq
    have hwO := hmap hq
    exact (hC i j l q ⟨hSec i ((hAtlas.2.1 i j).2.2 hqO), hRayMap i j μ hμ (hPar i j hqO)⟩
      ⟨hSec j ((hAtlas.2.1 j l).2.2 hwO), hRayMap j l μ hμ (hPar j l hwO)⟩).2
  have hQuadData : ∀ i j l m, ∀ μ ∈ M, MapsTo (A1 i j μ) (O4 i j l m) (O3 j l m) := by
    intro i j l m μ hμ
    have ho := hAtlas.2.2.1 j l m
    exact edge_maps_to_from_symbol_action (hAnalytic.2.2.2.2.2.2.2.2.1 i j l m)
      hAnalytic.1 hμ ho.1 ho.2.1 (fun q hq f => hAct i j μ hμ q (hO4 i j l m hq) f)
  have hTr := hTriples K5Chart E Rs M U O_par O O3_par O3 O4 h5K5RefOp E0 _ _ _ Ecl A1 op
    hAnalytic.2 hAtlas hSec hPar hPairData hTripleData hQuadData hLoc hEq
  intro μ hμ
  refine ⟨(hTr μ hμ).1, (hTr μ hμ).2, ?_⟩
  intro i j
  let D := O_par j i
  let V := O i j
  have hDsub (a b : K5Chart) : O_par a b ⊆ U a := by
    obtain ⟨_, _, hBig, _, _, _, _, _, _, _, hMid, _, _, hTgt, _, _, hParT, _⟩ := hOpen a b
    exact hParT.trans (hTgt.trans (hMid.trans hBig))
  have hDo : IsOpen D := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ho, _, _, _⟩ := hOpen j i
    exact ho
  have hDc : f1IsConic D := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc, _, _⟩ := hOpen j i
    exact hc
  have hVo := (hAtlas.2.1 i j).1
  have hVc := (hAtlas.2.1 i j).2.1
  have hMapD : MapsTo (A1 j i μ) D (U i) := by
    intro q hq
    simpa only [A1, one_mul] using (hActual j i 1 hAnalytic.1 μ hμ q hq).2.1
  have hMapV : MapsTo (A1 i j μ) V D :=
    edge_maps_to_from_symbol_action (hAnalytic.2.2.2.2.2.1 i j) hAnalytic.1 hμ hDo hDc
      (fun q hq f => hAct i j μ hμ q (hPar i j hq) f)
  have hCont : ContinuousOn (A1 j i μ) D :=
    stored_actual_phase_continuous P a W B hNorm (hΩB hμ.2) (hAmp μ hμ) j i
      ((hDsub j i).trans (hSec j)) (hRayMap j i μ hμ)
  have hAInv : ∀ q ∈ V, A1 j i μ (A1 i j μ q) = q := by
    intro q hq
    have hC := (hPhase P a W B ha hNorm μ.2 (hΩB hμ.2) μ.1 (hAmp μ hμ)).2.1
    exact (hC i j q ⟨hSec i ((hAtlas.2.1 i j).2.2 hq), hRayMap i j μ hμ (hPar i j hq)⟩).2.1
  have hLocV : f1IsSheafLocalOpMap D V (op i j μ) (A1 i j μ) := by
    intro X Y hXo hXc hX hYo hYc hY hM
    exact hLoc i j μ hμ X Y hXo hXc (hX.trans (hDsub j i)) hYo hYc (hY.trans (hPar i j)) hM
  let run (a b : K5Chart) := f4OrientedOverlapMap isFwd h5K5RefOp
    (fun u v s => f1OfDrop 1 (f1SkewLift (H u v s μ)))
    (fun u v s => Φ u v s μ) (fun u v s => Ψ u v s μ) a b 1
  exact hInverse (U i) D V (op j i μ) (op i j μ) (A1 j i μ) (A1 i j μ) (run j i) (run i j)
    (hAtlas.1 i).1 (hAtlas.1 i).2 (hSec i) hDo hDc hVo hVc (hAtlas.2.1 i j).2.2
    hCont (fun q _ c hc => h4c1_symplect_conic _ _ hc) hMapD hMapV hAInv
    (hLoc j i μ hμ) hLocV
    (fun m Q hQ => hEq j i μ hμ (U i) D (hAtlas.1 i).1 (hAtlas.1 i).2 Subset.rfl hDo hDc Subset.rfl hMapD m Q hQ)
    (fun m Q hQ => hEq i j μ hμ D V hDo hDc (hDsub j i) hVo hVc (hPar i j) hMapV m Q hQ)
    (fun m Q hQ => hAnalytic.2.2.2.2.2.2.2.2.2.1 i j m 1 μ Q hAnalytic.1 hμ hQ)

end ProjectiveTwistorEinsteinGerms.Cards

end
