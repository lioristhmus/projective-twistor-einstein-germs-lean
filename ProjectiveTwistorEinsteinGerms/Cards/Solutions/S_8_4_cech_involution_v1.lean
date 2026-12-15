module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_cech_involution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix ComplexConjugate

private theorem cechChartDomain_mono {δ' ρ' δ ρ : ℝ} (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) :
    cechChartDomain δ' ρ' ⊆ cechChartDomain δ ρ := fun _ hp =>
  ⟨lt_of_lt_of_le hp.1 hδ, lt_of_lt_of_le hp.2 hρ⟩

private theorem cechOverlapDomain_mono {δ' ρ' δ ρ : ℝ} (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) :
    cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ := fun _ hp =>
  ⟨cechChartDomain_mono hδ hρ hp.1, hp.2.1, cechChartDomain_mono hδ hρ hp.2.2⟩

private theorem isCechRep_mono {δ ρ δ' ρ' : ℝ} {F : CechPt → ℂ}
    (hF : IsCechRep δ ρ F) (hδ' : 0 < δ') (hρ' : 1 < ρ') (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) :
    IsCechRep δ' ρ' F :=
  ⟨hδ', hρ', hF.2.2.mono (cechOverlapDomain_mono hδ hρ)⟩

private theorem cechCohomologous_refl (m : ℤ) {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F : CechPt → ℂ}
    (hδ₁ : 0 < δ₁) (hρ₁ : 1 < ρ₁) (hδ₂ : 0 < δ₂) (hρ₂ : 1 < ρ₂) :
    CechCohomologous m δ₁ ρ₁ F δ₂ ρ₂ F := by
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, lt_min hδ₁ hδ₂, lt_min hρ₁ hρ₂,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
  intro p _
  simp [cechDiff]

private theorem cechCohomologous_symm {m : ℤ} {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F₁ F₂ : CechPt → ℂ}
    (h : CechCohomologous m δ₁ ρ₁ F₁ δ₂ ρ₂ F₂) :
    CechCohomologous m δ₂ ρ₂ F₂ δ₁ ρ₁ F₁ := by
  rcases h with ⟨δ, ρ, hδ, hρ, hδ1, hδ2, hρ1, hρ2, aN, aS, haN, haS, heq⟩
  refine ⟨δ, ρ, hδ, hρ, hδ2, hδ1, hρ2, hρ1, -aN, -aS, haN.neg, haS.neg, ?_⟩
  intro p hp
  have h1 := heq p hp
  simp only [cechDiff, Pi.neg_apply] at h1 ⊢
  rw [← neg_sub (F₁ p) (F₂ p), h1, neg_sub, mul_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg]

private theorem cechCohomologous_trans {m : ℤ} {δ₁ ρ₁ δ₂ ρ₂ δ₃ ρ₃ : ℝ} {F₁ F₂ F₃ : CechPt → ℂ}
    (h12 : CechCohomologous m δ₁ ρ₁ F₁ δ₂ ρ₂ F₂)
    (h23 : CechCohomologous m δ₂ ρ₂ F₂ δ₃ ρ₃ F₃) :
    CechCohomologous m δ₁ ρ₁ F₁ δ₃ ρ₃ F₃ := by
  rcases h12 with ⟨δa, ρa, hδa, hρa, hδa1, _, hρa1, _, aN, aS, haN, haS, heqa⟩
  rcases h23 with ⟨δb, ρb, hδb, hρb, _, hδb3, _, hρb3, bN, bS, hbN, hbS, heqb⟩
  let δ := min δa δb
  let ρ := min ρa ρb
  have hδ : 0 < δ := lt_min hδa hδb
  have hρ : 1 < ρ := lt_min hρa hρb
  have hδL : δ ≤ δa := min_le_left _ _
  have hδR : δ ≤ δb := min_le_right _ _
  have hρL : ρ ≤ ρa := min_le_left _ _
  have hρR : ρ ≤ ρb := min_le_right _ _
  refine ⟨δ, ρ, hδ, hρ, hδL.trans hδa1, hδR.trans hδb3, hρL.trans hρa1, hρR.trans hρb3,
    aN + bN, aS + bS,
    (haN.mono (cechChartDomain_mono hδL hρL)).add (hbN.mono (cechChartDomain_mono hδR hρR)),
    (haS.mono (cechChartDomain_mono hδL hρL)).add (hbS.mono (cechChartDomain_mono hδR hρR)), ?_⟩
  intro p hp
  have h1 := heqa p (cechOverlapDomain_mono hδL hρL hp)
  have h2 := heqb p (cechOverlapDomain_mono hδR hρR hp)
  simp only [cechDiff, Pi.add_apply] at h1 h2 ⊢
  rw [← sub_add_sub_cancel (F₁ p) (F₂ p) (F₃ p), h1, h2, mul_add,
    sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  exact add_add_add_comm _ _ _ _

private theorem originalInputEquiv_refl (a : OriginalInputRep) (ha : IsOriginalInput a) :
    OriginalInputEquiv a a :=
  ⟨cechCohomologous_refl 2 ha.1.1 ha.1.2.1 ha.1.1 ha.1.2.1,
   cechCohomologous_refl (-6) ha.2.1 ha.2.2.1 ha.2.1 ha.2.2.1⟩

private theorem originalInputEquiv_symm (a b : OriginalInputRep) (h : OriginalInputEquiv a b) :
    OriginalInputEquiv b a :=
  ⟨cechCohomologous_symm h.1, cechCohomologous_symm h.2⟩

private theorem originalInputEquiv_trans (a b c : OriginalInputRep)
    (hab : OriginalInputEquiv a b) (hbc : OriginalInputEquiv b c) :
    OriginalInputEquiv a c :=
  ⟨cechCohomologous_trans hab.1 hbc.1, cechCohomologous_trans hab.2 hbc.2⟩

private theorem exists_common_encoded_radii
    (hFactPlus : ∀ Up : (r : ℕ) → Spinor.FreePlus ℂ r,
      ResidueFactorialPlus Up ↔ ResidueFactorialMinus (fun r => recordConjMinus r (Up r)))
    (hFactMinus : ∀ Um : (r : ℕ) → Spinor.FreeMinus ℂ r,
      ResidueFactorialMinus Um ↔ ResidueFactorialPlus (fun r => recordConjPlus r (Um r)))
    (hRes : T_3_1_residue_correspondence)
    (Up : (r : ℕ) → Spinor.FreePlus ℂ r)
    (Um : (r : ℕ) → Spinor.FreeMinus ℂ r)
    (hUp : ResidueFactorialPlus Up) (hUm : ResidueFactorialMinus Um) :
    ∃ δ ρ : ℝ,
      IsOriginalInput ((δ, ρ, residueEncoderPlus Up), (δ, ρ, residueEncoderMinus Um)) ∧
      IsOriginalInput
        ((δ, ρ, residueEncoderPlus (fun r => recordConjPlus r (Um r))),
         (δ, ρ, residueEncoderMinus (fun r => recordConjMinus r (Up r)))) := by
  obtain ⟨δ1, ρ1, h1, _⟩ := hRes.1.2.2 Up hUp
  obtain ⟨δ2, ρ2, h2, _⟩ := hRes.2.2.2 Um hUm
  obtain ⟨δ3, ρ3, h3, _⟩ := hRes.1.2.2
    (fun r => recordConjPlus r (Um r)) ((hFactMinus Um).mp hUm)
  obtain ⟨δ4, ρ4, h4, _⟩ := hRes.2.2.2
    (fun r => recordConjMinus r (Up r)) ((hFactPlus Up).mp hUp)
  let δ := min (min δ1 δ2) (min δ3 δ4)
  let ρ := min (min ρ1 ρ2) (min ρ3 ρ4)
  have hδ : 0 < δ := lt_min (lt_min h1.1 h2.1) (lt_min h3.1 h4.1)
  have hρ : 1 < ρ := lt_min (lt_min h1.2.1 h2.2.1) (lt_min h3.2.1 h4.2.1)
  refine ⟨δ, ρ,
    ⟨isCechRep_mono h1 hδ hρ ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_left _ _)),
     isCechRep_mono h2 hδ hρ ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_left _ _).trans (min_le_right _ _))⟩,
    ⟨isCechRep_mono h3 hδ hρ ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _)),
     isCechRep_mono h4 hδ hρ ((min_le_right _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))⟩⟩

private theorem isInputConj_total
    (hEquiv : T_8_4_record_reality_equiv)
    (hRes : T_3_1_residue_correspondence)
    (a : OriginalInputRep) (ha : IsOriginalInput a) :
    ∃ b : OriginalInputRep, IsInputConj a b := by
  rcases hEquiv with ⟨_, _, _, _, hFactPlus, hFactMinus, _, _, _, _⟩
  obtain ⟨Up, hUp, δ1', ρ1', hδ1', hρ1', hδ1le, hρ1le, aN1, aS1, haN1, haS1, hsum1⟩ :=
    hRes.1.1 a.1.1 a.1.2.1 a.1.2.2 ha.1
  obtain ⟨Um, hUm, δ2', ρ2', hδ2', hρ2', hδ2le, hρ2le, aN2, aS2, haN2, haS2, hsum2⟩ :=
    hRes.2.1 a.2.1 a.2.2.1 a.2.2.2 ha.2
  obtain ⟨δ0, ρ0, h0, h0c⟩ := exists_common_encoded_radii hFactPlus hFactMinus hRes Up Um hUp hUm
  let δ := min (min δ1' δ2') δ0
  let ρ := min (min ρ1' ρ2') ρ0
  have hδ : 0 < δ := lt_min (lt_min hδ1' hδ2') h0.1.1
  have hρ : 1 < ρ := lt_min (lt_min hρ1' hρ2') h0.1.2.1
  have hδ1 : δ ≤ δ1' := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ2' := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : ρ ≤ ρ1' := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ2' := (min_le_left _ _).trans (min_le_right _ _)
  have hEnc : IsOriginalInput ((δ, ρ, residueEncoderPlus Up), (δ, ρ, residueEncoderMinus Um)) :=
    ⟨isCechRep_mono h0.1 hδ hρ (min_le_right _ _) (min_le_right _ _),
     isCechRep_mono h0.2 hδ hρ (min_le_right _ _) (min_le_right _ _)⟩
  have hEncC : IsOriginalInput
      ((δ, ρ, residueEncoderPlus (fun r => recordConjPlus r (Um r))),
       (δ, ρ, residueEncoderMinus (fun r => recordConjMinus r (Up r)))) :=
    ⟨isCechRep_mono h0c.1 hδ hρ (min_le_right _ _) (min_le_right _ _),
     isCechRep_mono h0c.2 hδ hρ (min_le_right _ _) (min_le_right _ _)⟩
  have hEqA : OriginalInputEquiv a ((δ, ρ, residueEncoderPlus Up), (δ, ρ, residueEncoderMinus Um)) := by
    constructor
    · refine ⟨δ, ρ, hδ, hρ, hδ1.trans hδ1le, le_rfl, hρ1.trans hρ1le, le_rfl,
        aN1, aS1, haN1.mono (cechChartDomain_mono hδ1 hρ1),
        haS1.mono (cechChartDomain_mono hδ1 hρ1), ?_⟩
      intro p hp
      have hts : residueEncoderPlus Up p = a.1.2.2 p - cechDiff 2 aN1 aS1 p :=
        (hsum1 p (cechOverlapDomain_mono hδ1 hρ1 hp)).tsum_eq
      change a.1.2.2 p - residueEncoderPlus Up p = cechDiff 2 aN1 aS1 p
      rw [hts, sub_sub_cancel]
    · refine ⟨δ, ρ, hδ, hρ, hδ2.trans hδ2le, le_rfl, hρ2.trans hρ2le, le_rfl,
        aN2, aS2, haN2.mono (cechChartDomain_mono hδ2 hρ2),
        haS2.mono (cechChartDomain_mono hδ2 hρ2), ?_⟩
      intro p hp
      have hts : residueEncoderMinus Um p = a.2.2.2 p - cechDiff (-6) aN2 aS2 p :=
        (hsum2 p (cechOverlapDomain_mono hδ2 hρ2 hp)).tsum_eq
      change a.2.2.2 p - residueEncoderMinus Um p = cechDiff (-6) aN2 aS2 p
      rw [hts, sub_sub_cancel]
  exact ⟨_, ha, hEncC, Up, Um, δ, ρ, hUp, hUm, hEnc, hEncC, hEqA,
    originalInputEquiv_refl _ hEncC⟩

private theorem isInputConj_symm
    (hConj : T_8_4_conj_holomorphic)
    (hEquiv : T_8_4_record_reality_equiv)
    (a b : OriginalInputRep) (h : IsInputConj a b) :
    IsInputConj b a := by
  rcases hConj with ⟨_, _, hMinusPlus, hPlusMinus, _, _, _, _, _, _, _⟩
  rcases hEquiv with ⟨_, _, _, _, hFactPlus, hFactMinus, _, _, _, _⟩
  rcases h with ⟨ha, hb, Up, Um, δ, ρ, hUp, hUm, hEnc, hEncC, hEqA, hEqB⟩
  have h1 : (fun r => recordConjPlus r (recordConjMinus r (Up r))) = Up :=
    funext fun r => hPlusMinus r (Up r)
  have h2 : (fun r => recordConjMinus r (recordConjPlus r (Um r))) = Um :=
    funext fun r => hMinusPlus r (Um r)
  refine ⟨hb, ha, fun r => recordConjPlus r (Um r), fun r => recordConjMinus r (Up r), δ, ρ,
    (hFactMinus Um).mp hUm, (hFactPlus Up).mp hUp, hEncC, ?_, hEqB, ?_⟩
  · rw [h1, h2]; exact hEnc
  · rw [h1, h2]; exact hEqA

private theorem isInputConj_congr (a a' b b' : OriginalInputRep)
    (ha' : IsOriginalInput a') (hb' : IsOriginalInput b')
    (haa' : OriginalInputEquiv a a') (hbb' : OriginalInputEquiv b b')
    (hab : IsInputConj a b) : IsInputConj a' b' := by
  rcases hab with ⟨_, _, Up, Um, δ, ρ, hUp, hUm, hEnc, hEncC, hEqA, hEqB⟩
  exact ⟨ha', hb', Up, Um, δ, ρ, hUp, hUm, hEnc, hEncC,
    originalInputEquiv_trans _ _ _ (originalInputEquiv_symm _ _ haa') hEqA,
    originalInputEquiv_trans _ _ _ (originalInputEquiv_symm _ _ hbb') hEqB⟩

private theorem isInputConj_unique (hRes : T_3_1_residue_correspondence)
    (a b₁ b₂ : OriginalInputRep)
    (h1 : IsInputConj a b₁) (h2 : IsInputConj a b₂) :
    OriginalInputEquiv b₁ b₂ := by
  rcases h1 with ⟨_, _, Up1, Um1, δ1, ρ1, hUp1, hUm1, _, hEncC1, hEqA1, hEqB1⟩
  rcases h2 with ⟨_, _, Up2, Um2, δ2, ρ2, hUp2, hUm2, _, hEncC2, hEqA2, hEqB2⟩
  have hEq12 := originalInputEquiv_trans _ _ _ (originalInputEquiv_symm _ _ hEqA1) hEqA2
  have hUpEq : Up1 = Up2 :=
    hRes.1.2.1 Up1 Up2 hUp1 hUp2 δ1 ρ1 δ2 ρ2 hEq12.1
  have hUmEq : Um1 = Um2 :=
    hRes.2.2.1 Um1 Um2 hUm1 hUm2 δ1 ρ1 δ2 ρ2 hEq12.2
  subst hUpEq
  subst hUmEq
  have hMid : OriginalInputEquiv
      ((δ1, ρ1, residueEncoderPlus (fun r => recordConjPlus r (Um1 r))),
       (δ1, ρ1, residueEncoderMinus (fun r => recordConjMinus r (Up1 r))))
      ((δ2, ρ2, residueEncoderPlus (fun r => recordConjPlus r (Um1 r))),
       (δ2, ρ2, residueEncoderMinus (fun r => recordConjMinus r (Up1 r)))) :=
    ⟨cechCohomologous_refl 2 hEncC1.1.1 hEncC1.1.2.1 hEncC2.1.1 hEncC2.1.2.1,
     cechCohomologous_refl (-6) hEncC1.2.1 hEncC1.2.2.1 hEncC2.2.1 hEncC2.2.2.1⟩
  exact originalInputEquiv_trans _ _ _ (originalInputEquiv_trans _ _ _ hEqB1 hMid)
    (originalInputEquiv_symm _ _ hEqB2)

private theorem isInputConj_self_iff
    (hConj : T_8_4_conj_holomorphic)
    (hEquiv : T_8_4_record_reality_equiv)
    (hRes : T_3_1_residue_correspondence)
    (a : OriginalInputRep) :
    IsInputConj a a ↔ IsLorentzRealInput a := by
  rcases hConj with ⟨_, _, _, hPlusMinus, _, _, _, _, _, _, _⟩
  rcases hEquiv with ⟨_, _, _, _, hFactPlus, _, _, _, _, _⟩
  constructor
  · rintro ⟨ha, _, Up, Um, δ, ρ, hUp, hUm, hEnc, _, hEqA, hEqB⟩
    have hEq := originalInputEquiv_trans _ _ _ (originalInputEquiv_symm _ _ hEqA) hEqB
    have hUmEq : Um = fun r => recordConjMinus r (Up r) :=
      hRes.2.2.1 Um (fun r => recordConjMinus r (Up r))
        hUm ((hFactPlus Up).mp hUp) δ ρ δ ρ hEq.2
    subst hUmEq
    exact ⟨ha, Up, δ, ρ, hUp, hEnc, hEqA⟩
  · rintro ⟨ha, Up, δ, ρ, hUp, hEnc, hEqA⟩
    have h1 : (fun r => recordConjPlus r (recordConjMinus r (Up r))) = Up :=
      funext fun r => hPlusMinus r (Up r)
    refine ⟨ha, ha, Up, fun r => recordConjMinus r (Up r), δ, ρ, hUp,
      (hFactPlus Up).mp hUp, hEnc, ?_, hEqA, ?_⟩
    · rw [h1]; exact hEnc
    · rw [h1]; exact hEqA

private theorem germInput_conjMetric
    (hConj : T_8_4_conj_holomorphic)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hMet : T_2_4_metric_level)
    (Λ : ℂ) (g : MetricField) (hE : IsMarkedEinsteinGerm Λ g) :
    ∃ δ ρ : ℝ,
      IsOriginalInput (germInput Λ g δ ρ) ∧
      IsOriginalInput (germInput (star Λ) (conjMetric g) δ ρ) ∧
      IsInputConj (germInput Λ g δ ρ) (germInput (star Λ) (conjMetric g) δ ρ) := by
  rcases hConj with ⟨_, _, _, _, _, _, hEinConj, _, _, hRecConj, _⟩
  have hEσ : IsMarkedEinsteinGerm (star Λ) (conjMetric g) := hEinConj Λ g hE
  obtain ⟨hUp, hUm, δ1, ρ1, hIn1⟩ := (hMet Λ).2.1 g hE
  obtain ⟨_, _, δ2, ρ2, hIn2⟩ := (hMet (star Λ)).2.1 (conjMetric g) hEσ
  let δ := min δ1 δ2
  let ρ := min ρ1 ρ2
  have hδ : 0 < δ := lt_min hIn1.1.1 hIn2.1.1
  have hρ : 1 < ρ := lt_min hIn1.1.2.1 hIn2.1.2.1
  have hG1 : IsOriginalInput (germInput Λ g δ ρ) :=
    ⟨isCechRep_mono hIn1.1 hδ hρ (min_le_left _ _) (min_le_left _ _),
     isCechRep_mono hIn1.2 hδ hρ (min_le_left _ _) (min_le_left _ _)⟩
  have hG2 : IsOriginalInput (germInput (star Λ) (conjMetric g) δ ρ) :=
    ⟨isCechRep_mono hIn2.1 hδ hρ (min_le_right _ _) (min_le_right _ _),
     isCechRep_mono hIn2.2 hδ hρ (min_le_right _ _) (min_le_right _ _)⟩
  have hd0 : (g 0).det ≠ 0 := by
    obtain ⟨h, ρh, _, hhN, _, _⟩ := hExNorm Λ g hE
    rw [hE.2.2.1, ← hhN.2.1]
    exact (hhN.2.2 0 (Metric.mem_ball_self hhN.1)).2.1
  have hrec := hRecConj Λ g hE.1 hd0
  have hp : germPlusRecord (star Λ) (conjMetric g) =
      fun r => recordConjPlus r (germMinusRecord Λ g r) := funext fun r => (hrec r).1
  have hm : germMinusRecord (star Λ) (conjMetric g) =
      fun r => recordConjMinus r (germPlusRecord Λ g r) := funext fun r => (hrec r).2
  have hG2eq : germInput (star Λ) (conjMetric g) δ ρ =
      ((δ, ρ, residueEncoderPlus (fun r => recordConjPlus r (germMinusRecord Λ g r))),
       (δ, ρ, residueEncoderMinus (fun r => recordConjMinus r (germPlusRecord Λ g r)))) := by
    unfold germInput
    rw [hp, hm]
  refine ⟨δ, ρ, hG1, hG2, hG1, hG2, germPlusRecord Λ g, germMinusRecord Λ g, δ, ρ, hUp, hUm,
    hG1, ?_, originalInputEquiv_refl _ hG1, ?_⟩
  · rwa [← hG2eq]
  · rw [← hG2eq]; exact originalInputEquiv_refl _ hG2

private theorem isLorentzRealInput_germInput_iff
    (hEquiv : T_8_4_record_reality_equiv)
    (hRes : T_3_1_residue_correspondence)
    (hMet : T_2_4_metric_level)
    (Λ : ℂ) (g : MetricField) (δ ρ : ℝ)
    (hE : IsMarkedEinsteinGerm Λ g) (hIn : IsOriginalInput (germInput Λ g δ ρ)) :
    IsLorentzRealInput (germInput Λ g δ ρ) ↔
      ∀ r : ℕ, germMinusRecord Λ g r = recordConjMinus r (germPlusRecord Λ g r) := by
  rcases hEquiv with ⟨_, _, _, _, hFactPlus, _, _, _, _, _⟩
  obtain ⟨hUp, hUm, _⟩ := (hMet Λ).2.1 g hE
  constructor
  · rintro ⟨_, Up, δ', ρ', hUp', _, hEq⟩
    have hpeq : germPlusRecord Λ g = Up :=
      hRes.1.2.1 (germPlusRecord Λ g) Up hUp hUp' δ ρ δ' ρ' hEq.1
    have hmeq : germMinusRecord Λ g = fun r => recordConjMinus r (Up r) :=
      hRes.2.2.1 (germMinusRecord Λ g)
        (fun r => recordConjMinus r (Up r)) hUm ((hFactPlus Up).mp hUp')
        δ ρ δ' ρ' hEq.2
    intro r
    rw [hpeq]
    exact congrFun hmeq r
  · intro hU
    have hmeq : germMinusRecord Λ g = fun r => recordConjMinus r (germPlusRecord Λ g r) :=
      funext hU
    refine ⟨hIn, germPlusRecord Λ g, δ, ρ, hUp, ?_, ?_⟩
    · change IsOriginalInput ((δ, ρ, residueEncoderPlus (germPlusRecord Λ g)),
        (δ, ρ, residueEncoderMinus (germMinusRecord Λ g))) at hIn
      rwa [hmeq] at hIn
    · have he : OriginalInputEquiv (germInput Λ g δ ρ)
          ((δ, ρ, residueEncoderPlus (germPlusRecord Λ g)),
           (δ, ρ, residueEncoderMinus (germMinusRecord Λ g))) :=
        originalInputEquiv_refl _ hIn
      rwa [hmeq] at he

theorem S_8_4_cech_involution_v1
    (hConj : T_8_4_conj_holomorphic)
    (hEquiv : T_8_4_record_reality_equiv)
    (hExNorm : T_4_1_exists_normal_isometric)
    (hRes : T_3_1_residue_correspondence)
    (hMet : T_2_4_metric_level) :
    T_8_4_cech_involution :=
  ⟨isInputConj_total hEquiv hRes,
   isInputConj_symm hConj hEquiv,
   isInputConj_congr,
   isInputConj_unique hRes,
   isInputConj_self_iff hConj hEquiv hRes,
   germInput_conjMetric hConj hExNorm hMet,
   isLorentzRealInput_germInput_iff hEquiv hRes hMet,
   originalInputEquiv_refl,
   originalInputEquiv_symm,
   originalInputEquiv_trans⟩

end ProjectiveTwistorEinsteinGerms.Cards
