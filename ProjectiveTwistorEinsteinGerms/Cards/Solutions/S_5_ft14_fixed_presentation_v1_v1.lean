module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_repair_op_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_fixed_flat_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_fixed_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_poly_pderiv_hom
public import Mathlib.Tactic.NormNum

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude
open scoped NNReal Topology

private theorem ft12_genIdeal_mono {d : ℕ} (S : Finset (Fin d)) {U V : Set (Fin d → ℂ)}
    (hVU : V ⊆ U) : ∀ (n : ℕ) (h : (Fin d → ℂ) → ℂ),
      h ∈ k5GenIdeal S U n → h ∈ k5GenIdeal S V n
  | 0, _, hh => fun x hx => hh x (hVU hx)
  | n + 1, _, hh => by
    obtain ⟨f, hf, heq⟩ := hh
    exact ⟨f, fun i hi => ft12_genIdeal_mono S hVU n (f i) (hf i hi), heq.mono hVU⟩

private theorem ft12_locIdeal_mono {d : ℕ} (S : Finset (Fin d)) {U V : Set (Fin d → ℂ)}
    (hV : IsOpen V) (hVU : V ⊆ U) (n : ℕ) {h : (Fin d → ℂ) → ℂ}
    (hh : h ∈ k5LocIdeal S U n) : h ∈ k5LocIdeal S V n := by
  intro x hx
  obtain ⟨W, hW, hxW, _, hhW⟩ := hh x (hVU hx)
  exact ⟨W ∩ V, hW.inter hV, ⟨hxW, hx⟩, Set.inter_subset_right,
    ft12_genIdeal_mono S Set.inter_subset_left n h hhW⟩

private theorem ft12_cubicGauge_mono {U V : Set P9Pt} (hV : IsOpen V) (hVU : V ⊆ U)
    {h : P9Pt → ℂ} (hh : h ∈ k5CubicGauge U) : h ∈ k5CubicGauge V :=
  ft12_locIdeal_mono k5NormalIdx hV hVU 3 hh

private theorem ft12_repair_shrink {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N} {O : Sec5StepOutput N}
    (h : FT12StepRepair P a p previous O)
    (ov : K5Chart → K5Chart → Set P9Pt) (ch : K5Chart → Set P9Pt)
    (hopen : ∀ i j, IsOpen (ov i j)) (hov : ∀ i j, ov i j ⊆ O.next.overlap i j)
    (hch : ∀ i, ch i ⊆ O.next.chart i) :
    FT12StepRepair P a p previous
      { O with next := { O.next with overlap := ov, chart := ch } } := by
  obtain ⟨⟨u1, u2, u3, u4, u5, u6⟩, hT, hsub, hg, hcoc, hlog, hpt, hcht, hovp, hchp, h0⟩ := h
  refine ⟨⟨fun i j => (hov i j).trans (u1 i j), fun i j hij z hz => u2 i j hij z (hov j i hz),
      fun hN => ⟨fun z hz => (u3 hN).1 z (hov _ _ hz), fun z hz => (u3 hN).2 z (hov _ _ hz)⟩,
      fun i j hij z hz q => u4 i j hij z (hov i j hz) q,
      fun i j z hz q => u5 i j z (hov i j hz) q,
      fun i j l x h1 h2 h3 => u6 i j l x (hov _ _ h1) (hov _ _ h2) (hov _ _ h3)⟩,
    hT, fun i j => (hov i j).trans (hsub i j),
    fun i j => ft12_cubicGauge_mono (hopen j i) (hov j i) (hg i j),
    fun i j l z h1 h2 h3 => hcoc i j l z (hov _ _ h1) (hov _ _ h2) (hov _ _ h3),
    fun i j hij z hz => hlog i j hij z (hov j i hz), hpt,
    fun i => (hch i).trans (hcht i), fun i j => (hov i j).trans (hovp i j),
    fun i => (hch i).trans (hchp i),
    fun hN i j hij => ft12_cubicGauge_mono (hopen j i) (hov j i) (h0 hN i j hij)⟩

private theorem ft12_extendRepair_of_mem (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)) (r : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (hr : r ∈ W) : ft12ExtendRepair W K r = K ⟨r, hr⟩ :=
  congrArg K (Submodule.projectionOnto_apply_left _ ⟨r, hr⟩)

private theorem ft12_withRepair_linear (P : GenerationPresentation)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)) :
    (ft12WithRepair P W K).repair 0 = 0 ∧
      ∀ (r t : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (c : ℂ),
        (ft12WithRepair P W K).repair (r + c • t) =
          (ft12WithRepair P W K).repair r + c • (ft12WithRepair P W K).repair t :=
  ⟨map_zero (ft12ExtendRepair W K), fun r t c => by
    show ft12ExtendRepair W K (r + c • t) = ft12ExtendRepair W K r + c • ft12ExtendRepair W K t
    rw [map_add, map_smul]⟩

private theorem ft12_withRepair_presentation {P : GenerationPresentation}
    (hP : IsGenerationPresentation P)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ)) :
    IsGenerationPresentation (ft12WithRepair P W K) :=
  hP

private theorem ft12_withRepair_clauses (P : GenerationPresentation)
    (W : Submodule ℂ (K5Chart → K5Chart → K5Chart → P9Pt → ℂ))
    (K : W →ₗ[ℂ] (K5Chart → K5Chart → P9Pt → ℂ))
    (D : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (hD : D ∈ W)
    (U : K5Chart → K5Chart → Set P9Pt)
    (hgauge : ∀ i j, K ⟨D, hD⟩ i j ∈ k5CubicGauge (U j i))
    (hcoc : ∀ i j k, ∀ z ∈ U i j, z ∈ U i k →
      k5Transition i j z ∈ U j k →
      K ⟨D, hD⟩ j k (k5Transition i k z) +
          k5Multiplier j k (k5Transition i j z) * K ⟨D, hD⟩ i j (k5Transition i j z) -
        K ⟨D, hD⟩ i k (k5Transition i k z) = D i j k (k5Transition i k z)) :
    (∀ i j, (ft12WithRepair P W K).repair D i j ∈ k5CubicGauge (U j i)) ∧
    (∀ i j k, ∀ z ∈ U i j, z ∈ U i k →
      let w := k5Transition i j z
      let y := k5Transition i k z
      w ∈ U j k →
      (ft12WithRepair P W K).repair D j k y +
          k5Multiplier j k w * (ft12WithRepair P W K).repair D i j w -
        (ft12WithRepair P W K).repair D i k y = D i j k y) := by
  have e : (ft12WithRepair P W K).repair D = K ⟨D, hD⟩ := ft12_extendRepair_of_mem W K D hD
  rw [e]
  exact ⟨hgauge, hcoc⟩

private theorem ft12_defectOf_spec (h_coc : T_5_flat_charts_cocycle) {N : ℕ}
    (U : GenerationStage (N + 1))
    (V : K5Chart → K5Chart → Set P9Pt) (hV : ∀ i k, V i k ⊆ k5Overlap i k) :
    ∀ i j k, ∀ x ∈ V i j, x ∈ V i k →
      k5Transition i j x ∈ V j k →
      let z := k5Transition i k x
      let displacement := fun q =>
        jetCoeff (N + 1)
          (generationPointComp (N + 1) (U.point j k) (U.point i j) x q -
            U.point i k x q) (N + 1)
      ft12DefectOf U i j k z = -k5Alpha z displacement := by
  intro i j k x _ hik _
  have hx : k5Transition k i (k5Transition i k x) = x :=
    (h_coc.2.1 i k x (hV i k hik)).2
  simp only [ft12DefectOf]
  rw [hx]

private theorem ft14_c1Fixed_to_sec5 (P : GenerationPresentation)
    (h : IsC1FixedCochainOperations P) : IsFixedSec5CochainOperations P := h

private theorem ft14_guarded_isGenPres (P : GenerationPresentation) (lower : C1HomogeneousPartial)
    (h : IsGenerationPresentation P) :
    IsGenerationPresentation (appendixCGuardedC1Presentation P lower 3) := h

private theorem ft14_guarded_repair_eq (P : GenerationPresentation) (lower : C1HomogeneousPartial) :
    (appendixCGuardedC1Presentation P lower 3).repair = P.repair := rfl

private theorem ft14_guarded_lift_idem (P : GenerationPresentation) (l₁ l₂ : C1HomogeneousPartial) :
    (appendixCGuardedC1Presentation P l₁ 3).liftCorrection =
      (appendixCGuardedC1Presentation
        (appendixCGuardedC1Presentation P l₁ 3)
        l₂ 3).liftCorrection := rfl

@[expose] public section

theorem S_5_ft14_fixed_presentation_v1_v1
    (h_op : T_5_ft13_repair_op_v1)
    (h_coc : T_5_flat_charts_cocycle)
    (h_flat : T_6_fixed_flat_presentation)
    (h_c1 : T_c_1_fixed_lift)
    (h_pderiv : T_5_poly_pderiv_hom) :
    T_5_ft14_fixed_presentation_v1 := by
  obtain ⟨K, hK_eq, hK_spec⟩ := h_op.2.2.2.2
  let baseP : GenerationPresentation :=
    ft12WithRepair (fixedFlatGenerationPresentation (fun _ _ _ _ _ => 0) (fun _ _ _ _ => 0))
      ft13RepairSubspace K
  have hrep_eq : (ft12ExtendRepair ft13RepairSubspace K :
      (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) → (K5Chart → K5Chart → P9Pt → ℂ)) =
      ft12ExtendRepairFun ft13RepairSubspace ft13RepairOpFun := by
    funext r
    exact hK_eq _
  have hP_eq : appendixCGuardedC1Presentation baseP h_pderiv 3 = ft14MainPresentation := by
    unfold ft14MainPresentation baseP ft12WithRepair
    simp only [appendixCGuardedC1Presentation, hrep_eq]
  have hGen : IsGenerationPresentation ft14MainPresentation := by
    rw [← hP_eq]
    exact ft14_guarded_isGenPres baseP h_pderiv
      (ft12_withRepair_presentation (h_flat.1 _ _) ft13RepairSubspace K)
  have hRep : ft14MainPresentation.repair = ft12ExtendRepair ft13RepairSubspace K := by
    rw [← hP_eq]
    exact ft14_guarded_repair_eq baseP h_pderiv
  have hRep0 : ft14MainPresentation.repair 0 = 0 := by
    rw [hRep]
    exact map_zero (ft12ExtendRepair ft13RepairSubspace K)
  have hLiftEq : ∀ lower : C1HomogeneousPartial,
      ft14MainPresentation.liftCorrection =
        (appendixCGuardedC1Presentation ft14MainPresentation lower 3).liftCorrection := by
    intro lower
    rw [← hP_eq]
    exact ft14_guarded_lift_idem baseP h_pderiv lower
  have hLift0 : ∀ m, 2 ≤ m → ft14MainPresentation.liftCorrection m 0 = 0 := by
    intro m _
    rw [← hP_eq]
    exact (h_c1 h_pderiv).2.2.1 baseP 3 m
  have hCoch : IsFixedSec5CochainOperations ft14MainPresentation := by
    rw [← hP_eq]
    exact ft14_c1Fixed_to_sec5 _
      ((h_c1 h_pderiv).2.2.2.2.2 baseP
        (ft12_withRepair_presentation (h_flat.1 _ _) ft13RepairSubspace K)
        3 2 1 (by norm_num) (by norm_num) (by norm_num)
        (ft12_withRepair_linear _ ft13RepairSubspace K).1
        (ft12_withRepair_linear _ ft13RepairSubspace K).2)
  exact ⟨
    ft12_genIdeal_mono,
    ft12_locIdeal_mono,
    ft12_cubicGauge_mono,
    ft12_repair_shrink,
    ft12_extendRepair_of_mem,
    ft12_withRepair_linear,
    ft12_withRepair_presentation,
    ft12_withRepair_clauses,
    ft12_defectOf_spec h_coc,
    hGen,
    hCoch,
    hRep0,
    hLiftEq,
    hLift0,
    ⟨hGen, ft13RepairSubspace, K, hK_spec, hRep⟩,
    ⟨hGen, hCoch, hRep0, hLiftEq, hLift0⟩⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
