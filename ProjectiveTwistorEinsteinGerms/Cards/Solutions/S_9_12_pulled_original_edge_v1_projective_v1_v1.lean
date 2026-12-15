module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pulled_original_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_triangle_windows_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Project a nonzero lift to see the relative open double directly
-- from the open torsor parent, for either ordering of the charts.
private theorem pullOld_open {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (i j : ι) :
    IsOpen (h1RelativeContactOverlapV1 F.param (fun s => opToCalibratedAffine (O s.1 s.2)) i j) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨t, ht, hu'⟩ := F.torsorParent_covers i j u hu
  let g := fun z : H1PassiveParameterV1 k × P9Pt => (z.1, f1ContactToPhase z.2 t)
  have hc : Continuous g := by
    refine continuous_fst.prodMk (Continuous.prodMk (continuous_pi fun l => ?_)
      (continuous_pi fun l => ?_))
    · fin_cases l <;> fun_prop
    · fin_cases l <;> fun_prop
  refine Filter.mem_of_superset (((F.torsorParent_open i j).preimage hc).mem_nhds hu') ?_
  intro z hz
  obtain ⟨hp, hq⟩ := F.torsorParent_actual i j (g z) hz
  have h := ((F.base.fibre z.1 (F.param_subset hp)).2.2.2.2.2.1 i j).1 hq
  have he : f1PhaseToContact (f1ContactToPhase z.2 t) = z.2 := by
    funext l
    fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
  have hzY : z.2 ∈ (O z.1.1 z.1.2).OY i j := by simpa only [g, he] using h
  exact ⟨hp, hzY⟩

private theorem pullOld_op_atlas_contact {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY ∧ IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY ∧
    (∀ i, ∀ y ∈ O.UY i, ∀ w : P9Pt, O.alphaY i y w = p81ContactForm y w) :=
  ⟨hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1, hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1, hO.2.2.2.1⟩

private theorem pullOld_op_cY_inv {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) {y : P9Pt} (hy : y ∈ O.OY i j) :
    O.cY i j y ≠ 0 ∧ O.cY j i (O.phiY i j y) = (O.cY i j y)⁻¹ ∧
    O.phiY i j y ∈ O.OY j i ∧ O.phiY j i (O.phiY i j y) = y ∧
    (∀ v : P9Pt, p81ContactForm (O.phiY i j y) (fderiv ℂ (O.phiY i j) y v) = O.cY i j y * p81ContactForm y v) := by
  obtain ⟨hAt, hCt, hAl⟩ := pullOld_op_atlas_contact hO
  have hMap : O.phiY i j y ∈ O.OY j i := hAt.2.2.2.2.1 i j hy
  have hInv : O.phiY j i (O.phiY i j y) = y := hAt.2.2.2.2.2.1 i j y hy
  have hMul := hCt.1.2.2 i j i y hy hMap
  rw [hCt.1.2.1 i y ((hAt.2.1 i j).2 hy)] at hMul
  refine ⟨right_ne_zero_of_mul_eq_one hMul, eq_inv_of_mul_eq_one_left hMul, hMap, hInv, fun v => ?_⟩
  have h1 := hCt.2.2.2.2 i j y hy v
  rw [hAl i y ((hAt.2.1 i j).2 hy) v, hAl j (O.phiY i j y) ((hAt.2.1 j i).2 hMap)] at h1
  exact h1

-- A stored forward edge may also be the chosen local inverse. Only
-- its target has to lie over this ordered double. The two analytic
-- chart domains are taken around the given point and its actual image.
private theorem pullOld_forward (pull : T_9_12_coordinate_to_family_transport_v1)
    (phase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1)
    {k ℓ : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites)
    (i j : ι) (Ω : Set (H1PassiveParameterV1 k)) (S T : Set F1PhasePt)
    (A : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (π : H1PassiveParameterV1 ℓ → H1PassiveParameterV1 k) (Δ : Set (H1PassiveParameterV1 ℓ)) :
    let Q (p : H1PassiveParameterV1 k) := O p.1 p.2
    let Φ (p : H1PassiveParameterV1 k) := f1ContactSymplect ((Q p).phiY i j) ((Q p).cY i j)
    Ω ⊆ F.param → S ⊆ f1ConicSector → T ⊆ f1ConicSector →
    (∀ p ∈ Ω, T ⊆ (Q p).OOp i j) →
    h912ForwardEdgeV1 Ω S T Φ A →
    IsOpen Δ → AnalyticOnNhd ℂ π Δ → Δ ⊆ π ⁻¹' Ω →
    h912ForwardEdgeV1 Δ S T (fun μ => Φ (π μ)) (fun μ => A (π μ)) := by
  intro Q Φ hΩ hS hT ht H hΔ hπ hm
  refine pull.2.2 Ω S T (fun p => (Q p).phiY i j) (fun p => (Q p).phiY j i)
    (fun p => (Q p).cY i j) A π Δ hS hT ?_ H hΔ hπ hm
  intro p hp q hq
  let y := f1PhaseToContact q
  let z := (Q p).phiY i j y
  let VY := h1RelativeContactOverlapV1 F.param (fun s => opToCalibratedAffine (O s.1 s.2))
  have fib (s : H1PassiveParameterV1 k) (hs : s ∈ F.param) :
      IsIndependentOperatorObjectV2 (L s.1 s.2) (Q s) :=
    F.base.fibre s (F.param_subset hs)
  have hy : y ∈ (Q p).OY i j := ((fib p (hΩ hp)).2.2.2.2.2.1 i j).1 (ht p hp hq)
  have hc := pullOld_op_cY_inv (fib p (hΩ hp)) i j hy
  obtain ⟨B,X,hB,hX,hpB,hyX,hBX⟩ :=
    isOpen_prod_iff.mp (pullOld_open F i j) p y ⟨hΩ hp,hy⟩
  obtain ⟨D',Z,hD,hZ,hpD,hzZ,hDZ⟩ :=
    isOpen_prod_iff.mp (pullOld_open F j i) p z ⟨hΩ hp,hc.2.2.1⟩
  obtain ⟨s,hs,hXs⟩ := Metric.isOpen_iff.mp hX y hyX
  obtain ⟨t,ht',hZt⟩ := Metric.isOpen_iff.mp hZ z hzZ
  let G := Ω ∩ B ∩ D'
  let r := min s t
  have hGo : IsOpen G := (H.paramOpen.inter hB).inter hD
  have hpG : p ∈ G := ⟨⟨hp,hpB⟩,hpD⟩
  have hr : 0 < r := lt_min hs ht'
  have hL : G ×ˢ Metric.ball y r ⊆ VY i j :=
    fun _ hu => hBX ⟨hu.1.1.2,hXs (Metric.ball_subset_ball (min_le_left _ _) hu.2)⟩
  have hR : G ×ˢ Metric.ball z r ⊆ VY j i :=
    fun _ hu => hDZ ⟨hu.1.2,hZt (Metric.ball_subset_ball (min_le_right _ _) hu.2)⟩
  refine ⟨G,r,hGo,hpG,fun _ hu => hu.1.1,hr,
    (F.transition_an i j).mono hL, (F.transition_an j i).mono hR,
    ((phase F).2.1 i j).mono hL, hc.1, ?_, ?_, ?_⟩
  · intro ν hν w hw v
    have hu := hL (show (ν,w) ∈ G ×ˢ Metric.ball y r from ⟨hν,hw⟩)
    exact (pullOld_op_cY_inv (fib ν hu.1) i j hu.2).2.2.2.2 v
  · exact Filter.eventually_of_mem ((hGo.prod Metric.isOpen_ball).mem_nhds
      (show (p,y) ∈ G ×ˢ Metric.ball y r from ⟨hpG,Metric.mem_ball_self hr⟩))
      (fun u hu => (pullOld_op_cY_inv (fib u.1 (hL hu).1) i j (hL hu).2).2.2.2.1)
  · exact Filter.eventually_of_mem ((hGo.prod Metric.isOpen_ball).mem_nhds
      (show (p,z) ∈ G ×ˢ Metric.ball z r from ⟨hpG,Metric.mem_ball_self hr⟩))
      (fun u hu => (pullOld_op_cY_inv (fib u.1 (hR hu).1) j i (hR hu).2).2.2.2.1)

theorem S_9_12_pulled_original_edge_v1_projective_v1_v1
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (old : T_9_12_original_triangle_windows_v1_projective_v1)
    (phase : T_h_4c2d_relative_old_phase_analyticity_v1_projective_v1) :
    T_9_12_pulled_original_edge_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F Q Φ tag actual pulled
  have keep (i j : ι) (Ω : Set (H1PassiveParameterV1 k)) (S T Vr W : Set F1PhasePt)
      (r : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
      (hne : Ω.Nonempty) (hΩ : Ω ⊆ F.param) (ha : actual i j Ω S T Vr)
      (H : h912InverseEdgeV1 Ω S T Vr W (Φ i j) (Φ j i) (fun p => (Q p).phiOp i j) r) :
      pulled i j Ω S T Vr W r := by
    intro ℓ π Δ hΔ hπ hm
    obtain ⟨p₀,hp₀⟩ := hne
    have fib := F.base.fibre p₀ (F.param_subset (hΩ hp₀))
    have hS := (ha p₀ hp₀).1.trans (fib.2.2.2.2.1 j).1
    have hT := (ha p₀ hp₀).2.1.trans (((fib.1.2.1 i j).2.2).trans (fib.2.2.2.2.1 i).1)
    have hV := H.revSub.trans hS
    refine ⟨fun _ hμ => hΩ (hm hμ), fun μ hμ => ha (π μ) (hm hμ), ?_⟩
    exact ⟨pullOld_forward pull phase F i j Ω S T (fun p => (Q p).phiOp i j) π Δ
        hΩ hS hT (fun p hp => (ha p hp).2.1) H.fwd hΔ hπ hm,
      pullOld_forward pull phase F j i Ω T Vr r π Δ
        hΩ hT hV (fun p hp => (ha p hp).2.2) H.rev hΔ hπ hm,
      H.revSub,H.innerOpen,H.innerConic,H.innerSub,
      fun μ hμ => H.innerMaps (π μ) (hm hμ), fun μ hμ => H.left (π μ) (hm hμ),
      fun μ hμ => H.cancelSrc (π μ) (hm hμ), fun μ hμ => H.cancelTgt (π μ) (hm hμ)⟩
  refine ⟨keep,?_⟩
  intro i j p₀ q₀ hp₀ htag
  obtain ⟨Ω,S,T,Vr,W,r,hΩ,hp,hF,hq,ha,h⟩ := (old F).1 i j p₀ q₀ hp₀ htag
  have H := h Ω hΩ Subset.rfl
  exact ⟨Ω,S,T,Vr,W,r,hΩ,hp,hF,hq,ha,H,keep i j Ω S T Vr W r ⟨p₀,hp⟩ hF ha H⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
