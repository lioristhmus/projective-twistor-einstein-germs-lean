module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_family
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_restrict_decoded_representative_family_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_family

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix


private theorem jointRecords_overlap_mono {δ' ρ' δ ρ : ℝ} (hδ : δ' ≤ δ) (hρ : ρ' ≤ ρ) :
    cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ := fun _ hp =>
  ⟨⟨hp.1.1.trans_le hδ, hp.1.2.trans_le hρ⟩, hp.2.1,
    ⟨hp.2.2.1.trans_le hδ, hp.2.2.2.trans_le hρ⟩⟩

private theorem jointRecords_cech_restrict {k : ℕ} {T : Set (Fin k → ℂ)} {δ ρ δ' ρ' : ℝ}
    {F : (Fin k → ℂ) → CechPt → ℂ} (h : IsCechBoundedFamily k T δ ρ F)
    (hδ' : 0 < δ') (hρ' : 1 < ρ') (hs : cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ) :
    IsCechBoundedFamily k T δ' ρ' F := by
  rcases h with ⟨hT, _, _, hF, M, hM⟩
  exact ⟨hT, hδ', hρ', hF.mono (Set.prod_mono Subset.rfl hs), M, fun t ht p hp => hM t ht p (hs hp)⟩
private theorem dec_cech_same_fun {m : ℤ} {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F : CechPt → ℂ}
    (h1 : IsCechRep δ₁ ρ₁ F) (h2 : IsCechRep δ₂ ρ₂ F) :
    CechCohomologous m δ₁ ρ₁ F δ₂ ρ₂ F := by
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, lt_min h1.1 h2.1, lt_min h1.2.1 h2.2.1,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
  intro p _
  simp [cechDiff]

private lemma frSlice {k : ℕ} {V : Set (GenerationParam k)} {δ ρ : ℝ}
    {F : GenerationParam k → CechPt → ℂ} (h : IsCechBoundedFamily k V δ ρ F)
    {p : GenerationParam k} (hp : p ∈ V) : IsCechRep δ ρ (F p) := by
  refine ⟨h.2.1,h.2.2.1,?_⟩
  have hd : DifferentiableOn ℂ (fun x : CechPt => (p,x)) (cechOverlapDomain δ ρ) :=
    (differentiableOn_const p).prodMk differentiableOn_id
  exact h.2.2.2.1.comp hd (fun _ hx => ⟨hp,hx⟩)

private theorem frChange {k : ℕ} {T : Set (GenerationParam k)} {δ ρ : ℝ}
    {F G : GenerationParam k → CechPt → ℂ}
    (hf : IsCechBoundedFamily k T δ ρ F) (he : ∀ p ∈ T, G p = F p) :
    IsCechBoundedFamily k T δ ρ G := by
  obtain ⟨ho,hd,hr,hc,M,hM⟩ := hf
  refine ⟨ho,hd,hr,hc.congr ?_,M,?_⟩
  · exact fun z hz => congrFun (he z.1 hz.1) z.2
  · intro t ht
    rw [he t ht]
    exact hM t ht

theorem S_2_4_restrict_decoded_representative_family_v4_v1
    (hf : T_3_1_residue_family) : T_2_4_restrict_decoded_representative_family_v4 := by
  intro k U K l d hK hne hKU hl hb ho hp hm
  obtain ⟨M,hM⟩ := hb
  obtain ⟨δ₁,ρ₁,A,_⟩ := hf.1.2 k U _ hp
  obtain ⟨δ₂,ρ₂,B,_⟩ := hf.2.2 k U _ hm
  let δ := min δ₁ δ₂
  let ρ := min ρ₁ ρ₂
  have hδ : 0 < δ := lt_min A.2.1 B.2.1
  have hρ : 1 < ρ := lt_min A.2.2.1 B.2.2.1
  have hd := jointRecords_cech_restrict A hδ hρ
    (jointRecords_overlap_mono (min_le_left _ _) (min_le_left _ _))
  have hr := jointRecords_cech_restrict B hδ hρ
    (jointRecords_overlap_mono (min_le_right _ _) (min_le_right _ _))
  have hpc := frChange (G := fun p => (d p).1.2.2) hd (fun p h => (ho p h).2.1)
  have hmc := frChange (G := fun p => (d p).2.2.2) hr (fun p h => (ho p h).2.2)
  let a : GenerationInput k := ⟨U,K,l,fun p => ((δ,ρ,(d p).1.2.2),
        (δ,ρ,(d p).2.2.2)),fun _ _ => 1,fun _ _ => 1⟩
  have hi (p) (h : p ∈ U) : IsOriginalInput (a.input p) :=
    ⟨frSlice hpc h,frSlice hmc h⟩
  have ha : IsBoundedGenerationInput a := by
    refine ⟨δ,ρ,max M 1,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,hpc,hmc,hl,
      fun _ _ _ => ⟨differentiableOn_const _,differentiableOn_const _⟩,?_⟩
    intro p h
    refine ⟨(hM p h).trans (le_max_left _ _),?_⟩
    intro b
    refine ⟨Matrix.det_one,one_mul _,one_mul _,?_⟩
    intro i j
    have h1 : ‖(1 : P57Matrix ℂ) i j‖ ≤ max M 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    exact ⟨h1,h1⟩
  refine ⟨δ,ρ,⟨A.1,hK,hne,hKU,hi,Or.inr ha⟩,ha,?_⟩
  intro p h
  obtain ⟨f,g⟩ := (ho p h).1
  obtain ⟨f',g'⟩ := hi p h
  exact ⟨⟨dec_cech_same_fun f' f,dec_cech_same_fun g' g⟩,
    ⟨dec_cech_same_fun f f',dec_cech_same_fun g g'⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
