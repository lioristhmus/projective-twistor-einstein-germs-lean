module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_transition_jets_from_material
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_models_in_physical_buffer
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_overlap_germ_from_sky_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_sky_overlap_buffer_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_rechart_hit_angle_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude

open scoped Topology

private theorem overlapBranchArgumentAnalytic (rechartHitAngleAnalytic : T_6_3_rechart_hit_angle_analytic) {r : ℝ} {c d : Bool × Bool} {w : P9Pt}
    (hw : physicalSkyOverlapBuffer r c d w) : AnalyticAt ℂ (overlapBranchArgument c d) (0,w) := by
  obtain ⟨_,_,_,u3,u4,_,_⟩ := hw
  have co (j : Fin 5) : AnalyticAt ℂ (fun u : ℂ × P9Pt => u.2 j) (0,w) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) j).analyticAt _ |>.comp analyticAt_snd
  have base : AnalyticAt ℂ (fun u : ℂ × P9Pt => hitBase c u.2) (0,w) := by
    rw [analyticAt_pi_iff]
    intro s
    simp only [hitBase]
    split_ifs <;> first | exact analyticAt_const | exact co _
  have ang (a b : Bool) (j : Fin 5) (h : a ≠ b → w j ≠ 0) :
      AnalyticAt ℂ (fun u : ℂ × P9Pt => rechartHitAngle a b (u.2 j)) (0,w) :=
    AnalyticAt.comp (g := rechartHitAngle a b) (f := fun u : ℂ × P9Pt => u.2 j)
      (rechartHitAngleAnalytic a b (w j) h) (co j)
  exact analyticAt_fst.prod (base.prod ((ang _ _ _ u3).prod (ang _ _ _ u4)))

private theorem hitJetCongr (N : ℕ) {f g : ℂ → P9Pt} (h : f =ᶠ[𝓝 0] g) :
    jetTruncVec N f = jetTruncVec N g := by
  funext c
  have e : (fun s => f s c) =ᶠ[𝓝 0] fun s => g s c := h.mono fun _ eq => congrFun eq c
  unfold jetTruncVec jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  simp only [ampTaylorCoeff,e.iteratedDeriv_eq m]

/-- From material branch data to the actual physical transition, uniformly
near each retained source point, including boundary directions. -/
private theorem physicalTransitionJetsFromMaterial (compactModelsInPhysicalBuffer : T_6_3_compact_models_in_physical_buffer) (physicalOverlapGermFromSkyGluing : T_4_2_sky_branch → T_4_2_sky_glue → T_6_3_physical_overlap_germ_from_sky_gluing) (physicalSkyOverlapBuffer_near : T_6_3_physical_sky_overlap_buffer_near) (rechartHitAngleAnalytic : T_6_3_rechart_hit_angle_analytic) (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (N : ℕ) (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ)
    (γ η : ℂ → Point → Point → ℂ → Point) (ρ R K T σ S L V : ℝ)
    (φ ψ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt) (i j : K5Chart) (z : P9Pt)
    (marked : CompactModelSkyOverlap i j z)
    (finite : ∀ᶠ e in 𝓝 (0:ℂ), IsHitFlowData (g e) (F e) (γ e) ρ R K T ∧
      IsHitTransition (F e) (γ e) T R P.physicalChart (φ e))
    (cartan : ∀ᶠ e in 𝓝 (0:ℂ), IsHitFlowData (h e) (G e) (η e) σ S L V ∧
      IsHitTransition (G e) (η e) V S P.physicalChart (ψ e)) :
    let w := generationFlatToPhysical z
    let c := P.physicalChart i
    let d := P.physicalChart j
    let A := fun u : ℂ × (Point × (ℂ × ℂ)) => skyBranch (F u.1) (γ u.1) T R u.2.1 d u.2.2
    let B := fun u : ℂ × (Point × (ℂ × ℂ)) => skyBranch (G u.1) (η u.1) V S u.2.1 d u.2.2
    ∀ r : ℝ, 0 < r →
    AnalyticAt ℂ A (overlapBranchArgument c d (0,w)) →
    AnalyticAt ℂ B (overlapBranchArgument c d (0,w)) →
    (∀ (x : Point) (a : ℂ × ℂ), ‖x‖ < r/5 → ‖a.1‖ < 5/4 → ‖a.2‖ < 5/4 →
      jetTruncVec N (fun e => (A (e,x,a)).1) = jetTruncVec N (fun e => (B (e,x,a)).1)) →
    AnalyticAt ℂ (fun u : ℂ × P9Pt => φ u.1 i j u.2) (0,w) ∧
    AnalyticAt ℂ (fun u : ℂ × P9Pt => ψ u.1 i j u.2) (0,w) ∧
    (∀ᶠ u : ℂ × P9Pt in 𝓝 (0,w),
      u.2 ∈ hitOverlap (F u.1) (γ u.1) T R c d ∧ u.2 ∈ hitOverlap (G u.1) (η u.1) V S c d) ∧
    ∀ᶠ v in 𝓝 w, jetTruncVec N (fun e => φ e i j v) = jetTruncVec N (fun e => ψ e i j v) := by
  intro w c d A B r hr regA regB material
  have bf := compactModelsInPhysicalBuffer P present i j z marked finite.self_of_nhds.1.1
  have bc := compactModelsInPhysicalBuffer P present i j z marked cartan.self_of_nhds.1.1
  have region := compactModelsInPhysicalBuffer P present i j z marked hr
  have f := physicalOverlapGermFromSkyGluing branch glue g F γ ρ R K T P.physicalChart φ finite i j w bf
  have k := physicalOverlapGermFromSkyGluing branch glue h G η σ S L V P.physicalChart ψ cartan i j w bc
  have arg := (overlapBranchArgumentAnalytic rechartHitAngleAnalytic) region
  have fa : AnalyticAt ℂ (fun u => (A (overlapBranchArgument c d u)).1) (0,w) := analyticAt_fst.comp (f := fun u => A (overlapBranchArgument c d u)) (regA.comp arg)
  have ka : AnalyticAt ℂ (fun u => (B (overlapBranchArgument c d u)).1) (0,w) := analyticAt_fst.comp (f := fun u => B (overlapBranchArgument c d u)) (regB.comp arg)
  refine ⟨fa.congr (f.mono fun _ h => h.2.symm),ka.congr (k.mono fun _ h => h.2.symm),
    (f.and k).mono (fun _ h => ⟨h.1.1,h.2.1⟩),?_⟩
  have ins : ContinuousAt (fun v : P9Pt => ((0:ℂ),v)) w := continuousAt_const.prodMk continuousAt_id
  filter_upwards [physicalSkyOverlapBuffer_near region,ins.tendsto.eventually (f.and k).eventually_nhds] with v buf near
  have vert : ContinuousAt (fun e : ℂ => (e,v)) 0 := continuousAt_id.prodMk continuousAt_const
  have trueReads := vert.tendsto.eventually near
  have eqF := hitJetCongr N (trueReads.mono fun _ h => h.1.2)
  have eqC := hitJetCongr N (trueReads.mono fun _ h => h.2.2)
  exact eqF.trans ((material _ _ buf.1 buf.2.2.2.2.2.1 buf.2.2.2.2.2.2).trans eqC.symm)

/-- The card `T_6_3_physical_transition_jets_from_material`. -/
theorem S_6_3_physical_transition_jets_from_material_v1
    (h1 : T_6_3_compact_models_in_physical_buffer)
    (h2 : T_6_3_physical_overlap_germ_from_sky_gluing)
    (h3 : T_6_3_physical_sky_overlap_buffer_near)
    (h4 : T_6_3_rechart_hit_angle_analytic)
    (h5 : T_4_2_sky_branch)
    (h6 : T_4_2_sky_glue) :
    T_6_3_physical_transition_jets_from_material := by
  unfold T_6_3_physical_transition_jets_from_material
  intro N P present g h F G γ η ρ R K T σ S L V φ ψ i j z marked finite cartan
  exact @physicalTransitionJetsFromMaterial h1 (fun _ _ => h2) h3 h4 h5 h6 N P present g h F G γ η ρ R K T σ S L V φ ψ i j z marked finite cartan

end ProjectiveTwistorEinsteinGerms.Cards
