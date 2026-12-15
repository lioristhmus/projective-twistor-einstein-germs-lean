module

public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_compact_phase_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_compact_contact_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_compact_model_chart_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology Matrix

private theorem storedPaths_phase_projection (z : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase z t) = z := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

set_option maxHeartbeats 750000 in
theorem S_9_7_stored_compact_phase_paths_v1_v1
    (hParents : T_9_7_stored_compact_contact_parents_v1)
    (hCore : T_9_7_compact_model_chart_core_v1) (hFlat : T_5_flat_charts_cocycle) :
    T_9_7_stored_compact_phase_paths_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB R hR hRB
  obtain ⟨Ω, O, hΩ, hRet, hΩB, hPair⟩ := hParents P a W B ℓ ℓMax K Cc ha hP hW hB R hR hRB
  refine ⟨Ω, O, hΩ, hRet, hΩB, fun i j => ⟨(hPair i j).1, (hPair i j).2.1⟩, ?_, ?_⟩
  · intro i j p₀ hp₀ q hq
    obtain ⟨hPoint, hMultiplier⟩ := (hPair i j).2.2.2.2.1 p₀ hp₀
    have hp : storedPoint (B.Y p₀ 0) i j (f1PhaseToContact q) =
        k5Transition i j (f1PhaseToContact q) := hPoint hq.2
    have hc : B.Y p₀ 0 (.multiplier i j false) (f1PhaseToContact q) =
        k5Multiplier i j (f1PhaseToContact q) := hMultiplier hq.2
    unfold f1ContactSymplect
    rw [hp, hc]
  intro E γ χ _ _ _ C p τ hC hp hτ hpC hτC J i₀ path V C₀ hV D A L tube contactDomain phaseDomain
  have hD : IsOpen D := (hΩ.preimage hp).inter
    (isOpen_iInter_of_finite fun b => isOpen_ball.preimage (hτ b))
  have hCD : C ⊆ D := fun _ he =>
    ⟨hRet (hpC he), mem_iInter.mpr fun b => hτC b he⟩
  have hParam {e : E} (he : e ∈ D) (b : χ) : τ b e ∈ Metric.closedBall (0 : ℂ) R :=
    ball_subset_closedBall (mem_iInter.mp he.2 b)
  have hRead (i j : J) (b : χ) (e : E) (he : e ∈ D) (z : P9Pt) (hz : z ∈ O i.1 j.1) :=
    (hPair i.1 j.1).2.2.2.2.2 (p e) he.1 (τ b e) (hParam he b) z hz
  have hCont (i j : J) (b : χ) :
      ContinuousOn (fun x : E × P9Pt => (x.1, A i j b x.1 x.2)) (D ×ˢ O i.1 j.1) := by
    let X : (GenerationParam k × ℂ) × P9Pt → P9Pt := fun x => storedPoint (B.Y x.1.1 x.1.2) i.1 j.1 x.2
    let I : E × P9Pt → (GenerationParam k × ℂ) × P9Pt := fun x => ((p x.1, τ b x.1), x.2)
    have hI : Continuous I := ((hp.comp continuous_fst).prodMk ((hτ b).comp continuous_fst)).prodMk continuous_snd
    have hXI : ContinuousOn (X ∘ I) (D ×ˢ O i.1 j.1) :=
      (hPair i.1 j.1).2.2.1.continuousOn.comp hI.continuousOn (fun _ hx => ⟨⟨hx.1.1, hParam hx.1 b⟩, hx.2⟩)
    exact continuous_fst.continuousOn.prodMk hXI
  have hOpen (b : γ) (l : List (J × χ)) : ∀ i : J, IsOpen (contactDomain b l i) := by
    induction l with
    | nil =>
      intro i
      exact hD.prod (hV b i).1
    | cons edge l ih =>
      intro i
      exact (hCont i edge.1 edge.2).isOpen_inter_preimage (hD.prod (hPair i.1 edge.1.1).1)
        (ih edge.1)
  have hCoreData := hCore.2 J i₀.1 Subtype.val
  have hC₀ : IsCompact C₀ := hCoreData.1
  have hSeed (b : γ) (l : List (J × χ)) (e : E) (he : e ∈ C) (z : P9Pt) (hz : z ∈ C₀) :
      ∀ i : J, (e, k5Transition i₀.1 i.1 z) ∈ contactDomain b l i := by
    induction l with
    | nil =>
      intro i
      exact ⟨hCD he, (hV b i).2 hz⟩
    | cons edge l ih =>
      intro i
      let y := k5Transition i₀.1 i.1 z
      obtain ⟨hy, hNext⟩ := hCoreData.2 z hz i edge.1
      have hyO : y ∈ O i.1 edge.1.1 := (hPair i.1 edge.1.1).2.1 hy
      have hyA : A i edge.1 edge.2 e y = k5Transition i₀.1 edge.1.1 z :=
        ((hRead i edge.1 edge.2 e (hCD he) y hyO).2.2.2.2.2.2 hy).trans hNext
      change (e, y) ∈ (D ×ˢ O i.1 edge.1.1) ∩
        (fun x : E × P9Pt => (x.1, A i edge.1 edge.2 x.1 x.2)) ⁻¹' contactDomain b l edge.1
      refine ⟨⟨hCD he, hyO⟩, ?_⟩
      change (e, A i edge.1 edge.2 e y) ∈ contactDomain b l edge.1
      rw [hyA]
      exact ih edge.1
  let Full := ⋂ b : γ, contactDomain b (path b) i₀
  have hFull : IsOpen Full := isOpen_iInter_of_finite fun b => hOpen b (path b) i₀
  have hIn : C ×ˢ C₀ ⊆ Full := by
    rintro ⟨e, z⟩ ⟨he, hz⟩
    refine mem_iInter.mpr fun b => ?_
    have h := hSeed b (path b) e he z hz i₀
    rw [(hFlat.1 i₀.1 z).2.1] at h
    exact h
  obtain ⟨G, U, hG, hU, hCG, hKU, hGU⟩ := generalized_tube_lemma hC hC₀ hFull hIn
  obtain ⟨δ, hδ, hThick⟩ := hC₀.exists_cthickening_subset_open hU hKU
  have hPhase (b : γ) (l : List (J × χ)) (e : E) :
      ∀ (i : J) (q : F1PhasePt), q ∈ f1ConicSector →
        (e, f1PhaseToContact q) ∈ contactDomain b l i → (e, q) ∈ phaseDomain b l i := by
    induction l with
    | nil =>
      intro i q hq hg
      exact ⟨hg.1, hq, hg.2⟩
    | cons edge l ih =>
      intro i q hq hg
      let y := f1PhaseToContact q
      have he : e ∈ D := hg.1.1
      have hy : y ∈ O i.1 edge.1.1 := hg.1.2
      have h := hRead i edge.1 edge.2 e he y hy
      let c := B.Y (p e) (τ edge.2 e) (.multiplier i.1 edge.1.1 false) y
      have hc : c ≠ 0 := right_ne_zero_of_mul_eq_one h.2.2.2.2.2.1
      have ht : c⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
      have hs : L i edge.1 edge.2 e q ∈ f1ConicSector := ht
      have hw : f1PhaseToContact (L i edge.1 edge.2 e q) = A i edge.1 edge.2 e y :=
        storedPaths_phase_projection _ ht
      have htail : (e, f1PhaseToContact (L i edge.1 edge.2 e q)) ∈ contactDomain b l edge.1 := by
        rw [hw]
        exact hg.2
      exact ⟨⟨⟨he, hq, hy⟩, h.1⟩, ih edge.1 (L i edge.1 edge.2 e q) hs htail⟩
  refine ⟨G ∩ D, δ, hG.inter hD, fun _ he => ⟨hCG he, hCD he⟩, inter_subset_right, hδ, ?_⟩
  intro b
  have hBase : (G ∩ D) ×ˢ Metric.cthickening δ C₀ ⊆ contactDomain b (path b) i₀ := fun _ h =>
    mem_iInter.mp (hGU ⟨h.1.1, hThick h.2⟩) b
  exact ⟨hBase, fun _ h => hPhase b (path b) _ i₀ _ h.2.1 (hBase ⟨h.1, h.2.2⟩)⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
