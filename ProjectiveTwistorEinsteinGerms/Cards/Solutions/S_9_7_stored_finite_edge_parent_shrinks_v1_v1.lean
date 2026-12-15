module

public import Mathlib.Tactic.FinCases
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_compact_contact_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_finite_edge_parent_shrinks_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

private theorem edgeParent_project (z : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase z t) = z := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

theorem S_9_7_stored_finite_edge_parent_shrinks_v1_v1
    (hParents : T_9_7_stored_compact_contact_parents_v1) : T_9_7_stored_finite_edge_parent_shrinks_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB R hR hRT A A₀ tube η _ i j C U V h
  let R' := (R + B.Tc) / 2
  have hRR' : R < R' := by dsimp [R']; linarith
  have hR'T : R' < B.Tc := by dsimp [R']; linarith
  obtain ⟨Ω₀, O, hΩ₀, hRet₀, hΩB, hO⟩ :=
    hParents P a W B ℓ ℓMax K Cc ha hP hW hB R' (hR.trans hRR') hR'T
  let Q := Metric.closedBall (0 : ℂ) R
  let L := a.retained ×ˢ Q
  let D := Ω₀ ×ˢ Metric.ball (0 : ℂ) R'
  have hL : IsCompact L := ha.2.1.prod (isCompact_closedBall _ _)
  have hLD : L ⊆ D := prod_mono hRet₀ (closedBall_subset_ball hRR')
  have hD : IsOpen D := hΩ₀.prod isOpen_ball
  have hPsub : D ⊆ Ω₀ ×ˢ Metric.closedBall (0 : ℂ) R' := prod_mono Subset.rfl ball_subset_closedBall
  have hTime : Q ⊆ Metric.closedBall (0 : ℂ) R' := closedBall_subset_closedBall hRR'.le
  let F := fun e (x : (GenerationParam k × ℂ) × P9Pt) => storedPoint (B.Y x.1.1 x.1.2) (i e) (j e) x.2
  have hOne (e : η) :
      ∃ (G₀ : Set (GenerationParam k)) (G₁ : Set P9Pt),
        IsOpen G₀ ∧ a.retained ⊆ G₀ ∧ IsOpen G₁ ∧ C e ⊆ G₁ ∧ G₁ ⊆ U e ∧ G₁ ⊆ O (i e) (j e) ∧
        ∀ p ∈ G₀, ∀ t ∈ Q, MapsTo (fun z => F e ((p,t), z)) G₁ (V e) := by
    obtain ⟨hC, hCore, hU, hCU, hV, hCV⟩ := h e
    obtain ⟨hOpen, hIn, hAna, _, _, hRead⟩ := hO (i e) (j e)
    let Z := U e ∩ O (i e) (j e)
    let Good := (D ×ˢ Z) ∩ F e ⁻¹' V e
    have hZ : IsOpen Z := hU.inter hOpen
    have hLCZ : C e ⊆ Z := fun _ hz => ⟨hCU hz, hIn (hCore hz)⟩
    have hGood : IsOpen Good :=
      (hAna.mono (prod_mono hPsub inter_subset_right)).continuousOn.isOpen_inter_preimage (hD.prod hZ) hV
    have hSeed : L ×ˢ C e ⊆ Good := by
      rintro ⟨⟨p, t⟩, z⟩ ⟨hpT, hz⟩
      have hRead' := hRead p (hRet₀ hpT.1) t (hTime hpT.2) z (hIn (hCore hz))
      refine ⟨⟨hLD hpT, hLCZ hz⟩, ?_⟩
      change F e ((p,t), z) ∈ V e
      have hEq : F e ((p,t), z) = k5Transition (i e) (j e) z := hRead'.2.2.2.2.2.2 (hCore hz)
      rw [hEq]
      exact hCV hz
    obtain ⟨L', K', hL', hK', hLL', hCK', hProd⟩ := generalized_tube_lemma hL hC hGood hSeed
    obtain ⟨G₀, Q', hG₀, _, hRet, hQQ', hGQ⟩ :=
      generalized_tube_lemma ha.2.1 (isCompact_closedBall (0 : ℂ) R) hL' hLL'
    refine ⟨G₀, K' ∩ Z, hG₀, hRet, hK'.inter hZ, fun _ hz => ⟨hCK' hz, hLCZ hz⟩,
      inter_subset_right.trans inter_subset_left, inter_subset_right.trans inter_subset_right, ?_⟩
    intro p hp t ht z hz
    exact (hProd ⟨hGQ ⟨hp, hQQ' ht⟩, hz.1⟩).2
  choose G₀ G hOpen₀ hRet hOpen hCore hSub hOsub hImage using hOne
  let Ω := Ω₀ ∩ ⋂ e : η, G₀ e
  refine ⟨Ω, G, hΩ₀.inter (isOpen_iInter_of_finite hOpen₀),
    fun p hp => ⟨hRet₀ hp, mem_iInter.mpr fun e => hRet e hp⟩, inter_subset_left.trans hΩB, ?_⟩
  intro e
  obtain ⟨_, _, _, _, hZero, hRead⟩ := hO (i e) (j e)
  refine ⟨hOpen e, hCore e, hSub e, ?_, ?_⟩
  · intro p hp q hq
    let z := f1PhaseToContact q
    have hPoint : storedPoint (B.Y p 0) (i e) (j e) z = k5Transition (i e) (j e) z :=
      (hZero p hp.1).1 (hOsub e hq.2)
    have hMult : B.Y p 0 (.multiplier (i e) (j e) false) z = k5Multiplier (i e) (j e) z :=
      (hZero p hp.1).2 (hOsub e hq.2)
    exact congrArg₂ f1ContactToPhase hPoint (congrArg (fun c : ℂ => c⁻¹ * q.2 0) hMult)
  · intro p hp t ht q hq
    let z := f1PhaseToContact q
    let c := B.Y p t (.multiplier (i e) (j e) false) z
    let w := F e ((p,t), z)
    have hRead' := hRead p hp.1 t (hTime ht) z (hOsub e hq.2)
    have hc : c ≠ 0 := right_ne_zero_of_mul (by rw [hRead'.2.2.2.2.2.1]; exact one_ne_zero)
    have hScale : c⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq.1
    have hTarget : w ∈ V e := hImage e p (mem_iInter.mp hp.2 e) t ht hq.2
    have hProj : f1PhaseToContact (A (i e) (j e) p t q) = w := edgeParent_project w hScale
    refine ⟨hRead'.1, ⟨hScale, ?_⟩, hProj⟩
    rw [hProj]
    exact hTarget

end ProjectiveTwistorEinsteinGerms.Cards

end
