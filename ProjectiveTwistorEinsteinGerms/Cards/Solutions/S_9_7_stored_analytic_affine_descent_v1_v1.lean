module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_analytic_operator_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_inverse_affine_translation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_phase_cocycle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_affine_first_unit_analytic_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_2_first_unit_torsor_and_moyal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_analytic_affine_descent_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set

theorem S_9_7_stored_analytic_affine_descent_v1_v1
    (hDescent : T_9_7_stored_analytic_operator_descent_v1)
    (hAffine : T_9_7_stored_inverse_affine_translation_v1)
    (hCocycle : T_9_7_stored_phase_cocycle_v1)
    (hRep : T_9_7_affine_first_unit_analytic_v1)
    (hFirst : T_f_2_first_unit_torsor_and_moyal_v1) :
    T_9_7_stored_analytic_affine_descent_v1 := by
  intro k P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT isFwd hOrient hDiag
    E A A₀ Φ Ψ H tube C₂ C₃ C₄
  obtain ⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
    hΩ, hRet, hΩB, hO, h3, h4, hF4, hF6, hActual, hUnits⟩ :=
    hDescent P a W B ℓ ℓMax K Cc ha hP hW hB Rs Re hRs hRe hRT isFwd hOrient hDiag
  let B_fwd : K5Chart → K5Chart → ℂ → E → F1ZSym := fun i j s μ =>
    f1OfDrop 1 (f1SkewLift (H i j s μ))
  let φ : K5Chart → K5Chart → ℂ → E → ℤ → F1ZSym → F1ZSym := fun i j s μ =>
    f4OrientedOverlapMap isFwd h5K5RefOp (fun u v b => B_fwd u v b μ)
      (fun u v b => Φ u v b μ) (fun u v b => Ψ u v b μ) i j s
  have hParIncl (i j : K5Chart) : O i j ⊆ O_par i j := by
    obtain ⟨_, _, _, _, _, _, hDomains, _⟩ := hF4
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub⟩ := hDomains i j
    exact hSub
  have hSet (i j : K5Chart) : IsOpen (O i j) ∧ f1IsConic (O i j) ∧ O i j ⊆ f1ConicSector := by
    obtain ⟨_, _, _, _, hAtlas, hSector, _⟩ := hF4
    obtain ⟨hOpen, hConic, hSub⟩ := hAtlas.2.1 i j
    exact ⟨hOpen, hConic, hSub.trans (hSector i)⟩
  refine ⟨Ω, O_big, O_src_big, O_src, O_mid, O_tgt, O_par, O, O3_par, O3, O4,
    hΩ, hRet, hΩB, hO, h3, h4, hF4, hF6, hActual, ?_⟩
  intro i j s hs μ hμ Y c b X Hg
  let ε := s * μ.1
  have hp := hΩB hμ.2
  have ht' : ε ∈ Metric.ball (0 : ℂ) (Rs * Re) := by
    apply mem_ball_zero_iff.mpr
    rw [show ε = s * μ.1 from rfl, norm_mul]
    exact mul_lt_mul' (mem_ball_zero_iff.mp hs).le (mem_ball_zero_iff.mp hμ.1)
      (norm_nonneg _) (zero_lt_one.trans hRs)
  have ht := closedBall_subset_closedBall hRT.le (ball_subset_closedBall ht')
  have hAt (q : F1PhasePt) (hq : q ∈ O i j) :
      f1PhaseToContact q ∈ (B.ray μ.2 ε).2.1 i j ∧ A i j μ.2 ε q ∈ tube (B.D.chart j) :=
    ⟨(hActual i j s hs μ hμ q (hParIncl i j hq)).1,
      (hActual i j s hs μ hμ q (hParIncl i j hq)).2.1⟩
  have hBAt (q : F1PhasePt) (hq : q ∈ O i j) :
      AnalyticAt ℂ (fun z : P9Pt => b z) (f1PhaseToContact q) := by
    let z := f1PhaseToContact q
    let read := fun x : GenerationParam k × ℂ × P9Pt =>
      -B.Y x.1 x.2.1 (.multiplier i j false) x.2.2 *
        (storedAffine (B.Y x.1 x.2.1) i j (x.2.2, 0)).2
    have hRead : AnalyticAt ℂ read (μ.2, ε, z) := (hAffine P a W B ℓ ℓMax K Cc hB μ.2 hp ε ht
      i j z (hAt q hq).1).1
    have hJ : AnalyticAt ℂ (fun w : P9Pt => (μ.2, ε, w)) z :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    exact hRead.comp_of_eq hJ rfl
  obtain ⟨hHg, hHgClass, hHgLog⟩ :=
    hRep (O i j) b (hSet i j).1 (hSet i j).2.1 (hSet i j).2.2 hBAt
  refine ⟨hHg, hHgClass, hHgLog, ?_⟩
  intro τ_j F hF hFClass hFLog G
  obtain ⟨hPhiFClass, hPhiFLog⟩ := hUnits i j s hs μ hμ F hF hFClass
  have hProd := hFirst.2.2.1 (O i j) Hg _ (f1InvHomLift b) (hSet i j).1 hHgClass hPhiFClass
  have hLog (q : F1PhasePt) (hq : q ∈ O i j) :
      f1UnitLog G q = (q.2 0)⁻¹ * (c (f1PhaseToContact q) * τ_j (X (f1PhaseToContact q)) +
        b (f1PhaseToContact q)) := by
    have hq' := hAt q hq
    have hProj : f1PhaseToContact (A i j μ.2 ε q) = X (f1PhaseToContact q) := by
      exact ((hCocycle P a W B ha hB.1 μ.2 hp ε ht).2.1 i j q ⟨(hSet i j).2.2 hq, hq'.1⟩).2.2
    have he := hFLog hq'.2
    have hLogA : f1UnitLog F (A i j μ.2 ε q) =
        (q.2 0)⁻¹ * (c (f1PhaseToContact q) * τ_j (X (f1PhaseToContact q))) := by
      rw [he]
      unfold f1InvHomLift
      rw [hProj]
      change ((c (f1PhaseToContact q))⁻¹ * q.2 0)⁻¹ * τ_j (X (f1PhaseToContact q)) = _
      rw [mul_inv_rev, inv_inv, mul_assoc]
    calc
      f1UnitLog G q = f1UnitLog Hg q + f1UnitLog (φ i j s μ 0 F) q := hProd.2.1 q hq
      _ = (q.2 0)⁻¹ * (c (f1PhaseToContact q) * τ_j (X (f1PhaseToContact q)) +
          b (f1PhaseToContact q)) := by
        rw [hHgLog hq, hPhiFLog q hq, hLogA]
        unfold f1InvHomLift
        ring
  refine ⟨hProd.1, hLog, ?_⟩
  intro q hq t ht' z hEq
  have hInv : c z * (storedAffine Y i j (z, t)).2 + b z = t :=
    ((hAffine P a W B ℓ ℓMax K Cc hB μ.2 hp ε ht i j z (hAt q hq).1).2.2.1 t ht').2
  rw [hLog q hq]
  change (q.2 0)⁻¹ * (c z * τ_j (X z) + b z) = _
  rw [hEq, hInv]

end ProjectiveTwistorEinsteinGerms.Cards

end
