module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_phase_homogeneous_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set Metric
open scoped Topology

private theorem phaseProjectionAnalytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun x : F1PhasePt => x.1 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp (i : Fin 3) : AnalyticAt ℂ (fun x : F1PhasePt => x.2 i) q :=
    ((ContinuousLinearMap.proj (R := ℂ) i).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  apply analyticAt_pi_iff.mpr
  intro a
  fin_cases a
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem phaseProjectionScale (q : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
    f1PhaseToContact (q.1, a • q.2) = f1PhaseToContact q := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha]

private lemma h4c1_phaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]


private lemma h4c1_symplect_comp {phi1 phi2 : P9Pt → P9Pt} {c1 c2 : P9Pt → ℂ}
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc1 : c1 (f1PhaseToContact q) ≠ 0) :
    f1ContactSymplect phi2 c2 (f1ContactSymplect phi1 c1 q) =
      f1ContactSymplect (fun y => phi2 (phi1 y)) (fun y => c2 (phi1 y) * c1 y) q := by
  dsimp only [f1ContactSymplect]
  rw [h4c1_phaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hc1) hq)]
  refine Prod.ext rfl (by ext i; fin_cases i <;> simp only [f1ContactToPhase, Matrix.cons_val_zero, mul_inv_rev] <;> ring)


private lemma h4c1_symplect_id {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactSymplect id (fun _ => 1) q = q := by
  ext i
  · fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact]
  · fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]

private theorem contactPhaseAnalytic (Z : ℂ → P9Pt → P9Pt) (c : ℂ → P9Pt → ℂ)
    (q : F1PhasePt) (hq : q ∈ f1ConicSector)
    (hZ : AnalyticAt ℂ (fun p : ℂ × P9Pt => Z p.1 p.2) (0, f1PhaseToContact q))
    (hc : AnalyticAt ℂ (fun p : ℂ × P9Pt => c p.1 p.2) (0, f1PhaseToContact q))
    (h0 : c 0 (f1PhaseToContact q) ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × F1PhasePt => f1ContactSymplect (Z p.1) (c p.1) p.2) (0, q) := by
  let J := fun p : ℂ × F1PhasePt => (p.1, f1PhaseToContact p.2)
  let Q := fun p : ℂ × F1PhasePt => Z p.1 (f1PhaseToContact p.2)
  let C := fun p : ℂ × F1PhasePt => c p.1 (f1PhaseToContact p.2)
  let hπ := phaseProjectionAnalytic q hq
  have hJ : AnalyticAt ℂ J (0, q) := analyticAt_fst.prod (hπ.comp_of_eq analyticAt_snd rfl)
  have hQ : AnalyticAt ℂ Q (0, q) := hZ.comp_of_eq hJ rfl
  have hC : AnalyticAt ℂ C (0, q) := hc.comp_of_eq hJ rfl
  let p₀ : (ℂ × F1PhasePt) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 3)).comp
      ((ContinuousLinearMap.snd ℂ F1Coord F1Coord).comp (ContinuousLinearMap.snd ℂ ℂ F1PhasePt))
  have hτ : AnalyticAt ℂ (fun p => (C p)⁻¹ * p₀ p) (0, q) :=
    (hC.inv h0).fun_mul (p₀.analyticAt (0, q))
  let pr (i : Fin 5) : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hQi (i : Fin 5) : AnalyticAt ℂ (fun p => Q p i) (0, q) :=
    ((pr i).analyticAt _).comp hQ
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact hQi 0
    · exact hQi 1
    · exact hQi 4
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact hτ
    · exact hτ.fun_mul (hQi 2)
    · exact hτ.fun_mul (hQi 3)

private theorem goodSectorNear (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    ∀ᶠ u in 𝓝 q, u ∈ f1ConicSector := by
  let p₀ : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
  exact p₀.continuous.continuousAt.eventually_ne hq

theorem S_9_7_contact_phase_homogeneous_inverse_v1_v1
    (hInvert : T_6_2_compact_parameter_inverse) : T_9_7_contact_phase_homogeneous_inverse_v1 := by
  intro Z c z hZ hc hZ0 hc0
  have hz0 : Z 0 z = z := by
    have h : z ∈ {y | Z 0 y = id y} := mem_of_mem_nhds hZ0
    exact h
  have hc1 : c 0 z = 1 := by
    have h : z ∈ {y | c 0 y = 1} := mem_of_mem_nhds hc0
    exact h
  let K : Set (ℂ × P9Pt) := {(0, z)}
  have hInj : InjOn (fun x : ℂ × P9Pt => (x.1, Z x.1 x.2)) K := by
    intro x hx y hy _
    have hx' : x = (0, z) := hx
    have hy' : y = (0, z) := hy
    exact hx'.trans hy'.symm
  have hA : ∀ x ∈ K, AnalyticAt ℂ (fun x : ℂ × P9Pt => Z x.1 x.2) x := by
    intro x hx
    have hx' : x = (0, z) := hx
    rwa [hx']
  have hD : ∀ x ∈ K, ∃ L : P9Pt ≃L[ℂ] P9Pt,
      HasFDerivAt (fun w => Z x.1 w) (L : P9Pt →L[ℂ] P9Pt) x.2 := by
    intro x hx
    have hx' : x = (0, z) := hx
    rw [hx']
    exact ⟨ContinuousLinearEquiv.refl ℂ P9Pt, (hasFDerivAt_id z).congr_of_eventuallyEq hZ0⟩
  obtain ⟨U, V, I, hU, hKU, hV, hKV, _, hLeft, hRight, hIA⟩ :=
    hInvert (fun x : ℂ × P9Pt => Z x.1 x.2) K isCompact_singleton hInj hA hD
  have hu : (0, z) ∈ U := hKU rfl
  have hv : (0, z) ∈ V := by
    have h := hKV (Set.mem_image_of_mem (fun x : ℂ × P9Pt => (x.1, Z x.1 x.2))
      (show (0, z) ∈ K from rfl))
    change (0, Z 0 z) ∈ V at h
    rwa [hz0] at h
  have hI0 : I (0, z) = z := by
    have h := hLeft (0, z) hu
    change I (0, Z 0 z) = z at h
    rwa [hz0] at h
  have hI := hIA (0, z) hv
  let cI := fun p : ℂ × P9Pt => (c p.1 (I p))⁻¹
  have hCIcol : AnalyticAt ℂ (fun p : ℂ × P9Pt => c p.1 (I p)) (0, z) :=
    hc.comp_of_eq (analyticAt_fst.prod hI) (Prod.ext rfl hI0)
  have hCIf : c 0 (I (0, z)) = 1 := by rw [hI0, hc1]
  have hCI : AnalyticAt ℂ cI (0, z) :=
    hCIcol.inv (by simpa only [hI0, hc1] using (one_ne_zero : (1 : ℂ) ≠ 0))
  refine ⟨I, hI0, hI, ?_⟩
  intro q hq hqz
  let Φ := fun ε => f1ContactSymplect (Z ε) (c ε)
  let Ψ := fun ε => f1ContactSymplect (fun y => I (ε, y)) (fun y => cI (ε, y))
  have hΦ : AnalyticAt ℂ (fun p : ℂ × F1PhasePt => Φ p.1 p.2) (0, q) := by
    apply contactPhaseAnalytic (Z := Z) (c := c) q hq
    · rwa [hqz]
    · rwa [hqz]
    · rw [hqz, hc1]
      exact one_ne_zero
  have hΨ : AnalyticAt ℂ (fun p : ℂ × F1PhasePt => Ψ p.1 p.2) (0, q) := by
    apply contactPhaseAnalytic (Z := fun ε y => I (ε, y)) (c := fun ε y => cI (ε, y)) q hq
    · rwa [hqz]
    · rwa [hqz]
    · rw [hqz]
      have hNZ : c 0 (I (0, z)) ≠ 0 := by rw [hCIf]; exact one_ne_zero
      exact inv_ne_zero hNZ
  let A := fun u : ℂ × F1PhasePt => (u.1, f1PhaseToContact u.2)
  have hπ := phaseProjectionAnalytic q hq
  have hA : ContinuousAt A (0, q) :=
    (analyticAt_fst.prod (hπ.comp_of_eq analyticAt_snd rfl)).continuousAt
  have hA0 : A (0, q) = (0, z) := Prod.ext rfl hqz
  have hΦflat : Φ 0 =ᶠ[𝓝 q] id := by
    have hCN : ∀ᶠ u in 𝓝 q, c 0 (f1PhaseToContact u) = 1 :=
      hπ.continuousAt.eventually (hqz.symm ▸ hc0)
    have hZN : ∀ᶠ u in 𝓝 q, Z 0 (f1PhaseToContact u) = f1PhaseToContact u :=
      hπ.continuousAt.eventually (hqz.symm ▸ hZ0)
    filter_upwards [goodSectorNear q hq, hCN, hZN] with u hu hcu hzu
    have h := h4c1_symplect_id hu
    change f1ContactToPhase (Z 0 (f1PhaseToContact u)) ((c 0 (f1PhaseToContact u))⁻¹ * u.2 0) = u
    rw [hzu, hcu]
    exact h
  have hΦ0 : Φ 0 q = q := by
    have h : q ∈ {u | Φ 0 u = id u} := mem_of_mem_nhds hΦflat
    exact h
  have hCone : ∀ᶠ p in 𝓝 ((0 : ℂ), q), p.2 ∈ f1ConicSector :=
    continuous_snd.continuousAt.eventually (goodSectorNear q hq)
  have hUn : U ∈ 𝓝 (A (0, q)) := by rw [hA0]; exact hU.mem_nhds hu
  have hVn : V ∈ 𝓝 (A (0, q)) := by rw [hA0]; exact hV.mem_nhds hv
  have hCne : ∀ᶠ p : ℂ × P9Pt in 𝓝 (A (0, q)), c p.1 p.2 ≠ 0 := by
    rw [hA0]
    exact hc.continuousAt.eventually_ne (hc1.symm ▸ one_ne_zero)
  have hCIne : ∀ᶠ p : ℂ × P9Pt in 𝓝 (A (0, q)), c p.1 (I p) ≠ 0 := by
    rw [hA0]
    exact hCIcol.continuousAt.eventually_ne (hCIf.symm ▸ one_ne_zero)
  have hLeftJoint : ∀ᶠ p in 𝓝 ((0 : ℂ), q), Ψ p.1 (Φ p.1 p.2) = p.2 := by
    have hU' := hA.eventually hUn
    have hC' := hA.eventually hCne
    filter_upwards [hCone, hU', hC'] with p hp hpu hpc
    have h := hLeft (A p) hpu
    change I (p.1, Z p.1 (f1PhaseToContact p.2)) = f1PhaseToContact p.2 at h
    have hcNZ : c p.1 (f1PhaseToContact p.2) ≠ 0 := hpc
    change f1ContactSymplect (fun y => I (p.1, y)) (fun y => (c p.1 (I (p.1, y)))⁻¹)
      (f1ContactSymplect (Z p.1) (c p.1) p.2) = p.2
    rw [h4c1_symplect_comp hp hcNZ]
    dsimp only [f1ContactSymplect]
    rw [h, inv_mul_cancel₀ hcNZ]
    exact h4c1_symplect_id hp
  have hRightJoint : ∀ᶠ p in 𝓝 ((0 : ℂ), q), Φ p.1 (Ψ p.1 p.2) = p.2 := by
    have hV' := hA.eventually hVn
    have hC' := hA.eventually hCIne
    filter_upwards [hCone, hV', hC'] with p hp hpv hpc
    have h := hRight (A p) hpv
    change Z p.1 (I (p.1, f1PhaseToContact p.2)) = f1PhaseToContact p.2 at h
    have hcNZ : c p.1 (I (p.1, f1PhaseToContact p.2)) ≠ 0 := hpc
    change f1ContactSymplect (Z p.1) (c p.1)
      (f1ContactSymplect (fun y => I (p.1, y)) (fun y => (c p.1 (I (p.1, y)))⁻¹) p.2) = p.2
    rw [h4c1_symplect_comp hp (inv_ne_zero hcNZ)]
    dsimp only [f1ContactSymplect]
    rw [h, mul_inv_cancel₀ hcNZ]
    exact h4c1_symplect_id hp
  refine ⟨hΦ, hΨ, hΦflat, hLeftJoint, hRightJoint, ?_, ?_, ?_⟩
  · rw [nhds_prod_eq, Filter.eventually_prod_iff] at hLeftJoint
    obtain ⟨E₀, hE, W₀, hW, hEW⟩ := hLeftJoint
    exact hE.mono fun ε hε => hW.mono fun _ hw => hEW hε hw
  · rw [nhds_prod_eq, Filter.eventually_prod_iff] at hRightJoint
    obtain ⟨E₀, hE, W₀, hW, hEW⟩ := hRightJoint
    obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hW
    have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, q)) 0 := analyticAt_id.prod analyticAt_const
    have hMov := (hΦ.comp_of_eq hLine rfl).continuousAt
    have hCen : ball q r ∈ 𝓝 (Φ 0 q) := by
      rw [hΦ0]
      exact isOpen_ball.mem_nhds (mem_ball_self hr)
    have hCenter : ∀ᶠ ε in 𝓝 (0 : ℂ), Φ ε q ∈ ball q r := hMov.eventually hCen
    filter_upwards [hE, hCenter] with ε he hq'
    have hNear : ∀ᶠ w in 𝓝 (Φ ε q), w ∈ ball q r := isOpen_ball.mem_nhds hq'
    exact hNear.mono fun _ hw => hEW he (hBall hw)
  · intro ε a u ha
    let Zh := fun w => I (ε, w)
    let ch := fun w => cI (ε, w)
    change f1ContactSymplect Zh ch (u.1, a • u.2) =
      ((f1ContactSymplect Zh ch u).1, a • (f1ContactSymplect Zh ch u).2)
    unfold f1ContactSymplect
    rw [phaseProjectionScale u a ha]
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring

end ProjectiveTwistorEinsteinGerms.Cards

end
