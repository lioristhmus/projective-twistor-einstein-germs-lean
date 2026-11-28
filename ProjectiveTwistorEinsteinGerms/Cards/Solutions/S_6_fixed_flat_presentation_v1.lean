module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_fixed_flat_presentation
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

private theorem ffp_inverseCharts (z : P9Pt) :
    generationFlatFromPhysical (generationFlatToPhysical z) = z ∧
    generationFlatToPhysical (generationFlatFromPhysical z) = z := by
  constructor <;> funext q <;> fin_cases q <;>
    simp [generationFlatFromPhysical, generationFlatToPhysical]

private theorem ffp_forwardAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatToPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 3).fun_neg
  · exact proj 1
  · exact (proj 0).fun_add ((proj 4).fun_mul (proj 3))
  · exact (proj 2).fun_neg
  · exact (proj 4).fun_neg

private theorem ffp_inverseAnalytic (z : P9Pt) : AnalyticAt ℂ generationFlatFromPhysical z := by
  have proj (i : Fin 5) : AnalyticAt ℂ (fun y : P9Pt => y i) z :=
    (ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt z
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact (proj 2).fun_sub ((proj 4).fun_mul (proj 0))
  · exact proj 1
  · exact (proj 3).fun_neg
  · exact (proj 0).fun_neg
  · exact (proj 4).fun_neg

private theorem ffp_hilbertInFixedCoordinates (i : K5Chart) (z v : P9Pt) :
    hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) fixedFlatPhysicalChart i
      (generationFlatToPhysical z) v =
    generationHilbertFrameSign i * (z 4 * v 0 + z 2 * v 1 + v 2) := by
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;>
    norm_num [hilbertForm, hilbertCovec, hitCoordCLM, canonDir, fixedFlatPhysicalChart,
      generationHilbertFrameSign, generationFlatToPhysical, nullDir, hitDir, p1Spinor, p1Hat,
      p1Other, FixedTangent.metric, epsilonLower, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem ffp_signedHilbertPullback (i : K5Chart) (z : P9Pt) :
    (generationHilbertFrameSign i •
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) fixedFlatPhysicalChart i
          (generationFlatToPhysical z)).comp (fderiv ℂ generationFlatToPhysical z) =
      k5AlphaCLM z := by
  ext v
  have hd := (ffp_forwardAnalytic z).differentiableAt
  have fd (i : Fin 5) : fderiv ℂ generationFlatToPhysical z v i =
      fderiv ℂ (fun y => generationFlatToPhysical y i) z v :=
    congrArg (fun M : P9Pt →L[ℂ] ℂ => M v) (fderiv_apply hd i).symm
  have a0 : fderiv ℂ generationFlatToPhysical z v 0 = -v 3 := by
    have h : HasFDerivAt (fun y => generationFlatToPhysical y 0)
        (-(ContinuousLinearMap.proj 3 : P9Pt →L[ℂ] ℂ)) z :=
      (hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) z).neg
    rw [fd 0, h.fderiv]
    rfl
  have a1 : fderiv ℂ generationFlatToPhysical z v 1 = v 1 := by
    have h : HasFDerivAt (fun y => generationFlatToPhysical y 1)
        (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) z := hasFDerivAt_apply (𝕜 := ℂ) (1 : Fin 5) z
    rw [fd 1, h.fderiv]
    rfl
  have a2 : fderiv ℂ generationFlatToPhysical z v 2 = v 0 + z 4 * v 3 + z 3 * v 4 := by
    have h := (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin 5) z).fun_add
      ((hasFDerivAt_apply (𝕜 := ℂ) (4 : Fin 5) z).fun_mul
        (hasFDerivAt_apply (𝕜 := ℂ) (3 : Fin 5) z))
    rw [fd 2]
    change fderiv ℂ (fun y : P9Pt => y 0 + y 4 * y 3) z v = _
    rw [h.fderiv]
    change v 0 + (z 4 * v 3 + z 3 * v 4) = _
    ring
  rw [ContinuousLinearMap.comp_apply, smul_apply,
    ffp_hilbertInFixedCoordinates, a0, a1, a2]
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;> simp [generationHilbertFrameSign, k5AlphaCLM] <;> ring

private theorem ffp_presentation
    (liftCorrection : (m : ℕ) → D5C m → K5Chart → K5Chart → P9Pt → ℂ)
    (repair : (K5Chart → K5Chart → K5Chart → P9Pt → ℂ) → K5Chart → K5Chart → P9Pt → ℂ) :
    IsGenerationPresentation (fixedFlatGenerationPresentation liftCorrection repair) := by
  unfold IsGenerationPresentation
  refine ⟨?_, ?_, ?_, fun _ => rfl, rfl, rfl, 1, 2, by norm_num, by norm_num, ?_⟩
  · change (0 : Fin 4) < 2
    decide
  · change (0 : Fin 4) < 1
    decide
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [fixedFlatGenerationPresentation, wChartNumber] at h ⊢
  · intro i
    exact ⟨fun z _ => ffp_forwardAnalytic z, fun z _ =>
      ⟨ffp_inverseAnalytic (generationFlatToPhysical z), (ffp_inverseCharts z).1,
        ffp_signedHilbertPullback i z⟩⟩

private theorem ffp_algebraOnOverlap (i j : K5Chart) (z : P9Pt) (hz : z ∈ k5Overlap i j) :
    fixedFlatHitSpeed i j z ≠ 0 ∧
    fixedFlatPosition j (k5Transition i j z) =
      fixedFlatPosition i z + fixedFlatHitTime i j z • fixedFlatDirection i z ∧
    fixedFlatDirection i z = fixedFlatHitSpeed i j z • fixedFlatDirection j (k5Transition i j z) ∧
    (generationHilbertFrameSign j / generationHilbertFrameSign i) * (fixedFlatHitSpeed i j z)⁻¹ =
      k5Multiplier i j z := by
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  obtain ⟨hζ, hρ⟩ := hz
  have nonzeroSpeed : fixedFlatHitSpeed (a, b) (c, d) z ≠ 0 := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [fixedFlatHitSpeed, flatHitPivot, fixedFlatPhysicalChart,
        fixedFlatDirection, generationFlatToPhysical, hitDir, nullDir, p1Spinor, p1Hat]
  refine ⟨nonzeroSpeed, ?_, ?_, ?_⟩
  · funext p
    obtain ⟨u, v⟩ := p
    cases a <;> cases b <;> cases c <;> cases d <;> fin_cases u <;> fin_cases v <;>
      simp_all [fixedFlatHitTime, fixedFlatHitSpeed, fixedFlatPosition, fixedFlatDirection,
        fixedFlatPhysicalChart, flatHitPivot, generationFlatToPhysical, hitBase, hitDir,
        p1Hat, p1Other, nullDir, p1Spinor, k5Transition, k5FlipKappa, k5FlipPi,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> field_simp <;> ring
  · funext p
    obtain ⟨u, v⟩ := p
    cases a <;> cases b <;> cases c <;> cases d <;> fin_cases u <;> fin_cases v <;>
      simp_all [fixedFlatHitSpeed, fixedFlatDirection, fixedFlatPhysicalChart, flatHitPivot,
        generationFlatToPhysical, hitDir, p1Hat, nullDir, p1Spinor,
        k5Transition, k5FlipKappa, k5FlipPi, Pi.smul_apply, smul_eq_mul] <;> field_simp
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [generationHilbertFrameSign, fixedFlatHitSpeed, fixedFlatDirection,
        fixedFlatPhysicalChart, flatHitPivot, generationFlatToPhysical, hitDir, p1Hat, nullDir,
        p1Spinor, k5Multiplier]

private theorem ffp_slicePositions (c : Bool × Bool) (w : P9Pt) :
    hitBase c w (flatHitPivot c) = 0 ∧
    hitBase c w (p1Other c.1, p1Hat c.2) = w 0 ∧
    hitBase c w (p1Hat c.1, p1Other c.2) = w 1 ∧
    hitBase c w (p1Other c.1, p1Other c.2) = w 2 := by
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [flatHitPivot, hitBase, p1Hat, p1Other]

private theorem ffp_sliceDirections (c : Bool × Bool) (w : P9Pt) :
    nullDir c (hitDir w) (flatHitPivot c) = 1 ∧
    nullDir c (hitDir w) (p1Other c.1, p1Hat c.2) = w 3 ∧
    nullDir c (hitDir w) (p1Hat c.1, p1Other c.2) = w 4 := by
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> simp [flatHitPivot, nullDir, p1Spinor, hitDir, p1Hat, p1Other]

private theorem ffp_straightDerivative (x k : Point) (t : ℂ) :
    deriv (fun s : ℂ => x + s • k) t = k := by
  simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const k).const_add x).deriv

private theorem ffp_coordinatesOfDirection {x k : Point} {c : Bool × Bool} {w : P9Pt}
    {s t : ℂ} {Tm : ℝ}
    (h : canonHitAt (fun _ => 1) (fun x k t => x + t • k) Tm x k c w s t) :
    k = s • nullDir c (hitDir w) := by
  simpa only [ffp_straightDerivative, canonDir, Matrix.one_mulVec] using h.2.2

private theorem ffp_uniqueHit {x k : Point} {c : Bool × Bool} {w₁ w₂ : P9Pt}
    {s₁ s₂ t₁ t₂ : ℂ} {Tm : ℝ}
    (hunit : k (flatHitPivot c) ≠ 0)
    (h₁ : canonHitAt (fun _ => 1) (fun x k t => x + t • k) Tm x k c w₁ s₁ t₁)
    (h₂ : canonHitAt (fun _ => 1) (fun x k t => x + t • k) Tm x k c w₂ s₂ t₂) :
    w₁ = w₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have t₁eq : x (flatHitPivot c) + t₁ * k (flatHitPivot c) = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (ffp_slicePositions c w₁).1] using
      congrFun h₁.2.1 (flatHitPivot c)
  have t₂eq : x (flatHitPivot c) + t₂ * k (flatHitPivot c) = 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, (ffp_slicePositions c w₂).1] using
      congrFun h₂.2.1 (flatHitPivot c)
  have ht : t₁ = t₂ := by
    apply mul_right_cancel₀ hunit
    linear_combination t₁eq - t₂eq
  have hs₁ : k (flatHitPivot c) = s₁ := by
    simpa [Pi.smul_apply, smul_eq_mul, (ffp_sliceDirections c w₁).1] using
      congrFun (ffp_coordinatesOfDirection h₁) (flatHitPivot c)
  have hs₂ : k (flatHitPivot c) = s₂ := by
    simpa [Pi.smul_apply, smul_eq_mul, (ffp_sliceDirections c w₂).1] using
      congrFun (ffp_coordinatesOfDirection h₂) (flatHitPivot c)
  have hs : s₁ = s₂ := hs₁.symm.trans hs₂
  have hpos : hitBase c w₁ = hitBase c w₂ := h₁.2.1.symm.trans (ht.symm ▸ h₂.2.1)
  have hvel :
      s₁ • nullDir c (hitDir w₁) = s₂ • nullDir c (hitDir w₂) :=
    (ffp_coordinatesOfDirection h₁).symm.trans (ffp_coordinatesOfDirection h₂)
  have hsn : s₁ ≠ 0 := hs₁ ▸ hunit
  refine ⟨?_, hs, ht⟩
  funext l
  fin_cases l
  · change w₁ 0 = w₂ 0
    simpa only [(ffp_slicePositions c w₁).2.1, (ffp_slicePositions c w₂).2.1] using
      congrFun hpos (p1Other c.1, p1Hat c.2)
  · change w₁ 1 = w₂ 1
    simpa only [(ffp_slicePositions c w₁).2.2.1, (ffp_slicePositions c w₂).2.2.1] using
      congrFun hpos (p1Hat c.1, p1Other c.2)
  · change w₁ 2 = w₂ 2
    simpa only [(ffp_slicePositions c w₁).2.2.2, (ffp_slicePositions c w₂).2.2.2] using
      congrFun hpos (p1Other c.1, p1Other c.2)
  · change w₁ 3 = w₂ 3
    apply mul_left_cancel₀ hsn
    simpa only [Pi.smul_apply, smul_eq_mul, (ffp_sliceDirections c w₁).2.1,
      (ffp_sliceDirections c w₂).2.1, ← hs] using congrFun hvel (p1Other c.1, p1Hat c.2)
  · change w₁ 4 = w₂ 4
    apply mul_left_cancel₀ hsn
    simpa only [Pi.smul_apply, smul_eq_mul, (ffp_sliceDirections c w₁).2.2,
      (ffp_sliceDirections c w₂).2.2, ← hs] using congrFun hvel (p1Hat c.1, p1Other c.2)

theorem S_6_fixed_flat_presentation_v1 : T_6_fixed_flat_presentation := by
  refine ⟨ffp_presentation, ffp_inverseCharts, ?_⟩
  intro i j z hz
  dsimp only
  obtain ⟨hs, hpos, hvel, hm⟩ := ffp_algebraOnOverlap i j z hz
  refine ⟨hs, hpos, hvel, hm, ?_⟩
  intro r Tm hr hw
  let γ := fun x k : Point => fun t : ℂ => x + t • k
  let F := fun _ : Point => (1 : Matrix Index Index ℂ)
  let e := fixedFlatPhysicalChart
  let w := generationFlatToPhysical z
  let w' := generationFlatToPhysical (k5Transition i j z)
  let x := fixedFlatPosition i z
  let k := fixedFlatDirection i z
  let s := fixedFlatHitSpeed i j z
  let τ := fixedFlatHitTime i j z
  have srcDir : canonDir F (e i) w = k := by simp [F, e, w, k, canonDir, fixedFlatDirection]
  have coordTime : hitBase (e j) w' (flatHitPivot (e i)) = τ := by
    have h := congrFun hpos (flatHitPivot (e i))
    simpa [w', x, k, τ, e, fixedFlatPosition, fixedFlatDirection, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, (ffp_slicePositions (e i) w).1,
      (ffp_sliceDirections (e i) w).1, w] using h
  have mkHit (ht : ‖τ‖ < Tm) : canonHitAt F γ Tm x k (e j) w' s τ := by
    refine ⟨ht, hpos.symm, ?_⟩
    simpa only [F, γ, x, k, s, τ, e, w', ffp_straightDerivative,
      canonDir, Matrix.one_mulVec, fixedFlatDirection] using hvel
  have exactTime {u : P9Pt} {v t : ℂ} (hu : canonHitAt F γ Tm x k (e j) u v t) : t = τ := by
    have h1 : x (flatHitPivot (e j)) + t * s = 0 := by
      simpa [γ, s, fixedFlatHitSpeed, e, k, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (ffp_slicePositions (e j) u).1] using
        congrFun hu.2.1 (flatHitPivot (e j))
    have h2 : x (flatHitPivot (e j)) + τ * s = 0 := by
      simpa [x, k, s, τ, e, fixedFlatHitSpeed, fixedFlatPosition, w',
        Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (ffp_slicePositions (e j) w').1] using
        congrFun hpos.symm (flatHitPivot (e j))
    apply mul_right_cancel₀ hs
    linear_combination h1 - h2
  have hitOnTarget (ht : w' ∈ canonChart r (e j)) : canonHitAt F γ Tm x k (e j) w' s τ := by
    apply mkHit
    have hnorm : ‖τ‖ ≤ ‖hitBase (e j) w'‖ := by
      rw [← coordTime]
      exact norm_le_pi_norm _ _
    exact (hnorm.trans_lt ht.1).trans_le hr
  change (w ∈ hitOverlap F γ Tm r (e i) (e j) ↔ w' ∈ canonChart r (e j)) ∧
    (w' ∈ canonChart r (e j) →
      canonHitAt F γ Tm x k (e j) w' s τ ∧ hitTransition F γ Tm r e i j w = w' ∧
      hitContactScale F γ Tm e (hitTransition F γ Tm r e) i j w = s⁻¹)
  constructor
  · constructor
    · rintro ⟨_, u, hu, v, t, hHt⟩
      have hHt' : canonHitAt F γ Tm x k (e j) u v t := by
        simpa only [srcDir, x, fixedFlatPosition, e, w] using hHt
      have ht := exactTime hHt'
      have he := ffp_uniqueHit (c := e j) hs hHt' (mkHit (ht ▸ hHt'.1))
      exact he.1 ▸ hu
    · intro ht
      exact ⟨hw, w', ht, s, τ, (srcDir.symm ▸ hitOnTarget ht)⟩
  · intro ht
    have hh := hitOnTarget ht
    let φ := hitTransition F γ Tm r e
    have existsHit : ∃ u ∈ canonChart r (e j), ∃ v t : ℂ,
        canonHitAt F γ Tm x (canonDir F (e i) w) (e j) u v t :=
      ⟨w', ht, s, τ, srcDir.symm ▸ hh⟩
    obtain ⟨_, v, t, hChoice⟩ := Classical.epsilon_spec existsHit
    have hChoice' : canonHitAt F γ Tm x k (e j) (φ i j w) v t := by
      simpa only [srcDir, φ, hitTransition, x, fixedFlatPosition] using hChoice
    have hφ := (ffp_uniqueHit (c := e j) hs hChoice' hh).1
    refine ⟨hh, hφ, ?_⟩
    have hSpeedEx : ∃ u : ℂ, ∃ t : ℂ, canonHitAt F γ Tm x (canonDir F (e i) w)
        (e j) (φ i j w) u t := ⟨v, t, hChoice⟩
    obtain ⟨t', hv⟩ := Classical.epsilon_spec hSpeedEx
    have hv' : canonHitAt F γ Tm x k (e j) (φ i j w) (hitSpeed F γ Tm e φ i j w) t' := by
      simpa only [srcDir, hitSpeed, x, fixedFlatPosition] using hv
    have hs' := (ffp_uniqueHit (c := e j) hs hv' hh).2.1
    change (hitSpeed F γ Tm e φ i j w)⁻¹ = s⁻¹
    rw [hs']

end ProjectiveTwistorEinsteinGerms.Cards
