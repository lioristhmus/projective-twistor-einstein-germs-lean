module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

/-!
# Definitions for S-4 Trial Optical Potential, Corrected Atlas Core, and Zero-Seed Spec (FT13/FT14)

Pure definition card (zero `C_*` imports) collecting:
* `FT13TrialOpticalPotentialSpec`,
* `addOpticalContactClass`, `OpticalContactUpdateLawsIndependent`, `opticalTrialClass`,
  `fixedOpticalWeight`, `LocallyBoundedWeightSum`, `skyNormalProjection`, `skyNormalScale`,
  `IsSkyNormalHomogeneousOn`,
* `HasVacuumOpticalPotential`, `HasTrialRecordFactorialBound`,
* `FT14StepCorrectedAtlasSpec` and `FT14ZeroSeedClassSpec`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Amplitude MvPolynomial Set
open scoped NNReal Topology BigOperators

/-- Contract for `ft13_trial_optical_potential_of_metric`. -/
def FT13TrialOpticalPotentialSpec : Prop :=
  ∀ (N : ℕ) (g : ℂ → MetricField),
    (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) →
    (g 0 0).det ≠ 0 →
    ∀ (schouten : (m : ℕ) → d5SymTF (m - 2)),
      (∀ r a₁ b₁ v,
        MvPolynomial.eval v ((schouten (r + 2)).1 a₁ b₁) =
          ampTaylorCoeff (fun ε =>
            ampTaylorCoeff (fun t : ℂ =>
              generationTraceFreeSchouten (g ε) (t • v) a₁ b₁) r) (N + 1)) →
      (∀ m, 2 ≤ m → d5SymbolD m (Submodule.Quotient.mk (schouten m) : D5Q m) = 0) →
      ∃ f : (Index → ℂ) → Index → Index → ℂ, AnalyticAt ℂ f 0 ∧
        ∀ r, ∃ h : d5SymTF (r + 2),
          d5Obstruction (r + 2) (Submodule.Quotient.mk h) =
            (Submodule.Quotient.mk (schouten (r + 2)) : D5Q (r + 2)) ∧
          ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
            MvPolynomial.eval x (h.1 i j) =
              ampTaylorCoeff (fun t : ℂ => f (t • x) i j) (r + 2)

/-- Stage obtained by adding an optical contact class `H` on the paired tube `(δ, R)`. -/
def addOpticalContactClass (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (H : K5Chart → K5Chart → P9Pt → ℂ) (δ R : ℝ) : GenerationStage (n + 1) :=
  { sec5RepairFromCochain n P C (fun i j w => -H i j w) with
    chart := fun _ => k5Tube δ R, overlap := sec5TubeOverlap δ R }

/-- Update laws satisfied by adding an optical contact class `H` to stage `C`. -/
def OpticalContactUpdateLawsIndependent (n : ℕ) (P : GenerationPresentation)
    (C D : GenerationStage (n + 1)) (H : K5Chart → K5Chart → P9Pt → ℂ) : Prop :=
  IsFiniteContactStage D ∧
  (∀ i j, P.independent i j → ∀ z ∈ D.overlap i j,
    D.point i j z = generationPointFromLog (n + 1) (D.logCoeff i j) i j z) ∧
  (∀ i j, ∀ z ∈ D.overlap i j, ∀ d,
    D.point i j z d - C.point i j z d =
      -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator n) ∧
  (∀ i j z d, restriction n (D.point i j z d) = restriction n (C.point i j z d)) ∧
  (∀ i j z m, m ≤ n → D.logCoeff i j m z = C.logCoeff i j m z) ∧
  (∀ i j, P.independent i j → ∀ z,
    D.logCoeff i j (n + 1) z = C.logCoeff i j (n + 1) z + H i j z) ∧
  ((∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) →
    ∀ i j, P.independent i j → ∀ m, m ≤ n + 1 → D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i))

/-- Requested optical + free-record correction class at degree `r + 2`. -/
def opticalTrialClass {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (r : ℕ) : D5C (r + 2) :=
  -d5L (r + 2) (C.opticalClass (r + 2)) + d5Iota (r + 2)
    ((if n = 0 then (generationPlus (a.input p) (r + 2 - 2), generationMinus (a.input p) (r + 2 - 2)) else 0) -
      C.trialRecord (r + 2))

/-- Fixed Appendix C.1 Moore-Penrose lift weight for `opticalTrialClass` (defeq to
`appendixCFischerMoorePenrosePresentation P C_5_poly_pderiv_hom R` by proof irrelevance). -/
def fixedOpticalWeight {k : ℕ} (n : ℕ) (a : GenerationInput k) (p : GenerationParam k)
    (C : GenerationStage (n + 1)) (P : GenerationPresentation) (R : ℝ≥0) (m : ℕ) :=
  (appendixCFischerMoorePenrosePresentation P
    (by
      intro k i p hp
      have hp' : p.IsHomogeneous k := hp
      refine ⟨?_, fun hk => ?_⟩
      · show pderiv i p ∈ d5Hom (k - 1)
        rw [p.as_sum, map_sum]
        refine Submodule.sum_mem _ fun d hd => ?_
        have hdeg : d.degree = k := by
          by_contra h
          exact (mem_support_iff.mp hd) (hp'.coeff_eq_zero h)
        rw [pderiv_monomial]
        rcases Nat.eq_zero_or_pos (d i) with h0 | hpos
        · rw [h0, Nat.cast_zero, mul_zero, map_zero]
          exact Submodule.zero_mem _
        · show IsHomogeneous _ (k - 1)
          refine isHomogeneous_monomial _ ?_
          have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr hpos
          have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single] at h
          omega
      · subst hk
        have hc : p = MvPolynomial.C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
          ((totalDegree_zero_iff_isHomogeneous Index).mpr hp')
        show pderiv i p = 0
        rw [hc, pderiv_C]) R).liftCorrection
    (m + 2) (opticalTrialClass n a p C m)

/-- Local Weierstrass M-test domination for a series of functions on `U`. -/
def LocallyBoundedWeightSum (U : Set P9Pt) (f : ℕ → P9Pt → ℂ) : Prop :=
  ∀ x ∈ U, ∃ e : ℝ, 0 < e ∧ Metric.ball x e ⊆ U ∧
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ m, ∀ y ∈ Metric.ball x e, ‖f m y‖ ≤ u m

/-- Continuous linear projection onto the 3 normal coordinates `k5NormalIdx`. -/
def skyNormalProjection : P9Pt →L[ℂ] P9Pt :=
  ContinuousLinearMap.pi fun i => if i ∈ k5NormalIdx then ContinuousLinearMap.proj i else 0

/-- Scaling of the normal coordinates by `t` keeping angular coordinates fixed. -/
def skyNormalScale (t : ℂ) : P9Pt →L[ℂ] P9Pt :=
  ContinuousLinearMap.id ℂ P9Pt + (t - 1) • skyNormalProjection

/-- Degree-`d` homogeneity in the normal coordinates on `U`. -/
def IsSkyNormalHomogeneousOn (U : Set P9Pt) (d : ℕ) (f : P9Pt → ℂ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → ∀ z ∈ U, skyNormalScale t z ∈ U → f (skyNormalScale t z) = t ^ d * f z

/-- Analytic potential realization of the trial optical classes of `C`. -/
def HasVacuumOpticalPotential {n : ℕ} (C : GenerationStage (n + 1)) : Prop :=
  ∃ f : (Index → ℂ) → Index → Index → ℂ, AnalyticAt ℂ f 0 ∧
    ∀ r, ∃ h : d5SymTF (r + 2),
      d5Obstruction (r + 2) (Submodule.Quotient.mk h) = C.opticalClass (r + 2) ∧
      ∀ x : Index → ℂ, (∀ d, ‖x d‖ = 1) → ∀ i j,
        eval x (h.1 i j) = ampTaylorCoeff (fun t : ℂ => f (t • x) i j) (r + 2)

/-- Factorial-geometric growth bound on the trial free-record components of `C`. -/
def HasTrialRecordFactorialBound {n : ℕ} (C : GenerationStage (n + 1)) : Prop :=
  ∃ H D : ℝ, 0 ≤ H ∧ 0 ≤ D ∧ ∀ r i j,
    ‖residuePlusComp r (C.trialRecord (r + 2)).1 i j‖ ≤ (r.factorial : ℝ) * H * D ^ r ∧
    ‖residueMinusComp r (C.trialRecord (r + 2)).2 i j‖ ≤ (r.factorial : ℝ) * H * D ^ r

/-- Contract type of `ft13_stepCorrectedAtlas_of_metric`. -/
def FT14StepCorrectedAtlasSpec : Prop :=
  ∀ (_hPotSpec : FT13TrialOpticalPotentialSpec)
    {k : ℕ} (n : ℕ)
    (P : GenerationPresentation) (a : GenerationInput k) (p : GenerationParam k)
    (prev : GenerationStage n) (trial : GenerationStage (n + 1))
    (g : ℂ → MetricField),
    (∀ a₁ b₁, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 a₁ b₁) (0, 0)) →
    (g 0 0).det ≠ 0 →
    ∀ (schouten : (m : ℕ) → d5SymTF (m - 2)),
      (∀ r a₁ b₁ v,
        MvPolynomial.eval v ((schouten (r + 2)).1 a₁ b₁) =
          ampTaylorCoeff (fun ε =>
            ampTaylorCoeff (fun t : ℂ =>
              generationTraceFreeSchouten (g ε) (t • v) a₁ b₁) r) (n + 1)) →
      (∀ m, 2 ≤ m → d5SymbolD m (Submodule.Quotient.mk (schouten m) : D5Q m) = 0) →
      ∀ (record : (m : ℕ) → D5W m),
        (∀ r i j,
          residuePlusComp r (record (r + 2)).1 i j =
            ampTaylorCoeff (fun ε =>
              residuePlusComp r (germPlusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j) (n + 1) ∧
          residueMinusComp r (record (r + 2)).2 i j =
            ampTaylorCoeff (fun ε =>
              residueMinusComp r (germMinusRecord (generationEinsteinTrace (g ε) 0) (g ε) r) i j) (n + 1)) →
        IsGenerationPresentation P →
        ∀ (R : ℝ≥0) (lower : C1HomogeneousPartial),
          P.liftCorrection = (appendixCGuardedC1Presentation P lower R).liftCorrection →
          (∀ m, 2 ≤ m → P.liftCorrection m 0 = 0) →
          ∀ (δ r : ℝ), 0 < δ → 1 < r → r < R →
            IsGenerationInput a → p ∈ a.base →
            IsFiniteContactStage trial →
            (∀ i j, {x | x ∈ k5Tube δ r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ r} ⊆
              trial.overlap i j) →
            (∀ i j w, w ∈ {x | x ∈ k5Tube δ r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ r} →
              (fun q => residue (n + 1) (trial.point i j w q)) = k5Transition i j w) →
            (∀ i j, P.independent i j →
              ∀ z ∈ {x | x ∈ k5Tube δ r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ r},
                trial.point i j z = generationPointFromLog (n + 1) (trial.logCoeff i j) i j z) →
            (∀ i j m, trial.logCoeff i j m ∈
              k5CubicGauge {x | x ∈ k5Tube δ r ∧ x ∈ k5Overlap j i ∧ k5Transition j i x ∈ k5Tube δ r}) →
            (∀ i j, P.independent i j → ∀ z ∈ trial.overlap j i, ∀ m, m ≤ n →
              trial.logCoeff i j m z = prev.logCoeff i j m z) →
            (n = 0 →
              (∀ z ∈ trial.overlap (false, false) (true, false),
                trial.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
              (∀ z ∈ trial.overlap (false, false) (false, true),
                trial.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z)) →
            (n = 0 → ∀ m,
              -d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
                d5Iota (m + 2)
                  ((generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2)) -
                    record (m + 2)) = 0) →
            ∃ (e : ℝ) (D : GenerationStage (n + 1)) (H : K5Chart → K5Chart → P9Pt → ℂ),
              0 < e ∧ e ≤ δ ∧
              (∀ i, D.chart i = k5Tube e r) ∧
              (∀ i j, D.overlap i j =
                {x | x ∈ k5Tube e r ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube e r}) ∧
              (∀ i j, ∀ z ∈ D.overlap i j, ∀ d : Fin 5,
                D.point i j z d - trial.point i j z d =
                  -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator n) ∧
              (∀ i j, H i j ∈ k5CubicGauge (D.overlap j i)) ∧
              (∀ i j, ∀ z ∈ D.overlap j i,
                HasSum
                  (fun m : ℕ => P.liftCorrection (m + 2)
                    (-d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
                      d5Iota (m + 2)
                        ((if n = 0 then
                          (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                          else 0) - record (m + 2))) i j z)
                  (H i j z)) ∧
              (∀ i j, P.independent i j → ∀ z ∈ D.overlap j i,
                HasSum
                  (fun m : ℕ => P.liftCorrection (m + 2)
                    (-d5L (m + 2) (Submodule.Quotient.mk (schouten (m + 2)) : D5Q (m + 2)) +
                      d5Iota (m + 2)
                        ((if n = 0 then
                          (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                          else 0) - record (m + 2))) i j z)
                  (D.logCoeff i j (n + 1) z - trial.logCoeff i j (n + 1) z)) ∧
              (∀ i j, P.independent i j → ∀ z ∈ D.overlap j i, ∀ m, m ≤ n →
                D.logCoeff i j m z = prev.logCoeff i j m z) ∧
              IsFiniteContactStage D ∧
              (∀ i j, P.independent i j → ∀ z ∈ D.overlap i j, ∀ q,
                D.point i j z q = generationPointFromLog (n + 1) (D.logCoeff i j) i j z q) ∧
              (∀ i j m, D.logCoeff i j m ∈ k5CubicGauge (D.overlap j i)) ∧
              (n = 0 →
                (∀ z ∈ D.overlap (false, false) (true, false),
                  D.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
                (∀ z ∈ D.overlap (false, false) (false, true),
                  D.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))

/-- Thin `N = 0` linear seed-class vanishing contract (alignment point for M4 `FT13ZeroSeedClass`). -/
def FT14ZeroSeedClassSpec {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ)
    (a : GenerationInput k) : Prop :=
  ∀ p ∈ a.base, ∀ (C : GenerationStage 0) (R : SourceStageReadout),
    IsFT14MoserStageInvariant P a p C R →
    ∀ (δ r : ℝ) (zeroLift trial : GenerationStage 1)
      (r_pt_t r_dir_t ρ₀_t : ℝ) (T : SourceStageReadout),
      0 < δ → 1 < r → r < R_guard →
      trial.chart = (fun _ => k5Tube δ r) →
      trial.overlap = supplementTubeOverlap δ r →
      (∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i)) →
      Sec5StepRepair P a p C
        ⟨{ trial with trialDefect := 0 }, sec5JunkReadout, zeroLift, trial,
          sec5JunkReadout, sec5JunkStage 1, sec5JunkReadout⟩ →
      FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
        restriction 0 (trial.graph i x q) = C.graph i x q) →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
        trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
        (ft4LiftedDensity C)
      FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift 0 (C.density x) }
        r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T →
      (∀ m, 2 ≤ m →
        ft3TrialSchoutenReadout 0 g_trial m (ft3TrialSchoutenOf 0 g_trial m) ∧
        d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial m) : D5Q m) = 0) →
      ∀ m : ℕ,
        -d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf 0 g_trial (m + 2)) : D5Q (m + 2)) +
          d5Iota (m + 2)
            ((generationPlus (a.input p) m, generationMinus (a.input p) m) -
              trialCoefficientRecord g_trial 1 m) = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
