module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_symbol_maps
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_spatial_homogeneous
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor

/-!
# Non-Circular Trial Optical Defect and Weighted Čech Class Definitions (Section 5, Theorem 5.5, v1)

Pure definition card (zero `T_*` / `C_*` / `S_*` imports, zero proof terms) introducing the
non-circular trial optical defect readout on a pre-correction trial stage `(trial, T_read)`:

* `strictTrialRebundle`: rebundling `T_read` with the canonical contact pullback multiplier
  `strictContactMultiplier trial` and polynomial transitions `ft4PolyTransition trial.point`;
* `trialActualDefectAtOrder`: the `ε^(N + 1)`-order Taylor coefficient of
  `finiteSourceOpticalDefect T_strict.lift ε i j z q`;
* `trialK5Chart`, `trialFlatSkyPoint`: the inverse chart correspondence `s ↦ (!s.2, !s.1)`
  aligning `ft2RayDir` and `(p1Other i.2, p1Other i.1)` directly with `wNullFrame` and `wPivot`
  in physical spacetime coordinates (zero symplectic flip);
* `trialActualDefectScalar`, `trialSpatialHomogeneous`, `trialActualDefectCochain`: extraction
  of the weight-`m` Čech 1-cochain `r_m : WChart1` purely from `finiteSourceOpticalDefect`
  (no reference to `trialSchouten`, `opticalClass`, or `IsGenerationStep`);
* `HasNonCircularTrialOpticalClass`: predicate certifying strict contact multiplier V2, order-`N`
  defect vanishing, cocycle membership `r_m ∈ wKernelCocycles R m`, and non-circular identification
  `E_m([r_m]) = Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m)` with `d5SymbolD m = 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric
open scoped Classical

/-- Rebundle a canonical trial readout with the canonical contact pullback multiplier
`strictContactMultiplier trial` and polynomial transitions `ft4PolyTransition trial.point`. -/
def strictTrialRebundle {N : ℕ} (trial : GenerationStage (N + 1))
    (T_read : SourceStageReadout) : SourceStageReadout :=
  ft14LightRebundle { ft14LightConstBundle with c := strictContactMultiplier trial }
    (ft4PolyTransition trial.point) T_read

/-- The `ε^(N + 1)`-order actual optical Cauchy defect read directly from the rebundled trial
readout `T_strict` at overlap `(i, j)`, point `z`, and Cauchy slot `q : Fin 2`. -/
def trialActualDefectAtOrder (N : ℕ) (T_strict : SourceStageReadout)
    (i j : K5Chart) (z : P9Pt) (q : Fin 2) : ℂ :=
  ampTaylorCoeff (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z q) (N + 1)

/-- Chart correspondence sending a `ℙ¹ × ℙ¹` chart `s` to `(!s.2, !s.1) : K5Chart` (inverse to
`P.physicalChart i = (!i.2, !i.1)`), aligning `ft2RayDir` with `ft2Sign • wNullFrame s` and
`(p1Other i.2, p1Other i.1)` with `wPivot s`. -/
def trialK5Chart (s : P1P1Chart) : K5Chart :=
  (!s.2, !s.1)

/-- The flat contact point in chart `trialK5Chart s` determined by spacetime point `x : MPt` and
product-chart angular coordinates `p : ℂ × ℂ`. -/
def trialFlatSkyPoint (s : P1P1Chart) (p : ℂ × ℂ) (x : MPt) : P9Pt :=
  k5Jet1 (ft2FlatScalar (trialK5Chart s) x) ![-p.1, -p.2]

/-- Affine-linear scalar combination of the two `ε^(N + 1)`-order actual optical defect slots at
spacetime point `x`, reading the target-minus-source defect on the `s`-target / `t`-source overlap
in `s`-chart coordinates `p`. Constructed purely from `finiteSourceOpticalDefect T_strict.lift`. -/
def trialActualDefectScalar (N : ℕ) (T_strict : SourceStageReadout)
    (s t : P1P1Chart) (p : ℂ × ℂ) (x : MPt) : ℂ :=
  let j := trialK5Chart s
  let i := trialK5Chart t
  let z_src := trialFlatSkyPoint t (p1p1Coord s t p) x
  trialActualDefectAtOrder N T_strict i j z_src 0 +
    (ft2Sign j * x (wPivot s)) * trialActualDefectAtOrder N T_strict i j z_src 1

/-- The degree-`m` homogeneous spatial Taylor polynomial of `F : MPt → ℂ` at `0` (zero when `F` is
not analytic at `0`). -/
def trialSpatialHomogeneous (m : ℕ) (F : MPt → ℂ) : D5Poly :=
  if h : AnalyticAt ℂ F 0 then appendixCSpatialHomogeneous m (ActualSpinTaylor.taylor F h) else 0

/-- The weight-`m` Čech 1-cochain `r_m : WChart1` extracted purely from the `ε^(N + 1)`-order actual
optical Cauchy defect of `T_strict` (non-circular: depends only on `N` and `T_strict`). -/
def trialActualDefectCochain (N : ℕ) (T_strict : SourceStageReadout) (m : ℕ) : WChart1 :=
  fun s t p => trialSpatialHomogeneous m (trialActualDefectScalar N T_strict s t p)

/-- Non-circular trial optical-class predicate for a pre-correction trial stage `(trial, T_read)`:
with `T_strict := strictTrialRebundle trial T_read`,
1. `IsStrictSourceContactMultiplierV2 trial T_strict`;
2. `finiteSourceOpticalDefect T_strict.lift` vanishes modulo `ε^(N + 1)` on every overlap;
3. for every weight `m = n + 2 ≥ 2`, `r_m := trialActualDefectCochain N T_strict (n + 2)` lies in
   `wKernelCocycles R (n + 2)`;
4. under every connecting isomorphism `E : WWeightedH1 R (n + 2) ≃ₗ[ℂ] D5Q (n + 2)` characterized
   by `WConnects → E [r] = [A]`, the class `E [r_m]` equals
   `Submodule.Quotient.mk (ft3TrialSchoutenOf N T_read.lift.rawMetric (n + 2))` and satisfies
   `d5SymbolD (n + 2) (E [r_m]) = 0`. -/
def HasNonCircularTrialOpticalClass {N : ℕ} (R : ℝ)
    (trial : GenerationStage (N + 1)) (T_read : SourceStageReadout) : Prop :=
  let T_strict := strictTrialRebundle trial T_read
  let g_trial := T_read.lift.rawMetric
  IsStrictSourceContactMultiplierV2 trial T_strict ∧
  (∀ i j, ∀ z ∈ trial.overlap i j, ∀ q : Fin 2,
    jetTrunc N (fun ε => finiteSourceOpticalDefect T_strict.lift ε i j z q) = 0) ∧
  ∀ n : ℕ,
    let r_m := trialActualDefectCochain N T_strict (n + 2)
    ∃ hr : WKernelZ1 R (n + 2) r_m,
      ∀ E : WWeightedH1 R (n + 2) ≃ₗ[ℂ] D5Q (n + 2),
        (∀ (r : wKernelCocycles R (n + 2)) (A : d5SymTF n) (u : WChart0),
          WConnects R (n + 2) r A u → E (Submodule.Quotient.mk r) = Submodule.Quotient.mk A) →
        E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R (n + 2))) =
          Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (n + 2)) ∧
        d5SymbolD (n + 2) (E (Submodule.Quotient.mk (⟨r_m, hr⟩ : wKernelCocycles R (n + 2)))) = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
