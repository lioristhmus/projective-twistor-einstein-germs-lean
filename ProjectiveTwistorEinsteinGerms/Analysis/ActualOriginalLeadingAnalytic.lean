module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalLeadingFamily
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalQPowerSeries
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOriginalLeadingAnalytic

open FixedTangent Spinor PlaneWaves NormalizedQGroupedInput OriginalRecordPointHorizontal
open ActualGroupedAnalyticRecordSpace ActualOriginalFieldUniformTail ActualOriginalLeadingFamily
open scoped BigOperators

/-- Existing normed algebra parents,selected before instantiation at lp. -/
abbrev BanachLinearMap (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] := E →ₗ[𝕜] F

abbrev BanachBilinearMap (𝕜 A E F : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] := A →ₗ[𝕜] E →ₗ[𝕜] F

theorem tangentPoint_add (a b : EuclideanSpace ℂ Index) : tangentPoint (a+b) = tangentPoint a+tangentPoint b := rfl

theorem tangentPoint_smul (c : ℂ) (a : EuclideanSpace ℂ Index) : tangentPoint (c • a) = c • tangentPoint a := rfl

theorem leadingAt_add_input (a : EuclideanSpace ℂ Index) (r : ℕ) (V W : GroupedInput (r+1)) :
    leadingAt a r (V+W) = leadingAt a r V+leadingAt a r W := by
  simp [leadingAt,pairInput]

theorem leadingAt_smul_input (a : EuclideanSpace ℂ Index) (r : ℕ) (c : ℂ) (V : GroupedInput (r+1)) :
    leadingAt a r (c • V) = c • leadingAt a r V := by
  simp [leadingAt,pairInput]

theorem leadingAt_add_direction (a b : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) :
    leadingAt (a+b) r V = leadingAt a r V+leadingAt b r V := by
  simp [leadingAt,pairInput,tangentPoint,insertPlusPoint,insertMinusPoint,add_smul,Finset.sum_add_distrib]

theorem leadingAt_smul_direction (c : ℂ) (a : EuclideanSpace ℂ Index) (r : ℕ) (V : GroupedInput (r+1)) :
    leadingAt (c • a) r V = c • leadingAt a r V := by
  simp [leadingAt,pairInput,tangentPoint,insertPlusPoint,insertMinusPoint,smul_smul,Finset.smul_sum]

theorem leadingFamily_add_input (a : EuclideanSpace ℂ Index) (F G : Family) :
    leadingFamily a (F+G) = leadingFamily a F+leadingFamily a G := by
  funext r
  exact leadingAt_add_input a r (F (r+1)) (G (r+1))

theorem leadingFamily_smul_input (a : EuclideanSpace ℂ Index) (c : ℂ) (F : Family) :
    leadingFamily a (c • F) = c • leadingFamily a F := by
  funext r
  exact leadingAt_smul_input a r c (F (r+1))

theorem leadingFamily_add_direction (a b : EuclideanSpace ℂ Index) (F : Family) :
    leadingFamily (a+b) F = leadingFamily a F+leadingFamily b F := by
  funext r
  exact leadingAt_add_direction a b r (F (r+1))

theorem leadingFamily_smul_direction (c : ℂ) (a : EuclideanSpace ℂ Index) (F : Family) :
    leadingFamily (c • a) F = c • leadingFamily a F := by
  funext r
  exact leadingAt_smul_direction c a r (F (r+1))

theorem leadingRecord_add_input (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (a : EuclideanSpace ℂ Index) :
    leadingRecord s R hs hR hsR (X+Y) a = leadingRecord s R hs hR hsR X a+leadingRecord s R hs hR hsR Y a := by
  apply toFamily_injective s hs
  simp only [leadingRecord_toFamily,toFamily_add,leadingFamily_add_input]

theorem leadingRecord_smul_input (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (X : Record R) (a : EuclideanSpace ℂ Index) :
    leadingRecord s R hs hR hsR (c • X) a = c • leadingRecord s R hs hR hsR X a := by
  apply toFamily_injective s hs
  simp only [leadingRecord_toFamily,toFamily_smul,leadingFamily_smul_input]

theorem leadingRecord_add_direction (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a b : EuclideanSpace ℂ Index) :
    leadingRecord s R hs hR hsR X (a+b) = leadingRecord s R hs hR hsR X a+leadingRecord s R hs hR hsR X b := by
  apply toFamily_injective s hs
  simp only [leadingRecord_toFamily,toFamily_add,leadingFamily_add_direction]

theorem leadingRecord_smul_direction (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (c : ℂ) (X : Record R) (a : EuclideanSpace ℂ Index) :
    leadingRecord s R hs hR hsR X (c • a) = c • leadingRecord s R hs hR hsR X a := by
  apply toFamily_injective s hs
  simp only [leadingRecord_toFamily,toFamily_smul,leadingFamily_smul_direction]

def leadingInputLinear (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (a : EuclideanSpace ℂ Index) : BanachLinearMap ℂ (Record R) (Record s) where
  toFun X := leadingRecord s R hs hR hsR X a
  map_add' X Y := leadingRecord_add_input s R hs hR hsR X Y a
  map_smul' c X := leadingRecord_smul_input s R hs hR hsR c X a

def leadingBilinearMap (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    BanachBilinearMap ℂ (EuclideanSpace ℂ Index) (Record R) (Record s) where
  toFun := leadingInputLinear s R hs hR hsR
  map_add' a b := by
    apply LinearMap.ext
    intro X
    exact leadingRecord_add_direction s R hs hR hsR X a b
  map_smul' c a := by
    apply LinearMap.ext
    intro X
    exact leadingRecord_smul_direction s R hs hR hsR c X a

def leadingBilinear (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :=
  LinearMap.mkContinuous₂ (E := EuclideanSpace ℂ Index) (F := Record R) (G := Record s)
    (leadingBilinearMap s R hs hR hsR) (1/(R-s)) (fun a X =>
      (leadingRecord_norm_bound s R hs hR hsR X a).trans_eq (by ring))

theorem leadingBilinear_apply (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (a : EuclideanSpace ℂ Index) (X : Record R) :
    leadingBilinear s R hs hR hsR a X = leadingRecord s R hs hR hsR X a := rfl

theorem leadingBilinear_norm_bound (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    ‖leadingBilinear s R hs hR hsR‖ ≤ 1/(R-s) :=
  LinearMap.mkContinuous₂_norm_le (leadingBilinearMap s R hs hR hsR)
    (one_div_nonneg.mpr (sub_pos.mpr hsR).le)
    (fun a X => (leadingRecord_norm_bound s R hs hR hsR X a).trans_eq (by ring))

/-- Actual leading field is jointly Banach analytic EVERYWHERE,without theta. -/
theorem leadingRecord_analyticAt (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (p : Record R × EuclideanSpace ℂ Index) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index => leadingRecord s R hs hR hsR q.1 q.2) p := by
  simpa only [ContinuousLinearMap.flip_apply,leadingBilinear_apply] using
    (leadingBilinear s R hs hR hsR).flip.analyticAt_bilinear p

theorem leadingRecord_analyticOnNhd (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R) :
    AnalyticOnNhd ℂ (fun q : Record R × EuclideanSpace ℂ Index => leadingRecord s R hs hR hsR q.1 q.2) Set.univ :=
  fun p _ => leadingRecord_analyticAt s R hs hR hsR p

end ProjectiveTwistorEinsteinGerms.ActualOriginalLeadingAnalytic
end
