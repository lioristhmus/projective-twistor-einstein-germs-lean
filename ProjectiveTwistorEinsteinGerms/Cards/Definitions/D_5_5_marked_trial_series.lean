module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_5_marked_trial_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualSpinTaylor
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.RingTheory.MvPowerSeries.Trunc

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section
open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter Set
open scoped Topology BigOperators

/-- Scalar functions of amplitude and spatial point. -/
abbrev MarkedTrial.Family := ℂ × Point → ℂ
/-- Joint holomorphy at the marked origin `(0,0)`. -/
def MarkedTrial.Joint (F : Family) : Prop := AnalyticAt ℂ F (0,0)
/-- The spatial Taylor series of the slice at amplitude `e` (zero if the slice is not analytic). -/
def MarkedTrial.spaceSeries (F : Family) (e : ℂ) : MvPowerSeries Index ℂ := by
  classical
  exact if h : AnalyticAt ℂ (fun x : Point => F (e,x)) 0 then
    taylor (fun x : Point => F (e,x)) h else 0

/-- Each spatial coefficient truncated in amplitude to `A_{N+1}`. -/
def MarkedTrial.finiteTaylor (N : ℕ) (F : Family) : Field N :=
  fun α => jetTrunc (N+1) (fun e => coeff α (spaceSeries F e))

end

section
open FixedTangent PlaneWaves Amplitude MvPowerSeries Set Filter
open scoped BigOperators Topology

abbrev MarkedTrial.SSeries := MvPowerSeries Index ℂ

/-- Spatial series whose individual coefficients are holomorphic in amplitude at zero. -/
def MarkedTrial.analyticSeries : Subring (ℂ → SSeries) where
  carrier := {F | ∀ α, AnalyticAt ℂ (fun e => coeff α (F e)) 0}
  zero_mem' := by intro α; simpa using (analyticAt_const (v := (0 : ℂ)) (x := (0 : ℂ)))
  one_mem' := by intro α; exact analyticAt_const
  add_mem' := by
    intro f g hf hg α
    simpa only [Pi.add_apply, map_add] using (hf α).fun_add (hg α)
  neg_mem' := by
    intro f hf α
    simpa only [Pi.neg_apply, map_neg] using (hf α).fun_neg
  mul_mem' := by
    intro f g hf hg α
    change AnalyticAt ℂ (fun e => coeff α (f e * g e)) 0
    simp only [coeff_mul]
    exact Finset.analyticAt_fun_sum _ fun ij _ => (hf ij.1).fun_mul (hg ij.2)

/-- Amplitude truncation of every spatial coefficient. -/
def MarkedTrial.assemble (N : ℕ) (F : ℂ → SSeries) : Field N :=
  fun α => jetTrunc (N+1) (fun e => coeff α (F e))

/-- The finite stage of an analytic series family (the underlying function of the
truncation ring homomorphism). -/
def MarkedTrial.stage (N : ℕ) (F : analyticSeries) : Field N := assemble N F.val

def MarkedTrial.seriesConst (c : ℂ) : analyticSeries := ⟨fun _ => C c, fun _ => analyticAt_const⟩

def MarkedTrial.seriesPartial (i : Index) (F : analyticSeries) : analyticSeries :=
  ⟨fun e => pderiv i (F.val e), by
    intro α
    simp only [coeff_pderiv]
    exact (F.property _).fun_mul analyticAt_const⟩

end

section
open FixedTangent PlaneWaves ActualSpinTaylor Amplitude MvPowerSeries Filter
open scoped Topology BigOperators

/-- Exponents of total degree `d`. -/
def MarkedTrial.exponents (d : ℕ) : Finset (Index →₀ ℕ) :=
  ((Finsupp.finite_of_degree_lt (σ := Index) (d+1)).toFinset).filter (fun α => α.degree = d)

def MarkedTrial.monomialAt (v : Point) (α : Index →₀ ℕ) : ℂ := ∏ i, v i ^ α i

end

section
open FixedTangent Amplitude MvPowerSeries
open scoped BigOperators

abbrev MarkedTrial.AMatrix := Matrix Index Index analyticSeries

/-- Evaluation of an analytic series family at amplitude `e`. -/
def MarkedTrial.atAmplitude (e : ℂ) : analyticSeries →+* SSeries :=
  (Pi.evalRingHom (fun _ : ℂ => SSeries) e).comp analyticSeries.subtype

def MarkedTrial.familyConnection (G I : AMatrix) (i j k : Index) : analyticSeries :=
  ∑ a, I i a * (seriesConst (1/2) * (seriesPartial j (G a k) +
    seriesPartial k (G a j) - seriesPartial a (G j k)))

def MarkedTrial.familyCurvature (G I : AMatrix) (a b c e : Index) : analyticSeries :=
  let Γ := familyConnection G I
  seriesPartial a (Γ e b c) - seriesPartial b (Γ e a c) +
    ∑ m, (Γ e a m * Γ m b c - Γ e b m * Γ m a c)

def MarkedTrial.familyRicci (G I : AMatrix) (a b : Index) : analyticSeries :=
  ∑ i, familyCurvature G I i a b i

def MarkedTrial.familyTrace (I : AMatrix) (R : Index → Index → analyticSeries) : analyticSeries :=
  ∑ i, ∑ j, I i j * R j i

def MarkedTrial.familyP (G I : AMatrix) (a b : Index) : analyticSeries :=
  seriesConst (1/2) * (familyRicci G I a b -
    seriesConst (1/4) * familyTrace I (familyRicci G I) * G a b)

end

end ProjectiveTwistorEinsteinGerms.Cards
