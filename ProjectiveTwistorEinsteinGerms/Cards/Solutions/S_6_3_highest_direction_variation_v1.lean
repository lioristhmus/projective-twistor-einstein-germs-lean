module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_highest_direction_variation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_graph_normal_ideal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Amplitude
open scoped Topology BigOperators

theorem S_6_3_highest_direction_variation_v1.main (normal : T_d_1_analytic_graph_normal_ideal) (remainder : T_6_jet_trunc_remainder) (ofRemainder : T_6_jet_trunc_of_remainder) (ringJet : T_6_jet_trunc_ring_hom)
    {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (F : ℂ × (ι → ℂ) → ℂ)
    (Y : ℂ → ι → ℂ) (v : ι → ℂ)
    (aY : AnalyticAt ℂ Y 0) (aF : AnalyticAt ℂ F (0,Y 0)) :
    jetTrunc (N + 1) (fun ε => F (ε,Y ε + ε ^ (N + 1) • v)) =
      jetTrunc (N + 1) (fun ε => F (ε,Y ε)) +
        fderiv ℂ F (0,Y 0) (0,v) • highestGenerator N := by
  let D := d1_analyticGerm_mk F aF
  obtain ⟨a,divide,hPartial⟩ := (normal (0 : ℂ) Y aY).2 D
  have reps (i : ι) := d1_analyticGerm_exists_rep (a i)
  choose b analyticB rep using reps
  have divided : ∀ᶠ p in 𝓝 ((0 : ℂ),Y 0),
      F p - F (p.1,Y p.1) = ∑ i, b i p * (p.2 i - Y p.1 i) := by
    let incl := (d1_analyticGermSubring ((0 : ℂ),Y 0)).subtype
    let germs := Germ.coeRingHom (R := ℂ) (𝓝 ((0 : ℂ),Y 0))
    have eq := congrArg incl divide
    rw [map_sum] at eq
    apply Germ.coe_eq.mp
    change germs (fun p => F p - F (p.1,Y p.1)) =
      germs (fun p => ∑ i, b i p * (p.2 i - Y p.1 i))
    rw [← Finset.sum_fn, map_sum]
    refine eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [← rep i]
    rfl
  have vertical (i : ι) : b i (0,Y 0) = (fderiv ℂ F (0,Y 0)) (0,Pi.single i 1) := by
    have eq := hPartial i
    rw [← rep i] at eq
    have h : (fun ε => b i (ε,Y ε)) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => (fderiv ℂ F (ε,Y ε)) (0,Pi.single i 1)) :=
      Germ.coe_eq.mp (congrArg Subtype.val eq)
    exact h.self_of_nhds
  let Z := fun ε => Y ε + ε ^ (N + 1) • v
  have z0 : Z 0 = Y 0 := by simp [Z]
  have aZ : AnalyticAt ℂ Z 0 :=
    aY.add ((analyticAt_id.pow (N + 1)).smul analyticAt_const)
  have az : AnalyticAt ℂ (fun ε => (ε,Z ε)) 0 := analyticAt_id.prod aZ
  let q := fun ε => ∑ i, b i (ε,Z ε) * v i
  have aq : AnalyticAt ℂ q 0 := Finset.univ.analyticAt_fun_sum fun i _ => by
    have h : AnalyticAt ℂ (b i) (0,Z 0) := by rw [z0]; exact analyticB i
    exact (h.comp (f := fun ε => (ε,Z ε)) az).fun_mul analyticAt_const
  have linear : q 0 = fderiv ℂ F (0,Y 0) (0,v) := by
    let L := (fderiv ℂ F (0,Y 0)).comp (ContinuousLinearMap.inr ℂ ℂ (ι → ℂ))
    change q 0 = L v
    rw [← ContinuousLinearMap.sum_comp_single ℂ (fun _ : ι => ℂ) L v]
    apply Finset.sum_congr rfl
    intro i _
    rw [z0, vertical]
    let e := ContinuousLinearMap.single (R := ℂ) (φ := fun _ : ι => ℂ) i
    change (L.comp e) 1 * v i = (L.comp e) (v i)
    simpa only [smul_eq_mul,mul_one,mul_comm] using
      ((L.comp e).map_smul (v i) (1 : ℂ)).symm
  let new := fun ε => F (ε,Z ε)
  let old := fun ε => F (ε,Y ε)
  have diff : (fun ε => new ε - old ε) =ᶠ[𝓝 (0 : ℂ)] fun ε => ε ^ (N + 1) * q ε := by
    have hAt : Tendsto (fun ε => (ε,Z ε)) (𝓝 (0 : ℂ)) (𝓝 ((0 : ℂ),Y 0)) := by
      simpa only [z0] using az.continuousAt.tendsto
    filter_upwards [hAt.eventually divided] with ε he
    change F (ε,Z ε) - F (ε,Y ε) = _ at he
    change F (ε,Z ε) - F (ε,Y ε) = _
    rw [he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    ring
  obtain ⟨s,analyticS,rs⟩ := remainder 0 q aq
  have qExp (ε : ℂ) : q ε = q 0 + ε * s ε := by
    simpa [jetTruncPoly,ampTaylorCoeff] using rs ε
  have correction : jetTrunc (N + 1) (fun ε => new ε - old ε) =
      q 0 • highestGenerator N := by
    have h := ofRemainder (N + 1) (fun ε => new ε - old ε) s
      (Polynomial.C (q 0) * Polynomial.X ^ (N + 1)) analyticS (by
      filter_upwards [diff] with ε hε
      rw [hε, qExp ε, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [pow_succ ε (N + 1)]
      ring)
    rw [h, map_mul, map_pow]
    change algebraMap ℂ (JetAlgebra (N + 1)) (q 0) * highestGenerator N = q 0 • highestGenerator N
    exact (Algebra.smul_def (q 0) (highestGenerator N)).symm
  have aNew : AnalyticAt ℂ new 0 := (show AnalyticAt ℂ F (0,Z 0) by rw [z0]; exact aF).comp
    (f := fun ε => (ε,Z ε)) az
  have aOld : AnalyticAt ℂ old 0 := aF.comp (f := fun ε => (ε,Y ε)) (analyticAt_id.prod aY)
  have total := (ringJet (N + 1) (fun ε => new ε - old ε) old (aNew.sub aOld) aOld).1
  change jetTrunc (N + 1) (fun ε => new ε - old ε + old ε) =
    jetTrunc (N + 1) (fun ε => new ε - old ε) + jetTrunc (N + 1) old at total
  simp only [sub_add_cancel, correction, linear] at total
  exact total.trans (add_comm _ _)

theorem S_6_3_highest_direction_variation_v1 (h1 : T_d_1_analytic_graph_normal_ideal) (h2 : T_6_jet_trunc_remainder) (h3 : T_6_jet_trunc_of_remainder) (h4 : T_6_jet_trunc_ring_hom) : T_6_3_highest_direction_variation :=
  @S_6_3_highest_direction_variation_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
