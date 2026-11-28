module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_cech_differential_vectors
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_chart_naturality
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_hamiltonian_field_transport
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_1_contact_cech_differential_vectors_v1.contactSectionPush_differentiable (flat : T_5_flat_charts_contact)
    (atlas : T_5_flat_charts_cocycle) (i j : K5Chart) (x : P9Pt) (ox : x ∈ k5Overlap i j)
    (b : P9Pt → ℂ) (ab : DifferentiableAt ℂ b x) :
    DifferentiableAt ℂ (contactSectionPush i j b) (k5Transition i j x) := by
  obtain ⟨back,eval⟩ := atlas.2.1 i j x ox
  have reverseDiff := (flat.1 j i (k5Transition i j x) back).1
  have multDiff : DifferentiableAt ℂ (k5Multiplier i j) x := by
    have varying (d : Fin 5) : DifferentiableAt ℂ (fun y : P9Pt => y d) x :=
      (hasFDerivAt_apply d x (𝕜 := ℂ)).differentiableAt
    unfold k5Multiplier
    by_cases a : i.1 = j.1
    · simp only [ite_eq_left a,one_mul]
      by_cases b : i.2 = j.2
      · simpa only [ite_eq_left b] using (differentiableAt_const (𝕜 := ℂ) (c := (1:ℂ)))
      · simp only [ite_eq_right b]
        exact (varying 2).inv (ox.2 b)
    · simp only [ite_eq_right a]
      by_cases b : i.2 = j.2
      · simp only [ite_eq_left b,mul_one]
        exact (varying 4).inv (ox.1 a)
      · simp only [ite_eq_right b]
        exact ((varying 4).inv (ox.1 a)).fun_mul ((varying 2).inv (ox.2 b))
  rw [← eval] at multDiff ab
  exact (multDiff.comp _ reverseDiff).fun_mul (ab.comp _ reverseDiff)

theorem S_5_1_contact_cech_differential_vectors_v1.main (nat : T_5_contact_bracket_chart_naturality) (flat : T_5_flat_charts_contact) (atlas : T_5_flat_charts_cocycle) (flatHamiltonianFieldTransport : T_5_1_flat_hamiltonian_field_transport) (j k : K5Chart) (x : P9Pt) (ox : x ∈ k5Overlap j k)
    (bij bjk bik h : P9Pt → ℂ)
    (abij : DifferentiableAt ℂ bij x)
    (abjk : DifferentiableAt ℂ bjk (k5Transition j k x))
    (abik : DifferentiableAt ℂ bik (k5Transition j k x))
    (repair : (fun z => bjk z + contactSectionPush j k bij z - bik z)
      =ᶠ[𝓝 (k5Transition j k x)] h) :
    let y := k5Transition j k x
    p81ContactVector bjk y + fderiv ℂ (k5Transition j k) x (p81ContactVector bij x) -
      p81ContactVector bik y = p81ContactVector h y := by
  intro y
  let b := contactSectionPush j k bij
  have ab : DifferentiableAt ℂ b y := contactSectionPush_differentiable flat atlas j k x ox bij abij
  have tran := flatHamiltonianFieldTransport j k x ox b ab
  let T := k5Transition j k
  have near : ∀ᶠ z in 𝓝 x, z ∈ k5Overlap j k := by
    have openOne (d : Fin 5) (a b : Bool) : IsOpen {z : P9Pt | a ≠ b → z d ≠ 0} := by
      by_cases same : a = b
      · simp [same]
      · simpa [same] using (isOpen_ne_fun (continuous_apply d : Continuous fun z : P9Pt => z d) continuous_const)
    have op : IsOpen (k5Overlap j k) :=
      (openOne 4 j.1 k.1).inter (openOne 2 j.2 k.2)
    exact op.mem_nhds ox
  have germ : (fun z => (k5Multiplier j k z)⁻¹ * b (T z)) =ᶠ[𝓝 x] bij := by
    filter_upwards [near] with z hz
    have goBack := (atlas.2.1 j k z hz).2
    have nz := (nat j k (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) z hz
      (differentiableAt_const 1) (differentiableAt_const 1)).1
    dsimp [b,contactSectionPush,T]
    rw [goBack,← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have changeGerm : p81ContactVector (fun z => (k5Multiplier j k z)⁻¹ * b (T z)) x =
      p81ContactVector bij x := by
    simp only [p81ContactVector,p9D,germ.self_of_nhds,germ.fderiv_eq (𝕜 := ℂ)]
  change fderiv ℂ T x
      (p81ContactVector (fun z => (k5Multiplier j k z)⁻¹ * b (T z)) x) = p81ContactVector b y at tran
  rw [changeGerm] at tran
  rw [tran]
  have derivative : fderiv ℂ h y =
      fderiv ℂ bjk y + fderiv ℂ b y - fderiv ℂ bik y := by
    change (fun z => bjk z + b z - bik z) =ᶠ[𝓝 y] h at repair
    rw [← repair.fderiv_eq (𝕜 := ℂ)]
    exact ((abjk.hasFDerivAt.add ab.hasFDerivAt).sub abik.hasFDerivAt).fderiv
  have value : h y = bjk y + b y - bik y := repair.self_of_nhds.symm
  funext d
  fin_cases d <;> simp [p81ContactVector,p9D,derivative,value] <;> ring

theorem S_5_1_contact_cech_differential_vectors_v1 (h1 : T_5_contact_bracket_chart_naturality) (h2 : T_5_flat_charts_contact) (h3 : T_5_flat_charts_cocycle) (h4 : T_5_1_flat_hamiltonian_field_transport) : T_5_1_contact_cech_differential_vectors :=
  @S_5_1_contact_cech_differential_vectors_v1.main h1 h2 h3 h4

end ProjectiveTwistorEinsteinGerms.Cards
