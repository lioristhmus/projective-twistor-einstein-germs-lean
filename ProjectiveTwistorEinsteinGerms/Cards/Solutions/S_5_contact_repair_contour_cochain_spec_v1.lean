module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_contour_cochain_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_all_ordered_faces
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_native_faces
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_native_holomorphy
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

theorem S_5_contact_repair_contour_cochain_spec_v1.main
    (contactRepairAllOrderedFaces : T_5_contact_repair_all_ordered_faces)
    (contactRepairNativeFaces : T_5_contact_repair_native_faces)
    (contactRepairNativeHolomorphy : T_5_contact_repair_native_holomorphy)    (r R : ℝ) (hr : 1 < r) (hR : r < R)
    (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (he : IsP1P1Cochain2 R e) (de : IsP1P1Cocycle2 1 1 R e) :
    IsP1P1Cochain1 r (contactRepairContourCochain r e) ∧
      ∀ i j k p, p ∈ p1p1Overlap3 r i j k →
        e i j k p = p1p1CechDelta1 1 1 (contactRepairContourCochain r e) i j k p := by
  unfold T_5_contact_repair_all_ordered_faces at contactRepairAllOrderedFaces
  unfold T_5_contact_repair_native_faces at contactRepairNativeFaces
  unfold T_5_contact_repair_native_holomorphy at contactRepairNativeHolomorphy
  let ann := fun t : ℝ => {z : ℂ | t⁻¹ < ‖z‖ ∧ ‖z‖ < t}
  have rp := zero_lt_one.trans hr
  have wide {z : ℂ} (hz : z ∈ ann r) : z ∈ ann R :=
    ⟨(inv_anti₀ rp hR.le).trans_lt hz.1,hz.2.trans hR⟩
  have invAnn {z : ℂ} (hz : z ∈ ann r) : z⁻¹ ∈ ann r := by
    have zp := (inv_pos.mpr rp).trans hz.1
    change r⁻¹ < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < r
    rw [norm_inv]
    exact ⟨(inv_lt_inv₀ rp zp).mpr hz.2,(inv_lt_comm₀ zp rp).mpr hz.1⟩
  have slice (i j k : P1P1Chart) (x : ℂ) (hx : x ∈ ann R) :
      DifferentiableOn ℂ (fun w => e i j k (x,w)) (ann R) :=
    (he i j k).comp (f := fun w : ℂ => (x,w)) (by fun_prop)
      (fun _ hy => ⟨⟨hx.2,fun _ => hx.1⟩,hy.2,fun _ => hy.1⟩)
  have four (x y : ℂ) (hx : x ∈ ann r) (hy : y ∈ ann r) :=
    contactRepairNativeFaces r R hr hR e de x y (wide hx) hy
      ((slice contactRepairNN contactRepairNS contactRepairSS x (wide hx)).fun_sub
       (slice contactRepairNN contactRepairSN contactRepairSS x (wide hx)))
  have narrow : IsP1P1Cochain2 r e := fun i j k => (he i j k).mono fun p hp =>
    ⟨⟨hp.1.1.trans hR,fun h => (inv_anti₀ rp hR.le).trans_lt (hp.1.2 h)⟩,
      hp.2.1.trans hR,fun h => (inv_anti₀ rp hR.le).trans_lt (hp.2.2 h)⟩
  have close : IsP1P1Cocycle2 1 1 r e := fun i j k l p hp => de i j k l p
    ⟨⟨hp.1.1.trans hR,fun h => (inv_anti₀ rp hR.le).trans_lt (hp.1.2 h)⟩,
      hp.2.1.trans hR,fun h => (inv_anti₀ rp hR.le).trans_lt (hp.2.2 h)⟩
  apply contactRepairAllOrderedFaces 1 1 r hr e (contactRepairNativeEdges r e) narrow close
    (fun i j _ => contactRepairNativeHolomorphy r R hr hR e he i j)
  intro i j k ij jk p hp
  have an (i j k : P1P1Chart) (h : p ∈ p1p1Overlap3 r i j k)
      (hx : i.1 ≠ j.1 ∨ i.1 ≠ k.1) (hy : i.2 ≠ j.2 ∨ i.2 ≠ k.2) :
      p.1 ∈ ann r ∧ p.2 ∈ ann r :=
    ⟨⟨h.1.2 hx,h.1.1⟩,h.2.2 hy,h.2.1⟩
  have last (hx : p.1 ∈ ann r) (hy : p.2 ∈ ann r) :=
    (four p.1⁻¹ p.2 (invAnn hx) hy).2.2.2.symm
  obtain ⟨ia,ib⟩ := i; obtain ⟨ja,jb⟩ := j; obtain ⟨ka,kb⟩ := k
  cases ia <;> cases ib <;> cases ja <;> cases jb <;> cases ka <;> cases kb
  all_goals try first | exact absurd ij (by decide) | exact absurd jk (by decide)
  all_goals obtain ⟨hx,hy⟩ := an _ _ _ hp (by decide) (by decide)
  all_goals first
    | exact (four p.1 p.2 hx hy).1.symm
    | exact (four p.1 p.2 hx hy).2.1.symm
    | exact (four p.1 p.2 hx hy).2.2.1.symm
    | simpa only [contactRepairSN,contactRepairNS,contactRepairSS,Nat.cast_one,inv_inv,Prod.mk.eta] using last hx hy

theorem S_5_contact_repair_contour_cochain_spec_v1 (h1 : T_5_contact_repair_all_ordered_faces) (h2 : T_5_contact_repair_native_faces) (h3 : T_5_contact_repair_native_holomorphy) : T_5_contact_repair_contour_cochain_spec :=
  @S_5_contact_repair_contour_cochain_spec_v1.main h1 h2 h3

end ProjectiveTwistorEinsteinGerms.Cards
