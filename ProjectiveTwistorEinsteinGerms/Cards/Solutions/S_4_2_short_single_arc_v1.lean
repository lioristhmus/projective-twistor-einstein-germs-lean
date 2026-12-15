module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_single_arc
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_chart_segment
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_return
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_core_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_flow_arc
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_leaf_equivalence
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric WithLp

theorem S_4_2_short_single_arc_v1 (graphs : T_4_2_short_chart_segment)
    (covering : T_4_2_short_core_cover) (back : T_4_2_short_hit_return)
    (arc : T_4_2_short_flow_arc) (leaves : T_4_2_short_leaf_equivalence) :
    T_4_2_short_single_arc := by
  intro g F γ ρ₀ R K T hf
  obtain ⟨δ,hδ,hδR,chart⟩ := graphs g F γ ρ₀ R K T hf
  have hT : 0 < T := by linarith [hf.1,hf.2.1]
  let r₀ := min (δ/5) (T/32)
  refine ⟨r₀,lt_min (by linarith) (by linarith),?_⟩
  intro r hr hr₀ P Q
  obtain ⟨q,rfl⟩ := Quotient.exists_rep P
  let x := q.val.1
  let k := q.val.2
  have hx : ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r := q.property.1
  have hrδ := hr₀.trans (min_le_left (δ/5) (T/32))
  have hrT := hr₀.trans (min_le_right (δ/5) (T/32))
  obtain ⟨c,z,a,hz₁,hz₂,hk,hits,_,_,_⟩ :=
    covering g F γ ρ₀ R K T hf δ hδ hδR x k (hx.trans_le hrδ) q.property.2.1 q.property.2.2
  let b := skyBranch F γ T δ x c z
  let w := b.1
  let s := b.2.1
  let τ := b.2.2
  change skyHits F γ T δ x c z w s τ at hits
  obtain ⟨θ,hd,ht,classes⟩ := chart c w hits.1
  let f := γ (hitBase c w) (canonDir F c w)
  let u := x (p1Hat c.1,p1Hat c.2)
  obtain ⟨hu,_,hpos,hvel,_⟩ :=
    back g F γ ρ₀ R K T hf δ r hδ hδR hrδ x c z hx hz₁ hz₂ w s τ hits θ ht
  let v := deriv f (θ u)
  let scale : ℂˣ := a * Units.mk0 s hits.2.1
  have hkv : k = (scale:ℂ) • v := by
    rw [hk,← hvel,smul_smul]
    rfl
  have vne : v ≠ 0 := by
    intro hv
    exact q.property.2.1 (by simpa [hv] using hkv)
  have nullv : metricPair (g x) v v = 0 := by
    have h : metricPair (g x) k k = 0 := q.property.2.2
    rw [hkv] at h
    simpa [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,scale.ne_zero] using h
  let q' : ShortNullCone g r := ⟨(x,v),hx,vne,nullv⟩
  have hrep : shortRep (Quotient.mk _ q) (f (θ u)) v := by
    refine ⟨q',Quotient.sound ?_,hpos.symm,rfl⟩
    exact ⟨rfl,scale,hkv⟩
  have one := classes r hr hrδ hrT (Quotient.mk _ q) ⟨u,hu,hrep⟩ Q
  refine ⟨⟨one,fun h => Relation.EqvGen.rel _ _ h⟩,⟨fun h =>
    arc g F γ ρ₀ R K T r hf _ _ (one h),?_⟩⟩
  exact fun h => (leaves g F γ ρ₀ R K T r hf (by linarith) _ _).mpr (Relation.EqvGen.rel _ _ h)
end ProjectiveTwistorEinsteinGerms.Cards
