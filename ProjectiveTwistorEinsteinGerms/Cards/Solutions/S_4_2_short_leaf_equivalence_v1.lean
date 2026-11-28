module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_leaf_equivalence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_flow_arc
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_pregeodesic_class

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp

theorem S_4_2_short_leaf_equivalence_v1 (forward : T_4_2_short_flow_arc)
    (backward : T_4_2_short_pregeodesic_class) : T_4_2_short_leaf_equivalence := by
  classical
  intro g F γ ρ₀ R K T r hf hr P Q
  have back (A B : ShortDirection g r) (arc : shortPregeodesicArc g r A B) :
      shortFlowRelated g γ r R K T A B := by
    obtain ⟨D,c,s,t,ho,hc,hs,ht,geometry,repS,repT⟩ := arc
    let v (u : ℂ) (hu : u ∈ D) : ShortNullCone g r :=
      ⟨(c u,deriv c u),(geometry u hu).2.1,(geometry u hu).2.2.1,(geometry u hu).2.2.2.1⟩
    let dir (u : ℂ) := if hu : u ∈ D then Quotient.mk (shortLineSetoid g r) (v u hu) else A
    have eq (u : ℂ) (hu : u ∈ D) {S : ShortDirection g r} (rep : shortRep S (c u) (deriv c u)) :
        dir u = S := by
      obtain ⟨q,hq,hx,hv⟩ := rep
      have e : q = v u hu := Subtype.ext (Prod.ext hx hv)
      simpa only [dir,dite_eq_left hu,←e] using hq
    have initial (u : ℂ) (hu : u ∈ D) : shortRep (dir u) (c u) (deriv c u) :=
      ⟨v u hu,by simp [dir,hu],rfl,rfl⟩
    have res := backward g F γ ρ₀ R K T r hf hr D c dir ho hc
      (fun u hu => ⟨(geometry u hu).1,initial u hu,(geometry u hu).2.2.2.2⟩) s hs t ht
    rwa [eq s hs repS,eq t ht repT] at res
  constructor
  · intro prog
    induction prog with
    | rel x y rel => exact .rel x y (forward g F γ ρ₀ R K T r hf x y rel)
    | refl x => exact .refl x
    | symm x y _ ih => exact .symm x y ih
    | trans x y z _ _ ih jh => exact .trans x y z ih jh
  · intro prog
    induction prog with
    | rel x y rel => exact back x y rel
    | refl x => exact .refl x
    | symm x y _ ih => exact .symm x y ih
    | trans x y z _ _ ih jh => exact .trans x y z ih jh
end ProjectiveTwistorEinsteinGerms.Cards
