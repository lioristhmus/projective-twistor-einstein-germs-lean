module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_projective_arc
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_projective_velocity_derivative

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp


private theorem rescaleShortArcRep {g : MetricField} {r : ℝ} {P : ShortDirection g r} {x v : Point}
    (h : shortRep P x v) (a : ℂ) (ha : a ≠ 0) : shortRep P x (a • v) := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  let a' := Units.mk0 a ha
  let b : ShortNullCone g r := ⟨(q.val.1,a • q.val.2),q.property.1,smul_ne_zero ha q.property.2.1,by
    simpa [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul] using
      congrArg (fun z : ℂ => a*(a*z)) q.property.2.2⟩
  refine ⟨b,?_,rfl,rfl⟩
  exact (Quotient.sound (show (shortLineSetoid g r).r q b from ⟨rfl,a',rfl⟩)).symm.trans hq

theorem S_4_2_short_projective_arc_v1 (changeRep : T_4_2_projective_velocity_derivative) :
    T_4_2_short_projective_arc := by
  intro g r P Q
  constructor
  · rintro ⟨D,c,s,t,ho,hc,hs,ht,geom,rep,rep'⟩
    refine ⟨D,c,deriv c,s,t,ho,hc,hs,ht,?_,rep,rep'⟩
    intro u hu
    obtain ⟨h,b,n,z,acc⟩ := geom u hu
    exact ⟨h,h.deriv,b,n,z,n,⟨1,(one_smul _ _).symm⟩,acc⟩
  · rintro ⟨D,c,k,s,t,ho,hc,hs,ht,geom,rep,rep'⟩
    have direction (u : ℂ) (hu : u ∈ D) : ∃ a : ℂ, deriv c u = a • k u :=
      (geom u hu).2.2.2.2.2.2.1
    have endrep (A : ShortDirection g r) (u : ℂ) (hu : u ∈ D) (h : shortRep A (c u) (k u)) :
        shortRep A (c u) (deriv c u) := by
      obtain ⟨a,ha⟩ := direction u hu
      have an : a ≠ 0 := fun eq => (geom u hu).2.2.2.2.2.1 (by simpa [eq] using ha)
      rw [ha]
      exact rescaleShortArcRep h a an
    refine ⟨D,c,s,t,ho,hc,hs,ht,?_,endrep P s hs rep,endrep Q t ht rep'⟩
    intro u hu
    obtain ⟨hol,kh,ball,kn,nul,cn,⟨a,ha⟩,parallel⟩ := geom u hu
    have germ : ∀ᶠ w in 𝓝 u, ∃ a : ℂ, deriv c w = a • k w := by
      filter_upwards [ho.mem_nhds hu] with w hw
      exact direction w hw
    refine ⟨hol,ball,cn,?_,(changeRep g c k u hol kh kn cn germ).mpr parallel⟩
    rw [ha]
    simpa [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul] using
      congrArg (fun z : ℂ => a*(a*z)) nul
end ProjectiveTwistorEinsteinGerms.Cards
