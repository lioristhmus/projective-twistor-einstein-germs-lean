module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_pregeodesic_class
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_launch_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_pregeodesic_prescribed_speed
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology WithLp Set

private theorem rescaleShortRep {g : MetricField} {r : ℝ} {P : ShortDirection g r} {x v : Point}
    (h : shortRep P x v) (a : ℂ) (ha : a ≠ 0) : shortRep P x (a • v) := by
  obtain ⟨q,hq,rfl,rfl⟩ := h
  let a' := Units.mk0 a ha
  let b : ShortNullCone g r := ⟨(q.val.1,a • q.val.2),q.property.1,smul_ne_zero ha q.property.2.1,by
    simpa [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul] using
      congrArg (fun z : ℂ => a*(a*z)) q.property.2.2⟩
  refine ⟨b,?_,rfl,rfl⟩
  exact (Quotient.sound (show (shortLineSetoid g r).r q b from ⟨rfl,a',rfl⟩)).symm.trans hq

theorem S_4_2_short_pregeodesic_class_v1 (aff : T_4_3_pregeodesic_prescribed_speed)
    (launch : T_4_2_short_launch_germ) : T_4_2_short_pregeodesic_class := by
  classical
  intro g F γ ρ₀ R K T r hf hr D c P openD conn data s hs t ht
  let π := Quotient.mk (Relation.EqvGen.setoid (shortFlowStep g γ r R K T))
  have near (p : ℂ) (hp : p ∈ D) : ∀ᶠ u in 𝓝 p, π (P p) = π (P u) := by
    obtain ⟨analytic,rep,_⟩ := data p hp
    obtain ⟨q,_,ex,ev⟩ := id rep
    have hball := q.property.1
    have hn := q.property.2.1
    have hnull := q.property.2.2
    rw [ex] at hball
    rw [ev] at hn
    rw [ex,ev] at hnull
    have hxR := ((pi_norm_le_iff_of_nonneg (norm_nonneg
      (toLp 2 (c p) : EuclideanSpace ℂ Index))).2 (PiLp.norm_apply_le (toLp 2 (c p) :
      EuclideanSpace ℂ Index))).trans_lt (hball.trans_le hr)
    let v := deriv c p
    let aR := K / (‖v‖+1)
    let a : ℂ := aR
    have hkpos := hf.2.2.2.1
    have aden : 0 < ‖v‖+1 := by positivity
    have apos : 0 < aR := div_pos hkpos aden
    have an : ‖a‖ = aR := Complex.norm_of_nonneg apos.le
    have ha : a ≠ 0 := norm_pos_iff.mp (an.symm ▸ apos)
    have hk : ‖a • v‖ < K := by
      rw [norm_smul,an]
      calc aR * ‖v‖ < aR * (‖v‖+1) := mul_lt_mul_of_pos_left (by linarith) apos
           _ = K := div_mul_cancel₀ _ aden.ne'
    obtain ⟨hR,hRT,hρ,_,hg,_,flow,_⟩ := id hf
    have hpODE : ∀ᶠ u in 𝓝 p, ∃ b : ℂ, deriv (deriv c) u +
        christoffelAction g (c u) (deriv c u) (deriv c u) = b • deriv c u := by
      filter_upwards [openD.mem_nhds hp] with u hu
      exact (data u hu).2.2
    obtain ⟨τ,_,dτ,_,τ0,_,_,param,_⟩ := aff g γ ρ₀ R K T c p
      (fun y hy => ⟨(hg y hy).1,(hg y hy).2.2⟩) flow (hxR.trans hρ) hxR (by linarith) analytic hn hpODE a ha hk
    have launchNull : metricPair (g (c p)) (a • v) (a • v) = 0 := by
      simpa [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,v] using
        congrArg (fun z : ℂ => a*(a*z)) hnull
    have step := launch g F γ ρ₀ R K T r hf hr (c p) (a • v) hball hk (smul_ne_zero ha hn) launchNull
    have tend : Tendsto τ (𝓝 p) (𝓝 0) := τ0 ▸ dτ.continuousAt.tendsto
    filter_upwards [openD.mem_nhds hp,param,tend step] with u hu hpar hstep
    obtain ⟨_,_,nz,hx,hv⟩ := hpar
    have raw := rescaleShortRep (data u hu).2.1 (deriv τ u)⁻¹ (inv_ne_zero nz)
    rw [hx,hv,smul_smul,inv_mul_cancel₀ nz,one_smul] at raw
    exact Quotient.sound (Relation.EqvGen.rel _ _ (hstep _ _ (rescaleShortRep rep a ha) raw))
  let U := {u ∈ D | π (P s) = π (P u)}
  let V := {u ∈ D | π (P s) ≠ π (P u)}
  have hoU : IsOpen U := isOpen_iff_mem_nhds.mpr fun u hu => by
    filter_upwards [openD.mem_nhds hu.1,near u hu.1] with y hy ey
    exact ⟨hy,hu.2.trans ey⟩
  have hoV : IsOpen V := isOpen_iff_mem_nhds.mpr fun u hu => by
    filter_upwards [openD.mem_nhds hu.1,near u hu.1] with y hy ey
    exact ⟨hy,fun h => hu.2 (h.trans ey.symm)⟩
  apply Quotient.exact (s := Relation.EqvGen.setoid (shortFlowStep g γ r R K T))
  change π (P s) = π (P t)
  by_contra ne
  have cover : D ⊆ U ∪ V := fun y hy => by
    by_cases e : π (P s) = π (P y)
    · exact Or.inl ⟨hy,e⟩
    · exact Or.inr ⟨hy,e⟩
  obtain ⟨y,_,hU,hV⟩ := conn U V hoU hoV cover ⟨s,hs,hs,rfl⟩ ⟨t,ht,ht,ne⟩
  exact hV.2 hU.2
end ProjectiveTwistorEinsteinGerms.Cards
