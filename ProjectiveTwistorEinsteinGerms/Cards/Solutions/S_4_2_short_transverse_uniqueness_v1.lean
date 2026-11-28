module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_transverse_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_parent_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_time_separation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Filter Topology Set

theorem S_4_2_short_transverse_uniqueness_v1 (parents : T_4_2_short_parent_identity)
    (sep : T_4_2_short_time_separation) (bounds : T_4_2_hit_estimates)
    (unique : T_4_2_hit_unique) : T_4_2_short_transverse_uniqueness := by
  intro g F γ ρ₀ R K T hf δ r c w z θ η hδ hw hz
  dsimp only
  intro dθ dη hθ hη hne hsub
  let p := (p1Hat c.1,p1Hat c.2)
  let f := fun b => γ (hitBase c b) (canonDir F c b)
  let U := ball (0 : ℂ) δ
  have h0 : (0 : ℂ) ∈ U := mem_ball_self hδ
  have hT : 0 < T := by linarith [hf.1,hf.2.1]
  have ht : ‖(0 : ℂ)‖ < T := by simpa using hT
  have hk (b : Fin 5 → ℂ) (hb : b ∈ canonChart R c) :=
    ((bounds g F γ ρ₀ R K T hf).1 c b hb.1 hb.2.1 hb.2.2).2.2
  obtain ⟨_,_,_,_,_,_,flow,_,_,ha,_⟩ := id hf
  have equal := parents g F γ ρ₀ R K T hf δ r p _ _ _ _ θ η hw.1 (hk _ hw)
    hz.1 (hk _ hz) dθ dη hθ hη hne hsub
  have hevent : (fun u => f w (θ u)) =ᶠ[𝓝 (0:ℂ)] (fun u => f z (η u)) :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds h0) fun u hu => equal hu
  have init (b : Fin 5 → ℂ) (hb : b ∈ canonChart R c) (ζ : ℂ → ℂ)
      (dz : DifferentiableOn ℂ ζ U) (inv : ∀ u ∈ U, ‖ζ u‖ < T/2 ∧ f b (ζ u) p = u) :
      ζ 0 = 0 ∧ deriv ζ 0 ≠ 0 ∧
      HasDerivAt (fun u => f b (ζ u)) (deriv ζ 0 • canonDir F c b) 0 := by
    obtain ⟨t0,v0,_⟩ := flow.2 _ _ hb.1 (hk _ hb)
    have hpos : f b 0 p = 0 := by rw [show f b 0 = hitBase c b from t0]; simp [p,hitBase]
    have hsep := (sep g F γ ρ₀ R K T hf c b hb 0 (ζ 0) ht (by linarith [(inv 0 h0).1])).1
    change ‖ζ 0 - 0‖ ≤ 2 * ‖f b (ζ 0) p - f b 0 p‖ at hsep
    rw [(inv 0 h0).2,hpos,sub_self,norm_zero,mul_zero,sub_zero] at hsep
    have hz0 := norm_le_zero_iff.mp hsep
    have hm : (hitBase c b,canonDir F c b,(0:ℂ)) ∈ flowDom R K T := ⟨hb.1,hk _ hb,ht⟩
    have hargs : DifferentiableAt ℂ (fun u : ℂ => (hitBase c b,canonDir F c b,u)) 0 :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
    have compAt := (ha _ hm).differentiableAt.comp (0 : ℂ) hargs
    have d : DifferentiableAt ℂ (f b) 0 := compAt
    have dd : HasDerivAt (f b) (canonDir F c b) (ζ 0) := by
      rw [hz0,←v0]
      exact d.hasDerivAt
    have derivG := dd.scomp 0 ((dz 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    refine ⟨hz0,?_,derivG⟩
    let proj := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p
    have hproj := proj.hasFDerivAt.comp_hasDerivAt 0 derivG
    have eid : (fun u => f b (ζ u) p) =ᶠ[𝓝 (0:ℂ)] id :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds h0) fun u hu => (inv u hu).2
    have did : HasDerivAt (fun u => f b (ζ u) p) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq eid
    intro hzero
    have contra := did.unique hproj
    simp [hzero] at contra
  obtain ⟨w0,dw,dW⟩ := init w hw θ dθ hθ
  obtain ⟨z0,_,dZ⟩ := init z hz η dη hη
  have hit0 := flow.2 _ _ hw.1 (hk _ hw)
  have hbase := hevent.self_of_nhds
  change f w (θ 0) = f z (η 0) at hbase
  rw [w0,z0,show f z 0 = hitBase c z from (flow.2 _ _ hz.1 (hk _ hz)).1] at hbase
  have he := dW.unique (dZ.congr_of_eventuallyEq hevent)
  have hvel : canonDir F c w = ((deriv θ 0)⁻¹ * deriv η 0) • canonDir F c z := by
    calc
      _ = (deriv θ 0)⁻¹ • (deriv θ 0 • canonDir F c w) := by rw [smul_smul,inv_mul_cancel₀ dw,one_smul]
      _ = _ := by rw [he,smul_smul]
  have hitW : canonHitAt F γ T (hitBase c w) (canonDir F c w) c w 1 0 :=
    ⟨ht,hit0.1,by rw [hit0.2.1,one_smul]⟩
  have hitZ : canonHitAt F γ T (hitBase c w) (canonDir F c w) c z _ 0 :=
    ⟨ht,hbase,hit0.2.1.trans hvel⟩
  exact (unique g F γ ρ₀ R K T R T hf le_rfl le_rfl c c w w z _ _ 0 0 hw hw hz hitW hitZ).1
end ProjectiveTwistorEinsteinGerms.Cards
