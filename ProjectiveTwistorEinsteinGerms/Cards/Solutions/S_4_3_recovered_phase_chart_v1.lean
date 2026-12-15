module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_recovered_phase_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_velocity_field
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_spin_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_velocity_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiberwise_inverse_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_null_pregeodesic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_recovered_phase_chart_v1 (hfield : T_4_3_incidence_velocity_field)
    (hspin : T_4_3_phase_spin_coordinates) (hfi : T_4_3_fiber_velocity_inverse)
    (hinv : T_4_3_fiberwise_inverse_chart) (hpt : T_4_3_qfiber_null_pregeodesic)
    (hC : T_holo_contDiffOn) : T_4_3_recovered_phase_chart := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec r F hr hF a b z₀
  obtain ⟨i,p,e,hs,he,hci,hm,hd⟩ :=
    (hfield ι U O φ α c Q hobj.1.1).self_of_nhds a b z₀
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
  let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).2
  let V := fun u : MPt × (ℂ × ℂ) => deriv (X (q u)) (u.1 p)
  let W := fun u : MPt × (ℂ × ℂ) => deriv (Z (q u)) (u.1 p)
  have hpt' := hpt Λ ι U O φ α c Q G H I Y T hobj g hrec
  have hx : Tendsto (Prod.fst : MPt × (ℂ × ℂ) → MPt) (𝓝 ((0 : MPt),z₀)) (𝓝 0) :=
    continuous_fst.continuousAt.tendsto
  have hnull : ∀ᶠ u in 𝓝 ((0 : MPt),z₀), DifferentiableAt ℂ V u ∧
      metricPair (g u.1) (V u) (V u) = 0 := by
    filter_upwards [hd,hx.eventually hpt'] with u hu hup
    obtain ⟨hmem,hqC,hV,hp,hker,hback,hX,hZ,hpos⟩ := hu
    have hb₁ : X (q u) (u.1 p) = u.1 := congrArg Prod.fst hback
    have hb₂ : Z (q u) (u.1 p) = u.2 := congrArg Prod.snd hback
    have hne : (V u,W u) ≠ 0 := by
      intro h0
      exact one_ne_zero (hp.symm.trans (congrArg (fun v : MPt × (ℂ × ℂ) => v.1 p) h0))
    have hmem' : AtlasInChart O (Q u.1 a b (Z (q u) (u.1 p))) i := by rwa [hb₂]
    have hqeq : ∀ᶠ t in 𝓝 (u.1 p), atlasCoord φ (Q (X (q u) t) a b (Z (q u) t)) i =
        atlasCoord φ (Q u.1 a b (Z (q u) (u.1 p))) i := by
      rw [hb₂]
      exact hpos
    exact ⟨hV,(hup a b i (X (q u)) (Z (q u)) (u.1 p) hb₁ hmem' hX hZ hne hqeq).2.1⟩
  obtain ⟨c₀,D,s,hcp,hz₁,hz₂,hds⟩ :=
    hspin g r F hr hF z₀ V p hd.self_of_nhds.2.2.2.1 hm hnull
  obtain ⟨Φ,_,hΦ⟩ := (hfi ι U O φ α c Q hobj.1.1).self_of_nhds a b
  let n := fun w => nullDir c₀ w
  let ρ := fun w => (-(Φ (n w) 2) / Φ (n w) 3, -(Φ (n w) 1) / Φ (n w) 3)
  have hslice : Tendsto (fun z : ℂ × ℂ => ((0 : MPt),z)) (𝓝 z₀) (𝓝 ((0 : MPt),z₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hread : ∀ᶠ z in 𝓝 z₀, Φ (n (D (0,z))) 3 ≠ 0 ∧ ρ (D (0,z)) = z := by
    filter_upwards [hslice.eventually hd.eventually_nhds,hslice.eventually hds] with z hl hs'
    obtain ⟨hin',hqC,_,hp,hker,_⟩ := hl.self_of_nhds
    have hvne : V (0,z) ≠ 0 := by
      intro hn
      exact one_ne_zero (hp.symm.trans (congrFun hn p))
    have hj := hΦ z i (hl.mono fun _ h => h.1) hqC (V (0,z)) (W (0,z)) hvne hker
    have heq : V (0,z) = s (0,z) • n (D (0,z)) := by
      simpa only [hF.1,Matrix.one_mulVec] using hs'.2.2.2
    rw [heq] at hj
    simp only [map_smul,Pi.smul_apply,smul_eq_mul] at hj
    have hn := (mul_ne_zero_iff.mp hj.1).2
    refine ⟨hn,Prod.ext ?_ ?_⟩
    · change -(Φ (n (D (0,z))) 2) / Φ (n (D (0,z))) 3 = z.1
      rw [hj.2.1]
      field_simp [hs'.2.2.1,hn]
    · change -(Φ (n (D (0,z))) 1) / Φ (n (D (0,z))) 3 = z.2
      rw [hj.2.2]
      field_simp [hs'.2.2.1,hn]
  have hnD : Differentiable ℂ n := by
    intro z
    rw [differentiableAt_pi]
    intro k
    change DifferentiableAt ℂ (fun w : ℂ × ℂ => p1Spinor c₀.1 w.1 k.1 * p1Spinor c₀.2 w.2 k.2) z
    unfold p1Spinor
    split_ifs <;> fun_prop
  let Φc := LinearMap.toContinuousLinearMap Φ
  have hφ := Φc.differentiableAt.comp (D (0,z₀)) (hnD _)
  have hφ' (j : Fin 4) : DifferentiableAt ℂ (fun w => Φ (n w) j) (D (0,z₀)) :=
    differentiableAt_pi.mp hφ j
  have hrat (j : Fin 4) : DifferentiableAt ℂ (fun w => -(Φ (n w) j) / Φ (n w) 3) (D (0,z₀)) := by
    exact ((hφ' j).neg.fun_mul ((hφ' 3).fun_inv hread.self_of_nhds.1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  have hrho : DifferentiableAt ℂ ρ (D (0,z₀)) := (hrat 2).prodMk (hrat 1)
  have h1 : ContDiffAt ℂ 1 D (0,z₀) := by
    obtain ⟨N,hN,hNo,h₀⟩ := eventually_nhds_iff.1 hds
    have hp₁ : DifferentiableOn ℂ (fun u => (D u).1) N := fun u hu =>
      (hN u hu).1.fst.differentiableWithinAt
    have hp₂ : DifferentiableOn ℂ (fun u => (D u).2) N := fun u hu =>
      (hN u hu).1.snd.differentiableWithinAt
    have h₁ := (hC _ N _ hNo hp₁ 1).contDiffAt (hNo.mem_nhds h₀)
    have h₂ := (hC _ N _ hNo hp₂ 1).contDiffAt (hNo.mem_nhds h₀)
    exact_mod_cast h₁.prodMk h₂
  obtain ⟨h,hsrc,hh,hback⟩ := hinv D ρ z₀ h1 hrho (hread.mono fun _ h => h.2)
  have hfor : ContDiffAt ℂ 1 h (0,z₀) := by
    have hf : (fun u => h u) = fun u => (u.1,D u) := funext hh
    rw [show (h : _ → _) = _ from hf]
    exact (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ)).contDiff.contDiffAt.prodMk h1
  refine ⟨i,c₀,e,h,D,s,hs,?_,?_,?_,hsrc,hh,hfor,hback,hz₁,hz₂,?_⟩
  · simpa only [hcp] using he
  · have hef : (e : _ → _) = fun u => (q u,u.1 p) := funext he
    rw [hef]
    exact hd.self_of_nhds.2.1.prodMk
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).comp
        (ContinuousLinearMap.fst ℂ MPt (ℂ × ℂ))).contDiff.contDiffAt)
  · exact hci
  · filter_upwards [hd,hds,hnull] with u hu hv hn
    simp only [hcp]
    exact ⟨hu.1,hv.2.2.1,hu.2.2.2.1,hv.2.2.2,hu.2.1,hn.1,hn.2,W u,hu.2.2.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
