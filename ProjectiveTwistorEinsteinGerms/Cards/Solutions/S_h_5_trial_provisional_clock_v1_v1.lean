module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_trial_provisional_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_fundamental_determinant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Amplitude
open scoped Topology

private theorem jet_unit_of_residue {N : ℕ} {a : JetAlgebra N} (h : residue N a ≠ 0) : IsUnit a := by
  by_contra hU
  have hmax : RingHom.ker (residue N) = IsLocalRing.maximalIdeal (JetAlgebra N) :=
    (residue_kernel N).trans (IsLocalRing.eq_maximalIdeal (parameterIdeal_isMaximal N))
  have hm : a ∈ IsLocalRing.maximalIdeal (JetAlgebra N) :=
    (IsLocalRing.mem_maximalIdeal a).2 (mem_nonunits_iff.mpr hU)
  rw [← hmax] at hm
  exact h (RingHom.mem_ker.mp hm)

private theorem adapted_clock_deriv
    (hDet : T_5_3_fundamental_determinant) {D : Set ℂ} (hc : IsPreconnected D)
    {κ : ℂ → ℂ} {F : ℂ → P57Matrix ℂ} (hF : IsOpticalFundamentalOn D κ F)
    (s : P57State ℂ) (t : ℂ) (ht : t ∈ D)
    (hn : (F t * p57Frame s) 0 0 ≠ 0) :
    HasDerivAt (fun u => (F u * p57Frame s) 0 1 / (F u * p57Frame s) 0 0)
      (((F t * p57Frame s) 0 0)⁻¹ ^ 2) t := by
  let A := fun u => F u * p57Frame s
  have hRow (j : Fin 2) : HasDerivAt (fun u => A u 0 j) (A t 1 j) t := by
    simpa only [A,Matrix.mul_apply,Fin.sum_univ_two] using
      (((hF.2.2.2 t ht 0).1.mul_const (p57Frame s 0 j)).fun_add
        ((hF.2.2.2 t ht 1).1.mul_const (p57Frame s 1 j)))
  have hFrame : (p57Frame s).det = 1 := by simp [p57Frame,Matrix.det_fin_two]
  have hA : (A t).det = 1 := by
    change (F t * p57Frame s).det = 1
    rw [Matrix.det_mul,hFrame,(hDet ℂ).1 D κ F hc hF t ht,mul_one]
  have hW : A t 1 1 * A t 0 0 - A t 0 1 * A t 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hA
    simpa only [mul_comm (A t 1 1)] using hA
  have h := (hRow 1).div (hRow 0) hn
  rw [hW,one_div,← inv_pow] at h
  exact h

theorem S_h_5_trial_provisional_clock_v1_v1
    (hDet : T_5_3_fundamental_determinant) (hRes : T_6_jet_trunc_residue) :
    T_h_5_trial_provisional_clock_v1 := by
  intro k P a E N p hTrial i z hz hBase R L σ A τ slope
  let C := E.trial N p
  let T := E.trialReadout N p
  obtain ⟨r_pt,r_dir,ρ,Ropt,d,hH,_,_,_⟩ := hTrial
  obtain ⟨_,_,_,_,hd0,hCanon,_,_,_⟩ := hH
  have hRad : T.pointRadius = r_pt := hCanon.1
  have hDom : T.rayDomain = fun _ _ => ball (0 : ℂ) ρ := hCanon.2.2.1
  have hDens : T.lift.density = d := hCanon.2.2.2.2.1
  have hAn := hCanon.2.2.2.2.2.2.2.2.2.2.1
  have hStart := hCanon.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i z hz
  have hFund := hCanon.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i z hz
  have hσ0 : σ 0 = 1 := by
    change T.lift.density 0 (T.lift.rayPoint 0 i z 0) = 1
    rw [hStart,hDens]
    exact hd0 _ (hRad ▸ hBase)
  have hray : z ∈ readoutRayBase C T i := Or.inl (Or.inl hz)
  obtain ⟨hPoint,hDensity⟩ := hAn.2.2.2.2.1 i z hray
  have hPointA : AnalyticAt ℂ (fun ε => T.lift.rayPoint ε i z 0) 0 :=
    analyticAt_pi_iff.mpr fun b => (hPoint b).comp (f := fun ε : ℂ => (ε,z,0))
      (analyticAt_id.prod analyticAt_const)
  have hσ : AnalyticAt ℂ σ 0 := hDensity.comp
    (f := fun ε : ℂ => (ε,T.lift.rayPoint ε i z 0))
    (analyticAt_id.prod hPointA)
  have hσne : σ 0 ≠ 0 := by rw [hσ0]; exact one_ne_zero
  have hSlope : AnalyticAt ℂ slope 0 := (hσ.inv hσne).pow 2
  have hRes0 : residue (N + 1) (jetTrunc (N + 1) slope) = 1 := by
    rw [hRes (N + 1) slope]
    change (σ 0)⁻¹ ^ 2 = 1
    rw [hσ0,inv_one,one_pow]
  refine ⟨hσ0,hSlope,?_,hRes0,jet_unit_of_residue (by rw [hRes0]; exact one_ne_zero),?_⟩
  swap
  · intro j _ ε φ c
    unfold p57Adapt
    change _ * (!![1, 0; 0, c] *
      (L.fundamental ε i (L.hitTime ε i j z) z * p57Frame (h5TrialState L ε i z))) =
      _ * finiteSourceOpticalMatrix L ε i j z * p57Frame (h5TrialState L ε i z)
    have hB : finiteSourceOpticalMatrix L ε i j z = !![1,0;0,c] *
        L.fundamental ε i (L.hitTime ε i j z) z := by
      dsimp only [c]
      unfold finiteSourceOpticalMatrix
      rcases L.raw ε with ⟨U,O,φ',α',c',Q,G,H,I,Y,T'⟩
      rfl
    rw [hB,Matrix.mul_assoc,Matrix.mul_assoc]
  filter_upwards [hFund,hσ.continuousAt.eventually_ne hσne] with ε hF hn
  let s := h5TrialState L ε i z
  have hUnit : (s.1 : ℂ) = σ ε := by
    change ((h5TrialState L ε i z).1 : ℂ) = σ ε
    have hn' : finiteSourceState L ε i z 0 ≠ 0 := hn
    simp only [h5TrialState, dite_eq_left hn', Units.val_mk0]
    rfl
  have hA0 : A ε 0 = p57Frame s := by
    change T.lift.fundamental ε i 0 z * p57Frame s = p57Frame s
    have hF0 : T.lift.fundamental ε i 0 z = 1 := hF.2.2.1
    rw [hF0,one_mul]
  have hτ0 : τ ε 0 = 0 := by
    change A ε 0 0 1 / A ε 0 0 0 = 0
    rw [hA0]
    simp [p57Frame]
  have hA00 : A ε 0 0 0 = σ ε := by
    rw [hA0]
    exact hUnit
  have hConnected : IsPreconnected (ball (0 : ℂ) ρ) := (convex_ball (0 : ℂ) ρ).isPreconnected
  have hTime (t : ℂ) (ht : t ∈ ball (0 : ℂ) ρ) (htn : A ε t 0 0 ≠ 0) :
      HasDerivAt (τ ε) ((A ε t 0 0)⁻¹ ^ 2) t :=
    adapted_clock_deriv hDet hConnected hF s t ht htn
  refine ⟨hn,hA0,hτ0,?_,?_⟩
  · have h := hTime 0 hF.2.1 (by rw [hA00]; exact hn)
    rwa [hA00] at h
  · intro t ht htne
    have ht' : t ∈ T.rayDomain i z := ht
    exact hTime t (by rwa [hDom] at ht') htne

end ProjectiveTwistorEinsteinGerms.Cards
end
