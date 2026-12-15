module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_patch_sky_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_subunit_sky_match
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_moving_incidence_flight
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_phase_patch_sky_seed_v2 (hFlight : T_4_3_moving_incidence_flight)
    (hMatch : T_4_3_phase_subunit_sky_match) : T_4_3_phase_patch_sky_seed := by
  intro Λ ι U O φ α c Q G H I Y T hObj g hRec κ U' O' φ' α' Q' lab F γ ρ r r₁ K Tm
    ha' hr₁ hle hρ hT hF hf hg hstay hbound hU ho hQ P z₀ D s u₀ d p a b q hP dD hD h₁ h₂ hSpin hVel
  have hr := hr₁.trans_le hle
  obtain ⟨hd₁,hD₁⟩ : d.1 = false ∧ (D u₀).1 = (3/4 : ℂ) := by
    rcases hSpin.1 with h | ⟨_,_,h⟩
    · exact h
    have hy : (D u₀).1 = (4/3 : ℂ) := by
      calc
        (D u₀).1 = (((D u₀).1)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (4/3 : ℂ) := by rw [← h]; norm_num
    rw [hy] at h₁
    norm_num [norm_div,Complex.norm_natCast] at h₁
  obtain ⟨hd₂,hD₂⟩ : d.2 = false ∧ (D u₀).2 = 0 := by
    rcases hSpin.2 with h | ⟨_,hne,he⟩
    · exact h
    exact False.elim (inv_ne_zero hne he.symm)
  have hdEq : d = (false,false) := Prod.ext hd₁ hd₂
  have hDEq : D u₀ = (3/4,0) := Prod.ext hD₁ hD₂
  let j := lab.symm (true,false)
  have hj : lab j = (true,false) := lab.apply_symm_apply _
  let w := fun u => P.forward (q u)
  obtain ⟨hs,he,dc,di,hin,hCut,_⟩ := hP
  have qread : q = fun u => (P.box u).1 := funext fun u => (congrArg Prod.fst (he u)).symm
  have dq : DifferentiableAt ℂ q u₀ := by
    rw [qread]
    exact (dc.differentiableAt (by decide)).fst
  have dw : DifferentiableAt ℂ w u₀ := (hCut.self_of_nhds.2.2.1).comp u₀ dq
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (P.box.symm (y,t)).1
  have hx : hitBase d (w u₀) = 0 := by
    have hback := P.box.left_inv hs
    have he₀ : P.box u₀ = (q u₀,0) := he _
    change P.box.symm (P.box u₀) = u₀ at hback
    rw [he₀] at hback
    exact hCut.self_of_nhds.2.2.2.2.2.1.trans (congrArg Prod.fst hback)
  have cut : ∀ᶠ y in 𝓝 (q u₀), DifferentiableAt ℂ P.forward y ∧ P.forward y ∈ canonChart r d ∧
      hitBase d (P.forward y) = X y 0 ∧
      ∃ t : ℂ, t ≠ 0 ∧ deriv (X y) 0 = t • canonDir F d (P.forward y) := by
    filter_upwards [hCut] with y hy
    have hm : P.forward y ∈ canonChart r d := by rw [← hU P.targetChart]; exact hy.2.2.2.2.1
    exact ⟨hy.2.2.1,hm,hy.2.2.2.2.2.1,hy.2.2.2.2.2.2.2.1⟩
  obtain ⟨τ,dτ,hτ,ht⟩ := hFlight Λ ι U O φ α c Q G H I Y T hObj g hRec F γ ρ r K Tm
    hr hρ hT hF hf (fun y hy => ⟨(hg y hy).1,(hg y hy).2.2⟩) hbound a b z₀ P.sourceChart d
    P.forward P.box hs he dc di hin cut
  have hl : ∀ᶠ u in 𝓝 u₀, w u ∈ U' P.targetChart ∧ ‖τ u‖ < Tm ∧
      γ (hitBase d (w u)) (canonDir F d (w u)) (τ u) = u.1 ∧
      ∃ t : ℂ, deriv (γ (hitBase d (w u)) (canonDir F d (w u))) (τ u) =
        t • (F u.1).mulVec (nullDir d (D u)) := by
    filter_upwards [ht,hVel,dq.continuousAt.tendsto.eventually hCut] with u hu hv hw
    let γu := γ (hitBase d (w u)) (canonDir F d (w u))
    have hv' : deriv γu (τ u) = (deriv γu (τ u) p) • deriv (X (q u)) (u.1 p) := hu.2.2
    refine ⟨hw.2.2.2.2.1,hu.1,hu.2.1,(deriv γu (τ u) p)*s u,?_⟩
    calc
      deriv γu (τ u) = (deriv γu (τ u) p) • deriv (X (q u)) (u.1 p) := hv'
      _ = _ := by rw [show deriv (X (q u)) (u.1 p) = _ from hv,smul_smul]
  have dk₀ : canonDir F d (w u₀) = nullDir (false,false) (3/4,0) := by
    unfold canonDir
    rw [hx,hF.1,← hD,hdEq,hDEq,Matrix.one_mulVec]
  have k₀ : canonDir F d (w u₀) (p1Hat (lab j).1,p1Hat (lab j).2) = (3/4 : ℂ) := by
    rw [dk₀,hj]
    norm_num [nullDir,p1Spinor,p1Hat]
  have k₁ : canonDir F d (w u₀) (p1Other (lab j).1,p1Hat (lab j).2) = 1 := by
    rw [dk₀,hj]
    norm_num [nullDir,p1Spinor,p1Hat,p1Other]
  have k₂ : canonDir F d (w u₀) (p1Hat (lab j).1,p1Other (lab j).2) = 0 := by
    rw [dk₀,hj]
    norm_num [nullDir,p1Spinor,p1Hat,p1Other]
  exact hMatch g F γ ρ r r₁ K Tm hr₁ hle hT hF hf hg hstay hbound κ U' O' φ' Q' lab ha'
    hU ho hQ P.targetChart j z₀ w D τ hx hD.symm
    (by rw [hD₁]; norm_num [norm_div,Complex.norm_natCast])
    (by change ‖(D u₀).2‖ < 1; rw [hD₂,norm_zero]; exact zero_lt_one)
    dw (dD.differentiableAt (by decide)) dτ hτ
    (by rw [k₀]; norm_num) (by rw [k₀]; norm_num [norm_div,Complex.norm_natCast])
    (by rw [k₁,k₀]; norm_num [norm_div,Complex.norm_natCast]) (by rw [k₂]; simp) hl

end ProjectiveTwistorEinsteinGerms.Cards
