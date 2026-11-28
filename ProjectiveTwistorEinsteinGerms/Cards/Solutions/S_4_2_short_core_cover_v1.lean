module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_core_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields WithLp Metric Matrix

/-- Choose a largest frame component as pivot. Rank-one readout gives two affine
coordinates of norm at most one, so the uniform sky-hit and time estimates apply. -/
theorem S_4_2_short_core_cover_v1 (hn : T_4_2_null_readout)
    (hb : T_4_2_sky_branch) (he : T_4_2_sky_branch_estimates) : T_4_2_short_core_cover := by
  intro g F γ ρ₀ R K T hf δ hδ hδR x k hx hk hnull
  have hsup : ‖x‖ ≤ ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le _)
  have hxR : ‖x‖ < R := by linarith
  have hframe := (hf.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr hxR)).2.1
  have hdet : (F x).det ≠ 0 := by
    intro hzero
    have hh := congrArg Matrix.det hframe
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hzero, zero_mul, zero_mul] at hh
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hh.symm
  let v := ((F x)⁻¹).mulVec k
  have hfv : (F x).mulVec v = k := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),Matrix.one_mulVec]
  have hv : v ≠ 0 := fun hvz => hk (by simpa [hvz] using hfv.symm)
  have hmetric (A M : Matrix Index Index ℂ) (t : Point) :
      metricPair (Aᵀ*M*A) t t = metricPair M (A.mulVec t) (A.mulVec t) := by
    unfold metricPair
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  have hvnull : metricPair metric v v = 0 := by rw [← hframe,hmetric,hfv,hnull]
  obtain ⟨p,_,hp⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hmax (i : Index) : ‖v i‖ ≤ ‖v p‖ := hp i (Finset.mem_univ _)
  have hpn : v p ≠ 0 := by
    intro hzero
    apply hv
    ext i
    have hi := hmax i
    simpa [hzero] using hi
  have hspin (i : SpinIndex) : ∃ c : Bool, p1Hat c = i := by
    fin_cases i
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨a,ha⟩ := hspin p.1
  obtain ⟨b,hb'⟩ := hspin p.2
  let c := (a,b)
  have hhat : (p1Hat a,p1Hat b) = p := Prod.ext ha hb'
  let z := (v (p1Other a,p1Hat b)/v p,v (p1Hat a,p1Other b)/v p)
  have hratio (i : Index) : ‖v i / v p‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hpn)]
    exact hmax i
  have hz1 : ‖z.1‖ ≤ 1 := hratio _
  have hz2 : ‖z.2‖ ≤ 1 := hratio _
  have hrep := hn.2 c v hvnull (by simpa only [c,hhat] using hpn)
  change v = v (p1Hat a,p1Hat b) • nullDir c (_,_) at hrep
  rw [hhat] at hrep
  have hrep' : (F x).mulVec v = (v p) • (F x).mulVec (nullDir c z) := by
    calc
      (F x).mulVec v = (F x).mulVec (v p • nullDir c z) := congrArg _ hrep
      _ = _ := Matrix.mulVec_smul _ _ _
  have h3δ : 3*δ ≤ T := by linarith [hf.2.1]
  have h1 : ‖z.1‖ < 5/4 := by linarith
  have h2 : ‖z.2‖ < 5/4 := by linarith
  have hhit := ((hb g F γ ρ₀ R K T δ T hf hδ hδR h3δ le_rfl).1 x c z
    (hsup.trans_lt hx) h1 h2).1
  have hest := (he g F γ ρ₀ R K T δ T hf hδ hδR h3δ le_rfl x c z
    (hsup.trans_lt hx) h1 h2).2.2.2 _ _ _ hhit
  exact ⟨c,z,Units.mk0 (v p) hpn,hz1,hz2,hfv.symm.trans hrep',hhit,hest.1,hest.2.1,hest.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
