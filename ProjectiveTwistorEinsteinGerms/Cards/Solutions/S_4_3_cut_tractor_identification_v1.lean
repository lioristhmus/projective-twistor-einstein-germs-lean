module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_cut_tractor_identification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_scale_split
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_tractor_split_connection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_pointwise_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_metric_nondegenerate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_theta_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_box_normalized_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_curve_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

private theorem evalForm_entry (M H : Matrix (Fin 6) (Fin 6) ℂ) (l k : Fin 6) :
    (M.transpose * H * M) l k = bundleForm H (M.col l) (M.col k) := by
  have e (A : Matrix (Fin 6) (Fin 6) ℂ) :
      A l k = bundleForm A (Pi.single l 1) (Pi.single k 1) := by
    rw [bundleForm, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  rw [e (M.transpose * H * M)]
  unfold bundleForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, Matrix.mulVec_single_one, Matrix.mulVec_single_one]

private theorem entriesMul_differentiable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A B : V → Matrix (Fin 6) (Fin 6) ℂ} {y : V}
    (hA : ∀ a b, DifferentiableAt ℂ (fun u => A u a b) y)
    (hB : ∀ a b, DifferentiableAt ℂ (fun u => B u a b) y) (a b : Fin 6) :
    DifferentiableAt ℂ (fun u => (A u * B u) a b) y := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (hA a c).mul (hB c b)

theorem S_4_3_cut_tractor_identification_v1
    (hSplit : T_4_3_tractor_scale_split) (hConn : T_4_3_tractor_split_connection)
    (hData : T_4_3_frame_pointwise_data) (hND : T_4_3_ray_metric_nondegenerate)
    (hθ : T_4_3_ray_theta_linear) (hBox : T_4_3_box_normalized_velocity)
    (hFiber : T_4_3_fiber_curve_transport) (hSlots : T_4_2_tractor_const_data)
    (hTrLin : T_4_2_tractor_linear) (hFM : T_4_2_tractor_frame_matrix) :
    T_4_3_cut_tractor_identification := by
  intro Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame hNormal
    g hg F r hF κ U' O' φ' α' Q' lab hU' P z₀ hp
  let a := P.sourceSpin.1
  let b := P.sourceSpin.2
  let i := P.sourceChart
  let j := P.targetChart
  let d := lab j
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (P.box.symm (y,t)).1
  let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (P.box.symm (y,t)).2
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
  let y₀ := q (0,z₀)
  let ev := fun y => Matrix.of fun l k => E (X y 0) k a b (Z y 0) i l
  let J := rayTractorSplit Λ A ιI ξ
  let M := fun y => trFrameMat (F (X y 0))
  let B := fun y => ev y * J (X y 0) * M y
  change ∀ᶠ y in 𝓝 y₀,
    y ∈ U i ∧ P.forward y ∈ U' j ∧
    (∀ l k, DifferentiableAt ℂ (fun u => B u l k) y) ∧
    (B y).transpose * H i y * B y = trFormMatAt metric ∧
    (B y).det ≠ 0 ∧ (B y).mulVec (trI Λ) = I i y ∧
    (∃ t : ℂ, t ≠ 0 ∧ (B y).mulVec (trTheta (nullDir d (hitDir (P.forward y)))) =
      t • T i y) ∧ ∃ t : ℂ, (B y).mulVec trX = Y i y + t • T i y
  obtain ⟨hs, he, _, hdiff, _, hcut, _⟩ := hp
  have he₀ : P.box (0,z₀) = (y₀,0) := he (0,z₀)
  have ht : (y₀,0) ∈ P.box.target := he₀ ▸ P.box.map_source hs
  have hinv₀ : P.box.symm (y₀,0) = (0,z₀) := he₀ ▸ P.box.left_inv hs
  let cut := fun y : Fin 5 → ℂ => (y,(0 : ℂ))
  have hct : Tendsto cut (𝓝 y₀) (𝓝 (y₀,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hlift : Tendsto (fun y : Fin 5 → ℂ => P.box.symm (y,0)) (𝓝 y₀) (𝓝 ((0 : MPt),z₀)) := by
    have h := hdiff.continuousAt.tendsto.comp hct
    rw [hinv₀] at h
    exact h
  have hbase : Tendsto (fun y => X y 0) (𝓝 y₀) (𝓝 (0 : MPt)) :=
    continuous_fst.continuousAt.tendsto.comp hlift
  have hBox' := hBox q (p1Hat d.1,p1Hat d.2) P.box y₀ 0 ht he hdiff
  have hD := hData Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame
  have hC := hConn Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame hNormal
  have hFiber' := hFiber Λ ι U O φ α c Q G H I Y T hRay E A ιI ξ Hm hFrame
  filter_upwards [hcut, hct.eventually (hdiff.eventually (by decide)), hct.eventually hBox',
    hbase.eventually hFrame, hbase.eventually hNormal, hbase.eventually hD,
    hbase.eventually hC, hbase.eventually hg, hbase.eventually hFiber']
      with y hy hcd hbx hfr hn hd hc hmetric hfc
  let x := X y 0
  let z := Z y 0
  let v := canonDir F d (P.forward y)
  obtain ⟨hyU, hinc, _, _, hyU', hhit, _, hvel, _, _⟩ := hy
  have hpos : hitBase d (P.forward y) = x := hhit
  have hyU'' : P.forward y ∈ canonChart r d := hU' j ▸ hyU'
  have hxr : ‖x‖ < r := hpos ▸ hyU''.1
  obtain ⟨hFa, hFo, _⟩ := hF.2 x (mem_ball_zero_iff.mpr hxr)
  obtain ⟨hsym, hdet, hii, hxx, hix, hxi, _, _⟩ := hd
  have hn' := hn.2.1
  have hdetg := (hND Λ A ιI ξ Hm x hsym hdet hii hxx hix hxi hn.1 hn').2
  obtain ⟨_, _, hI, hX, hTh, hform⟩ := hSplit Λ A ιI ξ Hm x
  obtain ⟨hJ, hJdet⟩ := hform hsym hii hxx hix hxi hn' hdetg
  obtain ⟨hM, hMdet⟩ := hFM (g x) (F x) hFo
  have hmetric' : g x = rayMetric A ξ Hm x := hmetric
  rw [hmetric'] at hM
  obtain ⟨hlin, hEd, hi, hY, hGr, _⟩ := hfr.2.2.2 a b z i hinc.1
  have hcoord : atlasCoord φ (Q (X y 0) a b z) i = y := hinc.2
  have hG : (ev y).transpose * H i y * ev y = Hm x := by
    apply Matrix.ext
    intro l k
    rw [evalForm_entry]
    change bundleForm (H i y) (E (X y 0) l a b z i) (E (X y 0) k a b z i) = Hm (X y 0) l k
    simpa only [hcoord] using (hGr l k).symm
  have hEdet : (ev y).det ≠ 0 := by
    exact ((Matrix.isUnit_iff_isUnit_det (ev y)).mp
      (Matrix.linearIndependent_col_iff_isUnit.mp hlin)).ne_zero
  have hBdet : (B y).det ≠ 0 := by
    dsimp only [B]
    rw [Matrix.det_mul, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero hEdet hJdet) hMdet
  have hBm (u : Fin 6 → ℂ) : (B y).mulVec u =
      (ev y).mulVec ((J x).mulVec (trFrame (F x) u)) := by
    change (ev y * J x * trFrameMat (F x)).mulVec u = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hTrLin.2.2.1]
  have hev (u : Fin 6 → ℂ) :
      (ev y).mulVec u = ∑ k, u k • E x k a b z i := by
    funext l
    simp only [Matrix.mulVec, dotProduct, ev, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hFr (σ ρ : ℂ) (μ : Point) : trFrame (F x) (trVec σ μ ρ) =
      trVec σ ((F x).mulVec μ) ρ := hSlots.2.2.1 (F x) σ ρ μ
  have hBi : (B y).mulVec (trI Λ) = I i y := by
    rw [hBm, trI, hFr, Matrix.mulVec_zero, ← trI, hI, hev]
    simpa only [hcoord] using hi.symm
  have hBy : ∃ t : ℂ, (B y).mulVec trX = Y i y + t • T i y := by
    rw [hBm, trX, hFr, Matrix.mulVec_zero, ← trX, hX, hev]
    simpa only [hcoord] using hY
  have hBv : (B y).mulVec (trTheta (nullDir d (hitDir (P.forward y)))) =
      (ev y).mulVec (rayTheta A ξ x v) := by
    rw [hBm, trTheta, hFr, ← trTheta, hTh]
    dsimp only [v, canonDir]
    rw [hpos]
  obtain ⟨s, hs₀, hsV⟩ := hvel
  obtain ⟨t, htV⟩ := (hfc a b i (X y) (Z y) 0 (deriv (X y) 0) (deriv (Z y) 0)
    rfl hinc.1 hbx.2.2.1.differentiableAt.hasDerivAt hbx.2.2.2.1.differentiableAt.hasDerivAt
    (hbx.2.2.2.2.mono fun _ ht => ht.1.trans hinc.2.symm)).2.2
  have htV' : s • (B y).mulVec (trTheta (nullDir d (hitDir (P.forward y)))) = t • T i y := by
    rw [hBv, ← Matrix.mulVec_smul, ← (hθ A ξ x v 0 s).2.1, ← hsV, hev]
    have hcoord' : atlasCoord φ (Q (X y 0) a b (Z y 0)) i = y := hcoord
    rw [hcoord'] at htV
    exact htV
  have hT₀ : trTheta (nullDir d (hitDir (P.forward y))) ≠ 0 := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hSlots.2.2.2.2.2 Λ d (hitDir (P.forward y))
    exact h
  have hT₁ : (B y).mulVec (trTheta (nullDir d (hitDir (P.forward y)))) ≠ 0 := by
    intro hz
    exact hT₀ (Matrix.mulVec_injective_of_det_ne_zero hBdet (hz.trans (Matrix.mulVec_zero _).symm))
  have ht₀ : t ≠ 0 := by
    intro ht
    exact smul_ne_zero hs₀ hT₁ (by simpa only [ht, zero_smul] using htV')
  have hBt : ∃ t : ℂ, t ≠ 0 ∧ (B y).mulVec (trTheta (nullDir d (hitDir (P.forward y)))) =
      t • T i y := by
    refine ⟨s⁻¹ * t, mul_ne_zero (inv_ne_zero hs₀) ht₀, ?_⟩
    rw [mul_smul, ← htV', ← mul_smul, inv_mul_cancel₀ hs₀, one_smul]
  refine ⟨hyU, hyU', ?_, ?_, hBdet, hBi, hBt, hBy⟩
  · have hcutd : DifferentiableAt ℂ cut y := differentiableAt_id.prodMk (differentiableAt_const _)
    have hld := (hcd.differentiableAt (by decide)).comp y hcutd
    have heD (l k : Fin 6) : DifferentiableAt ℂ (fun u => ev u l k) y := by
      exact ((differentiableAt_pi.mp (hEd k)) l).comp y hld
    have hJD (l k : Fin 6) : DifferentiableAt ℂ (fun u => J (X u 0) l k) y := by
      have hJx : DifferentiableAt ℂ (fun u => J u l k) x := by
        change DifferentiableAt ℂ (fun u => rayTractorSplit Λ A ιI ξ u l k) (X y 0)
        simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
          (differentiableAt_pi.mp (hc (Pi.single k 1)).1) l
      exact hJx.comp y (show DifferentiableAt ℂ (fun u => X u 0) y from hld.fst)
    have hMD (l k : Fin 6) : DifferentiableAt ℂ (fun u => M u l k) y := by
      have hμ (p : Index) : DifferentiableAt ℂ
          (fun u => (F (X u 0)).mulVec (trMu (Pi.single k 1)) p) y := by
        simp only [Matrix.mulVec, dotProduct]
        exact DifferentiableAt.fun_sum fun q _ => ((hFa p q).differentiableAt.comp y hld.fst).mul_const _
      by_cases h0 : l = 0
      · subst l
        simp [M, trFrameMat, trFrame, trVec]
      by_cases h5 : l = 5
      · subst l
        simp [M, trFrameMat, trFrame, trVec]
      · simpa only [M, trFrameMat, Matrix.of_apply, trFrame, trVec, h0, h5, ite_false] using hμ (trUnIdx l)
    exact entriesMul_differentiable (entriesMul_differentiable heD hJD) hMD
  · calc
      (B y).transpose * H i y * B y =
          (M y).transpose * ((J x).transpose * ((ev y).transpose * H i y * ev y) * J x) * M y := by
            change (ev y * J x * M y).transpose * H i y * (ev y * J x * M y) = _
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hG, hJ]; exact hM

end ProjectiveTwistorEinsteinGerms.Cards
