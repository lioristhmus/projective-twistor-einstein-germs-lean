module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_pi_adjoint_mixed_chain_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped BigOperators Topology Matrix
open Set Filter

private def yc (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)

private def pc (i : Fin 3) : F1PhasePt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private def yd (i : Fin 3) : F1PhasePt := (Pi.single i 1,0)
private def pd (i : Fin 3) : F1PhasePt := (0,Pi.single i 1)
private abbrev dz := yc 2

private def jy (q : F1PhasePt) (v : F1Coord) : F1Coord :=
  ![v 0 / dz q - q.1 0 * v 2 / dz q ^ 2,
    v 1 / dz q - q.1 1 * v 2 / dz q ^ 2, -v 2 / dz q ^ 2]

private def kp (q : F1PhasePt) (v : F1Coord) : F1Coord :=
  ![dz q * v 0, dz q * v 1, -dz q * (q.1 0 * v 0 + q.1 1 * v 1 + dz q * v 2)]

private theorem analyticRef {q : F1PhasePt} (hz : dz q ≠ 0) :
    AnalyticAt ℂ h5PiRefPhase q := by
  have y := fun i => (yc i).analyticAt q
  have p := fun i => (pc i).analyticAt q
  have h₁ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).1) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 0).div (y 2) hz
    · exact (y 1).div (y 2) hz
    · exact (y 2).inv hz
  have h₂ : AnalyticAt ℂ (fun u : F1PhasePt => (h5PiRefPhase u).2) q := by
    rw [analyticAt_pi_iff]
    intro i
    fin_cases i
    · exact (y 2).mul (p 0)
    · exact (y 2).mul (p 1)
    · exact (y 2).neg.mul (((y 0).mul (p 0)).add ((y 1).mul (p 1)) |>.add ((y 2).mul (p 2)))
  exact h₁.prod h₂

private theorem analyticDir {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) (v : F1PhasePt) :
    AnalyticAt ℂ (fun u => fderiv ℂ f u v) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem analyticSum {f : Fin 3 → F1PhasePt → ℂ} {q : F1PhasePt}
    (h : ∀ i, AnalyticAt ℂ (f i) q) : AnalyticAt ℂ (fun q => ∑ i, f i q) q := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem mixAnalytic {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (h : AnalyticAt ℂ f q) : AnalyticAt ℂ (h5AdjMix f) q := by
  exact analyticSum fun i => analyticDir (analyticDir h (pd i)) (yd i)

private theorem piDomNear {U : Set F1PhasePt} (hU : IsOpen U) {q : F1PhasePt}
    (hq : q ∈ h5PiAdjDom U) : ∀ᶠ u in 𝓝 q, u ∈ h5PiAdjDom U :=
  (((dz.analyticAt q).continuousAt.eventually_ne hq.1).and
    ((analyticRef hq.1).continuousAt.eventually_mem (hU.mem_nhds hq.2)))

private theorem pullAnalytic {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hz : dz q ≠ 0) (hf : AnalyticAt ℂ f (h5PiRefPhase q)) (j : ℕ) :
    AnalyticAt ℂ (h5PiAdjPull j f) q :=
  ((dz.analyticAt q).pow j).mul (hf.comp (analyticRef hz))

private theorem evalDerivative (q : F1PhasePt) (f : F1PhasePt → ℂ) (a b : F1Coord) :
    fderiv ℂ f q (a,b) =
      (∑ i, a i * f1DY i f q) + ∑ i, b i * f1DP i f q := by
  have h : (a,b) = (∑ i : Fin 3, a i • yd i) + ∑ i : Fin 3, b i • pd i := by
    apply Prod.ext <;> funext i <;> fin_cases i <;>
      simp [Fin.sum_univ_three, yd,pd]
  rw [h, map_add, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, f1DY, f1DP, yd,pd]

private theorem curve (q v : F1PhasePt) :
    HasDerivAt (fun t : ℂ => q + t • v) v 0 := by
  simpa using (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add q)

private theorem linCurve (q v : F1PhasePt) (L : F1PhasePt →L[ℂ] ℂ) :
    HasDerivAt (fun t : ℂ => L (q + t • v)) (L v) 0 :=
  HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (L.hasFDerivAt (x := q)) (curve q v) (by simp)

private theorem evalCurve {q v : F1PhasePt} {f : F1PhasePt → ℂ} {a : ℂ}
    (hf : DifferentiableAt ℂ f q) (ha : HasDerivAt (fun t : ℂ => f (q + t • v)) a 0) :
    fderiv ℂ f q v = a := by
  have hb : HasDerivAt (fun t : ℂ => f (q + t • v)) (fderiv ℂ f q v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hf.hasFDerivAt (curve q v) (by simp)
  exact hb.unique ha

private theorem evalRefDerivative {q : F1PhasePt} (hz : dz q ≠ 0) (v : F1PhasePt) :
    let z := dz q
    fderiv ℂ h5PiRefPhase q v =
      (jy q v.1, kp q v.2 +
        (v.1 2 / z) • (h5PiRefPhase q).2 + (1/z) •
          ((∑ i : Fin 3, v.1 i * q.2 i) • kp q (Pi.single 2 1))) := by
  let z := dz q
  have hθ := (analyticRef hz).differentiableAt.hasFDerivAt
  have hY (i : Fin 3) : (fderiv ℂ h5PiRefPhase q v).1 i =
      fderiv ℂ (fun u => (h5PiRefPhase u).1 i) q v :=
    (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
      (((yc i).hasFDerivAt).comp q hθ).fderiv).symm
  have hP (i : Fin 3) : (fderiv ℂ h5PiRefPhase q v).2 i =
      fderiv ℂ (fun u => (h5PiRefPhase u).2 i) q v :=
    (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
      (((pc i).hasFDerivAt).comp q hθ).fderiv).symm
  have y (i : Fin 3) := linCurve q v (yc i)
  have p (i : Fin 3) := linCurve q v (pc i)
  have hzp : dz (q + (0 : ℂ) • v) ≠ 0 := by simpa using hz
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [hY]
    have hd := (((yc i).hasFDerivAt).comp q hθ).differentiableAt
    apply evalCurve hd
    fin_cases i
    · refine ((y 0).div (y 2) hzp).congr_deriv ?_
      simp [jy,yc,div_eq_mul_inv]
      field_simp [show q.1 2 ≠ 0 from hz]
    · refine ((y 1).div (y 2) hzp).congr_deriv ?_
      simp [jy,yc,div_eq_mul_inv]
      field_simp [show q.1 2 ≠ 0 from hz]
    · refine ((y 2).inv hzp).congr_deriv ?_
      simp [jy,yc,div_eq_mul_inv]
  · rw [hP]
    have hd := (((pc i).hasFDerivAt).comp q hθ).differentiableAt
    apply evalCurve hd
    fin_cases i
    · refine ((y 2).mul (p 0)).congr_deriv ?_
      simp [kp,h5PiRefPhase,pc,yc]
      field_simp [show q.1 2 ≠ 0 from hz]
      ring
    · refine ((y 2).mul (p 1)).congr_deriv ?_
      simp [kp,h5PiRefPhase,pc,yc]
      field_simp [show q.1 2 ≠ 0 from hz]
      ring
    · refine (((y 2).neg.mul
        ((((y 0).mul (p 0)).add ((y 1).mul (p 1))).add ((y 2).mul (p 2))))).congr_deriv ?_
      simp [kp,h5PiRefPhase,pc,yc,Fin.sum_univ_three]
      field_simp [show q.1 2 ≠ 0 from hz]
      ring

private def K (q : F1PhasePt) (a i : Fin 3) : ℂ :=
  (!![dz q, 0, 0; 0, dz q, 0; -dz q * q.1 0, -dz q * q.1 1, -dz q * dz q] :
    Matrix (Fin 3) (Fin 3) ℂ) a i

private def J (q : F1PhasePt) (a i : Fin 3) : ℂ :=
  (!![(dz q)⁻¹, 0, -q.1 0 / (dz q)^2; 0, (dz q)⁻¹, -q.1 1 / (dz q)^2;
    0, 0, -((dz q)^2)⁻¹] : Matrix (Fin 3) (Fin 3) ℂ) a i

private def YP (q : F1PhasePt) (a i : Fin 3) : ℂ :=
  ((if i = 2 then 1 else 0) * (h5PiRefPhase q).2 a + q.2 i * K q a 2) / dz q

private theorem analK (q : F1PhasePt) (a i : Fin 3) :
    AnalyticAt ℂ (fun u => K u a i) q := by
  fin_cases a <;> fin_cases i
  all_goals
    first
    | exact dz.analyticAt q
    | exact analyticAt_const
    | exact (dz.analyticAt q).neg.mul ((yc 0).analyticAt q)
    | exact (dz.analyticAt q).neg.mul ((yc 1).analyticAt q)
    | exact (dz.analyticAt q).neg.mul (dz.analyticAt q)

private theorem refPd {q : F1PhasePt} (hz : dz q ≠ 0) (i : Fin 3) :
    fderiv ℂ h5PiRefPhase q (pd i) = (0,fun a => K q a i) := by
  rw [evalRefDerivative hz]
  apply Prod.ext
  · funext a; fin_cases a <;> simp [pd,jy]
  · funext a
    fin_cases i <;> fin_cases a <;> simp [pd,kp,K]

private theorem refYd {q : F1PhasePt} (hz : dz q ≠ 0) (i : Fin 3) :
    fderiv ℂ h5PiRefPhase q (yd i) = (fun a => J q a i,fun a => YP q a i) := by
  rw [evalRefDerivative hz]
  apply Prod.ext
  · funext a
    fin_cases i <;> fin_cases a <;> simp [jy,J,yd,div_eq_mul_inv]
  · funext a
    have hp (w : F1Coord) : Matrix.vecHead w = w 0 := rfl
    have hp' (w : F1Coord) : Matrix.vecHead (Matrix.vecTail w) = w 1 := rfl
    have hp'' (w : F1Coord) : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail w)) = w 2 := rfl
    fin_cases i <;> fin_cases a <;>
      simp [yd,YP,K,kp,Fin.sum_univ_three,div_eq_mul_inv,
        hp,hp',hp''] <;> ring

private theorem PDpull {q : F1PhasePt} (hz : dz q ≠ 0) {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f (h5PiRefPhase q)) (i : Fin 3) :
    f1DP i (fun u => f (h5PiRefPhase u)) q =
      ∑ a, K q a i * f1DP a f (h5PiRefPhase q) := by
  change fderiv ℂ (f ∘ h5PiRefPhase) q (pd i) = _
  rw [((hf.differentiableAt.hasFDerivAt).comp q (analyticRef hz).differentiableAt.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, refPd hz]
  rw [evalDerivative]
  simp [f1DP]

private theorem DYpull {q : F1PhasePt} (hz : dz q ≠ 0) {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f (h5PiRefPhase q)) (i : Fin 3) :
    f1DY i (fun u => f (h5PiRefPhase u)) q =
      (∑ a, J q a i * f1DY a f (h5PiRefPhase q)) +
        ∑ a, YP q a i * f1DP a f (h5PiRefPhase q) := by
  change fderiv ℂ (f ∘ h5PiRefPhase) q (yd i) = _
  rw [((hf.differentiableAt.hasFDerivAt).comp q (analyticRef hz).differentiableAt.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.comp_apply, refYd hz, evalDerivative]

private theorem partialComm (v w : F1PhasePt) {f : F1PhasePt → ℂ}
    {q : F1PhasePt} (hf : AnalyticAt ℂ f q) :
    fderiv ℂ (fun u => fderiv ℂ f u w) q v =
      fderiv ℂ (fun u => fderiv ℂ f u v) q w := by
  have hd := hf.fderiv.differentiableAt
  have hreg : ∀ᶠ z in 𝓝 q, HasFDerivAt f (fderiv ℂ f z) z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have hev (a b : F1PhasePt) :
      fderiv ℂ (fun u => fderiv ℂ f u b) q a = fderiv ℂ (fderiv ℂ f) q a b := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hev, hev]
  exact second_derivative_symmetric_of_eventually hreg hd.hasFDerivAt v w

private theorem dirSum (d q : F1PhasePt) {f : Fin 3 → F1PhasePt → ℂ}
    (h : ∀ i, DifferentiableAt ℂ (f i) q) :
    fderiv ℂ (fun u => ∑ i, f i u) q d = ∑ i, fderiv ℂ (f i) q d := by
  rw [fderiv_fun_sum (fun i _ => h i), sum_apply]

private def scaleMom (c : ℂ) : F1PhasePt →L[ℂ] F1PhasePt :=
  (ContinuousLinearMap.fst ℂ F1Coord F1Coord).prod (c • ContinuousLinearMap.snd ℂ F1Coord F1Coord)

private theorem derivHomog {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    (v : F1PhasePt) (b : ℕ) (hv : ∀ c : ℂ, c ≠ 0 → scaleMom c v = c^b • v) :
    f1IsHomog (d - (b : ℤ)) U (fun q => fderiv ℂ f q v) := by
  intro q hq c hc
  have heq : (fun u => f (scaleMom c u)) =ᶠ[𝓝 q] fun u => c ^ d * f u := by
    filter_upwards [hU.mem_nhds hq] with u hu
    exact hh u hu c hc
  have h₁ : HasFDerivAt (fun u => f (scaleMom c u))
      ((fderiv ℂ f (scaleMom c q)).comp (scaleMom c)) q :=
    (hf _ (hC q hq c hc)).differentiableAt.hasFDerivAt.comp q (scaleMom c).hasFDerivAt
  have h₂ := (hf q hq).differentiableAt.hasFDerivAt.const_mul (c ^ d)
  have he : (fderiv ℂ f (scaleMom c q)).comp (scaleMom c) = c ^ d • fderiv ℂ f q := by
    rw [← h₁.fderiv, heq.fderiv_eq, h₂.fderiv]
  have e := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) he
  rw [ContinuousLinearMap.comp_apply, hv c hc, map_smul] at e
  change c^b * fderiv ℂ f (q.1,c • q.2) v = c^d * fderiv ℂ f q v at e
  rw [zpow_sub₀ hc, zpow_natCast]
  have hn : c ^ b ≠ 0 := pow_ne_zero _ hc
  rw [div_eq_inv_mul, mul_assoc, ← e, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem dPHomog {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    (i : Fin 3) : f1IsHomog (d-1) U (f1DP i f) :=
  derivHomog hU hC d hf hh (pd i) 1 fun c _ => by simp [scaleMom,pd]

private theorem dYHomog {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f)
    (i : Fin 3) : f1IsHomog d U (f1DY i f) := by
  change f1IsHomog d U (fun q => fderiv ℂ f q (yd i))
  simpa only [Nat.cast_zero, sub_zero] using
    (derivHomog hU hC d hf hh (yd i) 0 fun c _ => by simp [scaleMom,yd])

private theorem mixHomog {U : Set F1PhasePt} (hU : IsOpen U) (hC : f1IsConic U)
    (d : ℤ) {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) (hh : f1IsHomog d U f) :
    f1IsHomog (d-1) U (h5AdjMix f) := by
  intro q hq c hc
  unfold h5AdjMix
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    dYHomog hU hC (d-1) (fun u hu => analyticDir (hf u hu) (pd i))
      (dPHomog hU hC d hf hh i) i q hq c hc

private theorem mixComm {U : Set F1PhasePt} (hU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn (h5AdjMix (f1DP 2 f)) (f1DP 2 (h5AdjMix f)) U := by
  intro q hq
  unfold h5AdjMix
  rw [show f1DP 2 (fun u => ∑ i, f1DY i (f1DP i f) u) q =
      ∑ i, f1DP 2 (f1DY i (f1DP i f)) q from
      dirSum (pd 2) q (fun i => (analyticDir (analyticDir (hf q hq) (pd i)) (yd i)).differentiableAt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (f1DP i (f1DP 2 f)) =ᶠ[𝓝 q] f1DP 2 (f1DP i f) :=
    Filter.mem_of_superset (hU.mem_nhds hq) fun u hu => partialComm (pd i) (pd 2) (hf u hu)
  have eq' := congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (yd i)) eq.fderiv_eq
  calc
    _ = f1DY i (f1DP 2 (f1DP i f)) q := eq'
    _ = _ := partialComm (yd i) (pd 2) (analyticDir (hf q hq) (pd i))

private theorem kDy (q : F1PhasePt) (a i : Fin 3) :
    f1DY i (fun u => K u a i) q =
      if a = 2 then if i = 2 then -2 * dz q else -dz q else 0 := by
  have lin (i j : Fin 3) : f1DY i (yc j) q = if i = j then 1 else 0 := by
    unfold f1DY
    rw [(yc j).fderiv]
    simp [yc,Pi.single_apply,eq_comm]
  have dyMul (i j : Fin 3) :
      f1DY i (fun u => -dz u * yc j u) q =
        -f1DY i dz q * yc j q - dz q * f1DY i (yc j) q := by
    change fderiv ℂ ((-dz : F1PhasePt → ℂ) * (yc j : F1PhasePt → ℂ)) q (yd i) = _
    rw [(dz.hasFDerivAt.neg.mul (yc j).hasFDerivAt).fderiv]
    unfold f1DY
    rw [(yc j).fderiv, dz.fderiv]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, Pi.neg_apply, yd]
    ring
  fin_cases a <;> fin_cases i
  · change f1DY 0 dz q = 0; exact lin 0 2
  · change f1DY 1 (fun _ => 0) q = 0; simp [f1DY]
  · change f1DY 2 (fun _ => 0) q = 0; simp [f1DY]
  · change f1DY 0 (fun _ => 0) q = 0; simp [f1DY]
  · change f1DY 1 dz q = 0; exact lin 1 2
  · change f1DY 2 (fun _ => 0) q = 0; simp [f1DY]
  · change f1DY 0 (fun u => -dz u * yc 0 u) q = _
    rw [dyMul,lin,lin]
    simp
  · change f1DY 1 (fun u => -dz u * yc 1 u) q = _
    rw [dyMul,lin,lin]
    simp
  · change f1DY 2 (fun u => -dz u * yc 2 u) q = _
    rw [dyMul,lin]
    simp
    ring

private theorem mixPlain {q : F1PhasePt} {U : Set F1PhasePt} (hU : IsOpen U)
    {d : ℤ} {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (euler : ∑ i : Fin 3, (h5PiRefPhase q).2 i * f1DP i (f1DP 2 f) (h5PiRefPhase q) =
      ((d-1 : ℤ) : ℂ) * f1DP 2 f (h5PiRefPhase q))
    (hq : q ∈ h5PiAdjDom U) :
    h5AdjMix (fun u => f (h5PiRefPhase u)) q =
      h5AdjMix f (h5PiRefPhase q) - 2 * dz q * ((d : ℂ)+1) * f1DP 2 f (h5PiRefPhase q) := by
  let θ := h5PiRefPhase q
  let G := fun a : Fin 3 => f1DP a f
  have hf' := hf θ hq.2
  have hG (a : Fin 3) : AnalyticAt ℂ (G a) θ := analyticDir hf' (pd a)
  have hGP (a : Fin 3) : AnalyticAt ℂ (fun u => G a (h5PiRefPhase u)) q :=
    (hG a).comp_of_eq (analyticRef hq.1) rfl
  have hnorm (i : Fin 3) :
      f1DP i (fun u => f (h5PiRefPhase u)) =ᶠ[𝓝 q]
        fun u => ∑ a, K u a i * G a (h5PiRefPhase u) :=
    (piDomNear hU hq).mono fun u hu => PDpull hu.1 (hf _ hu.2) i
  have hlin (i : Fin 3) :
      f1DY i (f1DP i (fun u => f (h5PiRefPhase u))) q =
        ∑ a, (f1DY i (fun u => K u a i) q * G a θ +
          K q a i * ((∑ b, J q b i * f1DY b (G a) θ) + ∑ b, YP q b i * f1DP b (G a) θ)) := by
    change fderiv ℂ (f1DP i (fun u => f (h5PiRefPhase u))) q (yd i) = _
    rw [(hnorm i).fderiv_eq]
    rw [dirSum (yd i) q (f := fun a u => K u a i * G a (h5PiRefPhase u))
      (fun a => ((analK q a i).mul (hGP a)).differentiableAt)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fderiv_fun_mul (analK q a i).differentiableAt (hGP a).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change K q a i * f1DY i (fun u => G a (h5PiRefPhase u)) q +
        G a θ * f1DY i (fun u => K u a i) q = _
    rw [DYpull hq.1 (hG a)]
    ring
  unfold h5AdjMix
  rw [Finset.sum_congr rfl (fun i _ => hlin i)]
  have hpComm (a : Fin 3) : f1DP 2 (G a) θ = f1DP a (G 2) θ :=
    partialComm (pd 2) (pd a) hf'
  have hcalc :
      (∑ i : Fin 3, ∑ a : Fin 3, (f1DY i (fun u => K u a i) q * G a θ +
          K q a i * ((∑ b, J q b i * f1DY b (G a) θ) + ∑ b, YP q b i * f1DP b (G a) θ))) =
        (∑ i : Fin 3, f1DY i (G i) θ) -
          4 * dz q * G 2 θ - 2 * dz q * ∑ i : Fin 3, θ.2 i * f1DP i (G 2) θ := by
    have hzp : q.1 2 ≠ 0 := hq.1
    simp only [Fin.sum_univ_three, kDy, hpComm]
    simp [K,J,YP,θ,h5PiRefPhase,yc]
    field_simp [hzp]
    ring
  rw [hcalc]
  change _ - 4 * dz q * G 2 θ - 2 * dz q * (∑ i, θ.2 i * f1DP i (G 2) θ) = _
  rw [euler]
  push_cast
  ring

private theorem pullDP {q : F1PhasePt} (hz : dz q ≠ 0) {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f (h5PiRefPhase q)) (j : ℕ) (i : Fin 3) :
    f1DP i (h5PiAdjPull j f) q = dz q^j * f1DP i (fun u => f (h5PiRefPhase u)) q := by
  have hθ : DifferentiableAt ℂ (fun u => f (h5PiRefPhase u)) q :=
    (hf.comp (analyticRef hz)).differentiableAt
  change fderiv ℂ (fun u => dz u^j * f (h5PiRefPhase u)) q (pd i) = _
  have h₁ : DifferentiableAt ℂ (fun u => dz u ^ j) q := ((dz.analyticAt q).pow j).differentiableAt
  have h₂ : HasFDerivAt (fun u => dz u ^ j) _ q := dz.hasFDerivAt.pow j
  rw [fderiv_fun_mul h₁ hθ, h₂.fderiv]
  simp [pd,yc,f1DP]

private theorem pullMix {U : Set F1PhasePt} (hU : IsOpen U)
    {d : ℤ} {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U)
    (Eul : ∀ v ∈ U, ∑ i : Fin 3, v.2 i * f1DP i (f1DP 2 f) v =
        ((d-1 : ℤ) : ℂ) * f1DP 2 f v)
    (j : ℕ) {q : F1PhasePt} (hq : q ∈ h5PiAdjDom U) :
    h5AdjMix (h5PiAdjPull j f) q = h5PiAdjPull j (h5AdjMix f) q -
      (2*((d : ℂ)+1)+(j : ℂ)) * h5PiAdjPull (j+1) (f1DP 2 f) q := by
  let g := fun u => f (h5PiRefPhase u)
  have ha : AnalyticAt ℂ g q := (hf _ hq.2).comp (analyticRef hq.1)
  have component (i : Fin 3) :
      f1DY i (f1DP i (h5PiAdjPull j f)) q =
        ((j : ℂ) * dz q^(j-1) * (if i=2 then 1 else 0)) * f1DP i g q +
          dz q^j * f1DY i (f1DP i g) q := by
    have e : f1DP i (h5PiAdjPull j f) =ᶠ[𝓝 q] fun u => dz u^j * f1DP i g u :=
      (piDomNear hU hq).mono fun u hu => pullDP hu.1 (hf _ hu.2) j i
    unfold f1DY
    rw [e.fderiv_eq]
    have h₁ : DifferentiableAt ℂ (fun u => dz u ^ j) q := ((dz.analyticAt q).pow j).differentiableAt
    have h₂ : HasFDerivAt (fun u => dz u ^ j) _ q := dz.hasFDerivAt.pow j
    have h₃ : DifferentiableAt ℂ (f1DP i g) q := (analyticDir ha (pd i)).differentiableAt
    rw [fderiv_fun_mul h₁ h₃, h₂.fderiv]
    simp [yc,Pi.single_apply,eq_comm]
    split_ifs <;> ring
  have hm : h5AdjMix (h5PiAdjPull j f) q =
      dz q^j * h5AdjMix g q + (j : ℂ) * dz q^(j-1) * f1DP 2 g q := by
    unfold h5AdjMix
    rw [Finset.sum_congr rfl (fun i _ => component i), Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Fin.sum_univ_three]
    ring
  have hp : f1DP 2 g q = -dz q^2 * f1DP 2 f (h5PiRefPhase q) := by
    rw [PDpull hq.1 (hf _ hq.2)]
    simp [Fin.sum_univ_three,K,pow_two]
  rw [hm, hp, mixPlain hU hf (Eul _ hq.2) hq]
  unfold h5PiAdjPull
  change _ = dz q^j * h5AdjMix f (h5PiRefPhase q) - _ * (dz q^(j+1) * _)
  cases j with
  | zero => simp; ring
  | succ j => push_cast; simp only [pow_succ]; ring

theorem S_h_5_pi_adjoint_mixed_chain_v1_v1 (cal : T_f_1_local_model_v1) :
    T_h_5_pi_adjoint_mixed_chain_v1 := by
  intro U hU hC d f hf hh
  have hp : ∀ i : Fin 3, AnalyticOnNhd ℂ (f1DP i f) U ∧ f1IsHomog (d-1) U (f1DP i f) :=
    fun i => ⟨fun q hq => analyticDir (hf q hq) (pd i), dPHomog hU hC d hf hh i⟩
  refine ⟨hp, ⟨fun q hq => mixAnalytic (hf q hq), mixHomog hU hC d hf hh⟩,
    mixComm hU hf, ?_⟩
  have euler := cal.2.2.2.2.2.2.2.2.2.1.2.2.2.1
  intro j q hq
  exact pullMix hU hf (euler (d-1) U hC (f1DP 2 f) (hp 2).1 (hp 2).2) j hq

end ProjectiveTwistorEinsteinGerms.Cards
end
