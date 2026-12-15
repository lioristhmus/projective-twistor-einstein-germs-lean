module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_linearized_weyl_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_neg_massless_free_records
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem nmfr_matrix_inv_analyticAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : X → Matrix Index Index ℂ} {q₀ : X}
    (hM : ∀ i j : Index, AnalyticAt ℂ (fun q => M q i j) q₀)
    (hdet : (M q₀).det ≠ 0) :
    ∀ i j : Index, AnalyticAt ℂ (fun q => (M q)⁻¹ i j) q₀ := by
  have hdet_an : AnalyticAt ℂ (fun q => (M q).det) q₀ := by
    have hform : (fun z => (M z).det) = fun z =>
        ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Index, M z (σ k) k := by
      funext z
      rw [Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hform]
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun k _ => hM (σ k) k)
  have hadj_an : ∀ i j : Index, AnalyticAt ℂ (fun q => (M q).adjugate i j) q₀ := by
    intro i j
    have hform : (fun z => (M z).adjugate i j) = fun z =>
        ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Index, (if σ k = j then (if k = i then (1 : ℂ) else 0) else M z (σ k) k) := by
      funext z
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      apply Finset.sum_congr rfl; intro σ _
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      apply Finset.prod_congr rfl; intro k _
      by_cases h : σ k = j
      · subst h; simp [Matrix.updateRow_self, Pi.single_apply]
      · simp [h]
    rw [hform]
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun k _ => ?_)
    by_cases h : σ k = j
    · simp [h, analyticAt_const]
    · simp only [h, ↓reduceIte]; exact hM (σ k) k
  intro i j
  have hinv_eq : (fun z => (M z)⁻¹ i j) = fun z => (M z).det⁻¹ * (M z).adjugate i j := by
    funext z; simp [Matrix.inv_def, smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_an.inv hdet).fun_mul (hadj_an i j)

private theorem joint_coordPartial {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {V : Set Q} (hV : IsOpen V) {ρ : ℝ} {F : Q × Point → ℂ}
    (hF : AnalyticOnNhd ℂ F (V ×ˢ ball (0 : Point) ρ)) (m : Index) :
    AnalyticOnNhd ℂ (fun q : Q × Point => coordPartial m (fun y => F (q.1, y)) q.2)
      (V ×ˢ ball (0 : Point) ρ) := by
  intro q hq
  have hopen : IsOpen (V ×ˢ ball (0 : Point) ρ) := hV.prod isOpen_ball
  have hev : (fun z : Q × Point => coordPartial m (fun y => F (z.1, y)) z.2) =ᶠ[𝓝 q]
      fun z => fderiv ℂ F z ((0 : Q), Pi.single m (1 : ℂ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hq) fun z hz => by
      have hFz : AnalyticAt ℂ F z := hF z hz
      have hsh : HasDerivAt (shift z.2 m) (Pi.single m (1 : ℂ)) 0 := by
        have heq : shift z.2 m = fun s : ℂ => z.2 + s • (Pi.single m (1 : ℂ) : Point) := by
          funext s j; by_cases hj : j = m
          · subst hj; simp [shift]
          · simp [shift, hj]
        rw [heq]
        have h1 := (hasDerivAt_const (0 : ℂ) z.2).fun_add
          ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single m (1 : ℂ) : Point))
        simpa using h1
      have hline : HasDerivAt (fun s : ℂ => (z.1, shift z.2 m s)) ((0 : Q), Pi.single m (1 : ℂ)) 0 :=
        (hasDerivAt_const (0 : ℂ) z.1).prodMk hsh
      have hFz' : HasFDerivAt F (fderiv ℂ F z) (z.1, shift z.2 m 0) := by
        rw [shift_zero]; exact hFz.differentiableAt.hasFDerivAt
      have hcomp := hFz'.comp_hasDerivAt (0 : ℂ) hline
      change deriv (F ∘ fun s : ℂ => (z.1, shift z.2 m s)) 0 = _
      exact hcomp.deriv
  exact (((ContinuousLinearMap.apply ℂ ℂ ((0 : Q), (Pi.single m (1 : ℂ) : Point))).analyticAt _).comp
    (hF q hq).fderiv).congr hev.symm

/-- Differentiate only in t. The scalar curvature subtraction is independent
of this variable and drops out before we take parameter derivatives. -/
theorem S_7_3_linearized_weyl_family_v1_v1
    (hNM : T_7_3_neg_massless_free_records) :
    T_7_3_linearized_weyl_family_v1 := by
  intro P _ _ _ W Λ R_t ρ g E U hW hRt hρ hg_an hE_an hME
  let ψ := fun p => linearizedNegWeyl (Λ p) (fun t => g (p,t)) (fun t => E (p,t))
  let V := W ×ˢ ball (0 : ℂ) R_t
  have hV : IsOpen V := hW.prod isOpen_ball
  let Ω := V ×ˢ ball (0 : Point) ρ
  have hginv_an : ∀ i j : Index, AnalyticOnNhd ℂ (fun q : (P × ℂ) × Point =>
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g q.1) q.2 i j) Ω := fun i j q hq =>
    nmfr_matrix_inv_analyticAt (fun p r => hg_an p r q hq) ((hME q.1.1 hq.1.1 q.1.2 hq.1.2).1.2.2 q.2 hq.2).2.1 i j
  have hconn_an : ∀ a₁ b₁ c₁ : Index, AnalyticOnNhd ℂ (fun q : (P × ℂ) × Point =>
      connection (g q.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g q.1)) q.2 a₁ b₁ c₁) Ω := by
    intro a₁ b₁ c₁
    have hmf (i₁ j₁ k₁ : Index) : AnalyticOnNhd ℂ (fun q : (P × ℂ) × Point => metricFirst (g q.1) q.2 i₁ j₁ k₁) Ω :=
      joint_coordPartial hV (hg_an j₁ k₁) i₁
    intro q hq
    unfold connection CoordinateCurvature.lowerConnection
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum _ fun k _ => (hginv_an c₁ k q hq).fun_mul ?_
    exact (((hmf a₁ b₁ k q hq).fun_add (hmf b₁ a₁ k q hq)).fun_sub (hmf k a₁ b₁ q hq)).div
      analyticAt_const (by norm_num)
  have hR0_an : ∀ a b c d : Index, AnalyticOnNhd ℂ (fun q : (P × ℂ) × Point =>
      ActualFullRiemannJets.riemannJet (g q.1) 0 q.2 (Sum.elim Fin.elim0 ![a, b, c, d])) Ω := by
    intro a b c d q hq
    change AnalyticAt ℂ (fun z : (P × ℂ) × Point =>
      curvature (g z.1) (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (g z.1)) z.2 a b c d) q
    unfold curvature raisedCurvature
    refine Finset.analyticAt_fun_sum _ fun m _ => (hg_an d m q hq).fun_mul ?_
    refine (((joint_coordPartial hV (hconn_an b c m) a q hq).fun_sub
      (joint_coordPartial hV (hconn_an a c m) b q hq)).fun_add ?_)
    exact Finset.analyticAt_fun_sum _ fun n _ =>
      ((hconn_an a n m q hq).fun_mul (hconn_an b c n q hq)).fun_sub
        ((hconn_an b n m q hq).fun_mul (hconn_an a c n q hq))
  let F := fun (B : Fin 4 → SpinIndex) (q : (P × ℂ) × Point) =>
    OrderZeroCurvature.readMinus (framedCurvature (g q.1) (E q.1) q.2) (B 0) (B 1) (B 2) (B 3)
  have hF : ∀ B, AnalyticOnNhd ℂ (F B) Ω := by
    intro B q hq
    unfold F OrderZeroCurvature.readMinus framedCurvature
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun a' _ =>
      Finset.analyticAt_fun_sum _ fun b' _ => Finset.analyticAt_fun_sum _ fun c' _ =>
      Finset.analyticAt_fun_sum _ fun d' _ => analyticAt_const.fun_mul ?_)
    exact Finset.analyticAt_fun_sum _ fun p _ => Finset.analyticAt_fun_sum _ fun q' _ =>
      Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun s _ =>
        ((((hR0_an p q' r s q hq).fun_mul (hE_an p _ q hq)).fun_mul (hE_an q' _ q hq)).fun_mul
          (hE_an r _ q hq)).fun_mul (hE_an s _ q hq)
  have hzero := mem_ball_self (x := (0 : ℂ)) hRt
  constructor
  · intro B q hq
    let v : (P × ℂ) × Point := ((0,1),0)
    let ι := fun w : P × Point => ((w.1,(0 : ℂ)),w.2)
    have hι : AnalyticAt ℂ ι q :=
      (((ContinuousLinearMap.fst ℂ P Point).analyticAt q).prod analyticAt_const).prod
        ((ContinuousLinearMap.snd ℂ P Point).analyticAt q)
    have hfd : AnalyticAt ℂ (fun w => fderiv ℂ (F B) (ι w) v) q :=
      (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp
        ((hF B (ι q) ⟨⟨hq.1, hzero⟩, hq.2⟩).fderiv)).comp_of_eq hι rfl
    apply hfd.congr
    filter_upwards [(hW.prod isOpen_ball).mem_nhds hq] with w hw
    have hd : HasDerivAt (fun t : ℂ => ((w.1,t),w.2)) v 0 :=
      ((hasDerivAt_const (0 : ℂ) w.1).prodMk (hasDerivAt_id (0 : ℂ))).prodMk
        (hasDerivAt_const (0 : ℂ) w.2)
    have he := ((hF B (ι w) ⟨⟨hw.1,hzero⟩,hw.2⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (0 : ℂ) hd).deriv
    let c := OrderZeroCurvature.readMinus (OrderZeroCurvature.scalarPart (Λ w.1))
      (B 0) (B 1) (B 2) (B 3)
    have hfun :
        (fun t : ℂ => negativeWeylSpinor (Λ w.1) (g (w.1,t)) (E (w.1,t)) w.2
          (B 0) (B 1) (B 2) (B 3)) = fun t => F B ((w.1,t),w.2) - c := by
      funext t
      simp only [negativeWeylSpinor, OrderZeroCurvature.readMinus, OrderZeroCurvature.weylPart,
        F, c, mul_sub, Finset.sum_sub_distrib]
    change fderiv ℂ (F B) (ι w) v = ψ w.1 w.2 B
    dsimp only [ψ, linearizedNegWeyl]
    rw [hfun, deriv_sub_const]
    exact he.symm
  · intro p hp
    have hmap : ∀ q : ℂ × Point,
        AnalyticAt ℂ (fun w : ℂ × Point => ((p,w.1),w.2)) q := fun q =>
      (analyticAt_const.prod ((ContinuousLinearMap.fst ℂ ℂ Point).analyticAt q)).prod
        ((ContinuousLinearMap.snd ℂ ℂ Point).analyticAt q)
    have hME0 := hME p hp 0 hzero
    have hNeg := (hNM.1 (Λ p) (g (p,0)) ρ (E (p,0)) hME0.1 hME0.2.1).2.2
      (fun r => by rw [hME0.2.2]; simp)
    have hLin := hNM.2.2.2 (Λ p) R_t ρ (fun t => g (p,t)) (fun t => E (p,t))
      hRt hρ
      (fun i j q hq => (hg_an i j ((p,q.1),q.2) ⟨⟨hp,hq.1⟩, hq.2⟩).comp_of_eq (hmap q) rfl)
      (fun i j q hq => (hE_an i j ((p,q.1),q.2) ⟨⟨hp,hq.1⟩, hq.2⟩).comp_of_eq (hmap q) rfl)
      (fun t ht => ⟨(hME p hp t ht).1,(hME p hp t ht).2.1⟩) hNeg
    refine ⟨hNeg,hLin.1,?_⟩
    funext r
    apply Spinor.mixedComponent_ext
    intro i j
    rw [hLin.2 r i j]
    have hev : (fun t : ℂ => Spinor.mixedComponent ℂ r (r+4) i j (germMinusRecord (Λ p) (g (p,t)) r))
        =ᶠ[𝓝 (0 : ℂ)] fun t => t * Spinor.mixedComponent ℂ r (r+4) i j (U p r) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hzero) fun t ht => by
        dsimp only
        rw [(hME p hp t ht).2.2]
        simp only [map_smul, smul_eq_mul]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℂ => t * Spinor.mixedComponent ℂ r (r+4) i j (U p r))
        (Spinor.mixedComponent ℂ r (r+4) i j (U p r)) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const
        (Spinor.mixedComponent ℂ r (r+4) i j (U p r))
    exact hd.deriv

end ProjectiveTwistorEinsteinGerms.Cards
