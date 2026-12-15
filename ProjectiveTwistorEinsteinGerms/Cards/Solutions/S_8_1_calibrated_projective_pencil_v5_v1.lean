module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_calibrated_projective_pencil_v5
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology Matrix

variable {ι κ : Type} {l : ℂ}

/-- The five identities for one arrow are stable under recharting. -/
private def pencilStep (H : R4Mat) (I Y R : R4V) (H' : R4Mat) (I' Y' R' : R4V)
    (J : R4Mat) (d u : ℂ) : Prop :=
  d ≠ 0 ∧ J.det ≠ 0 ∧ J.transpose * H' * J = H ∧ J.mulVec I = I' ∧
  ∀ x y : ℂ, J.mulVec (y • Y + x • R) = y • Y' + (d⁻¹ * x + u * y) • R'

private theorem pencilStep_of_basis {H H' J : R4Mat} {I Y R I' Y' R' : R4V} {d u : ℂ}
    (hd : d ≠ 0) (hn : J.det ≠ 0) (hh : J.transpose * H' * J = H) (hi : J.mulVec I = I')
    (hr : J.mulVec R = d⁻¹ • R') (hy : J.mulVec Y = Y' + u • R') :
    pencilStep H I Y R H' I' Y' R' J d u := by
  refine ⟨hd,hn,hh,hi,fun x y => ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hy, hr, smul_add,
    smul_smul, smul_smul, add_smul, mul_comm y u, mul_comm x, add_assoc, add_comm ((u * y) • R')]

private theorem pencilStep_comp {H H' H'' J K : R4Mat} {I Y R I' Y' R' I'' Y'' R'' : R4V}
    {d u e v : ℂ}
    (h : pencilStep H I Y R H' I' Y' R' J d u)
    (k : pencilStep H' I' Y' R' H'' I'' Y'' R'' K e v) :
    pencilStep H I Y R H'' I'' Y'' R'' (K * J) (e * d) (e⁻¹ * u + v) := by
  obtain ⟨hd,hJ,hm,hi,hx⟩ := h
  obtain ⟨he,hK,hn,hj,hy⟩ := k
  refine ⟨mul_ne_zero he hd, by rw [Matrix.det_mul]; exact mul_ne_zero hK hJ, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc] at hn
    rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc H'',
      ← Matrix.mul_assoc K.transpose, hn, ← Matrix.mul_assoc, hm]
  · rw [← Matrix.mulVec_mulVec, hi, hj]
  · intro x y
    rw [← Matrix.mulVec_mulVec, hx, hy, mul_inv_rev]
    congr 2
    ring

private theorem pencilStep_inv {H H' J : R4Mat} {I Y R I' Y' R' : R4V} {d u : ℂ}
    (h : pencilStep H I Y R H' I' Y' R' J d u) :
    pencilStep H' I' Y' R' H I Y R J⁻¹ d⁻¹ (-(d * u)) := by
  obtain ⟨hd,hJ,hm,hi,hx⟩ := h
  have un := isUnit_iff_ne_zero.mpr hJ
  have cancel (v : R4V) : J⁻¹.mulVec (J.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ un, Matrix.one_mulVec]
  refine ⟨inv_ne_zero hd, (J.isUnit_nonsing_inv_det un).ne_zero, ?_, ?_, ?_⟩
  · rw [← hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ un, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ un, Matrix.mul_one]
  · rw [← hi, cancel]
  · intro x y
    have e : d⁻¹ * ((d⁻¹)⁻¹ * x + -(d * u) * y) + u * y = x := by
      rw [inv_inv]
      field_simp
      ring
    have he := hx ((d⁻¹)⁻¹ * x + -(d * u) * y) y
    rw [e] at he
    rw [← he, cancel]

private theorem pencil_edge {S : RayTuple ι} {V R i j P}
    (hs : IsRayObjectT l S) (hv : IsContactDualTranslation S V R)
    (hp : IsCalibratedChartTransition S V R i j P) (z : R4Y) (hz : z ∈ P.ray.source) :
    z ∈ V i ∧ pencilStep (r4H S i z) (r4I S i z) (r4Y S i z) (R i z)
      (r4H S j (P.ray z)) (r4I S j (P.ray z)) (r4Y S j (P.ray z)) (R j (P.ray z))
      (r4G S i j z) (P.unit z) (P.shift z) := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  obtain ⟨ho,hi,hj,e,_,hr,hy⟩ := hp.2.2 z hz
  have hu : z ∈ U i := (hv.1.1 i).2 hi
  have hw : φ i j z ∈ U j := e ▸ (hv.1.1 j).2 hj
  have ht := hs.1.1.1.2.2.2.2.1 i j ho
  have hc := hs.1.2.1.2.2 i j i z ho ht
  rw [hs.1.2.1.2.1 i z hu] at hc
  have hn : (G i j z).det ≠ 0 := by
    intro h
    have he := congrArg Matrix.det hc
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at he
    exact zero_ne_one he
  have hm := hs.1.2.2.1.2.2 i j z ho
  have he := hs.1.2.2.2.1.2 i j z ho hu hw
  rw [← e] at hm he
  exact ⟨hi,pencilStep_of_basis (hp.1.2.2.2.2.1 z hz) hn hm he.symm hr hy⟩

private theorem pencil_middle {S : RayTuple ι} {T : RayTuple κ}
    {V W R U h i j B} (hc : IsRayComparisonT S T h)
    (hb : IsProp81ChartComparison S T V R W U h i j B)
    (z : R4Y) (hz : z ∈ B.ray.source) :
    pencilStep (r4H S i z) (r4I S i z) (r4Y S i z) (R i z)
      (r4H T j (B.ray z)) (r4I T j (B.ray z)) (r4Y T j (B.ray z)) (U j (B.ray z))
      (h.2.2.2.2.2 i j z) (B.unit z) (B.shift z) := by
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases T with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases h with ⟨_,_,_,_,_,J⟩
  obtain ⟨hv,_,hf,e,_,_,hi,_,hr,hy⟩ := hb.2.2.1 z hz
  obtain ⟨hm,hn,_⟩ := hc.2.2.2.2.2.2.2.2.2.2.2.2.2 i j z hv hf
  rw [← e] at hm
  exact pencilStep_of_basis (hb.1.2.2.2.2.1 z hz) hn hm hi hr hy

private theorem pencil_read {S : RayTuple ι} {V R} (hs : IsRayObjectT l S)
    (hv : IsContactDualTranslation S V R) (i : ι) (z : R4Y) (hz : z ∈ V i) :
    bundleForm (r4H S i z) (r4I S i z) (r4I S i z) = -l / 3 ∧
    ∀ v : ℂ × ℂ, bundleForm (r4H S i z) (r4I S i z)
        (v.2 • r4Y S i z + v.1 • R i z) = v.2 ∧
      (v ≠ 0 → v.2 • r4Y S i z + v.1 • R i z ≠ 0) := by
  rcases S with ⟨u,o,φ,α,c,Q,G,H,I,Y,T⟩
  obtain ⟨r,_,hr⟩ := hv.2.1
  have hu := (hv.1.1 i).2 hz
  have hn : R i z ≠ 0 := by
    rw [(hr i z hz).2]
    exact smul_ne_zero (hr i z hz).1 (hs.1.2.2.2.2.1.2.1 i z hu)
  obtain ⟨_,_,_,hy,ht⟩ := hs.1.2.2.2.2.2.2.1 i z hu
  have hR : bundleForm (H i z) (I i z) (R i z) = 0 := by
    rw [(hr i z hz).2]
    unfold bundleForm at ht ⊢
    rw [Matrix.mulVec_smul, dotProduct_smul, ht, smul_zero]
  refine ⟨hs.1.2.2.2.2.2.1 i z hu, ?_⟩
  rintro ⟨x,y⟩
  have ev : bundleForm (H i z) (I i z) (y • Y i z + x • R i z) = y := by
    unfold bundleForm at hy hR ⊢
    rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_smul, dotProduct_smul, hy, hR, smul_zero, add_zero, smul_eq_mul, mul_one]
  refine ⟨ev,?_⟩
  intro hxy he
  change y • Y i z + x • R i z = 0 at he
  rw [he] at ev
  have ey : y = 0 := by simpa [bundleForm] using ev.symm
  clear ev
  subst y
  rw [zero_smul,zero_add] at he
  have ex := (smul_eq_zero.mp he).resolve_right hn
  exact hxy (Prod.ext ex rfl)

private theorem pencil_clock {d u : ℂ} (hd : d ≠ 0)
    {s t : ℂ → ℂ} {a : ℂ} (ha : s a ≠ 0)
    (hs : DifferentiableAt ℂ s a) (ht : DifferentiableAt ℂ t a)
    (hw : s a * deriv t a - t a * deriv s a = 1) :
    deriv (fun b => t b / s b) a = (s a ^ 2)⁻¹ ∧
    d * deriv (fun b => (d⁻¹ * t b + u * s b) / s b) a = (s a ^ 2)⁻¹ := by
  have hp := ((ht.hasDerivAt.const_mul d⁻¹).add
    (hs.hasDerivAt.const_mul u)).fun_div hs.hasDerivAt ha
  constructor
  · rw [(ht.hasDerivAt.fun_div hs.hasDerivAt ha).deriv, mul_comm (deriv t a), hw, one_div]
  · simp only [Pi.add_apply] at hp
    rw [hp.deriv, ← mul_div_assoc, ← one_div (s a ^ 2)]
    congr 1
    calc
      _ = s a * deriv t a - t a * deriv s a := by field_simp; ring
      _ = 1 := hw

private theorem pencil_root {s σ : ℂ → ℂ} (hs : ContinuousAt s 0)
    (h0 : s 0 ≠ 0) (hσ : ContinuousAt σ 0) (hi : σ 0 = s 0)
    (he : ∀ᶠ a in 𝓝 (0 : ℂ), σ a ^ 2 = s a ^ 2) : σ =ᶠ[𝓝 0] s := by
  have h : σ 0 + s 0 ≠ 0 := by
    rw [hi, ← two_mul]
    exact mul_ne_zero two_ne_zero h0
  filter_upwards [he,(hσ.add hs).eventually_ne h] with a ha hn
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp ha).resolve_right fun e =>
    hn (show σ a + s a = 0 by rw [e,neg_add_cancel])

set_option maxHeartbeats 1400000 in
/-- Compose the two genuine rechartings with the bundle comparison, then
evaluate the transported pencil and differentiate its normalized clock. -/
theorem S_8_1_calibrated_projective_pencil_v5_v1 :
    T_8_1_calibrated_projective_pencil_v5 := by
  intro ι κ l S T h V W R U hs ht hc hv hw i j i' j' P B Q hp hb hq A z hz
    w d u J L M X Y
  change (z ∈ P.ray.source ∧ P.ray z ∈ B.ray.source) ∧ B.ray (P.ray z) ∈ Q.ray.target at hz
  have hwq : w ∈ Q.ray.source := Q.ray.map_target hz.2
  have eq : Q.ray w = B.ray (P.ray z) := Q.ray.right_inv hz.2
  obtain ⟨hzi,sp⟩ := pencil_edge hs hv hp z hz.1.1
  obtain ⟨hwj,sq⟩ := pencil_edge ht hw hq w hwq
  have sb := pencil_middle hc hb (P.ray z) hz.1.2
  have sq' := pencilStep_inv sq
  rw [eq] at sq'
  have H : pencilStep (r4H S i z) (r4I S i z) (r4Y S i z) (R i z)
      (r4H T j w) (r4I T j w) (r4Y T j w) (U j w) J d u :=
    pencilStep_comp (pencilStep_comp sp sb) sq'
  obtain ⟨hd,hn,hm,hi,he⟩ := H
  have inv (v : R4V) : J⁻¹.mulVec (J.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),
      Matrix.one_mulVec]
  obtain ⟨ns,rs⟩ := pencil_read hs hv i z hzi
  obtain ⟨nt,rt⟩ := pencil_read ht hw j w hwj
  refine ⟨hd,hn,hm,hi,by rw [← hi,inv],ns,nt,?_,?_⟩
  · intro v
    have ml (b) : M (L b) = b := by
      refine Prod.ext ?_ rfl
      change d * (d⁻¹ * b.1 + u * b.2 - u * b.2) = b.1
      rw [add_sub_cancel_right,mul_inv_cancel_left₀ hd]
    have lm (b) : L (M b) = b := by
      refine Prod.ext ?_ rfl
      change d⁻¹ * (d * (b.1 - u * b.2)) + u * b.2 = b.1
      rw [inv_mul_cancel_left₀ hd,sub_add_cancel]
    have act (b : ℂ × ℂ) : J.mulVec (X b) = Y (L b) := he b.1 b.2
    refine ⟨ml v,lm v,?_,?_,act v,?_,(rs v).1,(rt (L v)).1⟩
    · intro c
      constructor
      · refine Prod.ext ?_ rfl
        change d⁻¹ * (c * v.1) + u * (c * v.2) = c * (d⁻¹ * v.1 + u * v.2)
        ring
      · refine Prod.ext ?_ rfl
        change d * (c * v.1 - u * (c * v.2)) = c * (d * (v.1 - u * v.2))
        ring
    · intro hnz
      refine ⟨?_,?_,(rs v).2 hnz,(rt v).2 hnz⟩
      · intro h0
        exact hnz ((ml v).symm.trans (by simp [h0,M]))
      · intro h0
        exact hnz ((lm v).symm.trans (by simp [h0,L]))
    · have e := act (M v)
      rw [lm] at e
      rw [← e,inv]
  · intro s t h0 hh τ τ'
    have hcont := hh.self_of_nhds.1.continuousAt
    have hder : ∀ᶠ a in 𝓝 (0 : ℂ), deriv τ a = (s a ^ 2)⁻¹ ∧
        d * deriv τ' a = (s a ^ 2)⁻¹ := by
      filter_upwards [hh,hcont.eventually_ne h0] with a ha hnz
      exact pencil_clock (u := u) hd hnz ha.1 ha.2.1 ha.2.2
    constructor
    · filter_upwards [hder] with a ha
      exact ⟨ha.1,ha.2,(rt (L (t a,s a))).1⟩
    · intro σ hσ hinit hsquare
      apply pencil_root hcont h0 hσ hinit
      filter_upwards [hder,hsquare] with a ha heq
      rw [heq,ha.2,inv_inv]

end ProjectiveTwistorEinsteinGerms.Cards
end
