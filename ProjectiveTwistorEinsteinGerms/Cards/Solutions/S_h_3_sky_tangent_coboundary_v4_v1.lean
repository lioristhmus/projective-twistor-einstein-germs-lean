module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_tangent_coboundary_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_cousin_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_cousin_normalized
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_p1_one_refined_section_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

variable {ι : Type}

/-- Solve a signed degree-two problem on the base ruling. Remove
the value along the north origin, then divide by its local coordinate.
The divided difference makes sense even at that origin. -/
private theorem h3v4_base (hloc : T_4_2_sky_p1_one_cousin_local)
    (U : Bool → ι → Set ℂ) (c : Bool → ι → ι → ℂ → ℂ)
    (hop : ∀ a i, IsOpen (U a i)) (hc : ∀ a t, ∃ i, t ∈ U a i)
    (hw : ∀ i t, t ≠ 0 → (t ∈ U false i ↔ t⁻¹ ∈ U true i))
    (hd : ∀ a i j, DifferentiableOn ℂ (c a i j) (U a i ∩ U a j))
    (hδ : ∀ a i j k, ∀ t ∈ U a i ∩ U a j ∩ U a k, c a i j t + c a j k t = c a i k t)
    (ht : ∀ i j t, t ≠ 0 → t ∈ U false i → t ∈ U false j →
      c false i j t = -(t^2) * c true i j t⁻¹) :
    ∃ d : Bool → ι → ℂ → ℂ,
      (∀ a i, DifferentiableOn ℂ (d a i) (U a i)) ∧
      (∀ a i j, ∀ t ∈ U a i ∩ U a j, c a i j t = d a j t - d a i t) ∧
      ∀ i t, t ≠ 0 → t ∈ U false i → d false i t = -(t^2) * d true i t⁻¹ := by
  classical
  obtain ⟨o, ho⟩ := hc false 0
  let v (i : ι) := c false o i 0
  let g (i j : ι) (t : ℂ) := if t = 0 then v j - v i else c false i j t
  have ge (i j : ι) (t : ℂ) (h : t ∈ U false i ∩ U false j) : g i j t = c false i j t := by
    by_cases h0 : t = 0
    · subst t
      simp only [g, ite_eq_left rfl, v]
      linear_combination -(hδ false o i j 0 ⟨⟨ho,h.1⟩,h.2⟩)
    · simp [g, h0]
  have gd (i j : ι) : DifferentiableOn ℂ (g i j) (U false i ∩ U false j) :=
    (hd false i j).congr (ge i j)
  let r : Bool → ι → ι → ℂ → ℂ
    | false, i, j => dslope (g i j) 0
    | true, i, j => fun t => -c true i j t - t^2 * (v j - v i)
  have rd (a : Bool) (i j : ι) : DifferentiableOn ℂ (r a i j) (U a i ∩ U a j) := by
    cases a
    · intro t ht'
      have hu := ((hop false i).inter (hop false j)).mem_nhds ht'
      apply DifferentiableAt.differentiableWithinAt
      by_cases h : t = 0
      · subst t
        obtain ⟨p, hp⟩ := (gd i j).analyticAt hu
        exact hp.has_fpower_series_dslope_fslope.differentiableAt
      · exact (differentiableAt_dslope_of_ne h).mpr ((gd i j).differentiableAt hu)
    · exact (hd true i j).neg.fun_sub
        ((differentiableOn_id.pow 2).fun_mul (differentiableOn_const _))
  have rn (i j : ι) (t : ℂ) (h : t ∈ U false i ∩ U false j) :
      t * r false i j t = c false i j t - (v j - v i) := by
    have h0 : g i j 0 = v j - v i := ite_eq_left rfl
    simpa only [sub_zero, smul_eq_mul, ge i j t h, h0] using! sub_smul_dslope (g i j) 0 t
  have rδ (a : Bool) (i j k : ι) (t : ℂ) (h : t ∈ U a i ∩ U a j ∩ U a k) :
      r a i j t + r a j k t = r a i k t := by
    cases a
    · by_cases ht0 : t = 0
      · subst t
        have hg (i j : ι) (hij : (0 : ℂ) ∈ U false i ∩ U false j) :=
          (gd i j).differentiableAt (((hop _ _).inter (hop _ _)).mem_nhds hij)
        have he : (fun z => g i j z + g j k z) =ᶠ[𝓝 0] g i k := by
          filter_upwards [(((hop false i).inter (hop false j)).inter (hop false k)).mem_nhds h]
            with z hz
          rw [ge i j z hz.1, ge j k z ⟨hz.1.2,hz.2⟩, ge i k z ⟨hz.1.1,hz.2⟩]
          exact hδ false i j k z hz
        simp only [r, dslope_same]
        exact ((hg i j h.1).hasDerivAt.fun_add (hg j k ⟨h.1.2,h.2⟩).hasDerivAt).deriv.symm.trans
          he.deriv_eq
      · apply mul_left_cancel₀ ht0
        rw [mul_add, rn i j t h.1, rn j k t ⟨h.1.2,h.2⟩, rn i k t ⟨h.1.1,h.2⟩]
        linear_combination hδ false i j k t h
    · simp only [r]
      linear_combination -(hδ true i j k t h)
  have rt (i j : ι) (t : ℂ) (hn : t ≠ 0) (hi : t ∈ U false i) (hj : t ∈ U false j) :
      r false i j t = t * r true i j t⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [rn i j t ⟨hi,hj⟩, ht i j t hn hi hj]
    simp only [r]
    field_simp
  let W (a : Bool) (i : ι) := {p : ℂ × ℂ | p.2 ∈ U a i}
  let R (a : Bool) (i j : ι) (p : ℂ × ℂ) := r a i j p.2
  obtain ⟨ρ, u, hρ, hu⟩ := hloc ℂ ι W R 0 (fun a i => (hop a i).preimage continuous_snd)
    (fun i _ t hn => hw i t hn) hc
    (fun a i j => (rd a i j).comp differentiableOn_snd (fun _ h => h))
    (fun a i j k p h => rδ a i j k p.2 h) (fun i j _ t hn hi hj => rt i j t hn hi hj)
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := Metric.mem_ball_self hρ
  let V (a : Bool) (i : ι) (t : ℂ) := u a i (0,t)
  have hvd (a : Bool) (i : ι) : DifferentiableOn ℂ (V a i) (U a i) :=
    (hu.holo a i).comp ((differentiableOn_const 0).prodMk differentiableOn_id)
      (fun t h => ⟨h, hz, Set.mem_univ t⟩)
  have hvδ (a : Bool) (i j : ι) (t : ℂ) (h : t ∈ U a i ∩ U a j) :
      r a i j t = V a j t - V a i t := hu.delta a i j (0,t) ⟨h, hz, Set.mem_univ t⟩
  let d : Bool → ι → ℂ → ℂ
    | false, i => fun t => t * V false i t + v i
    | true, i => fun t => -V true i t - t^2 * v i
  refine ⟨d, ?_, ?_, ?_⟩
  · intro a i
    cases a
    · exact (differentiableOn_id.fun_mul (hvd _ _)).fun_add (differentiableOn_const _)
    · exact (hvd _ _).neg.fun_sub ((differentiableOn_id.pow 2).fun_mul (differentiableOn_const _))
  · intro a i j t h
    cases a
    · have hx := rn i j t h
      rw [hvδ false i j t h] at hx
      simp only [d]
      linear_combination -hx
    · have hx := hvδ true i j t h
      simp only [r] at hx
      simp only [d]
      linear_combination -hx
  · intro i t hn hi
    have tr : V false i t = t * V true i t⁻¹ := hu.transition i 0 t hz hn hi
    simp only [d, tr]
    field_simp
    ring


/-- First solve bidegree (2,1) with the tangent sign in the first
ruling. The two prescribed values in the second ruling enforce descent
over the first by uniqueness. -/
private theorem h3v4_mixed
    (hloc : T_4_2_sky_p1_one_cousin_local)
    (hnorm : T_4_2_sky_p1_one_cousin_normalized)
    (hzero : T_4_2_sky_p1_one_refined_section_zero)
    (W : Bool → Bool → ι → Set (ℂ × ℂ)) (c : Bool → Bool → ι → ι → ℂ × ℂ → ℂ)
    (hop : ∀ a b i, IsOpen (W a b i)) (hc : ∀ a b t z, ∃ i, (t,z) ∈ W a b i)
    (hz : ∀ a i t z, z ≠ 0 → ((t,z) ∈ W a false i ↔ (t,z⁻¹) ∈ W a true i))
    (ht : ∀ b i t z, t ≠ 0 → ((t,z) ∈ W false b i ↔ (t⁻¹,z) ∈ W true b i))
    (hd : ∀ a b i j, DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j))
    (hδ : ∀ a b i j k, ∀ p ∈ W a b i ∩ W a b j ∩ W a b k,
      c a b i j p + c a b j k p = c a b i k p)
    (hv : ∀ a i j t z, z ≠ 0 → (t,z) ∈ W a false i → (t,z) ∈ W a false j →
      c a false i j (t,z) = z * c a true i j (t,z⁻¹))
    (hu : ∀ b i j t z, t ≠ 0 → (t,z) ∈ W false b i → (t,z) ∈ W false b j →
      c false b i j (t,z) = -(t^2) * c true b i j (t⁻¹,z)) :
    ∃ d : Bool → Bool → ι → ℂ × ℂ → ℂ,
      (∀ a b i, DifferentiableOn ℂ (d a b i) (W a b i)) ∧
      (∀ a b i j, ∀ p ∈ W a b i ∩ W a b j, c a b i j p = d a b j p - d a b i p) ∧
      (∀ a i t z, z ≠ 0 → (t,z) ∈ W a false i →
        d a false i (t,z) = z * d a true i (t,z⁻¹)) ∧
      (∀ b i t z, t ≠ 0 → (t,z) ∈ W false b i →
        d false b i (t,z) = -(t^2) * d true b i (t⁻¹,z)) := by
  classical
  let U (b a : Bool) (i : ι) := {t : ℂ | (t,0) ∈ W a b i}
  let C (b a : Bool) (i j : ι) (t : ℂ) := c a b i j (t,0)
  have hbase (b : Bool) := h3v4_base hloc (U b) (C b)
    (fun a i => (hop a b i).preimage (continuous_id.prodMk continuous_const))
    (fun a t => hc a b t 0) (fun i t hn => ht b i t 0 hn)
    (fun a i j => (hd a b i j).comp (differentiableOn_id.prodMk (differentiableOn_const 0))
      (fun _ h => h))
    (fun a i j k t h => hδ a b i j k (t,0) h)
    (fun i j t hn hi hj => hu b i j t 0 hn hi hj)
  choose v hvd hvδ hvt using hbase
  have hfib (a : Bool) := hnorm ι (W a) (c a) (fun b => v b a)
    (hop a) (hz a) (hc a) (hd a) (hδ a) (hv a)
    (fun b i => hvd b a i) (fun b i j t hi hj => hvδ b a i j t ⟨hi,hj⟩)
  choose d hs h0 using hfib
  have dd (a b : Bool) (i : ι) : DifferentiableOn ℂ (d a b i) (W a b i) :=
    ((hs a).holo b i).mono (fun p hp => ⟨hp, Set.mem_univ p.1, Set.mem_univ p.2⟩)
  have dδ (a b : Bool) (i j : ι) (p : ℂ × ℂ) (h : p ∈ W a b i ∩ W a b j) :
      c a b i j p = d a b j p - d a b i p :=
    (hs a).delta b i j p ⟨h, Set.mem_univ p.1, Set.mem_univ p.2⟩
  have dz (a : Bool) (i : ι) (t z : ℂ) (hn : z ≠ 0) (hi : (t,z) ∈ W a false i) :
      d a false i (t,z) = z * d a true i (t,z⁻¹) :=
    (hs a).transition i t z (Set.mem_univ t) hn hi
  refine ⟨d, dd, dδ, dz, ?_⟩
  intro b i t z hn hi
  let V (s : Bool) (k : ι) := {w : ℂ | (t,w) ∈ W false s k}
  let g (s : Bool) (k : ι) (w : ℂ) := d false s k (t,w) - -(t^2) * d true s k (t⁻¹,w)
  apply sub_eq_zero.mp
  refine hzero ι V g (fun s k => (hop false s k).preimage (continuous_const.prodMk continuous_id))
    (fun s w => hc false s t w) (fun k w hn' => hz false k t w hn') ?_ ?_ ?_ ?_ b i z hi
  · intro s k
    have hf : DifferentiableOn ℂ (fun w : ℂ => d false s k (t,w)) (V s k) :=
      (dd false s k).comp ((differentiableOn_const t).prodMk differentiableOn_id) (fun _ h => h)
    have hg : DifferentiableOn ℂ (fun w : ℂ => d true s k (t⁻¹,w)) (V s k) :=
      (dd true s k).comp ((differentiableOn_const t⁻¹).prodMk differentiableOn_id)
        (fun w h => (ht s k t w hn).mp h)
    exact hf.fun_sub ((differentiableOn_const _).fun_mul hg)
  · intro s j k w h
    have h1 := dδ false s j k (t,w) ⟨h.1,h.2⟩
    have h2 := dδ true s j k (t⁻¹,w) ⟨(ht s j t w hn).mp h.1, (ht s k t w hn).mp h.2⟩
    have h3 := hu s j k t w hn h.1 h.2
    dsimp only [g]
    linear_combination h1 + t^2 * h2 - h3
  · intro k w hn' h
    dsimp only [g]
    rw [dz false k t w hn' h, dz true k t⁻¹ w hn' ((ht false k t w hn).mp h)]
    ring
  · intro s k h
    dsimp only [g]
    rw [h0 false s k t h, h0 true s k t⁻¹ ((ht s k t 0 hn).mp h), hvt s k t hn h, sub_self]

private def h3v4_dz (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (0,1)

private theorem h3v4_dz_spec {f : ℂ × ℂ → ℂ} {t z : ℂ}
    (hf : DifferentiableAt ℂ f (t,z)) :
    HasDerivAt (fun w => f (t,w)) (h3v4_dz f (t,z)) z := by
  exact hf.hasFDerivAt.comp_hasDerivAt z
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) t z).hasDerivAt

/-- A first-order left inverse for multiplication by the two homogeneous
coordinates. The north and south formulas exchange the arguments. -/
private def h3v4_project (x y : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  (x p - p.2 * h3v4_dz x p + h3v4_dz y p) / 2

private theorem h3v4_project_delta {t z : ℂ} {x y X Y c : ℂ × ℂ → ℂ}
    (hx : DifferentiableAt ℂ x (t,z)) (hy : DifferentiableAt ℂ y (t,z))
    (hX : DifferentiableAt ℂ X (t,z)) (hY : DifferentiableAt ℂ Y (t,z))
    (hc : DifferentiableAt ℂ c (t,z))
    (ha : ∀ᶠ w in 𝓝 z, c (t,w) = X (t,w) - x (t,w))
    (hb : ∀ᶠ w in 𝓝 z, w * c (t,w) = Y (t,w) - y (t,w)) :
    c (t,z) = h3v4_project X Y (t,z) - h3v4_project x y (t,z) := by
  have h1 := (h3v4_dz_spec hc).unique
    (((h3v4_dz_spec hX).sub (h3v4_dz_spec hx)).congr_of_eventuallyEq ha)
  have h2 := ((hasDerivAt_id' z).mul (h3v4_dz_spec hc)).unique
    (((h3v4_dz_spec hY).sub (h3v4_dz_spec hy)).congr_of_eventuallyEq hb)
  dsimp only [h3v4_project]
  linear_combination (ha.self_of_nhds - z * h1 + h2) / 2

private theorem h3v4_project_inv {t z : ℂ} (hn : z ≠ 0) {x y X Y : ℂ × ℂ → ℂ}
    (hx : DifferentiableAt ℂ x (t,z)) (hy : DifferentiableAt ℂ y (t,z))
    (hX : DifferentiableAt ℂ X (t,z⁻¹)) (hY : DifferentiableAt ℂ Y (t,z⁻¹))
    (ha : ∀ᶠ w in 𝓝 z, x (t,w) = w * X (t,w⁻¹))
    (hb : ∀ᶠ w in 𝓝 z, y (t,w) = w * Y (t,w⁻¹)) :
    h3v4_project x y (t,z) = h3v4_project Y X (t,z⁻¹) := by
  have h1 := (h3v4_dz_spec hx).unique (((hasDerivAt_id' z).mul
    ((h3v4_dz_spec hX).comp z (hasDerivAt_inv hn))).congr_of_eventuallyEq ha)
  have h2 := (h3v4_dz_spec hy).unique (((hasDerivAt_id' z).mul
    ((h3v4_dz_spec hY).comp z (hasDerivAt_inv hn))).congr_of_eventuallyEq hb)
  simp only [Function.comp_apply] at h1 h2
  simp only [h3v4_project, ha.self_of_nhds, h1, h2]
  field_simp
  ring

private theorem h3v4_project_base {t t' z m : ℂ} {x y X Y : ℂ × ℂ → ℂ}
    (hx : DifferentiableAt ℂ x (t,z)) (hy : DifferentiableAt ℂ y (t,z))
    (hX : DifferentiableAt ℂ X (t',z)) (hY : DifferentiableAt ℂ Y (t',z))
    (ha : ∀ᶠ w in 𝓝 z, x (t,w) = m * X (t',w))
    (hb : ∀ᶠ w in 𝓝 z, y (t,w) = m * Y (t',w)) :
    h3v4_project x y (t,z) = m * h3v4_project X Y (t',z) := by
  have h1 := (h3v4_dz_spec hx).unique
    (((h3v4_dz_spec hX).const_mul m).congr_of_eventuallyEq ha)
  have h2 := (h3v4_dz_spec hy).unique
    (((h3v4_dz_spec hY).const_mul m).congr_of_eventuallyEq hb)
  simp only [h3v4_project, ha.self_of_nhds, h1, h2]
  ring


/-- Multiply by each of the two coordinate sections, solve the two
mixed problems and descend by the invariant first-order projection. -/
private theorem h3v4_first
    (hloc : T_4_2_sky_p1_one_cousin_local)
    (hnorm : T_4_2_sky_p1_one_cousin_normalized)
    (hzero : T_4_2_sky_p1_one_refined_section_zero)
    (hpartial : T_holo_partial_differentiable)
    (W : Bool → Bool → ι → Set (ℂ × ℂ)) (c : Bool → Bool → ι → ι → ℂ × ℂ → ℂ)
    (hop : ∀ a b i, IsOpen (W a b i)) (hc : ∀ a b t z, ∃ i, (t,z) ∈ W a b i)
    (hz : ∀ a i t z, z ≠ 0 → ((t,z) ∈ W a false i ↔ (t,z⁻¹) ∈ W a true i))
    (ht : ∀ b i t z, t ≠ 0 → ((t,z) ∈ W false b i ↔ (t⁻¹,z) ∈ W true b i))
    (hd : ∀ a b i j, DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j))
    (hδ : ∀ a b i j k, ∀ p ∈ W a b i ∩ W a b j ∩ W a b k,
      c a b i j p + c a b j k p = c a b i k p)
    (hv : ∀ a i j t z, z ≠ 0 → (t,z) ∈ W a false i → (t,z) ∈ W a false j →
      c a false i j (t,z) = c a true i j (t,z⁻¹))
    (hu : ∀ b i j t z, t ≠ 0 → (t,z) ∈ W false b i → (t,z) ∈ W false b j →
      c false b i j (t,z) = -(t^2) * c true b i j (t⁻¹,z)) :
    ∃ d : Bool → Bool → ι → ℂ × ℂ → ℂ,
      (∀ a b i, DifferentiableOn ℂ (d a b i) (W a b i)) ∧
      (∀ a b i j, ∀ p ∈ W a b i ∩ W a b j, c a b i j p = d a b j p - d a b i p) ∧
      (∀ a i t z, z ≠ 0 → (t,z) ∈ W a false i →
        d a false i (t,z) = d a true i (t,z⁻¹)) ∧
      (∀ b i t z, t ≠ 0 → (t,z) ∈ W false b i →
        d false b i (t,z) = -(t^2) * d true b i (t⁻¹,z)) := by
  classical
  let m (k b : Bool) (p : ℂ × ℂ) : ℂ := if k = b then 1 else p.2
  let C (k a b : Bool) (i j : ι) (p : ℂ × ℂ) := m k b p * c a b i j p
  have hCd (k a b : Bool) (i j : ι) :
      DifferentiableOn ℂ (C k a b i j) (W a b i ∩ W a b j) := by
    have hm : Differentiable ℂ (m k b) := by
      by_cases h : k = b
      · simpa only [m, ite_eq_left h] using differentiable_const (𝕜 := ℂ) (E := ℂ × ℂ) (1 : ℂ)
      · simpa only [m, ite_eq_right h] using (differentiable_snd : Differentiable ℂ
          (Prod.snd : ℂ × ℂ → ℂ))
    exact hm.differentiableOn.fun_mul (hd _ _ _ _)
  have hCδ (k a b : Bool) (i j l : ι) (p : ℂ × ℂ)
      (h : p ∈ W a b i ∩ W a b j ∩ W a b l) :
      C k a b i j p + C k a b j l p = C k a b i l p := by
    unfold C
    rw [← mul_add, hδ a b i j l p h]
  have hCv (k a : Bool) (i j : ι) (t z : ℂ) (hn : z ≠ 0)
      (hi : (t,z) ∈ W a false i) (hj : (t,z) ∈ W a false j) :
      C k a false i j (t,z) = z * C k a true i j (t,z⁻¹) := by
    unfold C
    rw [hv a i j t z hn hi hj]
    cases k <;> simp [m, mul_inv_cancel_left₀ hn]
  have hCu (k b : Bool) (i j : ι) (t z : ℂ) (hn : t ≠ 0)
      (hi : (t,z) ∈ W false b i) (hj : (t,z) ∈ W false b j) :
      C k false b i j (t,z) = -(t^2) * C k true b i j (t⁻¹,z) := by
    unfold C
    rw [hu b i j t z hn hi hj, mul_left_comm]
  choose d dd dδ dv du using fun k => h3v4_mixed hloc hnorm hzero W (C k) hop hc hz ht
    (hCd k) (hCδ k) (hCv k) (hCu k)
  have hdin (k a b : Bool) (i : ι) (p : ℂ × ℂ) (h : p ∈ W a b i) :=
    (dd k a b i).differentiableAt ((hop a b i).mem_nhds h)
  have near (a b : Bool) (i : ι) (t z : ℂ) (h : (t,z) ∈ W a b i) :
      ∀ᶠ w in 𝓝 z, (t,w) ∈ W a b i :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually ((hop a b i).mem_nhds h)
  refine ⟨fun a b i => h3v4_project (d b a b i) (d (!b) a b i), ?_, ?_, ?_, ?_⟩
  · intro a b i
    have ddz (k : Bool) : DifferentiableOn ℂ (h3v4_dz (d k a b i)) (W a b i) :=
      hpartial _ _ _ _ (hop a b i) (dd k a b i)
    unfold h3v4_project
    simp only [div_eq_mul_inv]
    exact (((dd b a b i).fun_sub (differentiableOn_snd.fun_mul (ddz b))).fun_add
      (ddz (!b))).fun_mul (differentiableOn_const ((2:ℂ)⁻¹))
  · intro a b i j p hp
    rcases p with ⟨t,z⟩
    refine h3v4_project_delta (hdin b a b i _ hp.1) (hdin (!b) a b i _ hp.1)
      (hdin b a b j _ hp.2) (hdin (!b) a b j _ hp.2)
      ((hd a b i j).differentiableAt (((hop a b i).inter (hop a b j)).mem_nhds hp)) ?_ ?_
    · filter_upwards [near a b i t z hp.1, near a b j t z hp.2] with w hi hj
      simpa [C, m] using dδ b a b i j (t,w) ⟨hi,hj⟩
    · filter_upwards [near a b i t z hp.1, near a b j t z hp.2] with w hi hj
      simpa [C, m] using dδ (!b) a b i j (t,w) ⟨hi,hj⟩
  · intro a i t z hn hi
    have hi' := (hz a i t z hn).mp hi
    refine h3v4_project_inv hn (hdin false a false i _ hi) (hdin true a false i _ hi)
      (hdin false a true i _ hi') (hdin true a true i _ hi') ?_ ?_
    · filter_upwards [near a false i t z hi, isOpen_ne.mem_nhds hn] with w hw hn'
      exact dv false a i t w hn' hw
    · filter_upwards [near a false i t z hi, isOpen_ne.mem_nhds hn] with w hw hn'
      exact dv true a i t w hn' hw
  · intro b i t z hn hi
    have hi' := (ht b i t z hn).mp hi
    refine h3v4_project_base (hdin b false b i _ hi) (hdin (!b) false b i _ hi)
      (hdin b true b i _ hi') (hdin (!b) true b i _ hi') ?_ ?_
    · filter_upwards [near false b i t z hi] with w hw using du b b i t w hn hw
    · filter_upwards [near false b i t z hi] with w hw using du (!b) b i t w hn hw

/-- Restore both tangent components, exchanging the two ordered
rulings for the second application. -/
theorem S_h_3_sky_tangent_coboundary_v4_v1
    (hloc : T_4_2_sky_p1_one_cousin_local)
    (hnorm : T_4_2_sky_p1_one_cousin_normalized)
    (hzero : T_4_2_sky_p1_one_refined_section_zero)
    (hpartial : T_holo_partial_differentiable) : T_h_3_sky_tangent_coboundary_v4 := by
  intro ι W c hop hc hz ht hd hδ hv hu
  let c₁ (a b : Bool) (i j : ι) (p : ℂ × ℂ) := (c a b i j p).1
  obtain ⟨d, dd, dδ, dz, dt⟩ := h3v4_first hloc hnorm hzero hpartial W c₁ hop hc hz ht
    (fun a b i j => (hd a b i j).fst)
    (fun a b i j k p h => congrArg Prod.fst (hδ a b i j k p h))
    (fun a i j t z hn hi hj => by
      have h := congrArg Prod.fst (hv a i j t z hn hi hj)
      exact h)
    (fun b i j t z hn hi hj => by
      have h := congrArg Prod.fst (hu b i j t z hn hi hj)
      exact h)
  let V (a b : Bool) (i : ι) := Prod.swap ⁻¹' W b a i
  let c₂ (a b : Bool) (i j : ι) (p : ℂ × ℂ) := (c b a i j p.swap).2
  have hswap : Differentiable ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) :=
    differentiable_snd.prodMk differentiable_fst
  obtain ⟨e, ed, eδ, ez, et⟩ := h3v4_first hloc hnorm hzero hpartial V c₂
    (fun a b i => (hop b a i).preimage hswap.continuous)
    (fun a b t z => hc b a z t)
    (fun a i t z hn => ht a i z t hn)
    (fun b i t z hn => hz b i z t hn)
    (fun a b i j => (hd b a i j).snd.comp hswap.differentiableOn (fun _ h => h))
    (fun a b i j k p h => congrArg Prod.snd (hδ b a i j k p.swap h))
    (fun a i j t z hn hi hj => by
      have h := congrArg Prod.snd (hu a i j z t hn hi hj)
      exact h)
    (fun b i j t z hn hi hj => by
      have h := congrArg Prod.snd (hv b i j z t hn hi hj)
      exact h)
  refine ⟨fun a b i p => (d a b i p, e b a i p.swap), ?_, ?_, ?_, ?_⟩
  · intro a b i
    exact (dd a b i).prodMk ((ed b a i).comp hswap.differentiableOn (fun _ h => h))
  · intro a b i j p h
    exact Prod.ext (dδ a b i j p h) (eδ b a i j p.swap h)
  · intro a i t z hn hi
    exact Prod.ext (dz a i t z hn hi) (et a i z t hn hi)
  · intro b i t z hn hi
    exact Prod.ext (dt b i t z hn hi) (ez b i z t hn hi)

end ProjectiveTwistorEinsteinGerms.Cards

end
