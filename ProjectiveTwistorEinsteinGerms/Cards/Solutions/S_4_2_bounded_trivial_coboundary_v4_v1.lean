module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_sky_sup_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_bounded_trivial_coboundary_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_contact_line_arbitrary_cover_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00_vec

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open TopologicalSpace H3SkySup

open Filter Topology Set
set_option maxHeartbeats 1800000
set_option maxRecDepth 2200

private def Split (m n : ℂ → ℂ) : Prop :=
  ∀ (ι : Type)
    (W : Bool → Bool → ι → Set (ℂ × ℂ)) (c : Bool → Bool → ι → ι → ℂ × ℂ → ℂ)
    (_ : ∀ a b i, IsOpen (W a b i)) (_ : ∀ a b t z, ∃ i, (t,z) ∈ W a b i)
    (_ : ∀ a i t z, z ≠ 0 → ((t,z) ∈ W a false i ↔ (t,z⁻¹) ∈ W a true i))
    (_ : ∀ b i t z, t ≠ 0 → ((t,z) ∈ W false b i ↔ (t⁻¹,z) ∈ W true b i))
    (_ : ∀ a b i j, DifferentiableOn ℂ (c a b i j) (W a b i ∩ W a b j))
    (_ : ∀ a b i j k, ∀ p ∈ W a b i ∩ W a b j ∩ W a b k,
      c a b i j p + c a b j k p = c a b i k p)
    (_ : ∀ a i j t z, z ≠ 0 → (t,z) ∈ W a false i → (t,z) ∈ W a false j →
      c a false i j (t,z) = n z * c a true i j (t,z⁻¹))
    (_ : ∀ b i j t z, t ≠ 0 → (t,z) ∈ W false b i → (t,z) ∈ W false b j →
      c false b i j (t,z) = m t * c true b i j (t⁻¹,z)),
    ∃ d : Bool → Bool → ι → ℂ × ℂ → ℂ,
      (∀ a b i, DifferentiableOn ℂ (d a b i) (W a b i)) ∧
      (∀ a b i j, ∀ p ∈ W a b i ∩ W a b j, c a b i j p = d a b j p - d a b i p) ∧
      (∀ a i t z, z ≠ 0 → (t,z) ∈ W a false i →
        d a false i (t,z) = n z * d a true i (t,z⁻¹)) ∧
      (∀ b i t z, t ≠ 0 → (t,z) ∈ W false b i →
        d false b i (t,z) = m t * d true b i (t⁻¹,z))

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
private theorem lower (hpartial : T_holo_partial_differentiable)
    (M : ℂ → ℂ) (mixed : Split M id) : Split M (fun _ => 1) := by
  classical
  intro ι W c hop hc hz ht hd hδ hv hu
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
    rw [hv a i j t z hn hi hj, one_mul]
    cases k <;> simp [m, mul_inv_cancel_left₀ hn]
  have hCu (k b : Bool) (i j : ι) (t z : ℂ) (hn : t ≠ 0)
      (hi : (t,z) ∈ W false b i) (hj : (t,z) ∈ W false b j) :
      C k false b i j (t,z) = M t * C k true b i j (t⁻¹,z) := by
    unfold C
    rw [hu b i j t z hn hi hj, mul_left_comm]
  choose d dd dδ dv du using fun k => mixed ι W (C k) hop hc hz ht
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
    rw [one_mul]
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


private theorem exchange {m n : ℂ → ℂ} (h : Split m n) : Split n m := by
  intro ι W c hop hc hz ht hd hδ hv hu
  let V (a b : Bool) (i : ι) := Prod.swap ⁻¹' W b a i
  let C (a b : Bool) (i j : ι) (p : ℂ × ℂ) := c b a i j p.swap
  have hswap : Differentiable ℂ (Prod.swap : ℂ × ℂ → ℂ × ℂ) :=
    differentiable_snd.prodMk differentiable_fst
  obtain ⟨e, ed, eδ, ez, et⟩ := h ι V C
    (fun a b i => (hop b a i).preimage hswap.continuous)
    (fun a b t z => hc b a z t)
    (fun a i t z hn => ht a i z t hn)
    (fun b i t z hn => hz b i z t hn)
    (fun a b i j => (hd b a i j).comp hswap.differentiableOn (fun _ h => h))
    (fun a b i j k p h => hδ b a i j k p.swap h)
    (fun a i j t z hn hi hj => hu a i j z t hn hi hj)
    (fun b i j t z hn hi hj => hv b i j z t hn hi hj)
  exact ⟨fun a b i p => e b a i p.swap,
    fun a b i => (ed b a i).comp hswap.differentiableOn (fun _ h => h),
    fun a b i j p hp => eδ b a i j p.swap hp,
    fun a i t z hn hi => et a i z t hn hi,
    fun b i t z hn hi => ez b i z t hn hi⟩

private theorem eqT (b : Bool) (t z : ℂ) (hn : t ≠ 0) :
    skySpinChart false b (t,z) = skySpinChart true b (t⁻¹,z) :=
  Quotient.sound (s := skySpinSetoid)
    (show P1P1Same false b (t,z) true b (t⁻¹,z) from
      ⟨Or.inr ⟨by decide,hn,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩)

private theorem eqZ (a : Bool) (t z : ℂ) (hn : z ≠ 0) :
    skySpinChart a false (t,z) = skySpinChart a true (t,z⁻¹) :=
  Quotient.sound (s := skySpinSetoid)
    (show P1P1Same a false (t,z) a true (t,z⁻¹) from
      ⟨Or.inl ⟨rfl,rfl⟩, Or.inr ⟨by decide,hn,rfl⟩⟩)

private theorem changeOne {R : Type} {f : Bool → ℂ → R} {a b : Bool} {x y : ℂ}
    {A : Bool → ℂ → Prop} (h : P1Same a x b y)
    (shift : ∀ z : ℂ, z ≠ 0 → (A false z ↔ A true z⁻¹))
    (inv : ∀ z : ℂ, z ≠ 0 → A false z → f false z = f true z⁻¹)
    (hx : A a x) : f a x = f b y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨h,hn,rfl⟩
  · rfl
  cases a <;> cases b
  · exact (h rfl).elim
  · exact inv x hn hx
  · have eq := shift x⁻¹ (inv_ne_zero hn)
    rw [inv_inv] at eq
    simpa only [inv_inv] using (inv x⁻¹ (inv_ne_zero hn) (eq.mpr hx)).symm
  · exact (h rfl).elim

variable {I : Type} {d : ℕ} {U : I → Opens SkySpinPoint}

private theorem scalarPrimitive (H : Split (fun _ => 1) (fun _ => 1))
    (cov : ∀ x, ∃ i, x ∈ U i)
    (g : H3SkySup (fun e : I × I => U e.1 ⊓ U e.2) d)
    (coc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      ev _ d (i,j) x g + ev _ d (j,k) x g = ev _ d (i,k) x g) (l : Fin d) :
    ∃ f : I → SkySpinPoint → ℂ,
      (∀ i a b z, skySpinChart a b z ∈ U i →
        DifferentiableAt ℂ (fun w => f i (skySpinChart a b w)) z) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → f j x - f i x = ev _ d (i,j) x g l := by
  let W := fun e : I × I => U e.1 ⊓ U e.2
  let V := fun a b i => skySpinChart a b ⁻¹' (U i : Set SkySpinPoint)
  let c := fun a b i j z => ev W d (i,j) (skySpinChart a b z) g l
  obtain ⟨m,hm,md,mz,mt⟩ := H I V c (fun a b i => (U i).isOpen a b)
    (fun a b t z => cov (skySpinChart a b (t,z)))
    (fun a i t z h => by simp only [V,mem_preimage,eqZ a t z h])
    (fun b i t z h => by simp only [V,mem_preimage,eqT b t z h])
    (fun a b i j z h => (differentiableAt_pi.mp
      (hol (i,j) a b z (show skySpinChart a b z ∈ W (i,j) from h) g) l).differentiableWithinAt)
    (fun a b i j k z h => congrFun (coc i j k (skySpinChart a b z) h.1.1 h.1.2 h.2) l)
    (fun a i j t z h _ _ => by simp only [c,one_mul,eqZ a t z h])
    (fun b i j t z h _ _ => by simp only [c,one_mul,eqT b t z h])
  have rep : ∀ x : SkySpinPoint, ∃ a b z, skySpinChart a b z = x := by
    intro x
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
    exact ⟨a,b,z,rfl⟩
  choose a' b' z' hh using rep
  let f := fun i x => m (a' x) (b' x) i (z' x)
  have fe (a b : Bool) (z : ℂ × ℂ) (i : I) (h : skySpinChart a b z ∈ U i) :
      f i (skySpinChart a b z) = m a b i z := by
    dsimp only [f]
    generalize hu : skySpinChart a b z = x at *
    have he := hu.trans (hh x).symm
    have hp : P1P1Same a b z (a' x) (b' x) (z' x) := Quotient.exact (s := skySpinSetoid) he
    have hz : skySpinChart a b z ∈ U i := hu.symm ▸ h
    symm
    have hp1 : skySpinChart a b z = skySpinChart (a' x) b ((z' x).1,z.2) :=
      Quotient.sound (s := skySpinSetoid)
        (show P1P1Same a b z (a' x) b ((z' x).1,z.2) from ⟨hp.1,Or.inl ⟨rfl,rfl⟩⟩)
    refine Eq.trans (changeOne (f := fun r t => m r b i (t,z.2))
      (A := fun r t => skySpinChart r b (t,z.2) ∈ U i) hp.1
      (fun t hn => by rw [eqT b t z.2 hn]) (fun t hn hv => by
        simpa only [one_mul] using mt b i t z.2 hn hv) hz) ?_
    exact changeOne (f := fun r t => m (a' x) r i ((z' x).1,t))
      (A := fun r t => skySpinChart (a' x) r ((z' x).1,t) ∈ U i) hp.2
      (fun t hn => by rw [eqZ (a' x) (z' x).1 t hn]) (fun t hn hv => by
        simpa only [one_mul] using mz (a' x) i (z' x).1 t hn hv) (hp1 ▸ hz)
  refine ⟨f,?_,?_⟩
  · intro i a b z hz
    apply ((hm a b i).differentiableAt (((U i).isOpen a b).mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [((U i).isOpen a b).mem_nhds hz] with w hw
    exact fe a b w i hw
  · intro i j x hi hj
    obtain ⟨a,b,z,rfl⟩ : ∃ a b z, skySpinChart a b z = x := ⟨_,_,_,hh x⟩
    rw [fe _ _ _ _ hj,fe _ _ _ _ hi]
    exact (md a b i j z ⟨hi,hj⟩).symm

private theorem uniform (hc : T_4_2_spin_sky_compact_homeomorph)
    (cov : ∀ x, ∃ i, x ∈ U i) (f : I → SkySpinPoint → Fin d → ℂ)
    (hf : ∀ i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun w => f i (skySpinChart a b w)) z)
    {M : ℝ} (bd : ∀ i j x, x ∈ U i → x ∈ U j → ‖f j x - f i x‖ ≤ M) :
    ∃ g : H3SkySup U d, ∀ i x, x ∈ U i → ev U d i x g = f i x := by
  let V (r : ℝ) := {x : SkySpinPoint | ∃ i, x ∈ U i ∧ ‖f i x‖ < r}
  have op (r : ℝ) : IsOpen (V r) := by
    intro a b
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨i,hi,hr⟩
    filter_upwards [((U i).isOpen a b).mem_nhds hi,
      (hf i a b z hi).continuousAt.norm.eventually (isOpen_Iio.mem_nhds hr)] with y hy hy'
    exact ⟨i,hy,hy'⟩
  have cover : (Set.univ : Set SkySpinPoint) ⊆ ⋃ r, V r := by
    intro x _
    obtain ⟨i,hi⟩ := cov x
    exact Set.mem_iUnion.mpr ⟨_,i,hi,lt_add_one _⟩
  have mono : Monotone V := by
    rintro r R hr x ⟨i,hi,h⟩
    exact ⟨i,hi,h.trans_le hr⟩
  obtain ⟨R,hR⟩ := hc.1.elim_directed_cover V op cover mono.directed_le
  apply realize U f hf (le_max_left 0 (M+R))
  intro i x hi
  obtain ⟨j,hj,hj'⟩ := hR (Set.mem_univ x)
  apply le_trans _ (le_max_right _ _)
  calc
    ‖f i x‖ = ‖f i x - f j x + f j x‖ := by rw [sub_add_cancel]
    _ ≤ ‖f i x - f j x‖ + ‖f j x‖ := norm_add_le _ _
    _ ≤ M + R := add_le_add (bd j i x hj hi) hj'.le

private theorem rigid (h0 : T_p1p1_section_O00_vec)
    (cov : ∀ x, ∃ i, x ∈ U i) (f : H3SkySup U d)
    (hf : ∀ i j x, x ∈ U i → x ∈ U j → ev U d i x f = ev U d j x f) :
    ∃ v, ∀ i x, x ∈ U i → ev U d i x f = v := by
  choose j hj using cov
  let F := fun x => ev U d (j x) x f
  let G := fun a b z => F (skySpinChart a b z)
  have diff : ∀ a b, Differentiable ℂ (G a b) := by
    intro a b z
    let i := j (skySpinChart a b z)
    have hi : skySpinChart a b z ∈ U i := hj _
    apply (hol i a b z hi f).congr_of_eventuallyEq
    filter_upwards [((U i).isOpen a b).mem_nhds hi] with w hw
    exact hf _ _ _ (hj _) hw
  obtain ⟨v,hv⟩ := h0 d G diff
    (fun b z h => congrArg F (eqT b z.1 z.2 h))
    (fun a z h => congrArg F (eqZ a z.1 z.2 h))
  refine ⟨v,?_⟩
  intro i x hi
  refine (hf _ _ _ hi (hj _)).trans ?_
  change F x = v
  obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
  exact hv a b z

theorem S_4_2_bounded_trivial_coboundary_v4_v1
    (cousin : T_4_2_sky_contact_line_arbitrary_cover_h1)
    (partialD : T_holo_partial_differentiable)
    (hc : T_4_2_spin_sky_compact_homeomorph)
    (h0 : T_p1p1_section_O00_vec) : T_4_2_bounded_trivial_coboundary_v4 := by
  classical
  intro I U d cov i₀ x₀ hx W g coc
  have split : Split (fun _ => 1) (fun _ => 1) :=
    lower partialD _ (exchange (lower partialD id cousin))
  choose D hD diff using scalarPrimitive split cov g coc
  let f := fun i x (l : Fin d) => D l i x - D l i₀ x₀
  have hf : ∀ i a b z, skySpinChart a b z ∈ U i →
      DifferentiableAt ℂ (fun w => f i (skySpinChart a b w)) z :=
    fun i a b z h => differentiableAt_pi.mpr fun l => (hD l i a b z h).sub
      (differentiableAt_const _)
  have δ : ∀ i j x, x ∈ U i → x ∈ U j → f j x - f i x = ev W d (i,j) x g := by
    intro i j x hi hj
    funext l
    change (D l j x - D l i₀ x₀) - (D l i x - D l i₀ x₀) = _
    rw [sub_sub_sub_cancel_right]
    exact diff l i j x hi hj
  obtain ⟨v,hv⟩ := uniform hc cov f hf (M := ‖g‖)
    (fun i j x hi hj => by rw [δ i j x hi hj]; exact ev_le _ _ _)
  have hv0 : ev U d i₀ x₀ v = 0 := by
    rw [hv _ _ hx]
    funext l
    exact sub_self _
  have hvd : ∀ i j x, x ∈ U i → x ∈ U j →
      ev U d j x v - ev U d i x v = ev W d (i,j) x g :=
    fun i j x hi hj => by rw [hv _ _ hi,hv _ _ hj,δ i j x hi hj]
  refine ⟨v,⟨hv0,hvd⟩,?_⟩
  rintro w ⟨hw,hwd⟩
  have diff_ev (i : I) (x : SkySpinPoint) : ev U d i x (w-v) = ev U d i x w - ev U d i x v := rfl
  obtain ⟨c,hc'⟩ := rigid h0 cov (w - v) (by
    intro i j x hi hj
    rw [diff_ev,diff_ev,sub_eq_sub_iff_sub_eq_sub]
    exact (hwd j i x hj hi).trans (hvd j i x hj hi).symm)
  have h := hc' i₀ x₀ hx
  rw [diff_ev,hw,hv0,sub_zero] at h
  apply H3SkySup.ext
  intro i x hi
  have hvw := hc' i x hi
  rw [diff_ev,← h] at hvw
  exact sub_eq_zero.mp hvw

end ProjectiveTwistorEinsteinGerms.Cards
