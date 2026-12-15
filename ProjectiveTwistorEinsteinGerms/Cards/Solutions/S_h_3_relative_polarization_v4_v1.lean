module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_polarization_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_contact_line_arbitrary_cover_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_partial_differentiable
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology Set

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

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev Z := ℂ × ℂ
private abbrev Y := Fin 5 → ℂ
private abbrev Sky (ι : Type) := Bool → Bool → Z → ι × Y
private abbrev Vis (s : RelativeContactSeed E ι) (ρ : E) (Q : Sky ι) (a b : Bool) (z : Z) (i : ι) :=
  AtlasInChart (s.O ρ) (Q a b z) i
private abbrev C (s : RelativeContactSeed E ι) (ρ : E) (Q : Sky ι) (a b : Bool) (z : Z) (i j : ι) :=
  (s.c ρ) i j (atlasCoord (s.phi ρ) (Q a b z) i)
private abbrev R (s : RelativeContactSeed E ι) (ρ : E) (Q : Sky ι) (a b : Bool) (z : Z) (i j : ι) :=
  C s ρ Q a b z i j / C s 0 s.sky a b z i j

private theorem same (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) {p q : ι × Y} {i : ι}
    (h : AtlasSame (s.O ρ) (s.phi ρ) p q) (k : AtlasInChart (s.O ρ) q i) :
    AtlasInChart (s.O ρ) p i ∧ atlasCoord (s.phi ρ) p i = atlasCoord (s.phi ρ) q i := by
  have n : (s.phi ρ) p.1 q.1 p.2 ∈ (s.O ρ) q.1 i := by rw [h.2]; exact k
  obtain ⟨m,e⟩ := (s.atlas ρ hρ).2.2.2.2.2.2.1 _ _ _ _ h.1 n
  exact ⟨m, e.symm.trans (congrArg ((s.phi ρ) q.1 i) h.2)⟩

private theorem frame (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) {p : ι × Y} {i j : ι}
    (a : AtlasInChart (s.O ρ) p i) (b : AtlasInChart (s.O ρ) p j) :
    atlasCoord (s.phi ρ) p i ∈ (s.O ρ) i j ∧ (s.phi ρ) i j (atlasCoord (s.phi ρ) p i) = atlasCoord (s.phi ρ) p j :=
  same s ρ hρ (p := (i, atlasCoord (s.phi ρ) p i)) (q := p)
    ⟨(s.atlas ρ hρ).2.2.2.2.1 _ _ a,(s.atlas ρ hρ).2.2.2.2.2.1 _ _ _ a⟩ b

private theorem coc (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) {Q : Sky ι} {a b : Bool} {z : Z} {i j k : ι}
    (hi : Vis s ρ Q a b z i) (hj : Vis s ρ Q a b z j) (hk : Vis s ρ Q a b z k) :
    C s ρ Q a b z j k * C s ρ Q a b z i j = C s ρ Q a b z i k := by
  have e := frame s ρ hρ hi hj
  have h := (s.contact ρ hρ).1.2.2 i j k _ e.1 (by rw [e.2]; exact (frame s ρ hρ hj hk).1)
  rw [e.2] at h
  exact h

private theorem unitC (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) {Q : Sky ι} {a b : Bool} {z : Z} {i j : ι}
    (hi : Vis s ρ Q a b z i) (hj : Vis s ρ Q a b z j) : C s ρ Q a b z i j ≠ 0 := by
  have one : C s ρ Q a b z i i = 1 :=
    (s.contact ρ hρ).1.2.1 i _ (((s.atlas ρ hρ).2.1 _ _).2 (frame s ρ hρ hi hi).1)
  exact right_ne_zero_of_mul (show C s ρ Q a b z j i * C s ρ Q a b z i j ≠ 0 by
    rw [coc s ρ hρ hi hj hi, one]; exact one_ne_zero)

private theorem changeVis (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) {Q : Sky ι}
    (hc : IsSkyChartCompatible (s.O ρ) (s.phi ρ) Q) {a b c d : Bool} {z w : Z} {i : ι}
    (ang : P1P1Same a b z c d w) (hi : Vis s ρ Q a b z i) :
    Vis s ρ Q c d w i ∧ atlasCoord (s.phi ρ) (Q c d w) i = atlasCoord (s.phi ρ) (Q a b z) i :=
  same s ρ hρ (hc _ _ _ _ _ _ ⟨skySpinP1Same_symm ang.1,skySpinP1Same_symm ang.2⟩) hi

-- The inversion graph stays closed across the two missing poles.
private theorem closedSpinGraph {Z : Type} [TopologicalSpace Z] (a b : Bool)
    {f g : Z → ℂ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {z | P1Same a (f z) b (g z)} := by
  by_cases h : a = b
  · simpa [P1Same,h] using isClosed_eq hf hg
  have he : {z | P1Same a (f z) b (g z)} = {z | f z * g z = 1} := by
    ext z
    constructor
    · rintro (⟨h',_⟩ | ⟨_,hn,he⟩)
      · exact (h h').elim
      · change f z * g z = 1
        rw [he,mul_inv_cancel₀ hn]
    · intro he
      change f z * g z = 1 at he
      have hn : f z ≠ 0 := fun hz => zero_ne_one (by simpa only [hz,zero_mul] using he)
      refine Or.inr ⟨h,hn,?_⟩
      calc
        g z = (f z)⁻¹ * (f z * g z) := (inv_mul_cancel_left₀ hn _).symm
        _ = (f z)⁻¹ := by rw [he,mul_one]
  rw [he]
  exact isClosed_eq (hf.mul hg) continuous_const

private theorem direction {a b : Bool} {u v : ℂ} (h : P1Same a u b v) :
    ∃ e : ℂ → ℂ, e u = v ∧ ContinuousAt e u ∧ ∀ᶠ x in 𝓝 u, P1Same a x b (e x) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hne,hz,rfl⟩
  · exact ⟨id,rfl,continuousAt_id,Eventually.of_forall fun _ => Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨Inv.inv,rfl,continuousAt_id.inv₀ hz,
      (eventually_ne_nhds hz).mono fun _ k => Or.inr ⟨hne,k,rfl⟩⟩

private theorem topSky (charts : T_4_2_sky_open_presentation) :
    T2Space SkySpinPoint ∧ ∀ a b, IsOpenMap (skySpinChart a b) := by
  obtain ⟨ident,_,onto,_⟩ := charts
  have op (a b : Bool) : IsOpenMap (skySpinChart a b) := by
    intro U hU c d
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨w,hw,he⟩
    have e := (ident _ _ _ _ _ _).mp he.symm
    obtain ⟨f,ef,cf,nf⟩ := direction e.1
    obtain ⟨g,eg,cg,ng⟩ := direction e.2
    have C : ContinuousAt (fun u : Z => (f u.1,g u.2)) z :=
      (cf.comp continuousAt_fst).prodMk (cg.comp continuousAt_snd)
    have m : (f z.1,g z.2) ∈ U := by rw [ef,eg]; exact hw
    filter_upwards [C.eventually (hU.mem_nhds m),continuousAt_fst.tendsto.eventually nf,
      continuousAt_snd.tendsto.eventually ng] with t ht x y
    exact ⟨_,ht,((ident _ _ _ _ _ _).mpr ⟨x,y⟩).symm⟩
  refine ⟨?_,op⟩
  · constructor
    intro x y hne
    obtain ⟨a,b,z,rfl⟩ := onto x
    obtain ⟨c,d,w,rfl⟩ := onto y
    let E : Set ((ℂ × ℂ) × (ℂ × ℂ)) := {v | P1P1Same a b v.1 c d v.2}
    have hE : IsClosed E :=
      (closedSpinGraph a c continuous_fst.fst continuous_snd.fst).inter
        (closedSpinGraph b d continuous_fst.snd continuous_snd.snd)
    have hn : (z,w) ∈ Eᶜ := fun h => hne ((ident _ _ _ _ _ _).mpr h)
    obtain ⟨U,V,hu,hz,hv,hw,hsub⟩ := mem_nhds_prod_iff'.mp (hE.isOpen_compl.mem_nhds hn)
    refine ⟨_,_,op a b U hu,op c d V hv,⟨z,hz,rfl⟩,⟨w,hw,rfl⟩,disjoint_left.mpr ?_⟩
    rintro _ ⟨u,hu',rfl⟩ ⟨v,hv',he⟩
    exact hsub (show (u,v) ∈ U ×ˢ V from ⟨hu',hv'⟩) ((ident _ _ _ _ _ _).mp he.symm)

private def Good (s : RelativeContactSeed E ι) (ρ : E) (Q : Sky ι) (a b : Bool) (z : Z) (i j : ι) :=
  Vis s 0 s.sky a b z i ∧ Vis s 0 s.sky a b z j ∧ Vis s ρ Q a b z i ∧ Vis s ρ Q a b z j ∧
    0 < (R s ρ Q a b z i j).re

private theorem changeGood (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) {Q : Sky ι}
    (hc : IsSkyChartCompatible (s.O ρ) (s.phi ρ) Q) {a b c d : Bool} {z w : Z} {i j : ι}
    (ang : P1P1Same a b z c d w) (good : Good s ρ Q a b z i j) :
    Good s ρ Q c d w i j := by
  rcases good with ⟨hi,hj,ki,kj,pos⟩
  obtain ⟨hi',e⟩ := changeVis s 0 s.zero s.compatible ang hi
  obtain ⟨ki',f⟩ := changeVis s ρ hρ hc ang ki
  refine ⟨hi',(changeVis s 0 s.zero s.compatible ang hj).1,ki',(changeVis s ρ hρ hc ang kj).1,?_⟩
  unfold R C
  rw [e,f]
  exact pos

private theorem finiteCover (charts : T_4_2_sky_open_presentation)
    (compact : T_4_2_spin_sky_compact_homeomorph) (s : RelativeContactSeed E ι)
    (Q : (E × MPt) → Sky ι) (hc : ∀ᶠ t in 𝓝 (0 : (E × MPt)), t.1 ∈ s.V ∧ IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t))
    (central : ∀ a b z i, Vis s 0 s.sky a b z i → ∀ᶠ w in 𝓝 z, Vis s 0 s.sky a b w i)
    (near : ∀ a b z i j, Vis s 0 s.sky a b z i → Vis s 0 s.sky a b z j →
      ∀ᶠ p in 𝓝 ((0 : (E × MPt)),z), Good s p.1.1 (Q p.1) a b p.2 i j) :
    ∃ (I : Type) (_ : Fintype I) (A : I → ι) (W : I → Set SkySpinPoint),
      (∀ i, IsOpen (W i)) ∧ (∀ x, ∃ i, x ∈ W i) ∧
      ∀ᶠ t in 𝓝 (0 : (E × MPt)), ∀ i j a b z, skySpinChart a b z ∈ W i → skySpinChart a b z ∈ W j →
        Good s t.1 (Q t) a b z (A i) (A j) := by
  classical
  obtain ⟨haus,op⟩ := topSky charts
  let : T2Space SkySpinPoint := haus
  let : CompactSpace SkySpinPoint := ⟨compact.1⟩
  let U (i : ι) := {x | ∀ a b z, skySpinChart a b z = x → Vis s 0 s.sky a b z i}
  have hU (i : ι) : IsOpen (U i) := by
    intro a b
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [central a b z i (hz a b z rfl)] with w hw
    intro c d v e
    exact (changeVis s 0 s.zero s.compatible ((charts.1 _ _ _ _ _ _).mp e.symm) hw).1
  have small (x : SkySpinPoint) : ∃ i K, IsCompact K ∧ x ∈ interior K ∧ K ⊆ U i := by
    obtain ⟨a,b,z,rfl⟩ := charts.2.2.1 x
    let i := (s.sky a b z).1
    have m : Vis s 0 s.sky a b z i :=
      (s.compatible a b z a b z ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩).1
    have u : skySpinChart a b z ∈ U i :=
      fun _ _ _ e => (changeVis s 0 s.zero s.compatible ((charts.1 _ _ _ _ _ _).mp e.symm) m).1
    obtain ⟨L,hL,hx,sub⟩ := exists_compact_between isCompact_singleton (hU i) (singleton_subset_iff.mpr u)
    exact ⟨i,L,hL,hx (mem_singleton _),sub⟩
  choose A K cp inside sub using small
  obtain ⟨F,cov⟩ := compact.1.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun y _ => mem_iUnion.mpr ⟨y,inside y⟩)
  refine ⟨↥F, inferInstance, fun i => A i.val, fun i => interior (K i.val),
    fun _ => isOpen_interior, ?_, ?_⟩
  · intro x
    obtain ⟨y,h⟩ := mem_iUnion.mp (cov (mem_univ x))
    obtain ⟨hy,hxy⟩ := mem_iUnion.mp h
    exact ⟨⟨y,hy⟩,hxy⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let L := K i.val ∩ K j.val
  have cL : IsCompact L := (cp i.val).inter_right (cp j.val).isClosed
  let D := {p : (E × MPt) × SkySpinPoint | ∀ a b z, skySpinChart a b z = p.2 →
    Good s p.1.1 (Q p.1) a b z (A i.val) (A j.val)}
  have tube : ({0} : Set (E × MPt)) ×ˢ L ⊆ interior D := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := mem_singleton_iff.mp ht
    obtain ⟨a,b,z,rfl⟩ := charts.2.2.1 x
    have k := near a b z _ _ (sub i.val hx.1 a b z rfl) (sub j.val hx.2 a b z rfl)
    have oi : IsOpenMap (id : (E × MPt) → (E × MPt)) := fun _ h => by simpa using h
    have fst : Tendsto (Prod.fst : (E × MPt) × Z → (E × MPt)) (𝓝 ((0 : (E × MPt)),z)) (𝓝 (0 : (E × MPt))) :=
      (show ContinuousAt Prod.fst ((0 : (E × MPt)),z) from continuousAt_fst).tendsto
    have ev : ∀ᶠ p in 𝓝 ((0 : (E × MPt)),z), Good s p.1.1 (Q p.1) a b p.2 (A i.val) (A j.val) ∧
        (p.1.1 ∈ s.V ∧ IsSkyChartCompatible (s.O p.1.1) (s.phi p.1.1) (Q p.1)) :=
      k.and (fst.eventually hc)
    have m := (oi.prodMap (op a b)).image_mem_nhds
      (x := ((0 : (E × MPt)),z)) (s := {p | Good s p.1.1 (Q p.1) a b p.2 (A i.val) (A j.val) ∧
        (p.1.1 ∈ s.V ∧ IsSkyChartCompatible (s.O p.1.1) (s.phi p.1.1) (Q p.1))}) ev
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset m ?_
    rintro _ ⟨⟨t,w⟩,⟨ok,ct⟩,rfl⟩ c d v eq
    exact changeGood s _ ct.1 ct.2 ((charts.1 _ _ _ _ _ _).mp eq.symm) ok
  obtain ⟨B,E,o,_,cover,covered,region⟩ :=
    generalized_tube_lemma isCompact_singleton cL isOpen_interior tube
  filter_upwards [o.mem_nhds (cover (mem_singleton 0))] with t ht
  intro a b z hi hj
  have m : (t,skySpinChart a b z) ∈ interior D :=
    region ⟨ht,covered ⟨interior_subset hi,interior_subset hj⟩⟩
  exact (interior_subset m : (t,skySpinChart a b z) ∈ D) a b z rfl

private abbrev HolSky (s : RelativeContactSeed E ι) (ρ : E) (Q : Sky ι) :=
  ∀ a b z i, Vis s ρ Q a b z i → IsAtlasHolAt (s.O ρ) (s.phi ρ) (Q a b) z i

private theorem holoC (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) {Q : Sky ι} (hQ : HolSky s ρ Q)
    {a b : Bool} {z : Z} {i j : ι} (hi : Vis s ρ Q a b z i) (hj : Vis s ρ Q a b z j) :
    DifferentiableAt ℂ (fun w => C s ρ Q a b w i j) z :=
  (((s.contact ρ hρ).1.1 i j).differentiableAt (((s.atlas ρ hρ).2.1 i j).1.mem_nhds
    (frame s ρ hρ hi hj).1)).comp z (hQ _ _ _ _ hi).2

private theorem logDiff {x : ℂ} (h : 0 < x.re) : DifferentiableAt ℂ Complex.log x := by
  have slit : x ∈ Complex.slitPlane := Or.inl h
  have ne := Complex.slitPlane_ne_zero slit
  have hf : HasDerivAt Complex.exp x (Complex.log x) := by
    have e := Complex.hasDerivAt_exp (Complex.log x)
    rwa [Complex.exp_log ne] at e
  exact (hf.of_local_left_inverse (continuousAt_clog slit) ne
    ((eventually_ne_nhds ne).mono fun _ hy => Complex.exp_log hy)).differentiableAt

private theorem logSum {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    Complex.log (x*y) = Complex.log x + Complex.log y := by
  have bx := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  have by' := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy))
  exact Complex.log_mul (Complex.slitPlane_ne_zero (Or.inl hx))
    (Complex.slitPlane_ne_zero (Or.inl hy)) ⟨by linarith,by linarith⟩

private theorem splitRatio (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) (Q : Sky ι)
    (h0 : HolSky s 0 s.sky) (hQ : HolSky s ρ Q) (hc : IsSkyChartCompatible (s.O ρ) (s.phi ρ) Q)
    (split : Split (fun _ => 1) (fun _ => 1))
    {I : Type} (A : I → ι) (W : I → Set SkySpinPoint) (op : ∀ i, IsOpen (W i))
    (cover : ∀ x, ∃ i, x ∈ W i)
    (good : ∀ i j a b z, skySpinChart a b z ∈ W i → skySpinChart a b z ∈ W j →
      Good s ρ Q a b z (A i) (A j)) :
    ∃ d : Bool → Bool → I → Z → ℂ,
      (∀ a b i, DifferentiableOn ℂ (d a b i) (skySpinChart a b ⁻¹' W i)) ∧
      (∀ a b i j z, skySpinChart a b z ∈ W i → skySpinChart a b z ∈ W j →
        Complex.exp (d a b j z) * C s 0 s.sky a b z (A i) (A j) =
          C s ρ Q a b z (A i) (A j) * Complex.exp (d a b i z)) ∧
      (∀ a i t z, z ≠ 0 → skySpinChart a false (t,z) ∈ W i →
        d a false i (t,z) = d a true i (t,z⁻¹)) ∧
      (∀ b i t z, t ≠ 0 → skySpinChart false b (t,z) ∈ W i →
        d false b i (t,z) = d true b i (t⁻¹,z)) := by
  let U (a b : Bool) (i : I) := skySpinChart a b ⁻¹' W i
  let c (a b : Bool) (i j : I) (z : Z) := Complex.log (R s ρ Q a b z (A i) (A j))
  have flipZ (a : Bool) (t z : ℂ) (h : z ≠ 0) :
      P1P1Same a false (t,z) a true (t,z⁻¹) :=
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,h,rfl⟩⟩
  have flipT (b : Bool) (t z : ℂ) (h : t ≠ 0) :
      P1P1Same false b (t,z) true b (t⁻¹,z) :=
    ⟨Or.inr ⟨by decide,h,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have inv {a b a' b' : Bool} {z w : Z} {i j : I} (ang : P1P1Same a b z a' b' w)
      (hi : skySpinChart a b z ∈ W i) (hj : skySpinChart a b z ∈ W j) :
      c a b i j z = 1 * c a' b' i j w := by
    obtain ⟨vi,_,ui,_,_⟩ := good _ _ _ _ _ hi hj
    unfold c R C
    rw [one_mul, (changeVis s ρ hρ hc ang ui).2, (changeVis s 0 s.zero s.compatible ang vi).2]
  have diff (a b : Bool) (i j : I) : DifferentiableOn ℂ (c a b i j) (U a b i ∩ U a b j) := by
    intro z hz
    obtain ⟨vi,vj,ui,uj,pos⟩ := good i j a b z hz.1 hz.2
    have dr : DifferentiableAt ℂ (fun w => R s ρ Q a b w (A i) (A j)) z := by
      unfold R
      simp only [div_eq_mul_inv]
      exact (holoC s ρ hρ hQ ui uj).mul ((holoC s 0 s.zero h0 vi vj).inv (unitC s 0 s.zero vi vj))
    exact ((logDiff pos).comp (f := fun w => R s ρ Q a b w (A i) (A j)) z dr).differentiableWithinAt
  have add (a b : Bool) (i j k : I) (z : Z) (hz : z ∈ U a b i ∩ U a b j ∩ U a b k) :
      c a b i j z + c a b j k z = c a b i k z := by
    obtain ⟨vi,vj,ui,uj,pij⟩ := good i j a b z hz.1.1 hz.1.2
    obtain ⟨_,vk,_,uk,pjk⟩ := good j k a b z hz.1.2 hz.2
    unfold c
    rw [← logSum pij pjk, mul_comm]
    unfold R
    rw [div_mul_div_comm, coc s ρ hρ ui uj uk, coc s 0 s.zero vi vj vk]
  obtain ⟨d,dd,delta,dz,dt⟩ := split I U c (fun a b i => op i a b)
    (fun a b t z => cover (skySpinChart a b (t,z)))
    (fun a i t z h => iff_of_eq (congrArg (fun x => x ∈ W i)
      (Quotient.sound (s := skySpinSetoid) (flipZ a t z h))))
    (fun b i t z h => iff_of_eq (congrArg (fun x => x ∈ W i)
      (Quotient.sound (s := skySpinSetoid) (flipT b t z h))))
    diff add (fun a i j t z h => inv (flipZ a t z h)) (fun b i j t z h => inv (flipT b t z h))
  refine ⟨d,dd,?_,fun a i t z h k => (dz a i t z h k).trans (one_mul _),
    fun b i t z h k => (dt b i t z h k).trans (one_mul _)⟩
  intro a b i j z hi hj
  obtain ⟨vi,vj,_,_,pos⟩ := good i j a b z hi hj
  have he := congrArg Complex.exp (delta a b i j z ⟨hi,hj⟩)
  unfold c at he
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (Or.inl pos)), Complex.exp_sub] at he
  exact (div_eq_div_iff (unitC s 0 s.zero vi vj) (Complex.exp_ne_zero _)).mp he |>.symm

/-- Transport the old frame on each small patch, then extend into every
visible ambient chart. No choice of a representative at an overlap enters
the result. -/
private theorem transport (s : RelativeContactSeed E ι) (ρ : E) (hρ : ρ ∈ s.V) (Q : Sky ι)
    (h0 : HolSky s 0 s.sky) (hQ : HolSky s ρ Q) (hc : IsSkyChartCompatible (s.O ρ) (s.phi ρ) Q)
    (split : Split (fun _ => 1) (fun _ => 1))
    {I : Type} (A : I → ι) (W : I → Set SkySpinPoint) (op : ∀ i, IsOpen (W i))
    (cover : ∀ x, ∃ i, x ∈ W i)
    (good : ∀ i j a b z, skySpinChart a b z ∈ W i → skySpinChart a b z ∈ W j →
      Good s ρ Q a b z (A i) (A j)) :
    ∃ μ, IsSkyLineSection (s.O ρ) (s.phi ρ) (s.c ρ) Q (-1) (-1) μ ∧ SkyNowhereZero (s.O ρ) Q μ := by
  classical
  obtain ⟨d,dd,delta,dz,dt⟩ := splitRatio s ρ hρ Q h0 hQ hc split A W op cover good
  obtain ⟨m,hm,nm⟩ := s.polarized
  let B (a b : Bool) (z : Z) (i : I) := Complex.exp (d a b i z) * m a b z (A i)
  have glue (a b : Bool) (z : Z) (i j : I) (hi : skySpinChart a b z ∈ W i)
      (hj : skySpinChart a b z ∈ W j) :
      B a b z j = C s ρ Q a b z (A i) (A j) * B a b z i := by
    obtain ⟨vi,vj,_,_,_⟩ := good _ _ _ _ _ hi hj
    unfold B
    rw [hm.2.1 _ _ _ _ _ vi vj, ← mul_assoc, ← mul_assoc]
    exact congrArg (fun u => u * m a b z (A i)) (delta a b i j z hi hj)
  have allCovered := cover
  choose pick hp using allCovered
  let μ (a b : Bool) (z : Z) (j : ι) :=
    let i := pick (skySpinChart a b z)
    C s ρ Q a b z (A i) j * B a b z i
  have read (a b : Bool) (z : Z) (i : I) (j : ι)
      (hi : skySpinChart a b z ∈ W i) (hj : Vis s ρ Q a b z j) :
      μ a b z j = C s ρ Q a b z (A i) j * B a b z i := by
    let k := pick (skySpinChart a b z)
    have hk : skySpinChart a b z ∈ W k := hp _
    obtain ⟨_,_,vi,vk,_⟩ := good _ _ _ _ _ hi hk
    change C s ρ Q a b z (A k) j * B a b z k = _
    rw [glue a b z i k hi hk, ← mul_assoc, coc s ρ hρ vi vk hj]
  have flip {a b a' b' : Bool} {z w : Z} {u : ℂ} {j : ι} (ang : P1P1Same a b z a' b' w)
      (v : Vis s ρ Q a b z j) (v' : Vis s ρ Q a' b' w j)
      (e : ∀ i, skySpinChart a b z ∈ W i → d a b i z = d a' b' i w)
      (f : ∀ i, Vis s 0 s.sky a b z i → Vis s 0 s.sky a' b' w i →
        m a b z i = u * m a' b' w i) :
      μ a b z j = u * μ a' b' w j := by
    obtain ⟨i,hi⟩ := cover (skySpinChart a b z)
    have eq : skySpinChart a b z = skySpinChart a' b' w := Quotient.sound (s := skySpinSetoid) ang
    have hi' : skySpinChart a' b' w ∈ W i := eq ▸ hi
    obtain ⟨vi,_,ui,_,_⟩ := good i i _ _ _ hi hi
    rw [read a b z i j hi v, read a' b' w i j hi' v']
    unfold C B
    rw [(changeVis s ρ hρ hc ang ui).2, e i hi, f (A i) vi (changeVis s 0 s.zero s.compatible ang vi).1]
    ring
  refine ⟨μ, ⟨?_,?_,?_,?_⟩,?_⟩
  · intro a b j z hj
    obtain ⟨i,hi⟩ := cover (skySpinChart a b z)
    obtain ⟨vi,_,ui,_,_⟩ := good i i _ _ _ hi hi
    have near : ∀ᶠ y in 𝓝 z, skySpinChart a b y ∈ W i := (op i a b).mem_nhds hi
    have d₁ := (dd a b i).differentiableAt near
    have d₂ := (hm.1 a b (A i)).differentiableAt (h0 _ _ _ _ vi).1
    have diff := (holoC s ρ hρ hQ ui (show Vis s ρ Q a b z j from hj)).mul
      (((Complex.hasDerivAt_exp _).differentiableAt.comp z d₁).mul d₂)
    apply DifferentiableAt.differentiableWithinAt
    refine diff.congr_of_eventuallyEq ?_
    filter_upwards [near,(hQ a b z j hj).1] with y hy vy
    exact read a b y i j hy vy
  · intro a b z j k hj hk
    obtain ⟨i,hi⟩ := cover (skySpinChart a b z)
    have vi := (good i i a b z hi hi).2.2.1
    rw [read a b z i k hi hk, read a b z i j hi hj, ← coc s ρ hρ vi hj hk]
    exact mul_assoc _ _ _
  · intro b z j hz h h'
    exact flip ⟨Or.inr ⟨by decide,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ h h'
      (fun i => dt b i _ _ hz) (fun i => hm.2.2.1 b z i hz)
  · intro a z j hz h h'
    exact flip ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩ h h'
      (fun i => dz a i _ _ hz) (fun i => hm.2.2.2 a z i hz)
  · intro a b z j hj
    obtain ⟨i,hi⟩ := cover (skySpinChart a b z)
    obtain ⟨vi,_,ui,_,_⟩ := good i i _ _ _ hi hi
    rw [read a b z i j hi hj]
    exact mul_ne_zero (unitC s ρ hρ ui hj) (mul_ne_zero (Complex.exp_ne_zero _) (nm _ _ _ _ vi))

/-- Reduce the small multiplicative Cousin problem to the additive one by
shrinking the cover first. The ratios have positive real part on all pair
overlaps, so the principal logarithm is additive on the triple overlaps. -/
theorem S_h_3_relative_polarization_v4_v1 (hr : T_4_2_ray_atlas_chart)
    (charts : T_4_2_sky_open_presentation) (compact : T_4_2_spin_sky_compact_homeomorph)
    (cousin : T_4_2_sky_contact_line_arbitrary_cover_h1)
    (partialD : T_holo_partial_differentiable) : T_h_3_relative_polarization_v4 := by
  intro E ι _ _ s Q zero read hc
  have h0 : HolSky s 0 s.sky := by
    intro a b z i hi
    obtain ⟨j,hj⟩ := s.holomorphic a b z (mem_univ z)
    exact (hr Z ι 5 _ _ _ _ _ _ _ (s.atlas 0 s.zero) hj hi).1
  have near (a b : Bool) (z : Z) (i j : ι)
      (hi : Vis s 0 s.sky a b z i) (hj : Vis s 0 s.sky a b z j) :
      ∀ᶠ p in 𝓝 ((0 : E × MPt),z), Good s p.1.1 (Q p.1) a b p.2 i j := by
    have v := read.self_of_nhds a b z i (by rw [zero]; exact hi)
    have w := read.self_of_nhds a b z j (by rw [zero]; exact hj)
    have m : atlasCoord (s.phi 0) (Q 0 a b z) i ∈ s.O 0 i j := by
      rw [zero]
      exact (frame s 0 s.zero hi hj).1
    have c : ContinuousAt (fun p : (E × MPt) × Z => C s p.1.1 (Q p.1) a b p.2 i j) (0,z) :=
      ContinuousAt.comp (f := fun p : (E × MPt) × Z =>
        (p.1.1,atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i))
        (g := fun x : E × Y => s.c x.1 i j x.2) (x := ((0 : E × MPt),z))
        (s.multiplier i j (0,atlasCoord (s.phi 0) (Q 0 a b z) i) ⟨s.zero,m⟩).continuousAt
        ((continuousAt_fst.comp continuousAt_fst).prodMk v.2.continuousAt)
    have c₀ : ContinuousAt (fun p : (E × MPt) × Z => C s 0 s.sky a b p.2 i j) (0,z) :=
      ContinuousAt.comp (f := Prod.snd) (g := fun w => C s 0 s.sky a b w i j)
        (x := ((0 : E × MPt),z)) (holoC s 0 s.zero h0 hi hj).continuousAt continuousAt_snd
    have cr : ContinuousAt (fun p : (E × MPt) × Z => R s p.1.1 (Q p.1) a b p.2 i j) (0,z) :=
      c.div c₀ (unitC s 0 s.zero hi hj)
    have r : ContinuousAt (fun p : (E × MPt) × Z => (R s p.1.1 (Q p.1) a b p.2 i j).re) (0,z) :=
      Complex.continuous_re.continuousAt.comp
        (f := fun p : (E × MPt) × Z => R s p.1.1 (Q p.1) a b p.2 i j) cr
    have pos : 0 < (R s 0 (Q 0) a b z i j).re := by
      unfold R
      rw [zero, div_self (unitC s 0 s.zero hi hj), Complex.one_re]
      exact zero_lt_one
    filter_upwards [continuousAt_snd.tendsto.eventually (h0 _ _ _ _ hi).1,
      continuousAt_snd.tendsto.eventually (h0 _ _ _ _ hj).1,v.1,w.1,
      r.eventually (lt_mem_nhds pos)] with p i₀ j₀ it jt k
    exact ⟨i₀,j₀,it,jt,k⟩
  have base : ∀ᶠ t in 𝓝 (0 : E × MPt), t.1 ∈ s.V :=
    (continuous_fst.tendsto (0 : E × MPt)) (s.op.mem_nhds s.zero)
  obtain ⟨I,_,A,W,op,cover,ok⟩ := finiteCover charts compact s Q (base.and hc)
    (fun a b z i hi => (h0 _ _ _ _ hi).1) near
  have split : Split (fun _ => 1) (fun _ => 1) :=
    lower partialD _ (exchange (lower partialD id cousin))
  filter_upwards [ok,read,hc,base] with t ht rd ct bt
  apply transport s t.1 bt (Q t) h0 _ ct split A W op cover ht
  intro a b z i hi
  have h₁ := rd a b z i hi
  have incl : DifferentiableAt ℂ (fun w : Z => (t,w)) z :=
    (differentiableAt_const t).prodMk differentiableAt_id
  exact ⟨incl.continuousAt.tendsto.eventually h₁.1,h₁.2.differentiableAt.comp z incl⟩

end ProjectiveTwistorEinsteinGerms.Cards
