module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_cocycle_chart_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_cocycle_implicit_v4
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Asymptotics
open scoped Topology

variable {P E F G : Type}
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Inverting the joint map needs no splitting of the cocycle space
inside the cochains. It is enough that this kernel is closed. -/
private theorem h3v4_slice [CompleteSpace P] [CompleteSpace E] [CompleteSpace F]
    (D : E →L[ℂ] F) (L : F →L[ℂ] G) (b : E →L[ℂ] P)
    (hD : ∀ y, L y = 0 ↔ ∃ x, D x = y) (hb : ∀ t, ∃! x, D x = 0 ∧ b x = t) :
    ∃ (S : LinearMap.ker L.toLinearMap →L[ℂ] E) (A : P →L[ℂ] E),
      (∀ y, D (S y) = y.val) ∧ (∀ t, D (A t) = 0) ∧
      (∀ y, b (S y) = 0) ∧ (∀ t, b (A t) = t) ∧
      ∀ x, b x = 0 → ‖x‖ ≤ ‖S‖ * ‖D x‖ := by
  let K := LinearMap.ker L.toLinearMap
  have hK (x : E) : D x ∈ K := (hD _).mpr ⟨x, rfl⟩
  let T : E →L[ℂ] (K × P) := (D.codRestrict K hK).prod b
  have hinj : Function.Injective T := by
    intro x y h
    have h1 : D x = D y := congrArg (fun t : K × P => t.1.val) h
    have h2 : b x = b y := congrArg Prod.snd h
    apply sub_eq_zero.mp
    apply (hb 0).unique
    · rw [map_sub, h1, sub_self, map_sub, h2, sub_self]
      exact ⟨rfl, rfl⟩
    · exact ⟨map_zero D, map_zero b⟩
  have hsur : Function.Surjective T := by
    rintro ⟨y, t⟩
    obtain ⟨x, hx⟩ := (hD y.val).mp y.property
    obtain ⟨z, ⟨hz, hz'⟩, _⟩ := hb (t - b x)
    refine ⟨x + z, Prod.ext (Subtype.ext ?_) ?_⟩
    · change D (x + z) = y.val
      rw [map_add, hx, hz, add_zero]
    · change b (x + z) = t
      rw [map_add, hz', add_comm, sub_add_cancel]
  let : CompleteSpace K := L.isClosed_ker.completeSpace_coe
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsur)
  let S : K →L[ℂ] E := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ K P)
  let A : P →L[ℂ] E := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ K P)
  have hs (y : K) : T (S y) = (y, 0) := e.apply_symm_apply _
  have ha (t : P) : T (A t) = (0, t) := e.apply_symm_apply _
  refine ⟨S, A, fun y => congrArg (fun t : K × P => t.1.val) (hs y),
    fun t => congrArg (fun t : K × P => t.1.val) (ha t),
    fun y => congrArg Prod.snd (hs y), fun t => congrArg Prod.snd (ha t), ?_⟩
  intro x hx
  have he : S ⟨D x, hK x⟩ = x := by
    apply hinj
    rw [hs]
    exact Prod.ext rfl hx.symm
  have h := S.le_opNorm ⟨D x, hK x⟩
  rw [he] at h
  exact h

/-- The inverse estimate on differences with zero marking absorbs
the strict derivative remainder. This also covers coincident points. -/
private theorem h3v4_local_inj (f : E → F) (b : E →L[ℂ] P)
    (hf : AnalyticAt ℂ f 0) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, b x = 0 → ‖x‖ ≤ M * ‖fderiv ℂ f 0 x‖) :
    ∀ᶠ p : E × E in 𝓝 (0, 0), f p.1 = f p.2 → b p.1 = b p.2 → p.1 = p.2 := by
  obtain ⟨c, hc, hMc⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ) < 1) M
  filter_upwards [hf.hasStrictFDerivAt.isLittleO.def hc] with p hp
  intro h hp'
  rw [h, sub_self, zero_sub, norm_neg] at hp
  have h1 := hb (p.1 - p.2) (by rw [map_sub, hp', sub_self])
  by_contra hne
  have hlt := mul_lt_mul_of_pos_right hMc (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [mul_assoc, one_mul] at hlt
  exact (not_le_of_gt hlt) (h1.trans (mul_le_mul_of_nonneg_left hp hM))

/-- Passage from the exact linear complex and a kernel marking to a
complete analytic solution germ, including uniqueness under base change. -/
theorem S_h_3_cocycle_chart_v4_v1 (h : T_h_3_cocycle_implicit_v4) :
    T_h_3_cocycle_chart_v4 := by
  intro P E F G _ _ _ _ _ _ _ _ _ _ _ _ f L b hf hf0 hL hD hb
  obtain ⟨S, A, hS, hA, hbS, hbA, hest⟩ :=
    h3v4_slice (fderiv ℂ f 0) L b hD hb
  obtain ⟨q, hq, hq0, hqD, hqf⟩ := h f L S A b hf hf0 hL hS hA hbS hbA
  have ht : Tendsto b (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (b.continuous.tendsto (0 : E))
  have hqt : Tendsto q (𝓝 0) (𝓝 0) := hq0 ▸ hq.continuousAt.tendsto
  have hj := h3v4_local_inj f b hf (norm_nonneg S) hest
  have hclass : ∀ᶠ x in 𝓝 0, f x = 0 → q (b x) = x := by
    have hpair : Tendsto (fun x => (q (b x), x)) (𝓝 0) (𝓝 (0, 0)) :=
      (hqt.comp ht).prodMk_nhds tendsto_id
    filter_upwards [hpair.eventually hj, ht.eventually hqf] with x hx hs
    exact fun hfx => hx (hs.1.trans hfx.symm) hs.2
  refine ⟨q, hq, hq0, ?_, hqf, hclass, ?_⟩
  · intro t
    rw [hqD.fderiv]
    exact ⟨hA t, hbA t⟩
  · intro U _ _ u hu hu0 huf
    have hut : Tendsto u (𝓝 0) (𝓝 0) := hu0 ▸ hu.continuousAt.tendsto
    refine ⟨(b.analyticAt _).comp hu, by rw [Function.comp_apply, hu0, map_zero], ?_, ?_⟩
    · filter_upwards [hut.eventually hclass, huf] with z hz hzf using hz hzf
    · intro v hv hv0 hu'
      have hvt : Tendsto v (𝓝 0) (𝓝 0) := hv0 ▸ hv.tendsto
      filter_upwards [hvt.eventually hqf, hu'] with z hz he
      exact hz.2.symm.trans (congrArg b he)

end ProjectiveTwistorEinsteinGerms.Cards

end
