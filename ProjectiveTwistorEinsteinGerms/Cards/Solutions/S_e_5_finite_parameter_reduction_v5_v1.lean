module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_finite_parameter_reduction_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_joint_taylor_line_test_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_relative_taylor_factor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_analytic_curve_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_param_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_holomorphic_of_joint_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

private theorem em_curve_prod {P X Y : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {I : Set P} {W : Set ℂ} {γ : ℂ → P} {D : Set X}
    {F : P × X → Y} (hγ : AnalyticOnNhd ℂ γ W) (hm : Set.MapsTo γ W I)
    (hF : AnalyticOnNhd ℂ F (I ×ˢ D)) :
    AnalyticOnNhd ℂ (fun z : ℂ × X => F (γ z.1,z.2)) (W ×ˢ D) := by
  intro z hz
  have hmap : AnalyticAt ℂ (fun w : ℂ × X => (γ w.1,w.2)) z :=
    ((hγ z.1 hz.1).comp ((ContinuousLinearMap.fst ℂ ℂ X).analyticAt z)).prod
      ((ContinuousLinearMap.snd ℂ ℂ X).analyticAt z)
  exact (hF (γ z.1,z.2) ⟨hm hz.1,hz.2⟩).comp_of_eq hmap rfl

private theorem em_left {P X : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a : P} {x : X} {f : P × X → ℂ} (h : AnalyticAt ℂ f (a,x)) :
    AnalyticAt ℂ (fun u => f (u,x)) a :=
  h.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

private theorem em_line {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (p v : P) (u : ℂ) : AnalyticAt ℂ (fun t : ℂ => p + t • v) u :=
  analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt u)

private theorem em_xt {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (line : T_e_5_joint_taylor_line_test_v5)
    (test : T_6_jet_trunc_eq_iff_congruent) {N : ℕ} {p : P} {f g : P → ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (h : ∀ v : P, JetCongruent N (fun t : ℂ => f (p + t • v))
      (fun t : ℂ => g (p + t • v))) : h5JetEq N p f g := by
  refine (line N p f g hf hg).mpr fun v => ?_
  exact (test N _ _ (hf.comp_of_eq (em_line p v 0) (by simp))
    (hg.comp_of_eq (em_line p v 0) (by simp))).mpr (h v)

private lemma em_box (d : ℝ) (hd : 0 < d) :
    IsOpen (e1QuotientBox d (11/10)) ∧ IsPreconnected (e1QuotientBox d (11/10)) ∧
    (0 : Fin 3 → ℂ) ∈ e1QuotientBox d (11/10) := by
  have ho (i : Fin 3) (r : ℝ) : IsOpen {z : Fin 3 → ℂ | ‖z i‖ < r} :=
    isOpen_lt (continuous_apply i).norm continuous_const
  refine ⟨(ho 0 d).inter ((ho 1 d).inter (ho 2 (11/10))), ?_, by
    simp only [e1QuotientBox, mem_ofPred_eq, Pi.zero_apply, norm_zero]
    exact ⟨hd,hd,by norm_num⟩⟩
  have hc : Convex ℝ (e1QuotientBox d (11/10)) := by
    intro z hz w hw a b ha hb hab
    have h (x y : ℂ) (r : ℝ) (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖a • x + b • y‖ < r :=
      mem_ball_zero_iff.mp ((convex_ball (0 : ℂ) r)
        (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy) ha hb hab)
    exact ⟨h _ _ d hz.1 hw.1, h _ _ d hz.2.1 hw.2.1, h _ _ _ hz.2.2 hw.2.2⟩
  exact hc.isPreconnected

/-- The one-variable result allows the cochain box to depend on direction.
Analytic continuation of each retained coefficient removes this dependence. -/
private theorem em_box_extension (test : T_6_jet_trunc_eq_iff_congruent)
    (coeff : T_6_3_jet_holomorphic_of_joint_analytic) (extJet : T_5_jet_coeff_basic)
    (osgood : T_holo_osgood)
    {d : ℝ} (hd : 0 < d) {N : ℕ} {f g : ℂ × (Fin 3 → ℂ) → ℂ}
    (hf : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ f (0,z))
    (hg : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ g (0,z))
    {d' : ℝ} (hd' : 0 < d')
    (he : ∀ z ∈ e1QuotientBox d' (11/10),
      JetCongruent N (fun t => f (t,z)) (fun t => g (t,z))) :
    ∀ z ∈ e1QuotientBox d (11/10), JetCongruent N (fun t => f (t,z)) (fun t => g (t,z)) := by
  obtain ⟨ho,hc,hz⟩ := em_box d hd
  obtain ⟨ho',_,hz'⟩ := em_box d' hd'
  have hfg : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ),
      jetTrunc N (fun t => f (t,z)) = jetTrunc N (fun t => g (t,z)) := by
    filter_upwards [ho.mem_nhds hz, ho'.mem_nhds hz'] with z h h'
    exact (test N _ _ (em_left (hf z h)) (em_left (hg z h))).mpr (he z h')
  intro z h
  refine (test N _ _ (em_left (hf z h)) (em_left (hg z h))).mp ?_
  refine (extJet N).2.2.2.2.2 _ _ fun k _ => ?_
  have h₁ := osgood _ _ _ ho (coeff N f hf k)
  have h₂ := osgood _ _ _ ho (coeff N g hg k)
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc hz ?_ h
  exact hfg.mono fun y hy => congrArg (fun u => jetCoeff N u k) hy

private theorem em_puncture {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t = g t) : f 0 = g 0 :=
  tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- Extend the directional equalities before specializing to any of the
particular cochain operators. Only the neighbourhood returned on a line
is direction-dependent. -/
private theorem em_passive_box
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (line : T_e_5_joint_taylor_line_test_v5)
    (test : T_6_jet_trunc_eq_iff_congruent)
    (coeff : T_6_3_jet_holomorphic_of_joint_analytic)
    (extJet : T_5_jet_coeff_basic) (osgood : T_holo_osgood)
    {N : ℕ} {d : ℝ} (hd : 0 < d) (p : P)
    (f g : P × (Fin 3 → ℂ) → ℂ)
    (hf : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ f (p,z))
    (hg : ∀ z ∈ e1QuotientBox d (11/10), AnalyticAt ℂ g (p,z))
    (he : ∀ v : P, ∃ d' : ℝ, 0 < d' ∧ ∀ z ∈ e1QuotientBox d' (11/10),
      JetCongruent N (fun t => f (p + t • v,z)) (fun t => g (p + t • v,z))) :
    ∀ z ∈ e1QuotientBox d (11/10), h5JetEq N p (fun b => f (b,z)) (fun b => g (b,z)) := by
  intro z hz
  refine em_xt line test (em_left (hf z hz)) (em_left (hg z hz)) fun v => ?_
  obtain ⟨d',hd',hjet⟩ := he v
  let B := fun w : ℂ × (Fin 3 → ℂ) => (p + w.1 • v,w.2)
  have hs (u : Fin 3 → ℂ) : AnalyticAt ℂ B (0,u) :=
    ((em_line p v 0).comp_of_eq ((ContinuousLinearMap.fst ℂ ℂ (Fin 3 → ℂ)).analyticAt (0,u)) rfl).prod
      ((ContinuousLinearMap.snd ℂ ℂ (Fin 3 → ℂ)).analyticAt _)
  have hb (u : Fin 3 → ℂ) : B (0,u) = (p,u) := by simp [B]
  exact em_box_extension test coeff extJet osgood hd (N := N) (f := f ∘ B) (g := g ∘ B)
    (fun u hu => (hf u hu).comp_of_eq (hs u) (hb u))
    (fun u hu => (hg u hu).comp_of_eq (hs u) (hb u))
    hd' hjet z hz

set_option maxHeartbeats 2000000 in
private theorem em_kernel
    (line : T_e_5_joint_taylor_line_test_v5)
    (factor : T_e_5_relative_taylor_factor_v5)
    (curve : T_e_5_analytic_curve_restriction_v1)
    (family : T_e_5_filtration_families)
    (test : T_6_jet_trunc_eq_iff_congruent)
    (coeff : T_6_3_jet_holomorphic_of_joint_analytic)
    (extJet : T_5_jet_coeff_basic) (osgood : T_holo_osgood) :
  ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (I : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
    (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
    (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
    IsHoloShortLeafFamily I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ →
    ∀ K : Set P, IsCompact K → K ⊆ I →
      ∃ (W : Set P) (δ : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ I ∧ 0 < δ ∧ δ < ε ∧
        (∀ a, e1QuotientBox δ (11/10) ⊆ U_in a) ∧
        ∀ (p : P), p ∈ W → ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ O_in) →
          AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ O_in) →
          (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
            e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (b u) x B = 0) →
          (∀ u ∈ I, ∀ x ∈ ball (0 : Point) ε, ∀ B,
            e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) (c u) x B = 0) →
          (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
          ∀ a : Bool, ∀ z ∈ e1QuotientBox δ (11/10),
            h5JetEq N p
              (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (b u) a z)
              (fun u => e1CoboundaryCochain (g u) (E u) (H u) (Γ u) (c u) a z) := by
  intro P _ _ _ I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  have hi := h.1
  have ho := h.2.2.2.2.1
  have hf := family.2.1 P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  have hcurve := curve P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  let γ := fun (p v : P) (t : ℂ) => p + t • v
  let J := fun (p v : P) => {t : ℂ | γ p v t ∈ I}
  have hγ (p v : P) : AnalyticOnNhd ℂ (γ p v) (J p v) := fun t _ => em_line p v t
  have hop (p v : P) : IsOpen (J p v) :=
    hi.preimage (continuous_iff_continuousAt.mpr fun t => (em_line p v t).continuousAt)
  have h0 (p : P) (hpi : p ∈ I) (v : P) : (0 : ℂ) ∈ J p v := by simpa [J,γ] using hpi
  have hm (p v : P) : MapsTo (γ p v) (J p v) I := fun _ hq => hq
  intro K hK hKI
  obtain ⟨W,d,Cb,hw,hkw,hwi,hd,hdε,_,hbox,hcob⟩ := hf.2.2.2.1 K hK hKI
  refine ⟨W,d,hw,hkw,hwi,hd,hdε,hbox,?_⟩
  intro p hpw N b c hb hc hb₀ hc₀ he a
  have hpi := hwi hpw
  have hb' := (hcob b hb hb₀).1 a
  have hc' := (hcob c hc hc₀).1 a
  refine em_passive_box line test coeff extJet osgood hd p (N := N)
    (fun w => e1CoboundaryCochain (g w.1) (E w.1) (H w.1) (Γ w.1) (b w.1) a w.2)
    (fun w => e1CoboundaryCochain (g w.1) (E w.1) (H w.1) (Γ w.1) (c w.1) a w.2)
    (fun u hu => hb' (p,u) ⟨hpw,hu⟩)
    (fun u hu => hc' (p,u) ⟨hpw,hu⟩) fun v => ?_
  obtain ⟨q,hq,heq⟩ := factor hi ho hpi N b c hb hc he v
  have hq' := ((hcurve _ _ (hop p v) (h0 p hpi v) (hγ p v) (hm p v)).2 N).1
    (b ∘ γ p v) (c ∘ γ p v) q
      (em_curve_prod (hγ p v) (hm p v) hb) (em_curve_prod (hγ p v) (hm p v) hc)
      hq heq
  obtain ⟨d',hd',_,hjet⟩ := hq'.2
  exact ⟨d',hd',hjet a⟩

theorem S_e_5_finite_parameter_reduction_v5_v1
    (line : T_e_5_joint_taylor_line_test_v5)
    (factor : T_e_5_relative_taylor_factor_v5)
    (curve : T_e_5_analytic_curve_restriction_v1)
    (family : T_e_5_filtration_families)
    (core : T_e_5_param_core)
    (inverse : T_e_1_penrose_inverse)
    (test : T_6_jet_trunc_eq_iff_congruent)
    (coeff : T_6_3_jet_holomorphic_of_joint_analytic)
    (extJet : T_5_jet_coeff_basic) (osgood : T_holo_osgood) :
    T_e_5_finite_parameter_reduction_v5 := by
  intro P _ _ _ I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  have hi := h.1
  have ho := h.2.2.2.2.1
  have hf := family.2.1 P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  have hk := hf.2.1
  have hp := hf.2.2.1
  have hcurve := curve P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  let γ := fun (p v : P) (t : ℂ) => p + t • v
  let J := fun (p v : P) => {t : ℂ | γ p v t ∈ I}
  have hγ (p v : P) : AnalyticOnNhd ℂ (γ p v) (J p v) := fun t _ => em_line p v t
  have hop (p v : P) : IsOpen (J p v) :=
    hi.preimage (continuous_iff_continuousAt.mpr fun t => (em_line p v t).continuousAt)
  have h0 (p : P) (hpi : p ∈ I) (v : P) : (0 : ℂ) ∈ J p v := by simpa [J,γ] using hpi
  have hm (p v : P) : MapsTo (γ p v) (J p v) I := fun _ hq => hq
  refine ⟨?_,?_,?_⟩
  · intro p hpi N b c hb hc he x hx B
    refine em_xt line test (em_left (hp b hb B (p,x) ⟨hpi,hx⟩))
      (em_left (hp c hc B (p,x) ⟨hpi,hx⟩)) fun v => ?_
    obtain ⟨q,hq,heq⟩ := factor hi ho hpi N b c hb hc he v
    exact (((hcurve _ _ (hop p v) (h0 p hpi v) (hγ p v) (hm p v)).2 N).1
      (b ∘ γ p v) (c ∘ γ p v) q
        (em_curve_prod (hγ p v) (hm p v) hb) (em_curve_prod (hγ p v) (hm p v) hc)
        hq heq).1 x hx B
  · intro p hpi N ρ' ψ ξ hR hr hmss han he z hz
    have hψ := fun B => (han B).1
    have hξ := fun B => (han B).2
    have hψz := (hk ρ' ψ hR hr (fun u hu => (hmss u hu).1) hψ).2.2
    have hξz := (hk ρ' ξ hR hr (fun u hu => (hmss u hu).2) hξ).2.2
    refine em_xt line test (em_left (hψz (p,z) ⟨hpi,hz⟩))
      (em_left (hξz (p,z) ⟨hpi,hz⟩)) fun v => ?_
    have hj := h0 p hpi v
    have hlin := (hcurve _ _ (hop p v) hj (hγ p v) (hm p v)).1
    have hd (B : Fin 4 → SpinIndex) :=
      factor hi isOpen_ball hpi N (fun u x => ψ u x B) (fun u x => ξ u x B)
        (hψ B) (hξ B) (fun x hx => he x hx B) v
    choose D hD eD using hd
    -- Outside the open ball keep the formula linear for nonzero t as well.
    -- Inside it the analytic extension is the one provided by division.
    let χ := fun (t : ℂ) x B => if t = 0 then D B t x else
      (t ^ (N+1))⁻¹ * ψ (γ p v t) x B + -(t ^ (N+1))⁻¹ * ξ (γ p v t) x B
    have ha (B : Fin 4 → SpinIndex) :
        AnalyticOnNhd ℂ (fun q : ℂ × Point => χ q.1 q.2 B) (J p v ×ˢ ball (0 : Point) ρ') := by
      intro w hw
      refine (hD B w hw).congr ?_
      filter_upwards [((hop p v).prod isOpen_ball).mem_nhds hw] with y hy
      dsimp only [χ]
      split
      · rfl
      · rename_i hne
        rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
        symm
        change (y.1 ^ (N+1))⁻¹ * (ψ (p + y.1 • v) y.2 B - ξ (p + y.1 • v) y.2 B) = _
        rw [eD B y.1 hy.1 y.2 hy.2, inv_mul_cancel_left₀ (pow_ne_zero _ hne)]
    have hgen := core.1 ℂ (J p v) (Λ ∘ γ p v) (g ∘ γ p v) ρ (E ∘ γ p v) R₀ r ε
      (U ∘ γ p v) (O ∘ γ p v) U_in O_in (φ ∘ γ p v) (H ∘ γ p v) (Γ ∘ γ p v) hlin
    have hc := (hgen.2.2.1 ρ' χ hR hr ha).2
    let K := fun (u : P) (f : Point → (Fin 4 → SpinIndex) → ℂ) =>
      e1PenroseInverse (g u) (E u) (φ u) (Γ u) f z
    let f := fun t => K (γ p v t) (ψ (γ p v t)) - K (γ p v t) (ξ (γ p v t))
    let a := fun t => K (γ p v t) (χ t)
    have hc₀ : AnalyticAt ℂ a 0 := em_left (hc (0,z) ⟨hj,hz⟩)
    have hf₀ : AnalyticAt ℂ f 0 :=
      (em_left ((em_curve_prod (hγ p v) (hm p v) hψz) (0,z) ⟨hj,hz⟩)).fun_sub
        (em_left ((em_curve_prod (hγ p v) (hm p v) hξz) (0,z) ⟨hj,hz⟩))
    have ht (t : ℂ) (hjt : t ∈ J p v) (hne : t ≠ 0) :
        f t = t ^ (N+1) * a t := by
      let u := γ p v t
      have htu := hm p v hjt
      have hd' := h.2.2.2.2.2.1 u htu
      have hS := inverse (Λ u) (g u) ρ (E u) R₀ r ε (U u) (O u) (φ u) (H u) (Γ u)
        hd'.1 hd'.2.1 h.2.2.1 hd'.2.2.1
      have hev := hS.2.2.1.1 ρ' (t ^ (N+1))⁻¹ (-(t ^ (N+1))⁻¹)
        (ψ u) (ξ u) hR hr (hmss u htu).1 (hmss u htu).2 z (hd'.2.2.2.2.1 hz)
      simp only [a,f,K,χ,ite_eq_right hne]
      dsimp only [u] at hev
      rw [hev, neg_mul, ← sub_eq_add_neg, ← mul_sub, mul_inv_cancel_left₀ (pow_ne_zero _ hne)]
    have hlim : f 0 = (0 : ℂ) ^ (N+1) * a 0 := by
      refine em_puncture hf₀.continuousAt
        (g := fun t => t ^ (N+1) * a t)
        ((continuousAt_id.pow _).mul hc₀.continuousAt) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hop p v).mem_nhds hj),
        self_mem_nhdsWithin] with t h1 h2
      exact ht t h1 h2
    refine ⟨a,hc₀,?_⟩
    filter_upwards [(hop p v).mem_nhds hj] with t h1
    change f t = t ^ (N+1) * a t
    by_cases ht0 : t = 0
    · exact ht0.symm ▸ hlim
    exact ht t h1 ht0
  · exact em_kernel line factor curve family test coeff extJet osgood
      P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h

end ProjectiveTwistorEinsteinGerms.Cards
end
