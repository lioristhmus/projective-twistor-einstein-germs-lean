module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_inverse_defect_jets_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_joint_taylor_line_test_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_relative_taylor_factor_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_filtration_families
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_eq_iff_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_5_passive_interpolation_v5
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology

private theorem ek_curve_prod {P B X Y : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {I : Set P} {W : Set B} {γ : B → P} {D : Set X}
    {F : P × X → Y} (hγ : AnalyticOnNhd ℂ γ W) (hm : Set.MapsTo γ W I)
    (hF : AnalyticOnNhd ℂ F (I ×ˢ D)) :
    AnalyticOnNhd ℂ (fun z : B × X => F (γ z.1,z.2)) (W ×ˢ D) := by
  intro z hz
  have hmap : AnalyticAt ℂ (fun w : B × X => (γ w.1,w.2)) z :=
    ((hγ z.1 hz.1).comp ((ContinuousLinearMap.fst ℂ B X).analyticAt z)).prod
      ((ContinuousLinearMap.snd ℂ B X).analyticAt z)
  exact (hF (γ z.1,z.2) ⟨hm hz.1,hz.2⟩).comp_of_eq hmap rfl

private theorem ek_left {P X : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {a : P} {x : X} {f : P × X → ℂ} (h : AnalyticAt ℂ f (a,x)) :
    AnalyticAt ℂ (fun u => f (u,x)) a :=
  h.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

private theorem ek_line {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (p v : P) (u : ℂ) : AnalyticAt ℂ (fun t : ℂ => p + t • v) u :=
  analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt u)

private theorem ek_xt {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (line : T_e_5_joint_taylor_line_test_v5)
    (test : T_6_jet_trunc_eq_iff_congruent) {N : ℕ} {p : P} {f g : P → ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (h : ∀ v : P, JetCongruent N (fun t : ℂ => f (p + t • v))
      (fun t : ℂ => g (p + t • v))) : h5JetEq N p f g := by
  refine (line N p f g hf hg).mpr fun v => ?_
  exact (test N _ _ (hf.comp_of_eq (ek_line p v 0) (by simp))
    (hg.comp_of_eq (ek_line p v 0) (by simp))).mpr (h v)

private theorem ek_move {P : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (line : T_e_5_joint_taylor_line_test_v5) (factor : T_e_5_relative_taylor_factor_v5)
    (test : T_6_jet_trunc_eq_iff_congruent)
    {I : Set P} {D : Set (Fin 3 → ℂ)} (hI : IsOpen I) (hD : IsOpen D)
    {p : P} (hp : p ∈ I) {N : ℕ} (b c : P → (Fin 3 → ℂ) → ℂ)
    (hb : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => b q.1 q.2) (I ×ˢ D))
    (hc : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => c q.1 q.2) (I ×ˢ D))
    (he : ∀ y ∈ D, h5JetEq N p (fun u => b u y) (fun u => c u y))
    {z : P → (Fin 3 → ℂ)} (hz : AnalyticAt ℂ z p) (hy : z p ∈ D) :
    h5JetEq N p (fun u => b u (z u)) (fun u => c u (z u)) := by
  have hId : AnalyticAt ℂ (fun u => (u,z u)) p := analyticAt_id.prod hz
  refine ek_xt line test ((hb (p,z p) ⟨hp,hy⟩).comp_of_eq hId rfl)
    ((hc (p,z p) ⟨hp,hy⟩).comp_of_eq hId rfl) fun v => ?_
  obtain ⟨Q,hQ,eq⟩ := factor hI hD hp N b c hb hc he v
  have h₁ := hz.comp_of_eq (ek_line p v 0) (by simp)
  have h₂ : AnalyticAt ℂ (fun u : ℂ => (u,z (p + u • v))) 0 :=
    analyticAt_id.prod h₁
  refine ⟨fun u => Q u (z (p + u • v)),
    (hQ (0,z p) ⟨by simpa using hp,hy⟩).comp_of_eq h₂ (by simp),?_⟩
  have h₃ : ∀ᶠ u : ℂ in 𝓝 0, p + u • v ∈ I :=
    (ek_line p v 0).continuousAt.preimage_mem_nhds (hI.mem_nhds (by simpa using hp))
  have h₄ : ∀ᶠ u : ℂ in 𝓝 0, z (p + u • v) ∈ D :=
    h₁.continuousAt.preimage_mem_nhds (hD.mem_nhds (by simpa using hy))
  filter_upwards [h₃,h₄] with u hu hw
  exact eq u hu _ hw

private lemma ek_results {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P]
    (line : T_e_5_joint_taylor_line_test_v5) (test : T_6_jet_trunc_eq_iff_congruent)
    {N : ℕ} {p : P}
    {u v b c A A' B B' l : P → ℂ}
    (hu : AnalyticAt ℂ u p) (hv : AnalyticAt ℂ v p) (hl : AnalyticAt ℂ l p)
    (first : h5JetEq N p A A') (second : h5JetEq N p B B')
    (base : h5JetEq N p b c)
    (eq : ∀ᶠ q in 𝓝 p, u q - b q = l q ^ 6 * A q - B q ∧
      v q - c q = l q ^ 6 * A' q - B' q) :
    h5JetEq N p (fun q => u q - b q) (fun q => v q - c q) ∧
    h5JetEq N p u v := by
  have pass (f g : P → ℂ) (h : h5JetEq N p f g) (a : P) :
      JetCongruent N (fun t : ℂ => f (p + t • a)) (fun t => g (p + t • a)) :=
    (test N _ _ (h.1.comp_of_eq (ek_line p a 0) (by simp))
      (h.2.1.comp_of_eq (ek_line p a 0) (by simp))).mp
      ((line N p f g h.1 h.2.1).mp h a)
  have hd : h5JetEq N p (fun q => u q - b q) (fun q => v q - c q) := by
    refine ek_xt line test (hu.sub base.1) (hv.sub base.2.1) fun a => ?_
    obtain ⟨x,hx,ex⟩ := pass A A' first a
    obtain ⟨y,hy,ey⟩ := pass B B' second a
    have ha := ek_line p a 0
    have hc := hl.comp_of_eq ha (by simp)
    refine ⟨fun t => l (p + t • a)^6 * x t - y t, ((hc.pow _).mul hx).sub hy,?_⟩
    have eg : ∀ᶠ t : ℂ in 𝓝 0, u (p + t • a) - b (p + t • a) =
        l (p + t • a)^6 * A (p + t • a) - B (p + t • a) ∧
        v (p + t • a) - c (p + t • a) =
        l (p + t • a)^6 * A' (p + t • a) - B' (p + t • a) :=
      (show Tendsto (fun t : ℂ => p + t • a) (𝓝 0) (𝓝 p) from by
        simpa using ha.continuousAt.tendsto).eventually eq
    filter_upwards [ex,ey,eg] with t xt yt rt
    simp only [smul_eq_mul] at xt yt ⊢
    rw [rt.1,rt.2]
    linear_combination l (p + t • a)^6 * xt - yt
  refine ⟨hd,ek_xt line test hu hv fun a => ?_⟩
  obtain ⟨x,hx,ex⟩ := pass _ _ hd a
  obtain ⟨y,hy,ey⟩ := pass _ _ base a
  refine ⟨fun t => x t + y t, hx.add hy,?_⟩
  filter_upwards [ex,ey] with t xt yt
  simp only [smul_eq_mul] at xt yt ⊢
  linear_combination xt + yt

private theorem ek_passive
    (family : T_e_5_filtration_families)
    (P : Type) [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (I : Set P) (Λ : P → ℂ) (g : P → MetricField) (ρ : ℝ)
    (E : P → Point → Matrix Index Index ℂ)
    (R₀ r ε : ℝ)
    (U : P → Bool → Set (Fin 3 → ℂ)) (O : P → Bool → Bool → Set (Fin 3 → ℂ))
    (U_in : Bool → Set (Fin 3 → ℂ)) (O_in : Set (Fin 3 → ℂ))
    (φ : P → Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H : P → Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : P → Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)

    (h : IsHoloShortLeafFamily I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ)
    (a : Bool) (q : P) (hq : q ∈ I) (v : P) :
    let L := fun (a : Bool) (u : P) (b : (Fin 3 → ℂ) → ℂ) =>
      e1CoboundaryCochain (g u) (E u) (H u) (Γ u)
        (fun z => e1PenroseInverse (g u) (E u) (φ u) (Γ u)
          (e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) b) z - b z) a
    ∃ d' : ℝ, 0 < d' ∧
      ∀ B : ℂ × ℂ → (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × (Fin 3 → ℂ) => B w.1 w.2)
        (({t : ℂ | q + t • v ∈ I} ×ˢ univ) ×ˢ O_in) →
      ∀ z ∈ e1QuotientBox d' (11/10),
        AnalyticAt ℂ (fun u : ℂ × ℂ => L a (q + u.1 • v) (B u) z) (0,0) := by
  intro L
  obtain ⟨hi,_,hr,hU,ho,hD,hL,hA,hg,hE,hφ,hH,hΓ⟩ := h
  let J := fun (p v : P) => {t : ℂ | p + t • v ∈ I}
  have hop (p v : P) : IsOpen (J p v) :=
    hi.preimage (continuous_iff_continuousAt.mpr fun t => (ek_line p v t).continuousAt)
  let θ : ℂ → P := fun t => q + t • v
  let π : ℂ × ℂ → P := fun u => θ u.1
  let D : Set (ℂ × ℂ) := J q v ×ˢ univ
  have h0 : (0 : ℂ) ∈ J q v := by simpa [J] using hq
  have hd0 : ((0,0) : ℂ × ℂ) ∈ D := ⟨h0,mem_univ _⟩
  have hπ : AnalyticOnNhd ℂ π D := fun u _ =>
    (ek_line q v u.1).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt u)
  have hn : MapsTo π D I := fun _ hq => hq.1
  have h₂ : IsHoloShortLeafFamily D (Λ ∘ π) (g ∘ π) ρ (E ∘ π) R₀ r ε
      (U ∘ π) (O ∘ π) U_in O_in (φ ∘ π) (H ∘ π) (Γ ∘ π) :=
    ⟨(hop q v).prod isOpen_univ,⟨_,hd0⟩,hr,hU,ho,fun t ht => hD (π t) (hn ht),hL,hA,
      fun i j => ek_curve_prod hπ hn (hg i j), fun i j => ek_curve_prod hπ hn (hE i j),
      ek_curve_prod hπ hn hφ, fun a => ek_curve_prod hπ hn (hH a),
      fun a => ek_curve_prod hπ hn (hΓ a)⟩
  have h₂' := (family.2.1 (ℂ × ℂ) D (Λ ∘ π) (g ∘ π) ρ (E ∘ π) R₀ r ε (U ∘ π) (O ∘ π) U_in O_in (φ ∘ π) (H ∘ π) (Γ ∘ π) h₂).2.2.2.2
  obtain ⟨W',_,d',_,_,_,hkw',_,_,_,pd',_,_,_,_,_,spl⟩ := h₂'
    {(0,0)} isCompact_singleton (singleton_subset_iff.mpr hd0)

  refine ⟨d',pd',?_⟩
  intro B hb' x hx
  have hl := (spl B hb').2.1 a ((0,0),x) ⟨hkw' rfl,hx⟩
  have hleft := ek_left hl
  exact hleft

private theorem ek_compatible {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    (line : T_e_5_joint_taylor_line_test_v5)
    (factor : T_e_5_relative_taylor_factor_v5)
    (test : T_6_jet_trunc_eq_iff_congruent)
    (interp : T_e_5_passive_interpolation_v5)
    {I W : Set P} (hi : IsOpen I) (hw : IsOpen W) (hwi : W ⊆ I)
    {d : ℝ} (hd : 0 < d) {O_in : Set (Fin 3 → ℂ)} (ho : IsOpen O_in)
    (O : P → Set (Fin 3 → ℂ)) (hD : ∀ t ∈ I, O_in ⊆ O t)
    (φ : P → (Fin 3 → ℂ) → Fin 3 → ℂ)
    (l : P → (Fin 3 → ℂ) → ℂ)
    (hφ : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => φ q.1 q.2) (I ×ˢ O_in))
    (hl : AnalyticOnNhd ℂ (fun q : P × (Fin 3 → ℂ) => l q.1 q.2) (I ×ˢ O_in))
    (R : Set (Fin 3 → ℂ))
    (range : ∀ p ∈ W, ∀ z ∈ O p, z ∈ e1QuotientBox d (11/10) →
       φ p z ∈ e1QuotientBox d (11/10) → z ∈ R)
    (kp : (P → (Fin 3 → ℂ) → ℂ) → P → (Fin 3 → ℂ) → ℂ)
    (A : Bool → P → ((Fin 3 → ℂ) → ℂ) → (Fin 3 → ℂ) → ℂ)
    (hf : ∀ b : P → (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ O_in) →
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => kp b w.1 w.2) (W ×ˢ R) ∧
      (∀ a, AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => A a w.1 (b w.1) w.2)
        (W ×ˢ e1QuotientBox d (11/10))) ∧
      ∀ u ∈ W, ∀ z ∈ O u, z ∈ e1QuotientBox d (11/10) →
        φ u z ∈ e1QuotientBox d (11/10) →
        kp b u z - b u z = l u z ^ 6 * A true u (b u) (φ u z) - A false u (b u) z)
    (extra : ∀ a, ∀ q ∈ W, ∀ v : P, ∃ d' : ℝ, 0 < d' ∧
      ∀ B : ℂ × ℂ → (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ (fun w : (ℂ × ℂ) × (Fin 3 → ℂ) => B w.1 w.2)
        (({t : ℂ | q + t • v ∈ I} ×ˢ univ) ×ˢ O_in) →
      ∀ z ∈ e1QuotientBox d' (11/10),
        AnalyticAt ℂ (fun u : ℂ × ℂ => A a (q + u.1 • v) (B u) z) (0,0)) :
    ∀ p ∈ W, ∀ (N : ℕ) (b c : P → (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => b w.1 w.2) (I ×ˢ O_in) →
      AnalyticOnNhd ℂ (fun w : P × (Fin 3 → ℂ) => c w.1 w.2) (I ×ˢ O_in) →
      (∀ z ∈ O_in, h5JetEq N p (fun u => b u z) (fun u => c u z)) →
      ∀ z : P → (Fin 3 → ℂ), AnalyticAt ℂ z p → z p ∈ e1QuotientBox d (11/10) →
        (∀ a, h5JetEq N p (fun u => A a u (b u) (z u)) (fun u => A a u (c u) (z u))) ∧
        (z p ∈ O_in → φ p (z p) ∈ e1QuotientBox d (11/10) →
          h5JetEq N p (fun u => kp b u (z u) - b u (z u)) (fun u => kp c u (z u) - c u (z u)) ∧
          h5JetEq N p (fun u => kp b u (z u)) (fun u => kp c u (z u))) := by
  have hopen : IsOpen (e1QuotientBox d (11/10)) := by
    have op (i : Fin 3) (b : ℝ) : IsOpen {z : Fin 3 → ℂ | ‖z i‖ < b} :=
      isOpen_lt (continuous_apply i).norm continuous_const
    exact (op 0 d).inter ((op 1 d).inter (op 2 (11/10)))
  intro p hp N b c hb hc he
  have hpi := hwi hp

  let split := fun (b : P → (Fin 3 → ℂ) → ℂ) a u => A a u (b u)
  have moving (a : Bool) (z : P → (Fin 3 → ℂ)) (han : AnalyticAt ℂ z p)
      (hz : z p ∈ e1QuotientBox d (11/10)) :
      h5JetEq N p (fun u => split b a u (z u)) (fun u => split c a u (z u)) := by
    refine interp (A a) hi hw hwi ho hd (fun r₁ hr₁ => (hf r₁ hr₁).2.1 a)
      (extra a) p hp N b c hb hc he z han hz
  intro z han hz
  refine ⟨fun a => moving a z han hz,?_⟩
  intro hzo hφz
  let f := fun u => φ u (z u)
  have hz' : AnalyticAt ℂ (fun u => (u,z u)) p := analyticAt_id.prod han
  have hfan : AnalyticAt ℂ f p := (hφ (p,z p) ⟨hpi,hzo⟩).comp_of_eq hz' rfl
  have inside := fun {u : P} (hu : u ∈ W) (hw₁ : z u ∈ O_in)
      (hw₂ : z u ∈ e1QuotientBox d (11/10)) (hw₃ : f u ∈ e1QuotientBox d (11/10)) =>
    range u hu (z u) (hD u (hwi hu) hw₁) hw₂ hw₃
  have hzR := inside hp hzo hz hφz
  refine ek_results line test (N := N) (p := p)
    (b := fun t => b t (z t)) (c := fun t => c t (z t))
    (A := fun t => split b true t (f t)) (A' := fun t => split c true t (f t))
    (B := fun t => split b false t (z t)) (B' := fun t => split c false t (z t))
    (u := fun t => kp b t (z t)) (v := fun t => kp c t (z t))
    (l := fun t => l t (z t))
    (((hf b hb).1 (p,z p) ⟨hp,hzR⟩).comp_of_eq hz' rfl)
    (((hf c hc).1 (p,z p) ⟨hp,hzR⟩).comp_of_eq hz' rfl)
    ((hl (p,z p) ⟨hpi,hzo⟩).comp_of_eq hz' rfl)
    (moving true f hfan hφz) (moving false z han hz)
    (ek_move line factor test hi ho hpi (N := N) b c hb hc he (z := z) han hzo) ?_
  filter_upwards [hw.mem_nhds hp,han.continuousAt.preimage_mem_nhds (ho.mem_nhds hzo),
    han.continuousAt.preimage_mem_nhds (hopen.mem_nhds hz),
    hfan.continuousAt.preimage_mem_nhds (hopen.mem_nhds hφz)] with t ht ho' hz₁ hz₂
  have hzO := hD t (hwi ht) ho'
  exact ⟨(hf b hb).2.2 t ht _ hzO hz₁ hz₂, (hf c hc).2.2 t ht _ hzO hz₁ hz₂⟩

set_option maxHeartbeats 1350000 in
theorem S_e_5_inverse_defect_jets_v5_v1
    (line : T_e_5_joint_taylor_line_test_v5)
    (factor : T_e_5_relative_taylor_factor_v5)
    (family : T_e_5_filtration_families)
    (test : T_6_jet_trunc_eq_iff_congruent)
    (interp : T_e_5_passive_interpolation_v5) :
    T_e_5_inverse_defect_jets_v5 := by
  intro P _ _ _ I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h kp ret split admissible K hk hki
  have hh := family.2.1 P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h
  obtain ⟨W,R,d,C,C',hw,hkw,hwi,hR,hri,hd,hde,_,_,box,range,hf⟩ := hh.2.2.2.2 K hk hki
  have hi := h.1
  have ho := h.2.2.2.2.1
  have hD := h.2.2.2.2.2.1
  have hφ := h.2.2.2.2.2.2.2.2.2.2.1
  let A := fun (a : Bool) (u : P) (b : (Fin 3 → ℂ) → ℂ) =>
    e1CoboundaryCochain (g u) (E u) (H u) (Γ u)
      (fun z => e1PenroseInverse (g u) (E u) (φ u) (Γ u)
        (e1CurvedContour2Chart (g u) (E u) (H u) (Γ u) b) z - b z) a
  refine ⟨W,d,hw,hkw,hwi,hd,hde,box,fun b hb => ⟨(hf b hb).2.1,(hf b hb).2.2.1⟩,?_⟩

  exact ek_compatible line factor test interp hi hw hwi hd ho
    (fun t => O t false true) (fun u hu => (hD u hu).2.2.2.2.1)
    (fun u => φ u false true) (fun u => e1QuotientLineTrans (g u) (E u) (φ u) (Γ u))
    hφ hh.1.2 R range kp A
    (fun b hb => ⟨(hf b hb).1,(hf b hb).2.1,(hf b hb).2.2.1⟩)
    (fun a q hqw v => ek_passive family P I Λ g ρ E R₀ r ε U O U_in O_in φ H Γ h a q (hwi hqw) v)

end ProjectiveTwistorEinsteinGerms.Cards
end
