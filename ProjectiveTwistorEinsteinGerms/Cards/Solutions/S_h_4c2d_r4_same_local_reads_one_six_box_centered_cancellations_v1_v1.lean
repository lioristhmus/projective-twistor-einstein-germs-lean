module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_same_h2_open_quantizer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_enriched_pair_native_uncenter_family_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- One chosen H.2 pair on the prescribed native reference: both
sheaf maps and restricted joint family actions belong to this same choice. -/
private def dotR4ExactCenteredPacket
    {k : ℕ} {Z : Type} (Ω : Set (H1PassiveParameterV1 k))
    {G Us Ut : Set (H1PassiveParameterV1 k × P9Pt)}
    {refPoint sPoint tPoint : H1PassiveParameterV1 k → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G refPoint Us sPoint)
    (T : H4S3OriginalReadOnRelativeOpenV1 G refPoint Ut tPoint)
    (p₀ : H1PassiveParameterV1 k) (y₀ y₁ : P9Pt) : Prop :=
    let E := H1PassiveParameterV1 k
    let F := fun p x => T.fromRef p (S.toRef p x)
    let B := fun p y => S.fromRef p (T.toRef p y)
    let c := fun p x => S.toFactor p x / T.toFactor p (F p x)
    let a₀ : H2ContactPt := p9ToH2Pt y₀
    let a₀Inv : H2ContactPt :=
      (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
    let Phi := fun μ x => p9ToH2Pt (F μ (h2ToP9Pt (h2ContactTrans a₀ x)))
    let PhiInv := fun μ z => h2ContactTrans a₀Inv (p9ToH2Pt (B μ (h2ToP9Pt z)))
    let cH := fun μ x => c μ (h2ToP9Pt (h2ContactTrans a₀ x))
    ∃ (Ωpre : Set E) (r0 : ℝ),
      IsOpen Ωpre ∧ p₀ ∈ Ωpre ∧ Ωpre ⊆ Ω ∧ 0 < r0 ∧
      Phi p₀ 0 = p9ToH2Pt y₁ ∧
        ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
          IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ωpre ∧
          0 < r_rev ∧ r_rev ≤ r_src ∧ r_src ≤ r0 ∧
          0 < r_inv ∧ r_inv ≤ r_tgt ∧ r_tgt ≤ r0 ∧
          let U_src := h2ConicTube (Phi p₀ 0) r_src
          let U_tgt := h2ConicTube 0 r_tgt
          let U_rev := h2ConicTube (Phi p₀ 0) r_rev
          let U_inv := h2ConicTube 0 r_inv
          let Φ_sym : E → F1PhasePt → F1PhasePt := fun μ =>
            f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y))) (fun y => cH μ (p9ToH2Pt y))
          let ΦInv_sym : E → F1PhasePt → F1PhasePt := fun μ =>
            f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y))) (fun y => (cH μ (PhiInv μ (p9ToH2Pt y)))⁻¹)
          (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
          (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
          (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
          (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (k μ) (Φ_sym μ)) ∧
          (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ)) ∧
          (∀ μ ∈ Ω', ∀ V_src V_tgt V_rev : Set F1PhasePt,
            IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
            Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
            ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv μ (k μ P)) P) ∧
          (∀ μ ∈ Ω', ∀ V_tgt V_rev V_inv : Set F1PhasePt,
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
            IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
            Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
            ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (k μ (kInv μ P)) P) ∧
          (∀ (Ωs : Set E) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
            IsOpen Ωs → Ωs ⊆ Ω' →
            IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            (∀ μ ∈ Ωs, Set.MapsTo (Φ_sym μ) V_tgt V_src) →
            h2FamilyIsAnalytic m Ωs V_src P →
            h2FamilyIsAnalytic m Ωs V_tgt (fun μ => k μ (P μ))) ∧
          (∀ (Ωs : Set E) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
            IsOpen Ωs → Ωs ⊆ Ω' →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
            (∀ μ ∈ Ωs, Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
            h2FamilyIsAnalytic m Ωs V_tgt P →
            h2FamilyIsAnalytic m Ωs V_rev (fun μ => kInv μ (P μ)))

-- The coordinate-only setup of S_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1_v1.
-- This code mentions no atlas and is reused before applying H.2 itself.
private lemma mix58_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma mix58_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  exact Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma mix58_p9ToH2_cle :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt, (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) :=
  ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := p9ToH2Pt, invFun := h2ToP9Pt,
      left_inv := mix58_h2ToP9_p9ToH2, right_inv := mix58_p9ToH2_h2ToP9,
      map_add' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)),
      map_smul' := fun _ _ => Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)) },
   fun _ => rfl, fun _ => rfl⟩

private lemma mix58_p9ToH2_analyticAt (y : P9Pt) : AnalyticAt ℂ p9ToH2Pt y := by
  obtain ⟨L, hL, _⟩ := mix58_p9ToH2_cle
  simpa only [show (L : P9Pt → H2ContactPt) = p9ToH2Pt from funext hL] using L.analyticAt y

private lemma mix58_h2ToP9_analyticAt (x : H2ContactPt) : AnalyticAt ℂ h2ToP9Pt x := by
  obtain ⟨L, _, hLsymm⟩ := mix58_p9ToH2_cle
  simpa only [show (L.symm : H2ContactPt → P9Pt) = h2ToP9Pt from funext hLsymm] using L.symm.analyticAt x

private lemma mix58_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]; simp only [max_assoc]; congr 1; ac_rfl

private lemma mix58_dist_eq_h2Norm (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  obtain ⟨L, hL, _⟩ := mix58_p9ToH2_cle
  rw [dist_eq_norm, ← mix58_norm_p9ToH2, ← hL, map_sub, hL, hL]

private lemma mix58_h2Alpha_eq_p81 (x v : H2ContactPt) :
    h2Alpha x v = p81ContactForm (h2ToP9Pt x) (h2ToP9Pt v) := by
  simp [h2Alpha, p81ContactForm, h2ToP9Pt]

private lemma mix58_h2ContactTrans_cont (a : H2ContactPt) : Continuous (h2ContactTrans a) := by
  unfold h2ContactTrans
  exact Continuous.prodMk (by fun_prop)
    (Continuous.prodMk (continuous_pi fun i => by fun_prop) (continuous_pi fun i => by fun_prop))

private lemma mix58_shifted_quant_setup (hH2 : T_h_2_contact_factor_v1)
    {k : ℕ} (Ω_μ : Set (H1PassiveParameterV1 k)) (μ₀ : H1PassiveParameterV1 k)
    (y₀' : P9Pt) (r₀ : ℝ)
    (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt) (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (hΩ : IsOpen Ω_μ) (hμ₀ : μ₀ ∈ Ω_μ) (hr₀ : 0 < r₀)
    (hΦ : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hΦInv : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => ΦInv p.1 p.2)
      (Ω_μ ×ˢ Metric.ball (Φ μ₀ y₀') r₀))
    (hc : AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2) (Ω_μ ×ˢ Metric.ball y₀' r₀))
    (hc₀ : c μ₀ y₀' ≠ 0)
    (hContact : ∀ μ ∈ Ω_μ, ∀ y ∈ Metric.ball y₀' r₀, ∀ v : P9Pt,
      p81ContactForm (Φ μ y) (fderiv ℂ (Φ μ) y v) = c μ y * p81ContactForm y v)
    (hInvL : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), ΦInv p.1 (Φ p.1 p.2) = p.2)
    (hInvR : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'), Φ p.1 (ΦInv p.1 p.2) = p.2) :
    let a₀ : H2ContactPt := p9ToH2Pt y₀'
    let a₀Inv : H2ContactPt :=
      (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
    let Phi_s : H1PassiveParameterV1 k → H2ContactPt → H2ContactPt :=
      fun μ x => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ x)))
    let PhiInv_s : H1PassiveParameterV1 k → H2ContactPt → H2ContactPt :=
      fun μ z => h2ContactTrans a₀Inv (p9ToH2Pt (ΦInv μ (h2ToP9Pt z)))
    let c_s : H1PassiveParameterV1 k → H2ContactPt → ℂ := fun μ x => c μ (h2ToP9Pt (h2ContactTrans a₀ x))
    ∃ (Ω_pre : Set (H1PassiveParameterV1 k)) (r_s : ℝ),
      IsOpen Ω_pre ∧ μ₀ ∈ Ω_pre ∧ Ω_pre ⊆ Ω_μ ∧ 0 < r_s ∧ r_s ≤ r₀ ∧
      (∀ μ ∈ Ω_pre, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_s,
        let y := h2ToP9Pt (h2ContactTrans a₀ x)
        y ∈ Metric.ball y₀' r₀ ∧ ΦInv μ (Φ μ y) = y ∧ c μ y ≠ 0) ∧
      (∀ μ ∈ Ω_pre, ∀ z ∈ Metric.ball (Φ μ₀ y₀') r_s,
        Φ μ (ΦInv μ z) = z ∧ c μ (ΦInv μ z) ≠ 0) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × H2ContactPt => Phi_s p.1 p.2)
        (Ω_pre ×ˢ Metric.ball (0 : H2ContactPt) r_s) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × H2ContactPt => PhiInv_s p.1 p.2)
        (Ω_pre ×ˢ Metric.ball (Phi_s μ₀ 0) r_s) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × H2ContactPt => c_s p.1 p.2)
        (Ω_pre ×ˢ Metric.ball (0 : H2ContactPt) r_s) ∧
      (∀ μ ∈ Ω_pre, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_s, ∀ v : H2ContactPt,
        h2Alpha (Phi_s μ x) (fderiv ℂ (Phi_s μ) x v) = c_s μ x * h2Alpha x v) ∧
      (∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 (μ₀, (0 : H2ContactPt)),
        PhiInv_s p.1 (Phi_s p.1 p.2) = p.2) ∧
      (∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 (μ₀, Phi_s μ₀ 0),
        Phi_s p.1 (PhiInv_s p.1 p.2) = p.2) := by
  obtain ⟨L, hL, hLsymm⟩ := mix58_p9ToH2_cle
  let a₀ : H2ContactPt := p9ToH2Pt y₀'
  let a₀Inv : H2ContactPt :=
    (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
  have hT := hH2.1 a₀
  have hTa0 : h2ContactTrans a₀ 0 = a₀ := hT.1
  have hT_invL : ∀ x, h2ContactTrans a₀Inv (h2ContactTrans a₀ x) = x := fun x => (hT.2.1 x).1
  have hT_invR : ∀ x, h2ContactTrans a₀ (h2ContactTrans a₀Inv x) = x := fun x => (hT.2.1 x).2
  have hTa_cont : Continuous (h2ContactTrans a₀) := mix58_h2ContactTrans_cont a₀
  have hc_ev : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), c p.1 p.2 ≠ 0 :=
    (hc (μ₀, y₀') ⟨hμ₀, Metric.mem_ball_self hr₀⟩).continuousAt.eventually (isOpen_ne.mem_nhds hc₀)
  have hLsymm_cont : Continuous h2ToP9Pt := by
    simpa only [show (L.symm : H2ContactPt → P9Pt) = h2ToP9Pt from funext hLsymm] using L.symm.continuous
  have hEvL : ∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 (μ₀, (0 : H2ContactPt)),
      let y := h2ToP9Pt (h2ContactTrans a₀ p.2)
      y ∈ Metric.ball y₀' r₀ ∧ ΦInv p.1 (Φ p.1 y) = y ∧ c p.1 y ≠ 0 := by
    have hAt : (μ₀, h2ToP9Pt (h2ContactTrans a₀ 0)) = (μ₀, y₀') := by simp [hTa0, a₀, mix58_h2ToP9_p9ToH2]
    have hC2 : ContinuousAt (fun p : H1PassiveParameterV1 k × H2ContactPt =>
        h2ToP9Pt (h2ContactTrans a₀ p.2)) (μ₀, 0) :=
      (hLsymm_cont.comp hTa_cont).continuousAt.comp continuousAt_snd
    have hC : ContinuousAt (fun p : H1PassiveParameterV1 k × H2ContactPt =>
        (p.1, h2ToP9Pt (h2ContactTrans a₀ p.2))) (μ₀, 0) :=
      continuousAt_fst.prodMk hC2
    have hBall0 : Metric.ball y₀' r₀ ∈ 𝓝 (h2ToP9Pt (h2ContactTrans a₀ 0)) :=
      Metric.isOpen_ball.mem_nhds (by simpa [hTa0, a₀, mix58_h2ToP9_p9ToH2] using Metric.mem_ball_self (x := y₀') hr₀)
    filter_upwards [hC2.eventually hBall0, hC.eventually (hAt ▸ hInvL), hC.eventually (hAt ▸ hc_ev)] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hEvR : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'),
      Φ p.1 (ΦInv p.1 p.2) = p.2 ∧ c p.1 (ΦInv p.1 p.2) ≠ 0 := by
    have hAt : ΦInv μ₀ (Φ μ₀ y₀') = y₀' := hInvL.self_of_nhds
    have hC : ContinuousAt (fun p : H1PassiveParameterV1 k × P9Pt => (p.1, ΦInv p.1 p.2)) (μ₀, Φ μ₀ y₀') :=
      continuousAt_fst.prodMk (hΦInv (μ₀, Φ μ₀ y₀') ⟨hμ₀, Metric.mem_ball_self hr₀⟩).continuousAt
    filter_upwards [hInvR, hC.eventually (by simpa [hAt] using hc_ev)] with p h1 h2 using ⟨h1, h2⟩
  have hEvL' : ∀ᶠ p : H1PassiveParameterV1 k × H2ContactPt in 𝓝 μ₀ ×ˢ 𝓝 (0 : H2ContactPt),
      let y := h2ToP9Pt (h2ContactTrans a₀ p.2)
      y ∈ Metric.ball y₀' r₀ ∧ ΦInv p.1 (Φ p.1 y) = y ∧ c p.1 y ≠ 0 := by rwa [← nhds_prod_eq]
  have hEvR' : ∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 μ₀ ×ˢ 𝓝 (Φ μ₀ y₀'),
      Φ p.1 (ΦInv p.1 p.2) = p.2 ∧ c p.1 (ΦInv p.1 p.2) ≠ 0 := by rwa [← nhds_prod_eq]
  obtain ⟨P1, hP1, Q1, hQ1, hPQ1⟩ := Filter.eventually_prod_iff.mp hEvL'
  obtain ⟨P2, hP2, Q2, hQ2, hPQ2⟩ := Filter.eventually_prod_iff.mp hEvR'
  obtain ⟨r1, hr1, hB1⟩ := Metric.mem_nhds_iff.mp hQ1
  obtain ⟨r2, hr2, hB2⟩ := Metric.mem_nhds_iff.mp hQ2
  let Ω_pre : Set (H1PassiveParameterV1 k) := Ω_μ ∩ interior {μ | P1 μ} ∩ interior {μ | P2 μ}
  have hΩ_pre_o : IsOpen Ω_pre := (hΩ.inter isOpen_interior).inter isOpen_interior
  have hμ₀_pre : μ₀ ∈ Ω_pre := ⟨⟨hμ₀, mem_interior_iff_mem_nhds.mpr hP1⟩, mem_interior_iff_mem_nhds.mpr hP2⟩
  have hΩ_pre_sub : Ω_pre ⊆ Ω_μ := fun _ h => h.1.1
  let r_s : ℝ := min r₀ (min r1 r2)
  have hr_s : 0 < r_s := lt_min hr₀ (lt_min hr1 hr2)
  have hr_s_le : r_s ≤ r₀ := min_le_left _ _
  have hPreL : ∀ μ ∈ Ω_pre, ∀ x ∈ Metric.ball (0 : H2ContactPt) r_s,
      let y := h2ToP9Pt (h2ContactTrans a₀ x)
      y ∈ Metric.ball y₀' r₀ ∧ ΦInv μ (Φ μ y) = y ∧ c μ y ≠ 0 := fun μ hμ x hx =>
    hPQ1 (interior_subset hμ.1.2) (hB1 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx))
  have hPreR : ∀ μ ∈ Ω_pre, ∀ z ∈ Metric.ball (Φ μ₀ y₀') r_s,
      Φ μ (ΦInv μ z) = z ∧ c μ (ΦInv μ z) ≠ 0 := fun μ hμ z hz =>
    hPQ2 (interior_subset hμ.2) (hB2 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz))
  have hAn_Ta : ∀ x : H2ContactPt, AnalyticAt ℂ (h2ContactTrans a₀) x := hT.2.2.1
  have hAn_TaInv : ∀ x : H2ContactPt, AnalyticAt ℂ (h2ContactTrans a₀Inv) x := (hH2.1 a₀Inv).2.2.1
  refine ⟨Ω_pre, r_s, hΩ_pre_o, hμ₀_pre, hΩ_pre_sub, hr_s, hr_s_le, hPreL, hPreR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hT2 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) p :=
      (hAn_Ta p.2).comp (f := Prod.snd) analyticAt_snd
    have hP9 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ToP9Pt (h2ContactTrans a₀ z.2)) p :=
      (mix58_h2ToP9_analyticAt (h2ContactTrans a₀ p.2)).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) hT2
    have hG : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) p := analyticAt_fst.prod hP9
    have hMid : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        Φ z.1 (h2ToP9Pt (h2ContactTrans a₀ z.2))) p :=
      (hΦ (p.1, h2ToP9Pt (h2ContactTrans a₀ p.2)) ⟨hΩ_pre_sub hp.1, (hPreL p.1 hp.1 p.2 hp.2).1⟩).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) hG
    exact (mix58_p9ToH2_analyticAt (Φ p.1 (h2ToP9Pt (h2ContactTrans a₀ p.2)))).comp
      (f := fun z : H1PassiveParameterV1 k × H2ContactPt => Φ z.1 (h2ToP9Pt (h2ContactTrans a₀ z.2))) hMid
  · intro p hp
    have hmem : h2ToP9Pt p.2 ∈ Metric.ball (Φ μ₀ y₀') r₀ := by
      rw [Metric.mem_ball, mix58_dist_eq_h2Norm, mix58_p9ToH2_h2ToP9]
      have h2 : ‖p.2 - p9ToH2Pt (Φ μ₀ y₀')‖ < r_s := by
        simpa [hTa0, a₀, mix58_h2ToP9_p9ToH2, Metric.mem_ball, dist_eq_norm] using hp.2
      exact lt_of_lt_of_le h2 hr_s_le
    have hP9 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ToP9Pt z.2) p :=
      (mix58_h2ToP9_analyticAt p.2).comp (f := Prod.snd) analyticAt_snd
    have hG : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt z.2)) p :=
      analyticAt_fst.prod hP9
    have hΦI : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => ΦInv z.1 (h2ToP9Pt z.2)) p :=
      (hΦInv (p.1, h2ToP9Pt p.2) ⟨hΩ_pre_sub hp.1, hmem⟩).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt z.2)) hG
    have hH2m : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        p9ToH2Pt (ΦInv z.1 (h2ToP9Pt z.2))) p :=
      (mix58_p9ToH2_analyticAt (ΦInv p.1 (h2ToP9Pt p.2))).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => ΦInv z.1 (h2ToP9Pt z.2)) hΦI
    exact (hAn_TaInv (p9ToH2Pt (ΦInv p.1 (h2ToP9Pt p.2)))).comp
      (f := fun z : H1PassiveParameterV1 k × H2ContactPt => p9ToH2Pt (ΦInv z.1 (h2ToP9Pt z.2))) hH2m
  · intro p hp
    have hT2 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) p :=
      (hAn_Ta p.2).comp (f := Prod.snd) analyticAt_snd
    have hP9 : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt => h2ToP9Pt (h2ContactTrans a₀ z.2)) p :=
      (mix58_h2ToP9_analyticAt (h2ContactTrans a₀ p.2)).comp
        (f := fun z : H1PassiveParameterV1 k × H2ContactPt => h2ContactTrans a₀ z.2) hT2
    have hG : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × H2ContactPt =>
        (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) p := analyticAt_fst.prod hP9
    exact (hc (p.1, h2ToP9Pt (h2ContactTrans a₀ p.2)) ⟨hΩ_pre_sub hp.1, (hPreL p.1 hp.1 p.2 hp.2).1⟩).comp
      (f := fun z : H1PassiveParameterV1 k × H2ContactPt => (z.1, h2ToP9Pt (h2ContactTrans a₀ z.2))) hG
  · intro μ hμ x hx v
    have hM := (hPreL μ hμ x hx).1
    have hdΦ : DifferentiableAt ℂ (Φ μ) (h2ToP9Pt (h2ContactTrans a₀ x)) :=
      ((hΦ (μ, h2ToP9Pt (h2ContactTrans a₀ x)) ⟨hΩ_pre_sub hμ, hM⟩).comp
        (f := fun z : P9Pt => (μ, z)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hdT : DifferentiableAt ℂ (h2ContactTrans a₀) x := (hAn_Ta x).differentiableAt
    have hcomp : (fun z : H2ContactPt => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ z)))) =
        (L : P9Pt → H2ContactPt) ∘ (Φ μ) ∘ (L.symm : H2ContactPt → P9Pt) ∘
        (h2ContactTrans a₀) := by funext z; simp [hL, hLsymm]
    change h2Alpha ((fun z : H2ContactPt => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ z)))) x)
      (fderiv ℂ (fun z : H2ContactPt => p9ToH2Pt (Φ μ (h2ToP9Pt (h2ContactTrans a₀ z)))) x v) = _
    rw [hcomp]
    have hdΦ' : DifferentiableAt ℂ (Φ μ) (((L.symm : H2ContactPt → P9Pt) ∘ h2ContactTrans a₀) x) := by
      simpa [Function.comp_apply, hLsymm] using hdΦ
    have hda := L.symm.differentiableAt.comp x hdT
    have hdb := hdΦ'.comp x hda
    rw [fderiv_comp x L.differentiableAt hdb, fderiv_comp x hdΦ' hda,
      fderiv_comp x L.symm.differentiableAt hdT, L.fderiv, L.symm.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL, hLsymm,
      mix58_h2Alpha_eq_p81, Function.comp_apply, mix58_h2ToP9_p9ToH2]
    rw [hContact μ (hΩ_pre_sub hμ) _ hM _, ← mix58_h2Alpha_eq_p81, hT.2.2.2.1 x v, mix58_h2Alpha_eq_p81]
  · filter_upwards [(hΩ_pre_o.prod Metric.isOpen_ball).mem_nhds ⟨hμ₀_pre, Metric.mem_ball_self hr_s⟩] with p hp
    change h2ContactTrans a₀Inv (p9ToH2Pt (ΦInv p.1 (h2ToP9Pt (p9ToH2Pt (Φ p.1 (h2ToP9Pt (h2ContactTrans a₀ p.2))))))) = p.2
    rw [mix58_h2ToP9_p9ToH2, (hPreL p.1 hp.1 p.2 hp.2).2.1, mix58_p9ToH2_h2ToP9, hT_invL]
  · filter_upwards [(hΩ_pre_o.prod Metric.isOpen_ball).mem_nhds ⟨hμ₀_pre, Metric.mem_ball_self hr_s⟩] with p hp
    have hmem : h2ToP9Pt p.2 ∈ Metric.ball (Φ μ₀ y₀') r_s := by
      rw [Metric.mem_ball, mix58_dist_eq_h2Norm, mix58_p9ToH2_h2ToP9]
      simpa [hTa0, a₀, mix58_h2ToP9_p9ToH2, Metric.mem_ball, dist_eq_norm] using hp.2
    change p9ToH2Pt (Φ p.1 (h2ToP9Pt (h2ContactTrans a₀ (h2ContactTrans a₀Inv (p9ToH2Pt (ΦInv p.1 (h2ToP9Pt p.2))))))) = p.2
    rw [hT_invR, mix58_h2ToP9_p9ToH2, (hPreR p.1 hp.1 _ hmem).1, mix58_p9ToH2_h2ToP9]


private lemma mix58_f1ContactSymplect_homog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem mix58_relative_fibreD_equal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E × P9Pt → P9Pt) (u : E × P9Pt) (hf : DifferentiableAt ℂ f u) (e : P9Pt) :
    fderiv ℂ (fun y : P9Pt => f (u.1, y)) u.2 e = fderiv ℂ f u (0, e) := by
  let L : P9Pt →L[ℂ] E × P9Pt := (0 : P9Pt →L[ℂ] E).prod (ContinuousLinearMap.id ℂ P9Pt)
  have hL : HasFDerivAt (fun y : P9Pt => (u.1, y)) L u.2 :=
    (hasFDerivAt_const u.1 u.2).prodMk (hasFDerivAt_id u.2)
  exact congrArg (fun A : P9Pt →L[ℂ] P9Pt => A e) (hf.hasFDerivAt.comp u.2 hL).fderiv

private theorem mix58_relative_multiplier_analytic {P Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    {G U : Set (P × P9Pt)} {refPoint point : P → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G refPoint U point) (hU : IsOpen U) :
    AnalyticOnNhd ℂ (fun z : P × P9Pt => S.toFactor z.1 z.2) U := by
  let e : P9Pt := Pi.single 0 1
  let f := fun z : P × P9Pt => S.toRef z.1 z.2
  let J := fun z : P × P9Pt => fderiv ℂ f z (0,e)
  intro z hz
  have hf : AnalyticAt ℂ f z := S.to_an z hz
  have hJ : AnalyticAt ℂ J z :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0 : P),e)).analyticAt _).comp hf.fderiv
  have hφ (i : Fin 5) := ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt _).comp hf
  have hJp (i : Fin 5) := ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt _).comp hJ
  have hPoly : AnalyticAt ℂ (fun v => p81ContactForm (f v) (J v)) z :=
    ((hJp 0).add ((hφ 2).mul (hJp 1))).add ((hφ 3).mul (hJp 4))
  refine hPoly.congr ?_
  filter_upwards [hU.mem_nhds hz] with w hw
  have hl := (S.to_contact w hw).2 e
  rw [mix58_relative_fibreD_equal f w (S.to_an w hw).differentiableAt e] at hl
  change p81ContactForm (f w) (J w) = S.toFactor w.1 w.2
  simpa [e,p81ContactForm] using hl

private theorem mix58_identity_from_relative_reads {P Z : Type}
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (G Us Ut : Set (P × P9Pt)) (refPoint sPoint tPoint : P → P9Pt → Z)
    (S : H4S3OriginalReadOnRelativeOpenV1 G refPoint Us sPoint)
    (T : H4S3OriginalReadOnRelativeOpenV1 G refPoint Ut tPoint)
    (hUs : IsOpen Us) (hUt : IsOpen Ut) :
    let F := fun p x => T.fromRef p (S.toRef p x)
    let B := fun p y => S.fromRef p (T.toRef p y)
    let c := fun p x => S.toFactor p x / T.toFactor p (F p x)
    AnalyticOnNhd ℂ (fun z : P × P9Pt => F z.1 z.2) Us ∧
    AnalyticOnNhd ℂ (fun z : P × P9Pt => B z.1 z.2) Ut ∧
    AnalyticOnNhd ℂ (fun z : P × P9Pt => c z.1 z.2) Us ∧
    (∀ z ∈ Us, (z.1,F z.1 z.2) ∈ Ut ∧ B z.1 (F z.1 z.2) = z.2 ∧
      tPoint z.1 (F z.1 z.2) = sPoint z.1 z.2 ∧ c z.1 z.2 ≠ 0 ∧
      ∀ v : P9Pt,
        p81ContactForm (F z.1 z.2) (fderiv ℂ (F z.1) z.2 v) = c z.1 z.2 * p81ContactForm z.2 v) ∧
    ∀ z ∈ Ut, (z.1,B z.1 z.2) ∈ Us ∧ F z.1 (B z.1 z.2) = z.2 ∧
      sPoint z.1 (B z.1 z.2) = tPoint z.1 z.2 := by
  intro F B c
  have hF : AnalyticOnNhd ℂ (fun z : P × P9Pt => F z.1 z.2) Us := by
    intro z hz
    have hpass : AnalyticAt ℂ (fun u : P × P9Pt => (u.1, S.toRef u.1 u.2)) z :=
      analyticAt_fst.prod (S.to_an z hz)
    exact AnalyticAt.comp_of_eq (f := fun u : P × P9Pt => (u.1, S.toRef u.1 u.2))
      (T.from_an (z.1, S.toRef z.1 z.2) (S.to_mem z hz)) hpass rfl
  refine ⟨hF,?_,?_,?_,?_⟩
  · intro z hz
    have hpass : AnalyticAt ℂ (fun u : P × P9Pt => (u.1, T.toRef u.1 u.2)) z :=
      analyticAt_fst.prod (T.to_an z hz)
    exact AnalyticAt.comp_of_eq (f := fun u : P × P9Pt => (u.1, T.toRef u.1 u.2))
      (S.from_an (z.1, T.toRef z.1 z.2) (T.to_mem z hz)) hpass rfl
  · intro z hz
    have hm := T.from_mem _ (S.to_mem z hz)
    have hpass : AnalyticAt ℂ (fun u : P × P9Pt => (u.1, F u.1 u.2)) z :=
      analyticAt_fst.prod (hF z hz)
    have hDenom : AnalyticAt ℂ (fun u : P × P9Pt => T.toFactor u.1 (F u.1 u.2)) z :=
      AnalyticAt.comp_of_eq (f := fun u : P × P9Pt => (u.1, F u.1 u.2))
        (mix58_relative_multiplier_analytic T hUt (z.1,F z.1 z.2) hm) hpass rfl
    exact (mix58_relative_multiplier_analytic S hUs z hz).div hDenom (T.to_contact _ hm).1
  · rintro ⟨p,x⟩ hx
    have h := S.to_mem (p,x) hx
    have hm := T.from_mem _ h
    have he : T.toRef p (F p x) = S.toRef p x := T.right_inv _ h
    refine ⟨hm,?_,?_,div_ne_zero (S.to_contact _ hx).1 (T.to_contact _ hm).1,?_⟩
    · change S.fromRef p (T.toRef p (F p x)) = x
      rw [he]; exact S.left_inv _ hx
    · rw [T.same_point (p,F p x) hm, he]
      exact (S.same_point (p,x) hx).symm
    · intro v
      have hf : AnalyticAt ℂ (F p) x :=
        (hF (p,x) hx).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have ht : AnalyticAt ℂ (T.toRef p) (F p x) :=
        (T.to_an (p,F p x) hm).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
      have hslice : IsOpen {y : P9Pt | (p,y) ∈ Us} :=
        hUs.preimage (continuous_const.prodMk continuous_id)
      have heq : T.toRef p ∘ F p =ᶠ[𝓝 x] S.toRef p :=
        Filter.eventually_of_mem (hslice.mem_nhds hx)
          (fun y hy => T.right_inv _ (S.to_mem (p,y) hy))
      have hd := ht.differentiableAt.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt
      have hd' : fderiv ℂ (T.toRef p) (F p x) (fderiv ℂ (F p) x v) =
          fderiv ℂ (S.toRef p) x v := by
        change ((fderiv ℂ (T.toRef p) (F p x)).comp (fderiv ℂ (F p) x)) v = _
        rw [← hd.fderiv, heq.fderiv_eq]
      have hlaw := (T.to_contact (p,F p x) hm).2 (fderiv ℂ (F p) x v)
      rw [hd', he, (S.to_contact (p,x) hx).2] at hlaw
      change _ = (S.toFactor p x / T.toFactor p (F p x)) * _
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff (T.to_contact _ hm).1).2 ((mul_comm _ _).trans hlaw.symm)
  · rintro ⟨p,y⟩ hy
    have h := T.to_mem (p,y) hy
    have hm := S.from_mem _ h
    have he : S.toRef p (B p y) = T.toRef p y := S.right_inv _ h
    refine ⟨hm,?_,?_⟩
    · change T.fromRef p (S.toRef p (B p y)) = y
      rw [he]; exact T.left_inv _ hy
    · rw [S.same_point (p,B p y) hm, he]
      exact (T.same_point (p,y) hy).symm

/-- Enriched first selection from the two original assigned native reads.
Only the selected centers and exact phase actions from their actual
relative identity are used; keep sheaf locality and family restrictions. -/
private theorem actualNativeMixedSheafCenteredPair (hH2 : T_h_2_contact_factor_v1)
    (hQuant : T_h_4c2d_actual_same_h2_open_quantizer_v1) :
  ∀ {k : ℕ} {Z : Type},
    let E := H1PassiveParameterV1 k
    ∀ (Ω : Set E) (G Us Ut : Set (E × P9Pt)) (p₀ : E) (y₀ y₁ : P9Pt)
      (refPoint sPoint tPoint : E → P9Pt → Z)
      (S : H4S3OriginalReadOnRelativeOpenV1 G refPoint Us sPoint)
      (T : H4S3OriginalReadOnRelativeOpenV1 G refPoint Ut tPoint),
    let F := fun p x => T.fromRef p (S.toRef p x)
    let B := fun p y => S.fromRef p (T.toRef p y)
    let c := fun p x => S.toFactor p x / T.toFactor p (F p x)
    let a₀ : H2ContactPt := p9ToH2Pt y₀
    let a₀Inv : H2ContactPt :=
      (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
    let Phi := fun μ x => p9ToH2Pt (F μ (h2ToP9Pt (h2ContactTrans a₀ x)))
    let PhiInv := fun μ z => h2ContactTrans a₀Inv (p9ToH2Pt (B μ (h2ToP9Pt z)))
    let cH := fun μ x => c μ (h2ToP9Pt (h2ContactTrans a₀ x))
    IsOpen Ω → p₀ ∈ Ω → IsOpen Us → IsOpen Ut → (p₀,y₀) ∈ Us → F p₀ y₀ = y₁ →
    ∃ (Ωpre : Set E) (r0 : ℝ),
      IsOpen Ωpre ∧ p₀ ∈ Ωpre ∧ Ωpre ⊆ Ω ∧ 0 < r0 ∧
      Phi p₀ 0 = p9ToH2Pt y₁ ∧
        ∃ (Ω' : Set E) (r_src r_tgt r_rev r_inv : ℝ) (k kInv : E → F1ZSym → F1ZSym),
          IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ωpre ∧
          0 < r_rev ∧ r_rev ≤ r_src ∧ r_src ≤ r0 ∧
          0 < r_inv ∧ r_inv ≤ r_tgt ∧ r_tgt ≤ r0 ∧
          let U_src := h2ConicTube (Phi p₀ 0) r_src
          let U_tgt := h2ConicTube 0 r_tgt
          let U_rev := h2ConicTube (Phi p₀ 0) r_rev
          let U_inv := h2ConicTube 0 r_inv
          let Φ_sym : E → F1PhasePt → F1PhasePt := fun μ =>
            f1ContactSymplect (fun y => h2ToP9Pt (Phi μ (p9ToH2Pt y))) (fun y => cH μ (p9ToH2Pt y))
          let ΦInv_sym : E → F1PhasePt → F1PhasePt := fun μ =>
            f1ContactSymplect (fun y => h2ToP9Pt (PhiInv μ (p9ToH2Pt y))) (fun y => (cH μ (PhiInv μ (p9ToH2Pt y)))⁻¹)
          (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
          (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
          (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
          (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (k μ) (Φ_sym μ)) ∧
          (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ)) ∧
          (∀ μ ∈ Ω', ∀ V_src V_tgt V_rev : Set F1PhasePt,
            IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
            Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
            ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv μ (k μ P)) P) ∧
          (∀ μ ∈ Ω', ∀ V_tgt V_rev V_inv : Set F1PhasePt,
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
            IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
            Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
            ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (k μ (kInv μ P)) P) ∧
          (∀ (Ωs : Set E) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
            IsOpen Ωs → Ωs ⊆ Ω' →
            IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            (∀ μ ∈ Ωs, Set.MapsTo (Φ_sym μ) V_tgt V_src) →
            h2FamilyIsAnalytic m Ωs V_src P →
            h2FamilyIsAnalytic m Ωs V_tgt (fun μ => k μ (P μ))) ∧
          (∀ (Ωs : Set E) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
            IsOpen Ωs → Ωs ⊆ Ω' →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
            (∀ μ ∈ Ωs, Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
            h2FamilyIsAnalytic m Ωs V_tgt P →
            h2FamilyIsAnalytic m Ωs V_rev (fun μ => kInv μ (P μ))) := by
  intro k Z E Ω G Us Ut p₀ y₀ y₁ refPoint sPoint tPoint S T F B c a₀ a₀Inv Phi PhiInv cH
    hΩ hp₀ hUs hUt hy₀ hCenter
  obtain ⟨hF,hB,hc,hL,hR⟩ := mix58_identity_from_relative_reads G Us Ut refPoint sPoint tPoint S T hUs hUt
  have hy₁ : (p₀,F p₀ y₀) ∈ Ut := (hL (p₀,y₀) hy₀).1
  obtain ⟨PL,BL,hPL,hBL,hpL,hyL,hSL⟩ := isOpen_prod_iff.mp hUs p₀ y₀ hy₀
  obtain ⟨PR,BR,hPR,hBR,hpR,hyR,hSR⟩ := isOpen_prod_iff.mp hUt p₀ (F p₀ y₀) hy₁
  obtain ⟨rL,hrL,hBallL⟩ := Metric.isOpen_iff.mp hBL y₀ hyL
  obtain ⟨rR,hrR,hBallR⟩ := Metric.isOpen_iff.mp hBR (F p₀ y₀) hyR
  let Ωbox := Ω ∩ (PL ∩ PR)
  let r := min rL rR
  have hΩbox : IsOpen Ωbox := hΩ.inter (hPL.inter hPR)
  have hpBox : p₀ ∈ Ωbox := ⟨hp₀,hpL,hpR⟩
  have hr : 0 < r := lt_min hrL hrR
  have hLsub : Ωbox ×ˢ Metric.ball y₀ r ⊆ Us :=
    fun _ h => hSL ⟨h.1.2.1,hBallL (Metric.ball_subset_ball (min_le_left _ _) h.2)⟩
  have hRsub : Ωbox ×ˢ Metric.ball (F p₀ y₀) r ⊆ Ut :=
    fun _ h => hSR ⟨h.1.2.2,hBallR (Metric.ball_subset_ball (min_le_right _ _) h.2)⟩
  have hT₁ : ∀ᶠ z : E × P9Pt in 𝓝 (p₀,y₀), B z.1 (F z.1 z.2) = z.2 :=
    Filter.eventually_of_mem (hUs.mem_nhds hy₀) (fun z hz => (hL z hz).2.1)
  have hT₂ : ∀ᶠ z : E × P9Pt in 𝓝 (p₀,F p₀ y₀), F z.1 (B z.1 z.2) = z.2 :=
    Filter.eventually_of_mem (hUt.mem_nhds hy₁) (fun z hz => (hR z hz).2.1)
  obtain ⟨Ωpre,rs,hpre,hpPre,hpreSub,hrs,_,_,_,hPhi,hPhiInv,hcH,hLaw,hInvL,hInvR⟩ :=
    mix58_shifted_quant_setup hH2 Ωbox p₀ y₀ r F B c hΩbox hpBox hr
      (hF.mono hLsub) (hB.mono hRsub) (hc.mono hLsub) (hL (p₀,y₀) hy₀).2.2.2.1
      (fun p hp y hy => (hL (p,y) (hLsub ⟨hp,hy⟩)).2.2.2.2) hT₁ hT₂
  have hZero : Phi p₀ 0 = p9ToH2Pt y₁ := by
    change p9ToH2Pt (F p₀ (h2ToP9Pt (h2ContactTrans a₀ 0))) = _
    rw [(hH2.1 a₀).1]
    change p9ToH2Pt (F p₀ (h2ToP9Pt (p9ToH2Pt y₀))) = _
    rw [mix58_h2ToP9_p9ToH2,hCenter]
  have hcZero : cH p₀ 0 ≠ 0 := by
    change c p₀ (h2ToP9Pt (h2ContactTrans a₀ 0)) ≠ 0
    rw [(hH2.1 a₀).1]
    change c p₀ (h2ToP9Pt (p9ToH2Pt y₀)) ≠ 0
    rw [mix58_h2ToP9_p9ToH2]
    exact (hL (p₀,y₀) hy₀).2.2.2.1
  refine ⟨Ωpre,rs,hpre,hpPre,hpreSub.trans (fun _ h => h.1),hrs,hZero,?_⟩
  exact hQuant Ωpre p₀ rs Phi PhiInv cH
    hpre hpPre hrs hPhi hPhiInv hcH hcZero hLaw hInvL hInvR

/-- The exact pair of already prescribed native reads over a common
reference coordinate. No chosen native chart or phase is replaced. -/
private theorem prescribedNativePairCoordinates
    {k : ℕ} {Z : Type}
    {G U V : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref sPoint tPoint : H1PassiveParameterV1 k → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U sPoint)
    (T : H4S3OriginalReadOnRelativeOpenV1 G ref V tPoint)
    (p : H1PassiveParameterV1 k) (yS yT : P9Pt)
    (hS : (p,yS) ∈ U) (hT : (p,yT) ∈ V)
    (hOnce : S.toRef p yS = T.toRef p yT) :
    T.fromRef p (S.toRef p yS) = yT ∧
      S.fromRef p (T.toRef p yT) = yS ∧ sPoint p yS = tPoint p yT := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hOnce]
    exact T.left_inv (p,yT) hT
  · rw [← hOnce]
    exact S.left_inv (p,yS) hS
  · calc
      sPoint p yS = ref p (S.toRef p yS) := S.same_point (p,yS) hS
      _ = ref p (T.toRef p yT) := congrArg (ref p) hOnce
      _ = tPoint p yT := (T.same_point (p,yT) hT).symm

private theorem prescribedNativePairHasJointOperators (hH2 : T_h_2_contact_factor_v1)
    (hQuant : T_h_4c2d_actual_same_h2_open_quantizer_v1)
    {k : ℕ} {Z : Type}
    (Ω : Set (H1PassiveParameterV1 k))
    {G U V : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref sPoint tPoint : H1PassiveParameterV1 k → P9Pt → Z}
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref U sPoint)
    (T : H4S3OriginalReadOnRelativeOpenV1 G ref V tPoint)
    (p : H1PassiveParameterV1 k) (yS yT : P9Pt)
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hU : IsOpen U) (hV : IsOpen V)
    (hS : (p,yS) ∈ U) (hT : (p,yT) ∈ V)
    (hOnce : S.toRef p yS = T.toRef p yT) :
    dotR4ExactCenteredPacket Ω S T p yS yT := by
  have hPair := prescribedNativePairCoordinates S T p yS yT hS hT hOnce
  exact actualNativeMixedSheafCenteredPair hH2 hQuant Ω G U V p yS yT
    ref sPoint tPoint S T hΩ hp hU hV hS hPair.1


private theorem s3QuadPickOneActualPacket
    (hUncenter : T_h_4c2d_enriched_pair_native_uncenter_family_v1)
    {k : ℕ} {Z : Type} {G UR US : Set (H1PassiveParameterV1 k × P9Pt)}
    {ref xr xs : H1PassiveParameterV1 k → P9Pt → Z}
    (R : H4S3OriginalReadOnRelativeOpenV1 G ref UR xr)
    (S : H4S3OriginalReadOnRelativeOpenV1 G ref US xs)
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (x y : P9Pt)
    (h : dotR4ExactCenteredPacket Ω R S p x y) :
    Nonempty (S3R4PickedEdgeWithCenteredCancellationV1 R S Ω p x y) := by
  let a := p9ToH2Pt x
  let aInv := s3R4PickedCenterInverseV1 x
  let f := fun μ z => S.fromRef μ (R.toRef μ z)
  let g := fun μ z => R.fromRef μ (S.toRef μ z)
  let c := fun μ z => R.toFactor μ z / S.toFactor μ (f μ z)
  let Phi := fun μ w => p9ToH2Pt (f μ (h2ToP9Pt (h2ContactTrans a w)))
  let PhiInv := fun μ z => h2ContactTrans aInv (p9ToH2Pt (g μ (h2ToP9Pt z)))
  let cH := fun μ w => c μ (h2ToP9Pt (h2ContactTrans a w))
  let P := fun μ =>
    f1ContactSymplect (fun z => h2ToP9Pt (Phi μ (p9ToH2Pt z))) (fun z => cH μ (p9ToH2Pt z))
  let Pinv := fun μ =>
    f1ContactSymplect (fun z => h2ToP9Pt (PhiInv μ (p9ToH2Pt z))) (fun z => (cH μ (PhiInv μ (p9ToH2Pt z)))⁻¹)
  obtain ⟨Ωpre,r0,_,_,hpre,_,hc,Ω',rs,rt,rr,ri,kF,kI,ho,hm,hsub,
    hrr,hrs,_,hri,hrt,_,hForwardMap,hInverseMap,hReturnMap,hsF,hsI,hLeft,hRight,hfF,hfI⟩ := h
  have hc' : Phi p 0 = p9ToH2Pt y := hc
  have inF : H4UncenterFamilyOnEdgeV1 Ω' (h2ConicTube (Phi p 0) rs) (h2ConicTube 0 rt) kF P :=
    ⟨hsF,hfF⟩
  have inI : H4UncenterFamilyOnEdgeV1 Ω' (h2ConicTube 0 rt) (h2ConicTube (Phi p 0) rr) kI Pinv :=
    ⟨hsI,hfI⟩
  have hboth := hUncenter Ω' a
    (h2ConicTube (Phi p 0) rs) (h2ConicTube 0 rt) (h2ConicTube (Phi p 0) rr)
    kF kI P Pinv (fun _ hq => hq.1) inF inI
  have hforward : H4R4CanceledNativeBoxFieldsV1 Ω' (h2ConicTube (p9ToH2Pt y) rs)
      (h2ContactTransPhase aInv ⁻¹' h2ConicTube 0 rt)
      (fun μ X => h2ContactTransOpLift aInv (kF μ X)) (s3R4PickedForwardPhaseV1 R S x) := by
    rw [← hc']
    exact ⟨hboth.1.sheaf, hboth.1.family⟩
  have hinverse : H4R4CanceledNativeBoxFieldsV1 Ω'
      (h2ContactTransPhase aInv ⁻¹' h2ConicTube 0 rt)
      (h2ConicTube (p9ToH2Pt y) rr)
      (fun μ X => kI μ (h2ContactTransOpLift a X)) (s3R4PickedInversePhaseV1 R S x) := by
    rw [← hc']
    exact ⟨hboth.2.sheaf, hboth.2.family⟩
  have hCentered : S3R4PickedCenteredEvidenceV1 R S Ω' x y rs rt rr ri kF kI := by
    unfold S3R4PickedCenteredEvidenceV1
    dsimp only
    rw [← hc']
    exact ⟨hForwardMap,hInverseMap,hReturnMap,hsF,hsI,hLeft,hRight⟩
  exact ⟨⟨Ω',ho,hm,hsub.trans hpre,rs,rt,rr,lt_of_lt_of_le hrr hrs,
    lt_of_lt_of_le hri hrt,hrr,kF,kI,hforward,hinverse,ri,hri,hrt,hCentered⟩⟩


private theorem s3FourFixedOldSlotsGetOneSixEdgeBundle
    (hUncenter : T_h_4c2d_enriched_pair_native_uncenter_family_v1)
    {k : ℕ} {Z I : Type}
    {G : Set (H1PassiveParameterV1 k × P9Pt)}
    {V : I → Set (H1PassiveParameterV1 k × P9Pt)}
    {ref : H1PassiveParameterV1 k → P9Pt → Z}
    {native : I → H1PassiveParameterV1 k → P9Pt → Z}
    (Q : ∀ i, H4S3OriginalReadOnRelativeOpenV1 G ref (V i) (native i))
    (Ω : Set (H1PassiveParameterV1 k)) (p : H1PassiveParameterV1 k) (z₀ : P9Pt)
    (slot : Fin 4 → I)
    (hPairs : ∀ i j : I, dotR4ExactCenteredPacket Ω (Q i) (Q j) p
      ((Q i).fromRef p z₀) ((Q j).fromRef p z₀)) :
    Nonempty (∀ i j : Fin 4, i < j → S3R4PickedEdgeWithCenteredCancellationV1 (Q (slot i)) (Q (slot j)) Ω p
      ((Q (slot i)).fromRef p z₀) ((Q (slot j)).fromRef p z₀)) := by
  classical
  exact ⟨fun i j _ => Classical.choice
    (s3QuadPickOneActualPacket hUncenter (Q (slot i)) (Q (slot j)) Ω p
      ((Q (slot i)).fromRef p z₀) ((Q (slot j)).fromRef p z₀) (hPairs (slot i) (slot j)))⟩


theorem S_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1_v1
    (hH2 : T_h_2_contact_factor_v1) (hQuant : T_h_4c2d_actual_same_h2_open_quantizer_v1)
    (hUncenter : T_h_4c2d_enriched_pair_native_uncenter_family_v1) : T_h_4c2d_r4_same_local_reads_one_six_box_centered_cancellations_v1 := by
  intro k Z G V ref native Q Ω p z₀ hΩ hp hG hV slot
  apply s3FourFixedOldSlotsGetOneSixEdgeBundle hUncenter Q Ω p z₀ slot
  intro u v
  exact prescribedNativePairHasJointOperators hH2
    hQuant Ω (Q u) (Q v) p
    ((Q u).fromRef p z₀) ((Q v).fromRef p z₀)
    hΩ hp (hV u) (hV v) ((Q u).from_mem (p,z₀) hG) ((Q v).from_mem (p,z₀) hG)
    (((Q u).right_inv (p,z₀) hG).trans ((Q v).right_inv (p,z₀) hG).symm)

end ProjectiveTwistorEinsteinGerms.Cards
end
