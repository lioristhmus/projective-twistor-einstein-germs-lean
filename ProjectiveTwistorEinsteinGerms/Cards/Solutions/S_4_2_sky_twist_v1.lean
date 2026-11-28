module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_twist
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_sky_twist_v1.inChart_same {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) {p q : ι × (Fin 5 → ℂ)} {i : ι}
    (hp : AtlasInChart O p i) (hpq : AtlasSame O φ p q) : AtlasInChart O q i := by
  obtain ⟨-, -, -, -, hmaps, hinv, hcoc, -⟩ := hA
  obtain ⟨hpq1, hpq2⟩ := hpq
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 p.1 := hmaps p.1 q.1 hpq1
  have h2 : φ q.1 p.1 (φ p.1 q.1 p.2) = p.2 := hinv p.1 q.1 p.2 hpq1
  have h3 := (hcoc q.1 p.1 i (φ p.1 q.1 p.2) h1 (by rw [h2]; exact hp)).1
  unfold AtlasInChart
  rw [← hpq2]
  exact h3

/-- The set of parameters whose image lies in a given chart is open. -/
theorem S_4_2_sky_twist_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

/-- The normalized representative is the same point as the coordinate in any chart. -/
theorem S_4_2_sky_twist_v1.nsame (a c1 : Bool) (ζ : ℂ) (h : c1 = a ∨ ζ ≠ 0) :
    P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 c1 (if c1 = a then ζ else ζ⁻¹) := by
  unfold p1Normal
  by_cases hn : ‖ζ‖ ≤ 1 <;> by_cases hc : c1 = a
  · subst hc
    simp only [hn, ↓reduceIte]
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inr ⟨fun h' => hc h'.symm, h.resolve_left hc, rfl⟩
  · subst hc
    have hz : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    simp only [hn, ↓reduceIte]
    exact Or.inr ⟨by cases c1 <;> simp, inv_ne_zero hz, (inv_inv ζ).symm⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inl ⟨by cases a <;> cases c1 <;> simp_all, rfl⟩

theorem S_4_2_sky_twist_v1.cev (a : Bool) (ζ0 : ℂ) :
    ∀ᶠ ζ in 𝓝 ζ0, ‖(if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹)‖ < 5 / 4 ∧
      P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 (p1Normal a ζ0).1
        (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    have key : ∀ ζ : ℂ, (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = ζ := fun ζ => by
      simp [h1]
    simp only [key]
    rw [h1]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖ζ0‖ < 5 / 4 by linarith)] with ζ hζ
    refine ⟨hζ, ?_⟩
    have := S_4_2_sky_twist_v1.nsame a a ζ (Or.inl rfl)
    simpa using this
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    have h1 : (p1Normal a ζ0).1 = !a := by simp [p1Normal, hn]
    have key : ∀ ζ : ℂ, (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = ζ⁻¹ := fun ζ => by
      cases a <;> simp [h1]
    simp only [key]
    rw [h1]
    have hlt : ‖ζ0⁻¹‖ < 5 / 4 := by
      rw [norm_inv]
      have := inv_lt_one_of_one_lt₀ (lt_of_not_ge hn)
      linarith
    have hev1 : ∀ᶠ ζ in 𝓝 ζ0, ‖ζ⁻¹‖ < 5 / 4 :=
      ContinuousAt.eventually_lt (f := fun ζ : ℂ => ‖ζ⁻¹‖) (g := fun _ => (5 / 4 : ℝ))
        (continuousAt_inv₀ hz0).norm continuousAt_const hlt
    have hev2 : ∀ᶠ ζ in 𝓝 ζ0, ζ ≠ 0 := continuousAt_id.eventually_ne hz0
    filter_upwards [hev1, hev2] with ζ hζ hne
    refine ⟨hζ, ?_⟩
    have := S_4_2_sky_twist_v1.nsame a (!a) ζ (Or.inr hne)
    cases a <;> simpa using this

theorem S_4_2_sky_twist_v1.psymm {a a' : Bool} {ζ ζ' : ℂ} (h : P1Same a ζ a' ζ') :
    P1Same a' ζ' a ζ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨Ne.symm hne, inv_ne_zero hz, (inv_inv ζ).symm⟩

theorem S_4_2_sky_twist_v1.ptrans {a a' a'' : Bool} {ζ ζ' ζ'' : ℂ} (h1 : P1Same a ζ a' ζ')
    (h2 : P1Same a' ζ' a'' ζ'') : P1Same a ζ a'' ζ'' := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨hne', hz', rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne', hz', rfl⟩
  · exact Or.inr ⟨hne, hz, rfl⟩
  · refine Or.inl ⟨?_, (inv_inv ζ).symm⟩
    cases a <;> cases a' <;> cases a'' <;> simp_all

theorem S_4_2_sky_twist_v1.nself (a : Bool) (ζ : ℂ) :
    P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 a ζ := by
  simpa using S_4_2_sky_twist_v1.nsame a a ζ (Or.inl rfl)

theorem S_4_2_sky_twist_v1.cdiff (a : Bool) (ζ0 : ℂ) :
    DifferentiableAt ℂ (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) ζ0 := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ from
      funext fun ζ => by simp [h1]]
    exact differentiableAt_id
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    have h1 : (p1Normal a ζ0).1 = !a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ⁻¹ from
      funext fun ζ => by cases a <;> simp [h1]]
    exact differentiableAt_inv hz0

theorem S_4_2_sky_twist_v1.spin_normal (a : Bool) (ζ : ℂ) (s : SpinIndex) :
    p1Spinor a ζ s = (if ‖ζ‖ ≤ 1 then 1 else ζ) *
      p1Spinor (p1Normal a ζ).1 (p1Normal a ζ).2 s := by
  unfold p1Normal
  by_cases h : ‖ζ‖ ≤ 1
  · simp [h]
  · have hζ : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one
    simp only [h, ↓reduceIte]
    cases a <;> fin_cases s <;> simp [p1Spinor, p1Hat, hζ]

theorem S_4_2_sky_twist_v1.nullDir_normal (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [S_4_2_sky_twist_v1.spin_normal a z.1 p.1, S_4_2_sky_twist_v1.spin_normal b z.2 p.2]
  ring

theorem S_4_2_sky_twist_v1.skyMult_ne (z : ℂ × ℂ) : skyMult z ≠ 0 := by
  unfold skyMult
  apply mul_ne_zero
  · split_ifs with h
    · exact one_ne_zero
    · intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one
  · split_ifs with h
    · exact one_ne_zero
    · intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one

theorem S_4_2_sky_twist_v1.nullDir_hat (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  simp [nullDir, p1Spinor]

theorem S_4_2_sky_twist_v1.spin_rel (a c1 : Bool) (ζ : ℂ) (h : c1 = a ∨ ζ ≠ 0) (s : SpinIndex) :
    p1Spinor a ζ s = (if c1 = a then 1 else ζ) * p1Spinor c1 (if c1 = a then ζ else ζ⁻¹) s := by
  by_cases hc : c1 = a
  · subst hc
    simp
  · have hz := h.resolve_left hc
    simp only [hc, ↓reduceIte]
    cases a <;> cases c1
    · exact absurd rfl hc
    · fin_cases s <;> simp [p1Spinor, p1Hat, hz]
    · fin_cases s <;> simp [p1Spinor, p1Hat, hz]
    · exact absurd rfl hc

theorem S_4_2_sky_twist_v1.flip1 (b : Bool) (z : ℂ × ℂ) (hz : z.1 ≠ 0) :
    nullDir (false, b) z = z.1 • nullDir (true, b) (z.1⁻¹, z.2) := by
  funext p
  have h := S_4_2_sky_twist_v1.spin_rel false true z.1 (Or.inr hz) p.1
  simp only [Bool.true_eq_false, ↓reduceIte] at h
  simp only [nullDir, Pi.smul_apply, smul_eq_mul]
  rw [h]
  ring

theorem S_4_2_sky_twist_v1.flip2 (a : Bool) (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    nullDir (a, false) z = z.2 • nullDir (a, true) (z.1, z.2⁻¹) := by
  funext p
  have h := S_4_2_sky_twist_v1.spin_rel false true z.2 (Or.inr hz) p.2
  simp only [Bool.true_eq_false, ↓reduceIte] at h
  simp only [nullDir, Pi.smul_apply, smul_eq_mul]
  rw [h]
  ring

theorem S_4_2_sky_twist_v1.cnz (a : Bool) (ζ0 : ℂ) :
    ∀ᶠ ζ in 𝓝 ζ0, (p1Normal a ζ0).1 = a ∨ ζ ≠ 0 := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    exact Filter.Eventually.of_forall fun _ => Or.inl h1
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    filter_upwards [continuousAt_id.eventually_ne hz0] with ζ hζ
    exact Or.inr hζ

theorem S_4_2_sky_twist_v1.mu_diff (a : Bool) (ζ0 : ℂ) :
    DifferentiableAt ℂ (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then (1 : ℂ) else ζ) ζ0 ∧
      (if (p1Normal a ζ0).1 = a then (1 : ℂ) else ζ0) ≠ 0 := by
  by_cases h1 : (p1Normal a ζ0).1 = a
  · simp only [h1, ↓reduceIte]
    exact ⟨differentiableAt_const _, one_ne_zero⟩
  · simp only [h1, ↓reduceIte]
    refine ⟨differentiableAt_id, ?_⟩
    intro h0
    apply h1
    simp [p1Normal, h0]

theorem S_4_2_sky_twist_v1 (hGS : T_4_2_sky_glue_speed) (hLo : T_4_2_sky_local)
    (hBr : T_4_2_sky_branch) (hSp : T_4_2_hit_speed) (hTR : T_4_2_hilbert_transition)
    (hHA : T_4_2_hit_atlas_core) (hOH : T_4_2_hit_open_holo) : T_4_2_sky_twist := by
  unfold T_4_2_sky_twist
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hx
  have hA := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨hS1, -, hS3⟩ := hSp g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨hspec, hbhol⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  have hle1 : ∀ a b z, ‖(skyCoord a b z).1‖ < 5 / 4 := fun a _ z =>
    lt_of_le_of_lt (S_4_2_sky_twist_v1.normal_le a z.1) (by norm_num)
  have hle2 : ∀ a b z, ‖(skyCoord a b z).2‖ < 5 / 4 := fun _ b z =>
    lt_of_le_of_lt (S_4_2_sky_twist_v1.normal_le b z.2) (by norm_num)
  -- the speed relation between two representatives
  have hrel : ∀ (c1 c2 : Bool × Bool) (ζ1 ζ2 : ℂ × ℂ) (i : ι), ‖ζ1.1‖ < 5 / 4 → ‖ζ1.2‖ < 5 / 4 →
      ‖ζ2.1‖ < 5 / 4 → ‖ζ2.2‖ < 5 / 4 → P1P1Same c1.1 c1.2 ζ1 c2.1 c2.2 ζ2 →
      (skyBranch F γ Tm r x c1 ζ1).1 ∈ hitOverlap F γ Tm r (e (e.symm c1)) (e i) →
      ((skyBranch F γ Tm r x c1 ζ1).2.1 *
          hitSpeed F γ Tm e φ (e.symm c1) i (skyBranch F γ Tm r x c1 ζ1).1) • nullDir c2 ζ2 =
        ((skyBranch F γ Tm r x c2 ζ2).2.1 *
          hitSpeed F γ Tm e φ (e.symm c2) i (skyBranch F γ Tm r x c2 ζ2).1) • nullDir c1 ζ1 := by
    intro c1 c2 ζ1 ζ2 i h11 h12 h21 h22 hs hw1
    obtain ⟨hsame, hsp⟩ := hGS g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x c1 c2 ζ1 ζ2 hx
      h11 h12 h21 h22 hs
    have hw2 : (skyBranch F γ Tm r x c2 ζ2).1 ∈ hitOverlap F γ Tm r (e (e.symm c2)) (e i) :=
      S_4_2_sky_twist_v1.inChart_same (p := (e.symm c1, (skyBranch F γ Tm r x c1 ζ1).1))
        (q := (e.symm c2, (skyBranch F γ Tm r x c2 ζ2).1)) (i := i) hA hw1 hsame
    obtain ⟨hO12, hφ12⟩ := hsame
    have hcoc := hS3 (e.symm c1) (e.symm c2) i _ hO12 (by rw [hφ12]; exact hw2)
    rw [hcoc, hφ12]
    calc ((skyBranch F γ Tm r x c1 ζ1).2.1 *
          (hitSpeed F γ Tm e φ (e.symm c1) (e.symm c2) (skyBranch F γ Tm r x c1 ζ1).1 *
            hitSpeed F γ Tm e φ (e.symm c2) i (skyBranch F γ Tm r x c2 ζ2).1)) • nullDir c2 ζ2 =
          hitSpeed F γ Tm e φ (e.symm c2) i (skyBranch F γ Tm r x c2 ζ2).1 •
            (((skyBranch F γ Tm r x c1 ζ1).2.1 *
              hitSpeed F γ Tm e φ (e.symm c1) (e.symm c2) (skyBranch F γ Tm r x c1 ζ1).1) •
                nullDir c2 ζ2) := by
          rw [smul_smul]
          congr 1
          ring
      _ = hitSpeed F γ Tm e φ (e.symm c2) i (skyBranch F γ Tm r x c2 ζ2).1 •
            ((skyBranch F γ Tm r x c2 ζ2).2.1 • nullDir c1 ζ1) := by rw [hsp]
      _ = _ := by
          rw [smul_smul, mul_comm]
  -- nowhere vanishing
  have hPne : ∀ a b z i, AtlasInChart (fun i j => hitOverlap F γ Tm r (e i) (e j))
      (skyFamily F γ Tm r e x a b z) i →
      skyMult z * (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1 *
        hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) i (skyFamily F γ Tm r e x a b z).2 ≠ 0 := by
    intro a b z i hi
    refine mul_ne_zero (mul_ne_zero (S_4_2_sky_twist_v1.skyMult_ne z)
      ((hspec x _ _ hx (hle1 a b z) (hle2 a b z)).1.2.1)) (hS1 _ i _ hi).1
  refine ⟨⟨fun a b i => ?_, fun a b z i j hi hj => ?_, fun b z i hz hi hi' => ?_,
    fun a z i hz hi hi' => ?_⟩, fun a b z i hi => inv_ne_zero (hPne a b z i hi)⟩
  · -- holomorphy
    intro z₀ hz₀
    apply DifferentiableAt.differentiableWithinAt
    set c := skyChart a b z₀ with hc
    set i₀ := e.symm c with hi₀
    have hei : e i₀ = c := by rw [hi₀, Equiv.apply_symm_apply]
    obtain ⟨ζt, hζt⟩ : ∃ f : ℂ × ℂ → ℂ × ℂ, f = fun z' =>
        ((if c.1 = a then z'.1 else z'.1⁻¹), (if c.2 = b then z'.2 else z'.2⁻¹)) := ⟨_, rfl⟩
    obtain ⟨hval, -⟩ := hLo g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x a b z₀ hx
    have hζz : ζt z₀ = skyCoord a b z₀ := by rw [hζt]; exact hval
    have hζd : DifferentiableAt ℂ ζt z₀ := by
      rw [hζt]
      exact DifferentiableAt.prodMk
        ((S_4_2_sky_twist_v1.cdiff a z₀.1).comp z₀ differentiableAt_fst)
        ((S_4_2_sky_twist_v1.cdiff b z₀.2).comp z₀ differentiableAt_snd)
    have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
        ‖q.2.2‖ < 5 / 4} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
          continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
    have hBd : DifferentiableAt ℂ (fun ζ' => skyBranch F γ Tm r x c ζ') (ζt z₀) := by
      rw [hζz]
      have h1 := ((hbhol c) (x, skyCoord a b z₀) ⟨hx, hle1 a b z₀, hle2 a b z₀⟩).differentiableAt
        (hSo.mem_nhds ⟨hx, hle1 a b z₀, hle2 a b z₀⟩)
      have h2 : DifferentiableAt ℂ (fun ζ' : ℂ × ℂ => ((x, ζ') : Point × (ℂ × ℂ)))
          (skyCoord a b z₀) := by fun_prop
      have h3 : DifferentiableAt ℂ ((fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 c q.2) ∘
          (fun ζ' : ℂ × ℂ => ((x, ζ') : Point × (ℂ × ℂ)))) (skyCoord a b z₀) := h1.comp _ h2
      exact h3
    have hBz : DifferentiableAt ℂ (fun z => skyBranch F γ Tm r x c (ζt z)) z₀ := hBd.comp z₀ hζd
    -- the branch point stays in the chart `i`
    obtain ⟨hOo, -⟩ := hOH g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i₀ i
    have hw0 : (skyBranch F γ Tm r x c (ζt z₀)).1 ∈ hitOverlap F γ Tm r (e i₀) (e i) := by
      rw [hζz]
      exact hz₀
    have hevw : ∀ᶠ z in 𝓝 z₀, (skyBranch F γ Tm r x c (ζt z)).1 ∈
        hitOverlap F γ Tm r (e i₀) (e i) :=
      hBz.fst.continuousAt.preimage_mem_nhds (hOo.mem_nhds hw0)
    have t1 : Tendsto (fun z : ℂ × ℂ => z.1) (𝓝 z₀) (𝓝 z₀.1) := continuous_fst.continuousAt
    have t2 : Tendsto (fun z : ℂ × ℂ => z.2) (𝓝 z₀) (𝓝 z₀.2) := continuous_snd.continuousAt
    -- the multiplier between the two representatives
    set μ : ℂ × ℂ → ℂ := fun z => (if c.1 = a then (1 : ℂ) else z.1) *
      (if c.2 = b then (1 : ℂ) else z.2) with hμ
    have heq : (fun z => skyTwist F γ Tm r e φ x a b z i) =ᶠ[𝓝 z₀] fun z =>
        (μ z)⁻¹ * ((skyBranch F γ Tm r x c (ζt z)).2.1)⁻¹ *
          hitContactScale F γ Tm e φ i₀ i (skyBranch F γ Tm r x c (ζt z)).1 := by
      filter_upwards [hevw, t1.eventually (S_4_2_sky_twist_v1.cev a z₀.1),
        t2.eventually (S_4_2_sky_twist_v1.cev b z₀.2),
        t1.eventually (S_4_2_sky_twist_v1.cnz a z₀.1),
        t2.eventually (S_4_2_sky_twist_v1.cnz b z₀.2)] with z hz hz1 hz2 hn1 hn2
      obtain ⟨hb1, hs1⟩ := hz1
      obtain ⟨hb2, hs2⟩ := hz2
      have hζe : ζt z = ((if c.1 = a then z.1 else z.1⁻¹), (if c.2 = b then z.2 else z.2⁻¹)) := by
        rw [hζt]
      have hr := hrel c (skyChart a b z) (ζt z) (skyCoord a b z) i
        (by rw [hζe]; exact hb1) (by rw [hζe]; exact hb2) (hle1 a b z) (hle2 a b z)
        (by rw [hζe]; exact ⟨S_4_2_sky_twist_v1.psymm hs1, S_4_2_sky_twist_v1.psymm hs2⟩) hz
      have hμr : nullDir (a, b) z = μ z • nullDir c (ζt z) := by
        rw [hζe]
        funext p
        simp only [nullDir, Pi.smul_apply, smul_eq_mul, hμ]
        rw [S_4_2_sky_twist_v1.spin_rel a c.1 z.1 hn1 p.1,
          S_4_2_sky_twist_v1.spin_rel b c.2 z.2 hn2 p.2]
        ring
      have hM := S_4_2_sky_twist_v1.nullDir_normal a b z
      have hv : (skyMult z * ((skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1 *
          hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) i
            (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1)) • nullDir c (ζt z) =
          (μ z * ((skyBranch F γ Tm r x c (ζt z)).2.1 *
            hitSpeed F γ Tm e φ (e.symm c) i (skyBranch F γ Tm r x c (ζt z)).1)) •
              nullDir c (ζt z) := by
        rw [← smul_smul, ← hr, smul_comm (skyMult z), ← hM, hμr, smul_smul]
        congr 1
        ring
      have hv' := congrFun hv (p1Hat c.1, p1Hat c.2)
      simp only [Pi.smul_apply, smul_eq_mul, S_4_2_sky_twist_v1.nullDir_hat, mul_one] at hv'
      show (skyMult z * (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1 *
          hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) i
            (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).1)⁻¹ =
        (μ z)⁻¹ * ((skyBranch F γ Tm r x c (ζt z)).2.1)⁻¹ *
          (hitSpeed F γ Tm e φ i₀ i (skyBranch F γ Tm r x c (ζt z)).1)⁻¹
      rw [mul_assoc, hv']
      simp only [mul_inv]
      ring
    have hμd : DifferentiableAt ℂ μ z₀ ∧ μ z₀ ≠ 0 := by
      obtain ⟨d1, n1⟩ := S_4_2_sky_twist_v1.mu_diff a z₀.1
      obtain ⟨d2, n2⟩ := S_4_2_sky_twist_v1.mu_diff b z₀.2
      exact ⟨(d1.comp z₀ differentiableAt_fst).mul (d2.comp z₀ differentiableAt_snd),
        mul_ne_zero n1 n2⟩
    have hs0 : (skyBranch F γ Tm r x c (ζt z₀)).2.1 ≠ 0 := by
      rw [hζz]
      exact (hspec x c (skyCoord a b z₀) hx (hle1 a b z₀) (hle2 a b z₀)).1.2.1
    have hcd : DifferentiableAt ℂ (fun z =>
        hitContactScale F γ Tm e φ i₀ i (skyBranch F γ Tm r x c (ζt z)).1) z₀ := by
      have h1 := ((hTR g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i₀ i).1 _ hw0).differentiableAt
        (hOo.mem_nhds hw0)
      have hBw : DifferentiableAt ℂ (fun z => (skyBranch F γ Tm r x c (ζt z)).1) z₀ := hBz.fst
      have h2 := h1.comp z₀ hBw
      exact h2
    have hRHS := ((hμd.1.inv hμd.2).mul (hBz.snd.fst.inv hs0)).mul hcd
    exact hRHS.congr_of_eventuallyEq heq
  · -- chart transitions
    have hφi := S_4_2_sky_twist_v1.inChart_same hA hj
      (p := skyFamily F γ Tm r e x a b z) (q := (i, atlasCoord φ (skyFamily F γ Tm r e x a b z) i))
      ⟨hi, rfl⟩
    have hcoc : hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) j (skyFamily F γ Tm r e x a b z).2 =
        hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) i (skyFamily F γ Tm r e x a b z).2 *
          hitSpeed F γ Tm e φ i j (atlasCoord φ (skyFamily F γ Tm r e x a b z) i) :=
      hS3 _ i j _ hi hφi
    show (skyMult z * (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1 *
        hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) j (skyFamily F γ Tm r e x a b z).2)⁻¹ =
      (hitSpeed F γ Tm e φ i j (atlasCoord φ (skyFamily F γ Tm r e x a b z) i))⁻¹ *
        (skyMult z * (skyBranch F γ Tm r x (skyChart a b z) (skyCoord a b z)).2.1 *
          hitSpeed F γ Tm e φ (e.symm (skyChart a b z)) i (skyFamily F γ Tm r e x a b z).2)⁻¹
    rw [hcoc]
    simp only [mul_inv]
    ring
  · -- the first factor of `ℙ¹ × ℙ¹`
    have hs : P1P1Same (skyChart false b z).1 (skyChart false b z).2 (skyCoord false b z)
        (skyChart true b (z.1⁻¹, z.2)).1 (skyChart true b (z.1⁻¹, z.2)).2
        (skyCoord true b (z.1⁻¹, z.2)) :=
      ⟨S_4_2_sky_twist_v1.ptrans (S_4_2_sky_twist_v1.nself false z.1)
        (S_4_2_sky_twist_v1.ptrans (Or.inr ⟨by decide, hz, rfl⟩ : P1Same false z.1 true z.1⁻¹)
          (S_4_2_sky_twist_v1.psymm (S_4_2_sky_twist_v1.nself true z.1⁻¹))),
       S_4_2_sky_twist_v1.ptrans (S_4_2_sky_twist_v1.nself b z.2)
        (S_4_2_sky_twist_v1.psymm (S_4_2_sky_twist_v1.nself b z.2))⟩
    have hr := hrel _ _ _ _ i (hle1 false b z) (hle2 false b z) (hle1 true b (z.1⁻¹, z.2))
      (hle2 true b (z.1⁻¹, z.2)) hs hi
    have hv1 := S_4_2_sky_twist_v1.nullDir_normal false b z
    have hv2 := S_4_2_sky_twist_v1.nullDir_normal true b (z.1⁻¹, z.2)
    have hfl := S_4_2_sky_twist_v1.flip1 b z hz
    set M1 := skyMult z
    set M2 := skyMult (z.1⁻¹, z.2)
    set s1 := (skyBranch F γ Tm r x (skyChart false b z) (skyCoord false b z)).2.1
    set s2 := (skyBranch F γ Tm r x (skyChart true b (z.1⁻¹, z.2))
      (skyCoord true b (z.1⁻¹, z.2))).2.1
    set h1 := hitSpeed F γ Tm e φ (e.symm (skyChart false b z)) i
      (skyBranch F γ Tm r x (skyChart false b z) (skyCoord false b z)).1
    set h2 := hitSpeed F γ Tm e φ (e.symm (skyChart true b (z.1⁻¹, z.2))) i
      (skyBranch F γ Tm r x (skyChart true b (z.1⁻¹, z.2)) (skyCoord true b (z.1⁻¹, z.2))).1
    have key : (M1 * s1 * h1) • nullDir (true, b) (z.1⁻¹, z.2) =
        (z.1 * (M2 * s2 * h2)) • nullDir (true, b) (z.1⁻¹, z.2) := by
      calc (M1 * s1 * h1) • nullDir (true, b) (z.1⁻¹, z.2) =
            (M1 * M2) • ((s1 * h1) • nullDir (skyChart true b (z.1⁻¹, z.2))
              (skyCoord true b (z.1⁻¹, z.2))) := by
            rw [hv2, smul_smul, smul_smul]
            congr 1
            ring
        _ = (M1 * M2) • ((s2 * h2) • nullDir (skyChart false b z) (skyCoord false b z)) := by
            rw [hr]
        _ = (M2 * s2 * h2) • (M1 • nullDir (skyChart false b z) (skyCoord false b z)) := by
            rw [smul_smul, smul_smul]
            congr 1
            ring
        _ = (z.1 * (M2 * s2 * h2)) • nullDir (true, b) (z.1⁻¹, z.2) := by
            rw [← hv1, hfl, smul_smul, mul_comm]
    have hk := congrFun key (p1Hat true, p1Hat b)
    have hn : nullDir (true, b) (z.1⁻¹, z.2) (p1Hat true, p1Hat b) = 1 :=
      S_4_2_sky_twist_v1.nullDir_hat (true, b) _
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    rw [hn, mul_one, mul_one] at hk
    show (M1 * s1 * h1)⁻¹ = z.1 ^ (-1 : ℤ) * (M2 * s2 * h2)⁻¹
    rw [hk, mul_inv, zpow_neg_one]
  · -- the second factor of `ℙ¹ × ℙ¹`
    have hs : P1P1Same (skyChart a false z).1 (skyChart a false z).2 (skyCoord a false z)
        (skyChart a true (z.1, z.2⁻¹)).1 (skyChart a true (z.1, z.2⁻¹)).2
        (skyCoord a true (z.1, z.2⁻¹)) :=
      ⟨S_4_2_sky_twist_v1.ptrans (S_4_2_sky_twist_v1.nself a z.1)
        (S_4_2_sky_twist_v1.psymm (S_4_2_sky_twist_v1.nself a z.1)),
       S_4_2_sky_twist_v1.ptrans (S_4_2_sky_twist_v1.nself false z.2)
        (S_4_2_sky_twist_v1.ptrans (Or.inr ⟨by decide, hz, rfl⟩ : P1Same false z.2 true z.2⁻¹)
          (S_4_2_sky_twist_v1.psymm (S_4_2_sky_twist_v1.nself true z.2⁻¹)))⟩
    have hr := hrel _ _ _ _ i (hle1 a false z) (hle2 a false z) (hle1 a true (z.1, z.2⁻¹))
      (hle2 a true (z.1, z.2⁻¹)) hs hi
    have hv1 := S_4_2_sky_twist_v1.nullDir_normal a false z
    have hv2 := S_4_2_sky_twist_v1.nullDir_normal a true (z.1, z.2⁻¹)
    have hfl := S_4_2_sky_twist_v1.flip2 a z hz
    set M1 := skyMult z
    set M2 := skyMult (z.1, z.2⁻¹)
    set s1 := (skyBranch F γ Tm r x (skyChart a false z) (skyCoord a false z)).2.1
    set s2 := (skyBranch F γ Tm r x (skyChart a true (z.1, z.2⁻¹))
      (skyCoord a true (z.1, z.2⁻¹))).2.1
    set h1 := hitSpeed F γ Tm e φ (e.symm (skyChart a false z)) i
      (skyBranch F γ Tm r x (skyChart a false z) (skyCoord a false z)).1
    set h2 := hitSpeed F γ Tm e φ (e.symm (skyChart a true (z.1, z.2⁻¹))) i
      (skyBranch F γ Tm r x (skyChart a true (z.1, z.2⁻¹)) (skyCoord a true (z.1, z.2⁻¹))).1
    have key : (M1 * s1 * h1) • nullDir (a, true) (z.1, z.2⁻¹) =
        (z.2 * (M2 * s2 * h2)) • nullDir (a, true) (z.1, z.2⁻¹) := by
      calc (M1 * s1 * h1) • nullDir (a, true) (z.1, z.2⁻¹) =
            (M1 * M2) • ((s1 * h1) • nullDir (skyChart a true (z.1, z.2⁻¹))
              (skyCoord a true (z.1, z.2⁻¹))) := by
            rw [hv2, smul_smul, smul_smul]
            congr 1
            ring
        _ = (M1 * M2) • ((s2 * h2) • nullDir (skyChart a false z) (skyCoord a false z)) := by
            rw [hr]
        _ = (M2 * s2 * h2) • (M1 • nullDir (skyChart a false z) (skyCoord a false z)) := by
            rw [smul_smul, smul_smul]
            congr 1
            ring
        _ = (z.2 * (M2 * s2 * h2)) • nullDir (a, true) (z.1, z.2⁻¹) := by
            rw [← hv1, hfl, smul_smul, mul_comm]
    have hk := congrFun key (p1Hat a, p1Hat true)
    have hn : nullDir (a, true) (z.1, z.2⁻¹) (p1Hat a, p1Hat true) = 1 :=
      S_4_2_sky_twist_v1.nullDir_hat (a, true) _
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    rw [hn, mul_one, mul_one] at hk
    show (M1 * s1 * h1)⁻¹ = z.2 ^ (-1 : ℤ) * (M2 * s2 * h2)⁻¹
    rw [hk, mul_inv, zpow_neg_one]

end ProjectiveTwistorEinsteinGerms.Cards
