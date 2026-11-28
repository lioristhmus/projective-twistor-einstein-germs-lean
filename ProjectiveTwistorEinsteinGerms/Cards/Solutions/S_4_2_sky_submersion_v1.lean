module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_submersion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local_section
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

theorem S_4_2_sky_submersion_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

/-- The normalized representative is the same point as the coordinate in any chart. -/
theorem S_4_2_sky_submersion_v1.cdiff (a : Bool) (ζ0 : ℂ) :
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

theorem S_4_2_sky_submersion_v1.spin_normal (a : Bool) (ζ : ℂ) (s : SpinIndex) :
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

theorem S_4_2_sky_submersion_v1.nullDir_normal (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [S_4_2_sky_submersion_v1.spin_normal a z.1 p.1, S_4_2_sky_submersion_v1.spin_normal b z.2 p.2]
  ring

theorem S_4_2_sky_submersion_v1.cdn (a : Bool) (ζ0 : ℂ) :
    DifferentiableAt ℂ (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹)
      (p1Normal a ζ0).2 := by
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
    have h2 : (p1Normal a ζ0).2 = ζ0⁻¹ := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ⁻¹ from
      funext fun ζ => by cases a <;> simp [h1], h2]
    exact differentiableAt_inv (inv_ne_zero hz0)

theorem S_4_2_sky_submersion_v1 (hLo : T_4_2_sky_local) (hBr : T_4_2_sky_branch)
    (hLS : T_4_2_sky_local_section) (hHA : T_4_2_hit_atlas_core) (hOH : T_4_2_hit_open_holo) :
    T_4_2_sky_submersion := by
  unfold T_4_2_sky_submersion
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hx a b z j hj
  obtain ⟨hval, hev⟩ := hLo g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x a b z hx
  obtain ⟨-, -, -, -, hmaps, hinv, hcoc, -⟩ := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨hspec, hBH⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  set c := skyChart a b z with hc
  set i₀ := e.symm c with hi₀
  obtain ⟨ζt, hζt⟩ : ∃ f : ℂ × ℂ → ℂ × ℂ, f = fun z' =>
      ((if c.1 = a then z'.1 else z'.1⁻¹), (if c.2 = b then z'.2 else z'.2⁻¹)) := ⟨_, rfl⟩
  have hζz : ζt z = skyCoord a b z := by rw [hζt]; exact hval
  have hζinv : ∀ z' : ℂ × ℂ, ζt (ζt z') = z' := by
    intro z'
    rw [hζt]
    by_cases h1 : c.1 = a <;> by_cases h2 : c.2 = b <;> simp [h1, h2]
  have hζ1 : ‖(skyCoord a b z).1‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_submersion_v1.normal_le a z.1) (by norm_num)
  have hζ2 : ‖(skyCoord a b z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_submersion_v1.normal_le b z.2) (by norm_num)
  set w := (skyBranch F γ Tm r x c (skyCoord a b z)).1 with hwdef
  have hwj : w ∈ hitOverlap F γ Tm r (e i₀) (e j) := hj
  obtain ⟨hOo, hφd⟩ := hOH g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i₀ j
  obtain ⟨hOo', hφd'⟩ := hOH g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ j i₀
  have hdφ : DifferentiableAt ℂ (φ i₀ j) w := (hφd _ hwj).differentiableAt (hOo.mem_nhds hwj)
  -- the chart-`c` branch along `ζt`
  set H : MPt × (ℂ × ℂ) → (Fin 5 → ℂ) := fun y => (skyBranch F γ Tm r y.1 c (ζt y.2)).1 with hH
  have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hHd : DifferentiableAt ℂ H (x, z) := by
    have hζdz : DifferentiableAt ℂ ζt z := by
      rw [hζt]
      exact DifferentiableAt.prodMk
        ((S_4_2_sky_submersion_v1.cdiff a z.1).comp z differentiableAt_fst)
        ((S_4_2_sky_submersion_v1.cdiff b z.2).comp z differentiableAt_snd)
    have hm : DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => ((y.1, ζt y.2) : Point × (ℂ × ℂ)))
        (x, z) := differentiableAt_fst.prodMk (hζdz.comp (x, z) differentiableAt_snd)
    have hmem : ((x, ζt z) : Point × (ℂ × ℂ)) ∈
        {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} := by
      rw [hζz]
      exact ⟨hx, hζ1, hζ2⟩
    have hb := ((hBH c) _ hmem).differentiableAt (hSo.mem_nhds hmem)
    exact (hb.comp (x, z) hm).fst
  have hH0 : H (x, z) = w := by
    show (skyBranch F γ Tm r x c (ζt z)).1 = w
    rw [hζz]
  -- the chart-`j` coordinates near `(x, z)`
  set f := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) j with hfdef
  have hHin : ∀ᶠ y in 𝓝 ((x, z) : MPt × (ℂ × ℂ)), H y ∈ hitOverlap F γ Tm r (e i₀) (e j) :=
    hHd.continuousAt.preimage_mem_nhds (by rw [hH0]; exact hOo.mem_nhds hwj)
  have hfeq : f =ᶠ[𝓝 ((x, z) : MPt × (ℂ × ℂ))] fun y => φ i₀ j (H y) := by
    filter_upwards [hev, hHin] with y h1 h2
    obtain ⟨-, -, -, hs1, hs2⟩ := h1
    rw [hH, hζt] at h2 ⊢
    have hc2 := (hcoc _ i₀ j _ hs1 (by rw [hs2]; exact h2))
    show φ (skyFamily F γ Tm r e y.1 a b y.2).1 j (skyFamily F γ Tm r e y.1 a b y.2).2 = _
    rw [← hc2.2, hs2]
  have hdφH : DifferentiableAt ℂ (fun y => φ i₀ j (H y)) (x, z) := by
    have h1 : DifferentiableAt ℂ (φ i₀ j) (H (x, z)) := by rw [hH0]; exact hdφ
    exact h1.comp (x, z) hHd
  have hfd : DifferentiableAt ℂ f (x, z) := hdφH.congr_of_eventuallyEq hfeq
  -- the local section
  obtain ⟨X, Z, t₀, hX0, hZ0, hXd, hZd, hXt, hevS⟩ :=
    hLS g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x c (skyCoord a b z) hx hζ1 hζ2
  set p₀ : (Fin 5 → ℂ) × ℂ := (w, t₀) with hp₀
  have hζd : DifferentiableAt ℂ ζt (Z p₀) := by
    rw [hZ0, hζt]
    have hf1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1) (skyCoord a b z) := differentiableAt_fst
    have hf2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2) (skyCoord a b z) := differentiableAt_snd
    have g1 := (S_4_2_sky_submersion_v1.cdn a z.1).comp (skyCoord a b z) hf1
    have g2 := (S_4_2_sky_submersion_v1.cdn b z.2).comp (skyCoord a b z) hf2
    exact g1.prodMk g2
  have hZtd : DifferentiableAt ℂ (ζt ∘ Z) p₀ := hζd.comp p₀ hZd
  obtain ⟨S, hS⟩ : ∃ S : (Fin 5 → ℂ) × ℂ → MPt × (ℂ × ℂ), S = fun p => (X p, ζt (Z p)) :=
    ⟨_, rfl⟩
  have hSf : HasFDerivAt S ((fderiv ℂ X p₀).prod (fderiv ℂ (ζt ∘ Z) p₀)) p₀ := by
    rw [hS]
    exact hXd.hasFDerivAt.prodMk hZtd.hasFDerivAt
  have hS0 : S p₀ = (x, z) := by
    rw [hS]
    show (X p₀, ζt (Z p₀)) = (x, z)
    rw [hX0, hZ0, ← hζz, hζinv]
  have hts : Tendsto S (𝓝 p₀) (𝓝 ((x, z) : MPt × (ℂ × ℂ))) := by
    have h := hSf.differentiableAt.continuousAt.tendsto
    rwa [hS0] at h
  have hfS : (f ∘ S) =ᶠ[𝓝 p₀] fun p => φ i₀ j p.1 := by
    filter_upwards [hts.eventually hfeq, hevS] with p h1 h2
    obtain ⟨-, -, -, h3⟩ := h2
    have h1' : f (S p) = φ i₀ j (H (S p)) := h1
    rw [Function.comp_apply, h1']
    congr 1
    rw [hH, hS]
    show (skyBranch F γ Tm r (X p) c (ζt (ζt (Z p)))).1 = p.1
    rw [hζinv]
    exact h3
  have hfd' : DifferentiableAt ℂ f (S p₀) := by rw [hS0]; exact hfd
  have hchain : ∀ u : (Fin 5 → ℂ) × ℂ,
      fderiv ℂ f (x, z) ((fderiv ℂ X p₀ u, fderiv ℂ (ζt ∘ Z) p₀ u)) = fderiv ℂ (φ i₀ j) w u.1 := by
    intro u
    have e1 := hfS.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp p₀ hfd' hSf.differentiableAt, hSf.fderiv, hS0] at e1
    have e2 : fderiv ℂ (fun p : (Fin 5 → ℂ) × ℂ => φ i₀ j p.1) p₀ u = fderiv ℂ (φ i₀ j) w u.1 := by
      rw [show (fun p : (Fin 5 → ℂ) × ℂ => φ i₀ j p.1) = φ i₀ j ∘ Prod.fst from rfl,
        fderiv_comp p₀ hdφ differentiableAt_fst, fderiv_fst]
      rfl
    rw [← e2, ← e1]
    rfl
  -- the transition derivative is surjective
  have hwj' : φ i₀ j w ∈ hitOverlap F γ Tm r (e j) (e i₀) := hmaps i₀ j hwj
  have hback : φ j i₀ (φ i₀ j w) = w := hinv i₀ j w hwj
  have hdφ' : DifferentiableAt ℂ (φ j i₀) (φ i₀ j w) :=
    (hφd' _ hwj').differentiableAt (hOo'.mem_nhds hwj')
  have hid : ∀ v, fderiv ℂ (φ i₀ j) w (fderiv ℂ (φ j i₀) (φ i₀ j w) v) = v := by
    intro v
    have heq : (φ i₀ j ∘ φ j i₀) =ᶠ[𝓝 (φ i₀ j w)] id := by
      filter_upwards [hOo'.mem_nhds hwj'] with w' hw'
      exact hinv j i₀ w' hw'
    have h1 := heq.fderiv_eq (𝕜 := ℂ)
    have hdφb : DifferentiableAt ℂ (φ i₀ j) (φ j i₀ (φ i₀ j w)) := by rw [hback]; exact hdφ
    rw [fderiv_comp _ hdφb hdφ', fderiv_id, hback] at h1
    exact congrArg (fun L => L v) h1
  refine ⟨fun v => ⟨(fderiv ℂ X p₀ (fderiv ℂ (φ j i₀) (φ i₀ j w) v, 0),
    fderiv ℂ (ζt ∘ Z) p₀ (fderiv ℂ (φ j i₀) (φ i₀ j w) v, 0)), ?_⟩, ?_⟩
  · rw [hchain]
    exact hid v
  · set M := skyMult z
    set s := (skyBranch F γ Tm r x c (skyCoord a b z)).2.1
    refine ⟨(M * s) • fderiv ℂ (ζt ∘ Z) p₀ (0, 1), ?_⟩
    have hs0 : s ≠ 0 := (hspec x c (skyCoord a b z) hx hζ1 hζ2).1.2.1
    have hvec : (((F x).mulVec (nullDir (a, b) z), (M * s) • fderiv ℂ (ζt ∘ Z) p₀ (0, 1)) :
        MPt × (ℂ × ℂ)) = (M * s) • (fderiv ℂ X p₀ (0, 1), fderiv ℂ (ζt ∘ Z) p₀ (0, 1)) := by
      apply Prod.ext
      · show (F x).mulVec (nullDir (a, b) z) =
          ((M * s) • (fderiv ℂ X p₀ (0, 1), fderiv ℂ (ζt ∘ Z) p₀ (0, 1))).1
        rw [Prod.smul_fst, hXt, smul_smul, mul_assoc, mul_inv_cancel₀ hs0, mul_one,
          S_4_2_sky_submersion_v1.nullDir_normal a b z, Matrix.mulVec_smul]
      · show (M * s) • fderiv ℂ (ζt ∘ Z) p₀ (0, 1) =
          ((M * s) • (fderiv ℂ X p₀ (0, 1), fderiv ℂ (ζt ∘ Z) p₀ (0, 1))).2
        rw [Prod.smul_snd]
    rw [hvec, map_smul, hchain]
    simp

end ProjectiveTwistorEinsteinGerms.Cards
