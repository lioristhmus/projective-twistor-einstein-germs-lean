module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_fiber
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_curve
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_submersion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_ray_frame_fiber_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem S_4_2_ray_frame_fiber_v1.cdn (a : Bool) (ζ0 : ℂ) :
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

theorem S_4_2_ray_frame_fiber_v1 (hCv : T_4_2_ray_frame_curve) (hSe : T_4_2_ray_frame_section)
    (hLc : T_4_2_ray_frame_local) (hLo : T_4_2_sky_local) (hHA : T_4_2_hit_atlas_core)
    (hSu : T_4_2_sky_submersion) (hKe : T_4_2_sky_kernel_abstract) (hBr : T_4_2_sky_branch)
    (hEs : T_4_2_sky_branch_estimates) (hB : T_4_2_sky_basic) (hAC : T_4_2_ray_atlas_chart) :
    T_4_2_ray_frame_fiber := by
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx a b z j hj v u hvu k
  obtain ⟨hval, hev⟩ := hLo g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x a b z hx
  obtain ⟨_, hevE⟩ := hLc Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x a b z j hx hj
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
    lt_of_le_of_lt (S_4_2_ray_frame_fiber_v1.normal_le a z.1) (by norm_num)
  have hζ2 : ‖(skyCoord a b z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_ray_frame_fiber_v1.normal_le b z.2) (by norm_num)
  set w := (skyBranch F γ Tm r x c (skyCoord a b z)).1 with hwdef
  have hA := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨_, _, _, _, _, _, hcoc, _⟩ := id hA
  obtain ⟨hhol, _⟩ := hB g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨j₀, hj₀⟩ := hhol a b (x, z) ⟨hx, Set.mem_univ _⟩
  let f := fun y : MPt × (ℂ × ℂ) => atlasCoord φ (skyFamily F γ Tm r e y.1 a b y.2) j
  have hfd : DifferentiableAt ℂ f (x, z) := (hAC (MPt × (ℂ × ℂ)) ι 5 _ _ φ
    (fun y : MPt × (ℂ × ℂ) => skyFamily F γ Tm r e y.1 a b y.2) (x, z) j j₀ hA hj₀ hj).1.2
  obtain ⟨X, Z, t₀, hX0, hZ0, hXd, hZd, hXt, hevS, hcurve⟩ :=
    hCv Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x c (skyCoord a b z) j hx hζ1 hζ2 hj
  set p₀ : (Fin 5 → ℂ) × ℂ := (w, t₀) with hp₀
  have hζd : DifferentiableAt ℂ ζt (Z p₀) := by
    rw [hZ0, hζt]
    have hf1 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.1) (skyCoord a b z) := differentiableAt_fst
    have hf2 : DifferentiableAt ℂ (fun q : ℂ × ℂ => q.2) (skyCoord a b z) := differentiableAt_snd
    have g1 := (S_4_2_ray_frame_fiber_v1.cdn a z.1).comp (skyCoord a b z) hf1
    have g2 := (S_4_2_ray_frame_fiber_v1.cdn b z.2).comp (skyCoord a b z) hf2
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
  let dx := fderiv ℂ X p₀ (0, 1)
  let dz := fderiv ℂ (ζt ∘ Z) p₀ (0, 1)
  have hline : HasDerivAt (fun t : ℂ => ((w, t) : (Fin 5 → ℂ) × ℂ)) ((0, 1) : (Fin 5 → ℂ) × ℂ) t₀ :=
    (hasDerivAt_const t₀ w).prodMk (hasDerivAt_id t₀)
  have hpath : HasDerivAt (fun t : ℂ => S (w, t)) (dx, dz) t₀ :=
    hSf.comp_hasDerivAt t₀ hline
  have hlim : Tendsto (fun t : ℂ => S (w, t)) (𝓝 t₀) (𝓝 (x, z)) :=
    hts.comp hline.continuousAt.tendsto
  have hconst : (fun t : ℂ => f (S (w, t))) =ᶠ[𝓝 t₀] fun _ => φ i₀ j w := by
    filter_upwards [hlim.eventually hev, hlim.eventually hevE,
      hline.continuousAt.tendsto.eventually hevS] with t ht hEt hbranch
    obtain ⟨_, _, _, hs1, hs2⟩ := ht
    obtain ⟨_, _, _, hin, _⟩ := hEt
    have hval' : (skyBranch F γ Tm r (S (w, t)).1 c (ζt (S (w, t)).2)).1 = w := by
      rw [hS]
      change (skyBranch F γ Tm r (X (w, t)) c (ζt (ζt (Z (w, t))))).1 = w
      rw [hζinv]
      exact hbranch.2.2.2
    rw [hζt] at hval'
    have hcomp := (hcoc _ i₀ j _ hs1 (by rw [hs2]; exact hin)).2
    change φ _ j _ = φ i₀ j w
    rw [← hcomp, hs2]
    exact congrArg (φ i₀ j) hval'
  have hfd' : DifferentiableAt ℂ f (S (w, t₀)) := by rw [hS0]; exact hfd
  have hker : fderiv ℂ f (x, z) (dx, dz) = 0 := by
    have hd : HasDerivAt (fun t : ℂ => f (S (w, t))) (fderiv ℂ f (S (w, t₀)) (dx, dz)) t₀ :=
      HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℂ f (S (w, t₀)))
        (f := fun t : ℂ => S (w, t)) t₀ hfd'.hasFDerivAt hpath
    have h := hd.unique ((hasDerivAt_const t₀ (φ i₀ j w)).congr_of_eventuallyEq hconst)
    rwa [hS0] at h
  have hdx : dx ≠ 0 := by
    have hs := (hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm).1 x c (skyCoord a b z) hx hζ1 hζ2
    have hb := (hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x c (skyCoord a b z) hx hζ1 hζ2).2.2.1
    intro hz
    change fderiv ℂ X p₀ (0, 1) = 0 at hz
    rw [hXt] at hz
    rcases smul_eq_zero.mp hz with hs' | hk
    · exact (inv_ne_zero hs.1.2.1) hs'
    · norm_num [hk] at hb
  let E := fun y : MPt × (ℂ × ℂ) => skyFrame F γ P Tm r e φ y.1 k a b y.2 j
  have hEd : DifferentiableAt ℂ E (S (w, t₀)) := by
    rw [hS0]
    exact (hSe Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx).2 a b z j hj k
  have hEpath : (fun t : ℂ => E (S (w, t))) =ᶠ[𝓝 t₀] fun t =>
      skyFrameRep F γ P Tm r e φ (X (w, t)) k c (Z (w, t)) j := by
    filter_upwards [hlim.eventually hevE] with t h1
    have h := h1.2.2.2.2 k
    have heq : E (S (w, t)) =
        skyFrameRep F γ P Tm r e φ (S (w, t)).1 k c (ζt (S (w, t)).2) j := by
      rw [hζt]
      exact h
    rw [heq, hS]
    change skyFrameRep F γ P Tm r e φ (X (w, t)) k c (ζt (ζt (Z (w, t)))) j = _
    rw [hζinv]
  have hEdt : HasDerivAt (fun t : ℂ => E (S (w, t))) (fderiv ℂ E (S (w, t₀)) (dx, dz)) t₀ :=
    HasFDerivAt.comp_hasDerivAt (l := E) (l' := fderiv ℂ E (S (w, t₀)))
      (f := fun t : ℂ => S (w, t)) t₀ hEd.hasFDerivAt hpath
  have hparallel := hEdt.unique ((hcurve k).congr_of_eventuallyEq hEpath)
  rw [hS0] at hparallel
  have hsur := (hSu g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hx a b z j hj).1
  obtain ⟨hvertical, hbase⟩ := hKe (fderiv ℂ f (x, z)) dx dz hsur hker hdx
  obtain ⟨d, hv⟩ := hbase v u hvu
  have hdiff : ((v, u) : MPt × (ℂ × ℂ)) - d • (dx, dz) = (0, u - d • dz) := by
    rw [hv]; simp
  have hu : u - d • dz = 0 := by
    apply hvertical
    rw [← hdiff, map_sub, map_smul, hker, smul_zero, hvu, sub_zero]
  have heq : ((v, u) : MPt × (ℂ × ℂ)) = d • (dx, dz) := by
    rw [hv, sub_eq_zero.mp hu]; rfl
  change fderiv ℂ E (x, z) (v, u) = _
  rw [heq, map_smul, hparallel, hv, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, smul_eq_mul, smul_smul]
  rfl

end ProjectiveTwistorEinsteinGerms.Cards
