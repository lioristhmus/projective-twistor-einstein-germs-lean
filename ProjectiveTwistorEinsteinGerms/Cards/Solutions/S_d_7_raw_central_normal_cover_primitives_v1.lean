module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_normal_cover_primitives
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_contact_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_normal_local_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_levi_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_section_restriction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_section_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_additive_open_sieve_gluing
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_contact_line_arbitrary_cover_h1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_levi_signed_cech_primitive
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section


open Filter Topology

private abbrev RawCentralContactSeed.skyCoord {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (A : ι) (z : ℂ × ℂ) :=
  atlasCoord seed.phi (seed.sky a b z) A

/-- The actual Levi covector of an ambient tangent representative. -/
private def RawCentralContactSeed.leviCovector {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (v : Fin 5 → ℂ) :
    Module.Dual ℂ (ℂ × ℂ) :=
  let q := seed.skyCoord a b A
  let da := fderiv ℂ (seed.alpha A) (q z)
  ((da - ContinuousLinearMap.flip da) v).toLinearMap.comp (fderiv ℂ q z).toLinearMap

private theorem RawCentralContactSeed.leviCovector_apply {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (v : Fin 5 → ℂ) (t : ℂ × ℂ) :
    seed.leviCovector a b z A v t =
      formDeriv (seed.alpha A) (seed.skyCoord a b A z) v
        (fderiv ℂ (seed.skyCoord a b A) z t) := rfl

private theorem rawSkyDual_ext {f g : Module.Dual ℂ (ℂ × ℂ)}
    (h₁ : f (1,0) = g (1,0)) (h₂ : f (0,1) = g (0,1)) : f = g := by
  apply LinearMap.ext
  intro t
  have ht : t.1 • ((1,0) : ℂ × ℂ) + t.2 • ((0,1) : ℂ × ℂ) = t := by
    ext <;> simp
  conv_lhs => rw [← ht]
  conv_rhs => rw [← ht]
  simp only [map_add, map_smul, h₁, h₂]

/-- Three coordinates on the given ambient quotient before passing to classes:
the contact projection and the two components of the Levi covector. -/
private def RawCentralContactSeed.normalCoordinates {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) : (Fin 5 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  let q := seed.skyCoord a b A
  let da := fderiv ℂ (seed.alpha A) (q z)
  let lc := fun t : ℂ × ℂ =>
    ((da - ContinuousLinearMap.flip da).flip (fderiv ℂ q z t)).toLinearMap
  LinearMap.pi ![(seed.alpha A (q z)).toLinearMap, lc (1,0), lc (0,1)]

private theorem RawCentralContactSeed.normalCoordinates_apply {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (v : Fin 5 → ℂ) :
    seed.normalCoordinates a b z A v =
      ![seed.alpha A (seed.skyCoord a b A z) v, seed.leviCovector a b z A v (1,0),
        seed.leviCovector a b z A v (0,1)] := by
  funext i
  fin_cases i <;> rfl

private theorem RawCentralContactSeed.normalCoordinates_surjective_ker
    (normal : T_d_7_raw_central_contact_normal) {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    Function.Surjective (seed.normalCoordinates a b z A) ∧
      (seed.normalCoordinates a b z A).ker = skyTangentRange seed.phi seed.sky a b z A := by
  let T := skyTangentRange seed.phi seed.sky a b z A
  let L := seed.normalCoordinates a b z A
  let q := seed.skyCoord a b A
  let lv := seed.leviCovector a b z A
  have read v : L v = ![seed.alpha A (q z) v, lv v (1,0), lv v (0,1)] :=
    seed.normalCoordinates_apply a b z A v
  obtain ⟨_, _, out, sur, hOut, identify, hId, _⟩ := (normal ι seed).1 a b z A vis
  have proj (v : Fin 5 → ℂ) : out (T.mkQ v) = seed.alpha A (q z) v := hOut v
  have cov (v : Fin 5 → ℂ) (hz : out (T.mkQ v) = 0) : identify ⟨_,hz⟩ = lv v :=
    LinearMap.ext (hId v hz)
  change Function.Surjective L ∧ L.ker = T
  constructor
  · intro u
    obtain ⟨p, hp⟩ := sur (u 0)
    obtain ⟨v, hv⟩ := T.mkQ_surjective p
    let need : Module.Dual ℂ (ℂ × ℂ) :=
      (u 1 - lv v (1,0)) • LinearMap.fst ℂ ℂ ℂ + (u 2 - lv v (0,1)) • LinearMap.snd ℂ ℂ ℂ
    let k := identify.symm need
    obtain ⟨w, hw⟩ := T.mkQ_surjective k.val
    have hkw : out (T.mkQ w) = 0 := hw ▸ k.property
    have hCov : lv w = need := by
      rw [← cov w hkw, ← identify.apply_symm_apply need]
      exact congrArg identify (Subtype.ext hw)
    have h₀ : seed.alpha A (q z) v = u 0 := (proj v).symm.trans ((congrArg out hv).trans hp)
    have h₀w : seed.alpha A (q z) w = 0 := (proj w).symm.trans hkw
    have h₁ : lv w (1,0) = u 1 - lv v (1,0) := by rw [hCov]; simp [need]
    have h₂ : lv w (0,1) = u 2 - lv v (0,1) := by rw [hCov]; simp [need]
    refine ⟨v + w, ?_⟩
    rw [map_add, read v, read w]
    funext i
    fin_cases i
    · change seed.alpha A (q z) v + seed.alpha A (q z) w = u 0
      rw [h₀, h₀w, add_zero]
    · change lv v (1,0) + lv w (1,0) = u 1
      rw [h₁, add_sub_cancel]
    · change lv v (0,1) + lv w (0,1) = u 2
      rw [h₂, add_sub_cancel]
  · ext v
    constructor
    · intro hv
      change L v = 0 at hv
      rw [read v] at hv
      have h₀ : out (T.mkQ v) = 0 := (proj v).trans (congrFun hv 0)
      have hCov : identify ⟨_,h₀⟩ = 0 := by
        rw [cov v h₀]
        exact rawSkyDual_ext (congrFun hv 1) (congrFun hv 2)
      exact (Submodule.Quotient.mk_eq_zero T).mp
        (congrArg Subtype.val (identify.map_eq_zero_iff.mp hCov))
    · intro hv
      have hQ : T.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero T).mpr hv
      have h₀ : out (T.mkQ v) = 0 := by rw [hQ, map_zero]
      have hCov : lv v = 0 := by
        rw [← cov v h₀, show (⟨_,h₀⟩ : out.ker) = 0 from Subtype.ext hQ, map_zero]
      change L v = 0
      rw [read v, ← proj v, h₀, hCov]
      funext i
      fin_cases i <;> rfl

/-- A single holomorphic right inverse on a neighborhood in the same visible
angular and ambient chart. It lifts any three holomorphic coordinates. -/
private theorem RawCentralContactSeed.localNormalInverse
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    (localLift : T_4_2_normal_local_lift) {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    ∃ lift : (ℂ × ℂ) → (Fin 3 → ℂ) → (Fin 5 → ℂ), ∀ᶠ y in 𝓝 z,
      AtlasInChart seed.O (seed.sky a b y) A ∧
      (∀ u, seed.normalCoordinates a b y A (lift y u) = u) ∧
      ∀ f : (ℂ × ℂ) → Fin 3 → ℂ, DifferentiableAt ℂ f y →
        DifferentiableAt ℂ (fun t => lift t (f t)) y := by
  obtain ⟨B, hol⟩ := seed.holomorphic a b z (Set.mem_univ z)
  have near := (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z A B seed.atlas hol vis).1.1
  have holo : ∀ᶠ y in 𝓝 z, ∀ v i, DifferentiableAt ℂ (fun t => seed.normalCoordinates a b t A v i) y := by
    filter_upwards [near] with y hy
    obtain ⟨dAlpha, dLevi, _⟩ := (normal ι seed).1 a b y A hy
    intro v i
    simp only [seed.normalCoordinates_apply, seed.leviCovector_apply]
    fin_cases i
    · exact dAlpha v
    · exact dLevi v (1,0)
    · exact dLevi v (0,1)
  obtain ⟨lift, hlift⟩ := localLift _ _ 3 (fun y => seed.normalCoordinates a b y A) z
    (seed.normalCoordinates_surjective_ker normal a b z A vis).1 holo
  exact ⟨lift, near.and hlift⟩

/-- Equality of representatives read by the same three coordinates is
equality in the actual normal quotient. -/
private theorem RawCentralContactSeed.normalClass_eq_iff
    (normal : T_d_7_raw_central_contact_normal) {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (vis : AtlasInChart seed.O (seed.sky a b z) A)
    (v w : Fin 5 → ℂ) :
    (skyTangentRange seed.phi seed.sky a b z A).mkQ v =
        (skyTangentRange seed.phi seed.sky a b z A).mkQ w ↔
      seed.normalCoordinates a b z A v = seed.normalCoordinates a b z A w := by
  let T := skyTangentRange seed.phi seed.sky a b z A
  let L := seed.normalCoordinates a b z A
  change T.mkQ v = T.mkQ w ↔ L v = L w
  calc
    T.mkQ v = T.mkQ w ↔ v - w ∈ (T.mkQ).ker := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    _ ↔ v - w ∈ L.ker := by
      rw [Submodule.ker_mkQ, (seed.normalCoordinates_surjective_ker normal a b z A vis).2]
    _ ↔ L v = L w := by rw [LinearMap.mem_ker, map_sub, sub_eq_zero]

open Filter Topology

private abbrev RawSkyNormalValues {ι : Type} (seed : RawCentralContactSeed ι) :=
  ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A

/-- Holomorphic contact-line coefficients on a saturated open of the same sky. -/
private def RawCentralContactSeed.IsContactLineOn {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (l : Bool → Bool → (ℂ × ℂ) → ι → ℂ) : Prop :=
  (∀ a b z A, ¬ (z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A) → l a b z A = 0) ∧
  (∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A →
    DifferentiableAt ℂ (fun y => l a b y A) z) ∧
  ∀ a b z a' b' z' A B, z ∈ W.domain a b → P1P1Same a b z a' b' z' →
    AtlasInChart seed.O (seed.sky a b z) A → AtlasInChart seed.O (seed.sky a' b' z') B →
    l a' b' z' B = seed.c A B (seed.skyCoord a b A z) * l a b z A

/-- The contact projection of a holomorphic normal section in the existing
normal-sheaf presentation. Its reading is fixed by every representative. -/
private theorem RawCentralContactSeed.projectNormalSection
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch)
    (s : RawSkyNormalValues seed) (hs : IsSkyNormalOn seed.O seed.phi seed.sky W s) :
    ∃! l, seed.IsContactLineOn W l ∧
      ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ v,
        (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A →
        l a b z A = seed.alpha A (seed.skyCoord a b A z) v := by
  classical
  let T := skyTangentRange seed.phi seed.sky
  choose V hV using fun a b z A => (T a b z A).mkQ_surjective (s a b z A)
  let l (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
    if z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A then
      seed.alpha A (seed.skyCoord a b A z) (V a b z A) else 0
  have eval a b z A (hz : z ∈ W.domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A)
      v (hv : (T a b z A).mkQ v = s a b z A) :
      l a b z A = seed.alpha A (seed.skyCoord a b A z) v := by
    obtain ⟨_, _, out, _, proj, _⟩ := (normal ι seed).1 a b z A vis
    rw [show l a b z A = seed.alpha A (seed.skyCoord a b A z) (V a b z A) from ite_eq_left ⟨hz,vis⟩]
    exact ((proj _).symm.trans (congrArg out ((hV a b z A).trans hv.symm))).trans (proj v)
  refine ⟨l, ⟨⟨fun _ _ _ _ h => ite_eq_right h, ?_, ?_⟩, eval⟩, ?_⟩
  · intro a b z A hz vis
    obtain ⟨Vloc, hloc⟩ := hs.2.1 a b z A hz vis
    let q := seed.skyCoord a b A
    have eq : (fun y => l a b y A) =ᶠ[𝓝 z] fun y => seed.alpha A (q y) (Vloc y) :=
      hloc.mono fun y hy => eval a b y A hy.1 hy.2.2.1 _ hy.2.2.2
    have hx : q z ∈ seed.U A :=
      (seed.atlas.2.1 A (seed.sky a b z).1).2 (seed.atlas.2.2.2.2.1 (seed.sky a b z).1 A vis)
    obtain ⟨B, hB⟩ := seed.holomorphic a b z (Set.mem_univ z)
    have hq := (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z A B seed.atlas hB vis).1.2
    have hd := ((seed.contact.2.1 A).differentiableAt ((seed.atlas.1 A).mem_nhds hx)).comp z hq
    exact (hd.clm_apply hloc.self_of_nhds.2.1).congr_of_eventuallyEq eq
  · intro a b z a' b' z' A B hz same vis vis'
    obtain ⟨_, _, _, _, _, proj, _⟩ := (normal ι seed).2 a b a' b' z z' A B same vis vis'
    let v := V a b z A
    let w := fderiv ℂ (seed.phi A B) (seed.skyCoord a b A z) v
    have hw := hs.2.2 a b z a' b' z' A B hz same vis vis' v (hV a b z A)
    rw [eval a' b' z' B ((W.invariant same).mp hz) vis' w hw, eval a b z A hz vis v (hV a b z A)]
    exact proj v
  · intro m hm
    funext a b z A
    by_cases h : z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A
    · exact (hm.2 a b z A h.1 h.2 _ (hV a b z A)).trans
        (eval a b z A h.1 h.2 _ (hV a b z A)).symm
    · exact (hm.1.1 a b z A h).trans (ite_eq_right h).symm

private theorem rawNormalSectionFromCoordinates
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    (localLift : T_4_2_normal_local_lift) {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (u : Bool → Bool → (ℂ × ℂ) → ι → Fin 3 → ℂ)
    (holo : ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A →
      DifferentiableAt ℂ (fun y => u a b y A) z)
    (transport : ∀ a b z a' b' z' A B, z ∈ W.domain a b → P1P1Same a b z a' b' z' →
      AtlasInChart seed.O (seed.sky a b z) A → AtlasInChart seed.O (seed.sky a' b' z') B →
      ∀ v, seed.normalCoordinates a b z A v = u a b z A →
        seed.normalCoordinates a' b' z' B (fderiv ℂ (seed.phi A B) (seed.skyCoord a b A z) v) =
          u a' b' z' B) :
    ∃! s : RawSkyNormalValues seed, IsSkyNormalOn seed.O seed.phi seed.sky W s ∧
      ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ v,
        (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A ↔
        seed.normalCoordinates a b z A v = u a b z A := by
  classical
  let T := skyTangentRange seed.phi seed.sky
  choose V hV using fun a b z A (h : z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A) =>
    (seed.normalCoordinates_surjective_ker normal a b z A h.2).1 (u a b z A)
  let s (a b : Bool) (z : ℂ × ℂ) (A : ι) : (Fin 5 → ℂ) ⧸ T a b z A :=
    if h : z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A then
      (T a b z A).mkQ (V a b z A h) else 0
  have eval a b z A (hW : z ∈ W.domain a b) (hA : AtlasInChart seed.O (seed.sky a b z) A) v :
      (T a b z A).mkQ v = s a b z A ↔ seed.normalCoordinates a b z A v = u a b z A := by
    have h : z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A := ⟨hW,hA⟩
    rw [show s a b z A = (T a b z A).mkQ (V a b z A h) from dite_eq_left h]
    exact (seed.normalClass_eq_iff normal a b z A hA v (V a b z A h)).trans
      (by rw [hV])
  have outside a b z A (h : ¬ (z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A)) :
      s a b z A = 0 := dite_eq_right h
  refine ⟨s, ⟨⟨outside, ?_, ?_⟩, eval⟩, ?_⟩
  · intro a b z A hW vis
    obtain ⟨lift, hLift⟩ := seed.localNormalInverse normal rechart localLift a b z A vis
    refine ⟨fun y => lift y (u a b y A), ?_⟩
    filter_upwards [hLift, (W.isOpen a b).mem_nhds hW] with y hy hyW
    exact ⟨hyW, hy.2.2 _ (holo a b y A hyW hy.1), hy.1,
      (eval a b y A hyW hy.1 _).2 (hy.2.1 _)⟩
  · intro a b z a' b' z' A B hW same vis vis' v hv
    exact (eval a' b' z' B ((W.invariant same).mp hW) vis' _).2
      (transport a b z a' b' z' A B hW same vis vis' v ((eval a b z A hW vis v).1 hv))
  · intro t ht
    funext a b z A
    by_cases h : z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A
    · obtain ⟨v, hv⟩ := (T a b z A).mkQ_surjective (t a b z A)
      exact hv.symm.trans ((eval a b z A h.1 h.2 v).2 ((ht.2 a b z A h.1 h.2 v).1 hv))
    · exact (ht.1.1 a b z A h).trans (outside a b z A h).symm

private theorem rawP1DerivativeUnit (a b : Bool) (z z' : ℂ) (same : P1Same a z b z') :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun x : ℂ => if a = b then x else x⁻¹) d z := by
  rcases same with ⟨eq,rfl⟩ | ⟨ne,nz,rfl⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [show (fun x : ℂ => if a = b then x else x⁻¹) = id by
      funext x
      exact ite_eq_left eq]
    exact hasDerivAt_id z
  · exact ⟨-(z ^ 2)⁻¹, neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 nz)),
      by simpa only [ite_eq_right ne] using hasDerivAt_inv nz⟩

private theorem rawSkyChangeDerivSurjective (a b a' b' : Bool) (z z' : ℂ × ℂ)
    (same : P1P1Same a b z a' b' z') :
    Function.Surjective (fderiv ℂ (fun y : ℂ × ℂ =>
      (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)) z) := by
  obtain ⟨d, hD, hd⟩ := rawP1DerivativeUnit a a' _ _ same.1
  obtain ⟨e, hE, he⟩ := rawP1DerivativeUnit b b' _ _ same.2
  have D := (hd.hasFDerivAt.comp z hasFDerivAt_fst).prodMk (he.hasFDerivAt.comp z hasFDerivAt_snd)
  intro v
  refine ⟨(d⁻¹ * v.1,e⁻¹ * v.2), ?_⟩
  change fderiv ℂ (fun y : ℂ × ℂ => (((fun x => if a = a' then x else x⁻¹) ∘ Prod.fst) y,
    ((fun x => if b = b' then x else x⁻¹) ∘ Prod.snd) y)) z (d⁻¹ * v.1,e⁻¹ * v.2) = v
  rw [D.fderiv]
  change (d⁻¹ * v.1 * d, e⁻¹ * v.2 * e) = v
  apply Prod.ext
  · calc
      d⁻¹ * v.1 * d = (d⁻¹ * d) * v.1 := by ac_rfl
      _ = v.1 := by rw [inv_mul_cancel₀ hD, one_mul]
  · calc
      e⁻¹ * v.2 * e = (e⁻¹ * e) * v.2 := by ac_rfl
      _ = v.2 := by rw [inv_mul_cancel₀ hE, one_mul]

/-- Holomorphic sections of the sky cotangent bundle tensored with the
contact line, in the supplied angular and contact frames. -/
private def RawCentralContactSeed.IsLeviCovectorOn {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (l : Bool → Bool → (ℂ × ℂ) → ι → Module.Dual ℂ (ℂ × ℂ)) : Prop :=
  (∀ a b z A, ¬ (z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A) → l a b z A = 0) ∧
  (∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ t,
    DifferentiableAt ℂ (fun y => l a b y A t) z) ∧
  ∀ a b z a' b' z' A B, z ∈ W.domain a b → P1P1Same a b z a' b' z' →
    AtlasInChart seed.O (seed.sky a b z) A → AtlasInChart seed.O (seed.sky a' b' z') B →
    let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
    ∀ t, l a' b' z' B (fderiv ℂ h z t) = seed.c A B (seed.skyCoord a b A z) * l a b z A t

/-- A holomorphic covector section has a unique normal section in the contact
kernel, after descending via the actual ambient derivative on every overlap. -/
private theorem RawCentralContactSeed.injectLeviSection
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    (localLift : T_4_2_normal_local_lift) {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (l : Bool → Bool → (ℂ × ℂ) → ι → Module.Dual ℂ (ℂ × ℂ))
    (hl : seed.IsLeviCovectorOn W l) :
    ∃! s : RawSkyNormalValues seed, IsSkyNormalOn seed.O seed.phi seed.sky W s ∧
      ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ v,
        (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A ↔
        seed.alpha A (seed.skyCoord a b A z) v = 0 ∧ seed.leviCovector a b z A v = l a b z A := by
  let u (a b : Bool) (z : ℂ × ℂ) (A : ι) : Fin 3 → ℂ := ![0, l a b z A (1,0), l a b z A (0,1)]
  have reads a b z A v :
      seed.normalCoordinates a b z A v = u a b z A ↔
      seed.alpha A (seed.skyCoord a b A z) v = 0 ∧ seed.leviCovector a b z A v = l a b z A := by
    rw [seed.normalCoordinates_apply]
    constructor
    · intro hv
      exact ⟨congrFun hv 0, rawSkyDual_ext (congrFun hv 1) (congrFun hv 2)⟩
    · intro ⟨h₀, h⟩
      simp only [u,h₀,h]
  have holo a b z A (hz : z ∈ W.domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
      DifferentiableAt ℂ (fun y => u a b y A) z := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact differentiableAt_const 0
    · exact hl.2.1 a b z A hz vis (1,0)
    · exact hl.2.1 a b z A hz vis (0,1)
  have trans a b z a' b' z' A B (hz : z ∈ W.domain a b) (same : P1P1Same a b z a' b' z')
      (vis : AtlasInChart seed.O (seed.sky a b z) A) (vis' : AtlasInChart seed.O (seed.sky a' b' z') B)
      v (hv : seed.normalCoordinates a b z A v = u a b z A) :
      seed.normalCoordinates a' b' z' B (fderiv ℂ (seed.phi A B) (seed.skyCoord a b A z) v) =
        u a' b' z' B := by
    obtain ⟨h₀,hCov⟩ := (reads a b z A v).1 hv
    obtain ⟨_,_,_,_,_,proj,levi⟩ := (normal ι seed).2 a b a' b' z z' A B same vis vis'
    let w := fderiv ℂ (seed.phi A B) (seed.skyCoord a b A z) v
    apply (reads a' b' z' B w).2
    refine ⟨(proj v).trans (by rw [h₀,mul_zero]), ?_⟩
    apply LinearMap.ext
    intro t
    obtain ⟨r,rfl⟩ := rawSkyChangeDerivSurjective a b a' b' z z' same t
    rw [seed.leviCovector_apply, levi v h₀ r, ← seed.leviCovector_apply, hCov]
    exact (hl.2.2 a b z a' b' z' A B hz same vis vis' r).symm
  obtain ⟨s, hs, unique⟩ :=
    rawNormalSectionFromCoordinates normal rechart localLift seed W u holo trans
  refine ⟨s, ⟨hs.1, ?_⟩, ?_⟩
  · intro a b z A hz vis v
    exact (hs.2 a b z A hz vis v).trans (reads a b z A v)
  · intro t ht
    apply unique t
    refine ⟨ht.1, ?_⟩
    intro a b z A hz vis v
    exact (ht.2 a b z A hz vis v).trans (reads a b z A v).symm

open Filter Topology

private theorem mixedLevi (chain : T_4_2_sky_levi_chain) (smooth : T_4_2_holo_map_smooth_germ)
    {ι : Type} (seed : RawCentralContactSeed ι) (A B : ι) (p : Fin 5 → ℂ)
    (hp : p ∈ seed.O A B) (v w : Fin 5 → ℂ) (hw : seed.alpha A p w = 0) :
    let phi := seed.phi A B
    let c := seed.c A B
    formDeriv (seed.alpha B) (phi p) (fderiv ℂ phi p v) (fderiv ℂ phi p w) =
      c p * formDeriv (seed.alpha A) p v w -
        fderiv ℂ c p w * seed.alpha A p v := by
  let phi := seed.phi A B
  let c := seed.c A B
  obtain ⟨openU, openO, _, hphi, mapO, _⟩ := seed.atlas
  obtain ⟨line, hAlpha, _, _, tr⟩ := seed.contact
  have nh : ∀ᶠ y in 𝓝 p, y ∈ seed.O A B := (openO A B).1.mem_nhds hp
  have d := smooth _ _ phi p
    (nh.mono fun y hy => (hphi A B).differentiableAt ((openO A B).1.mem_nhds hy)) 2
  have da := (hAlpha A).differentiableAt ((openU A).mem_nhds ((openO A B).2 hp))
  have db := (hAlpha B).differentiableAt ((openU B).mem_nhds ((openO B A).2 (mapO A B hp)))
  have dc := (line.1 A B).differentiableAt nh
  have ev (u t : Fin 5 → ℂ) :
      fderiv ℂ (fun y => seed.alpha B (phi y) (fderiv ℂ phi y u)) p t =
        seed.alpha A p u * fderiv ℂ c p t + c p * fderiv ℂ (seed.alpha A) p t u := by
    have eq : (fun y => seed.alpha B (phi y) (fderiv ℂ phi y u)) =ᶠ[𝓝 p]
        (fun y => c y * seed.alpha A y u) := nh.mono fun y hy => tr A B y hy u
    have D := dc.hasFDerivAt.fun_mul (da.hasFDerivAt.clm_apply (hasFDerivAt_const u p))
    rw [eq.fderiv_eq, D.fderiv]
    simp [c, add_comm]
  change formDeriv (seed.alpha B) (phi p) (fderiv ℂ phi p v) (fderiv ℂ phi p w) = _
  rw [chain _ _ _ p d db v w, ev w v, ev v w, hw]
  unfold formDeriv
  ring

private theorem rawP1SameNear (a b : Bool) (z z' : ℂ) (same : P1Same a z b z') :
    ∀ᶠ y in 𝓝 z, P1Same a y b (if a = b then y else y⁻¹) := by
  rcases same with ⟨eq,rfl⟩ | ⟨ne,nz,rfl⟩
  · exact Eventually.of_forall fun y => Or.inl ⟨eq, by simp [eq]⟩
  · filter_upwards [eventually_ne_nhds nz] with y hy
    exact Or.inr ⟨ne,hy,by simp [ne]⟩

private theorem rawContactLineDeriv
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch)
    (l : Bool → Bool → (ℂ × ℂ) → ι → ℂ) (hl : seed.IsContactLineOn W l)
    (a b a' b' : Bool) (z z' : ℂ × ℂ) (A B : ι)
    (hW : z ∈ W.domain a b) (same : P1P1Same a b z a' b' z')
    (vis : AtlasInChart seed.O (seed.sky a b z) A) (vis' : AtlasInChart seed.O (seed.sky a' b' z') B)
    (t : ℂ × ℂ) :
    let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
    let q := seed.skyCoord a b A
    fderiv ℂ (fun y => l a' b' y B) z' (fderiv ℂ h z t) =
      l a b z A * fderiv ℂ (seed.c A B) (q z) (fderiv ℂ q z t) +
        seed.c A B (q z) * fderiv ℂ (fun y => l a b y A) z t := by
  let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
  let q := seed.skyCoord a b A
  let la := fun y => l a b y A
  let lb := fun y => l a' b' y B
  obtain ⟨hz,mem,_,_,_,_,_⟩ := (normal ι seed).2 a b a' b' z z' A B same vis vis'
  change h z = z' at hz
  obtain ⟨_,_,h1⟩ := rawP1DerivativeUnit a a' _ _ same.1
  obtain ⟨_,_,h2⟩ := rawP1DerivativeUnit b b' _ _ same.2
  have dh : DifferentiableAt ℂ h z := (h1.differentiableAt.comp z differentiableAt_fst).prodMk
    (h2.differentiableAt.comp z differentiableAt_snd)
  obtain ⟨i, hi⟩ := seed.holomorphic a b z (Set.mem_univ z)
  obtain ⟨j, hj⟩ := seed.holomorphic a' b' z' (Set.mem_univ z')
  have ha := (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z A i seed.atlas hi vis).1
  have hb := (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a' b') z' B j seed.atlas hj vis').1
  rw [← hz] at hb
  have eq : (lb ∘ h) =ᶠ[𝓝 z] fun y => seed.c A B (q y) * la y := by
    filter_upwards [ha.1, dh.continuousAt.tendsto.eventually hb.1,
      (W.isOpen a b).mem_nhds hW,
      continuousAt_fst.tendsto.eventually (rawP1SameNear a a' _ _ same.1),
      continuousAt_snd.tendsto.eventually (rawP1SameNear b b' _ _ same.2)] with y ay by' wy r s
    exact hl.2.2 a b y a' b' (h y) A B wy ⟨r,s⟩ ay by'
  have hBlo : DifferentiableAt ℂ lb (h z) := by
    rw [hz]
    exact hl.2.1 a' b' z' B ((W.invariant same).mp hW) vis'
  have hc := (seed.contact.1.1 A B).differentiableAt ((seed.atlas.2.1 A B).1.mem_nhds mem)
  have dL := hBlo.hasFDerivAt.comp z dh.hasFDerivAt
  have dR : HasFDerivAt (fun y => seed.c A B (q y) * la y) _ z :=
    (hc.hasFDerivAt.comp z ha.2.hasFDerivAt).fun_mul (hl.2.1 a b z A hW vis).hasFDerivAt
  have D : fderiv ℂ (lb ∘ h) z = fderiv ℂ (fun y => seed.c A B (q y) * la y) z :=
    eq.fderiv_eq
  rw [dL.fderiv, dR.fderiv] at D
  have Dh := congrArg (fun F : (ℂ × ℂ) →L[ℂ] ℂ => F t) D
  change fderiv ℂ lb z' (fderiv ℂ h z t) =
    la z * fderiv ℂ (seed.c A B) (q z) (fderiv ℂ q z t) + seed.c A B (q z) * fderiv ℂ la z t
  simpa only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, smul_eq_mul,
    hz, add_comm] using Dh

/-- The intrinsic first-jet lift of a contact-line section on the same
saturated open. The Levi component is the negative angular derivative. -/
private theorem RawCentralContactSeed.liftContactLineSection
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    (localLift : T_4_2_normal_local_lift) (chain : T_4_2_sky_levi_chain)
    (smooth : T_4_2_holo_map_smooth_germ) {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (l : Bool → Bool → (ℂ × ℂ) → ι → ℂ) (hl : seed.IsContactLineOn W l) :
    ∃! s : RawSkyNormalValues seed, IsSkyNormalOn seed.O seed.phi seed.sky W s ∧
      ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ v,
        (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A ↔
        seed.alpha A (seed.skyCoord a b A z) v = l a b z A ∧
          seed.leviCovector a b z A v = -(fderiv ℂ (fun y => l a b y A) z).toLinearMap := by
  let j (a b : Bool) (z : ℂ × ℂ) (A : ι) : Module.Dual ℂ (ℂ × ℂ) :=
    -(fderiv ℂ (fun y => l a b y A) z).toLinearMap
  let u (a b : Bool) (z : ℂ × ℂ) (A : ι) : Fin 3 → ℂ := ![l a b z A, j a b z A (1,0), j a b z A (0,1)]
  have reads a b z A v :
      seed.normalCoordinates a b z A v = u a b z A ↔
      seed.alpha A (seed.skyCoord a b A z) v = l a b z A ∧ seed.leviCovector a b z A v = j a b z A := by
    rw [seed.normalCoordinates_apply]
    constructor
    · intro hv
      exact ⟨congrFun hv 0, rawSkyDual_ext (congrFun hv 1) (congrFun hv 2)⟩
    · intro ⟨h0,hj⟩
      simp only [u,h0,hj]
  have holo a b z A (hW : z ∈ W.domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
      DifferentiableAt ℂ (fun y => u a b y A) z := by
    obtain ⟨i,hi⟩ := seed.holomorphic a b z (Set.mem_univ z)
    have ha := (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z A i seed.atlas hi vis).1
    have near := ha.1.and ((W.isOpen a b).mem_nhds hW)
    have sm := smooth _ _ (fun y => l a b y A) z (near.mono fun y hy => hl.2.1 a b y A hy.2 hy.1) 2
    have d := (sm.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact hl.2.1 a b z A hW vis
    · exact (d.clm_apply (differentiableAt_const (1,0))).neg
    · exact (d.clm_apply (differentiableAt_const (0,1))).neg
  have trans a b z a' b' z' A B (hW : z ∈ W.domain a b) (same : P1P1Same a b z a' b' z')
      (vis : AtlasInChart seed.O (seed.sky a b z) A) (vis' : AtlasInChart seed.O (seed.sky a' b' z') B)
      v (hv : seed.normalCoordinates a b z A v = u a b z A) :
      seed.normalCoordinates a' b' z' B (fderiv ℂ (seed.phi A B) (seed.skyCoord a b A z) v) =
        u a' b' z' B := by
    let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
    let q := seed.skyCoord a b A
    let q' := seed.skyCoord a' b' B
    let p := q z
    let w := fderiv ℂ (seed.phi A B) p v
    obtain ⟨h0,hj⟩ := (reads a b z A v).1 hv
    obtain ⟨_,mem,center,dt,_,proj,_⟩ := (normal ι seed).2 a b a' b' z z' A B same vis vis'
    have hc := hl.2.2 a b z a' b' z' A B hW same vis vis'
    apply (reads a' b' z' B w).2
    have alphaTarget : seed.alpha B (q' z') w = l a' b' z' B := by
      refine (proj v).trans ?_
      change seed.c A B p * seed.alpha A p v = l a' b' z' B
      rw [show seed.alpha A p v = l a b z A from h0]
      exact hc.symm
    refine ⟨alphaTarget, ?_⟩
    apply LinearMap.ext
    intro t
    obtain ⟨r,rfl⟩ := rawSkyChangeDerivSurjective a b a' b' z z' same t
    change seed.leviCovector a' b' z' B w (fderiv ℂ h z r) = j a' b' z' B (fderiv ℂ h z r)
    have hMixed := mixedLevi chain smooth seed A B p mem v (fderiv ℂ q z r)
      (seed.legendrian a b z A vis r)
    have hd := rawContactLineDeriv normal rechart seed W l hl a b a' b' z z' A B hW same vis vis' r
    change seed.phi A B p = q' z' at center
    have step := dt r
    change fderiv ℂ q' z' (fderiv ℂ h z r) =
      fderiv ℂ (seed.phi A B) p (fderiv ℂ q z r) at step
    calc
      seed.leviCovector a' b' z' B w (fderiv ℂ h z r) =
          formDeriv (seed.alpha B) (seed.phi A B p) w
            (fderiv ℂ (seed.phi A B) p (fderiv ℂ q z r)) := by
        rw [seed.leviCovector_apply]
        change formDeriv (seed.alpha B) (q' z') w (fderiv ℂ q' z' (fderiv ℂ h z r)) = _
        rw [center, step]
      _ = seed.c A B p * seed.leviCovector a b z A v r -
          fderiv ℂ (seed.c A B) p (fderiv ℂ q z r) * seed.alpha A p v := hMixed
      _ = j a' b' z' B (fderiv ℂ h z r) := by
        rw [hj, show seed.alpha A p v = l a b z A from h0]
        change seed.c A B p * (-(fderiv ℂ (fun y => l a b y A) z r)) -
          fderiv ℂ (seed.c A B) p (fderiv ℂ q z r) * l a b z A =
          -(fderiv ℂ (fun y => l a' b' y B) z' (fderiv ℂ h z r))
        rw [hd]
        ring
  obtain ⟨s, hs, unique⟩ := rawNormalSectionFromCoordinates normal rechart localLift seed W u holo trans
  refine ⟨s, ⟨hs.1, ?_⟩, ?_⟩
  · intro a b z A hz vis v
    exact (hs.2 a b z A hz vis v).trans (reads a b z A v)
  · intro n hn
    apply unique n
    refine ⟨hn.1, ?_⟩
    intro a b z A hz vis v
    exact (hn.2 a b z A hz vis v).trans (reads a b z A v).symm

open Filter Topology
open scoped BigOperators

/-- The kernel of the contact projection on a saturated open consists of
holomorphic Levi covectors, with their actual cotangent and contact changes. -/
private theorem RawCentralContactSeed.readLeviSection
    (normal : T_d_7_raw_central_contact_normal)
    {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch)
    (s : RawSkyNormalValues seed) (hs : IsSkyNormalOn seed.O seed.phi seed.sky W s)
    (vanishes : ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A →
      ∀ v, (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A →
        seed.alpha A (seed.skyCoord a b A z) v = 0) :
    ∃! l, seed.IsLeviCovectorOn W l ∧
      ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A →
        ∀ v, (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A →
          l a b z A = seed.leviCovector a b z A v := by
  classical
  let T := skyTangentRange seed.phi seed.sky
  choose V hV using fun a b z A => (T a b z A).mkQ_surjective (s a b z A)
  let l (a b : Bool) (z : ℂ × ℂ) (A : ι) : Module.Dual ℂ (ℂ × ℂ) :=
    if z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A then
      seed.leviCovector a b z A (V a b z A) else 0
  have eval a b z A (hz : z ∈ W.domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A)
      v (hv : (T a b z A).mkQ v = s a b z A) : l a b z A = seed.leviCovector a b z A v := by
    rw [show l a b z A = seed.leviCovector a b z A (V a b z A) from ite_eq_left ⟨hz,vis⟩]
    have e := (seed.normalClass_eq_iff normal a b z A vis (V a b z A) v).1 ((hV a b z A).trans hv.symm)
    simp only [seed.normalCoordinates_apply] at e
    exact rawSkyDual_ext (congrFun e 1) (congrFun e 2)
  refine ⟨l, ⟨⟨fun _ _ _ _ h => ite_eq_right h, ?_, ?_⟩, eval⟩, ?_⟩
  · intro a b z A hz vis t
    obtain ⟨Vloc, hloc⟩ := hs.2.1 a b z A hz vis
    let q := seed.skyCoord a b A
    let L (y : ℂ × ℂ) : (Fin 5 → ℂ) →L[ℂ] ℂ :=
      let da := fderiv ℂ (seed.alpha A) (q y)
      (da - ContinuousLinearMap.flip da).flip (fderiv ℂ q y t)
    let B := Pi.basisFun ℂ (Fin 5)
    obtain ⟨_, dLevi, _⟩ := (normal ι seed).1 a b z A vis
    have hd : DifferentiableAt ℂ (fun y : ℂ × ℂ => ∑ j, Vloc y j * L y (B j)) z := by
      apply DifferentiableAt.fun_sum
      intro j _
      exact ((differentiableAt_pi.mp hloc.self_of_nhds.2.1) j).mul (dLevi (B j) t)
    refine hd.congr_of_eventuallyEq (hloc.mono fun y hy => ?_)
    change l a b y A t = ∑ j, Vloc y j * L y (B j)
    rw [eval a b y A hy.1 hy.2.2.1 _ hy.2.2.2]
    change L y (Vloc y) = ∑ j, Vloc y j * L y (B j)
    have hB : (∑ j, Vloc y j • B j) = Vloc y := by
      simpa only [Pi.basisFun_repr, B] using B.sum_repr (Vloc y)
    conv_lhs => rw [← hB]
    simp only [map_sum, map_smul, smul_eq_mul]
  · intro a b z a' b' z' A B hz same vis vis'
    dsimp only
    intro t
    obtain ⟨_,_,_,_,_,_,levi⟩ := (normal ι seed).2 a b a' b' z z' A B same vis vis'
    let v := V a b z A
    let w := fderiv ℂ (seed.phi A B) (seed.skyCoord a b A z) v
    have hw := hs.2.2 a b z a' b' z' A B hz same vis vis' v (hV a b z A)
    rw [eval a' b' z' B ((W.invariant same).mp hz) vis' w hw, eval a b z A hz vis v (hV a b z A)]
    simpa only [seed.leviCovector_apply] using levi v (vanishes a b z A hz vis v (hV a b z A)) t
  · intro m hm
    funext a b z A
    by_cases h : z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A
    · exact (hm.2 a b z A h.1 h.2 _ (hV a b z A)).trans
        (eval a b z A h.1 h.2 _ (hV a b z A)).symm
    · exact (hm.1.1 a b z A h).trans (ite_eq_right h).symm

open Filter Topology

/-- Restrict the same visible chart values and extend by zero outside. -/
private def RawCentralContactSeed.cutSection {ι : Type} (seed : RawCentralContactSeed ι)
    {E : Bool → Bool → (ℂ × ℂ) → ι → Type} [∀ a b z A, Zero (E a b z A)]
    (V : SkyOpenPatch) (s : ∀ a b z A, E a b z A) (a b : Bool) (z : ℂ × ℂ) (A : ι) : E a b z A := by
  classical
  exact if z ∈ V.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A then s a b z A else 0

private theorem RawCentralContactSeed.cutSection_of {ι : Type} (seed : RawCentralContactSeed ι)
    {E : Bool → Bool → (ℂ × ℂ) → ι → Type} [∀ a b z A, Zero (E a b z A)]
    {V : SkyOpenPatch} (s : ∀ a b z A, E a b z A) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (hz : z ∈ V.domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    seed.cutSection V s a b z A = s a b z A := ite_eq_left ⟨hz,vis⟩

private theorem RawCentralContactSeed.cutSection_off {ι : Type} (seed : RawCentralContactSeed ι)
    {E : Bool → Bool → (ℂ × ℂ) → ι → Type} [∀ a b z A, Zero (E a b z A)]
    {V : SkyOpenPatch} (s : ∀ a b z A, E a b z A) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (hn : ¬ (z ∈ V.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A)) :
    seed.cutSection V s a b z A = 0 := ite_eq_right hn

private theorem RawCentralContactSeed.visibleNear (rechart : T_4_2_ray_atlas_chart) {ι : Type}
    (seed : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    ∀ᶠ y in 𝓝 z, AtlasInChart seed.O (seed.sky a b y) A := by
  obtain ⟨B,hB⟩ := seed.holomorphic a b z (Set.mem_univ z)
  exact (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z A B seed.atlas hB vis).1.1

private theorem RawCentralContactSeed.cutSection_near (rechart : T_4_2_ray_atlas_chart)
    {ι E : Type} [Zero E] (seed : RawCentralContactSeed ι)
    {V : SkyOpenPatch} (s : Bool → Bool → (ℂ × ℂ) → ι → E) {a b : Bool} {z : ℂ × ℂ} {A : ι}
    (hz : z ∈ V.domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    (fun y => seed.cutSection V s a b y A) =ᶠ[𝓝 z] (fun y => s a b y A) := by
  filter_upwards [(V.isOpen a b).mem_nhds hz, seed.visibleNear rechart a b z A vis] with y hy hv
  exact seed.cutSection_of s hy hv

private theorem RawCentralContactSeed.restrictNormal [rawRestriction : Fact T_4_2_sky_normal_section_restriction] {ι : Type} (seed : RawCentralContactSeed ι)
    {W V : SkyOpenPatch} (inc : ∀ a b, V.domain a b ⊆ W.domain a b)
    {s : RawSkyNormalValues seed} (hs : IsSkyNormalOn seed.O seed.phi seed.sky W s) :
    IsSkyNormalOn seed.O seed.phi seed.sky V (seed.cutSection V s) :=
  (rawRestriction.out ι seed.O seed.phi seed.sky).1 W V s inc hs

private theorem RawCentralContactSeed.restrictContact (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι)
    {W V : SkyOpenPatch} (inc : ∀ a b, V.domain a b ⊆ W.domain a b)
    {l : Bool → Bool → (ℂ × ℂ) → ι → ℂ} (hl : seed.IsContactLineOn W l) :
    seed.IsContactLineOn V (seed.cutSection V l) := by
  refine ⟨fun _ _ _ _ hn => seed.cutSection_off l hn, ?_, ?_⟩
  · intro a b z A hz vis
    exact (hl.2.1 a b z A (inc a b hz) vis).congr_of_eventuallyEq
      (seed.cutSection_near rechart l hz vis)
  · intro a b z a' b' z' A B hz same vis vis'
    rw [seed.cutSection_of l hz vis, seed.cutSection_of l ((V.invariant same).mp hz) vis']
    exact hl.2.2 a b z a' b' z' A B (inc a b hz) same vis vis'

private theorem RawCentralContactSeed.restrictLevi (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι)
    {W V : SkyOpenPatch} (inc : ∀ a b, V.domain a b ⊆ W.domain a b)
    {l : Bool → Bool → (ℂ × ℂ) → ι → Module.Dual ℂ (ℂ × ℂ)} (hl : seed.IsLeviCovectorOn W l) :
    seed.IsLeviCovectorOn V (seed.cutSection V l) := by
  refine ⟨fun _ _ _ _ hn => seed.cutSection_off l hn, ?_, ?_⟩
  · intro a b z A hz vis t
    exact (hl.2.1 a b z A (inc a b hz) vis t).congr_of_eventuallyEq
      ((seed.cutSection_near rechart l hz vis).mono fun _ h =>
        congrArg (fun k : Module.Dual ℂ (ℂ × ℂ) => k t) h)
  · intro a b z a' b' z' A B hz same vis vis'
    dsimp only
    intro t
    rw [seed.cutSection_of l hz vis, seed.cutSection_of l ((V.invariant same).mp hz) vis']
    exact hl.2.2 a b z a' b' z' A B (inc a b hz) same vis vis' t

private abbrev RawCentralContactSeed.ProjectsTo {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (s : RawSkyNormalValues seed) (l : Bool → Bool → (ℂ × ℂ) → ι → ℂ) :=
  ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ v,
    (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A →
      l a b z A = seed.alpha A (seed.skyCoord a b A z) v

private abbrev RawCentralContactSeed.HasLeviRead {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (s : RawSkyNormalValues seed)
    (l : Bool → Bool → (ℂ × ℂ) → ι → Module.Dual ℂ (ℂ × ℂ)) :=
  ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ v,
    (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A ↔
      seed.alpha A (seed.skyCoord a b A z) v = 0 ∧ seed.leviCovector a b z A v = l a b z A

private abbrev RawCentralContactSeed.HasJetRead {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (s : RawSkyNormalValues seed) (l : Bool → Bool → (ℂ × ℂ) → ι → ℂ) :=
  ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → ∀ v,
    (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s a b z A ↔
      seed.alpha A (seed.skyCoord a b A z) v = l a b z A ∧
        seed.leviCovector a b z A v = -(fderiv ℂ (fun y => l a b y A) z).toLinearMap

private theorem RawCentralContactSeed.restrictProjectsTo {ι : Type} (seed : RawCentralContactSeed ι)
    {W V : SkyOpenPatch} (inc : ∀ a b, V.domain a b ⊆ W.domain a b)
    {s : RawSkyNormalValues seed} {l} (p : seed.ProjectsTo W s l) :
    seed.ProjectsTo V (seed.cutSection V s) (seed.cutSection V l) := by
  intro a b z A hz vis v
  rw [seed.cutSection_of s hz vis, seed.cutSection_of l hz vis]
  exact p a b z A (inc a b hz) vis v

private theorem RawCentralContactSeed.restrictHasLeviRead {ι : Type} (seed : RawCentralContactSeed ι)
    {W V : SkyOpenPatch} (inc : ∀ a b, V.domain a b ⊆ W.domain a b)
    {s : RawSkyNormalValues seed} {l} (p : seed.HasLeviRead W s l) :
    seed.HasLeviRead V (seed.cutSection V s) (seed.cutSection V l) := by
  intro a b z A hz vis v
  rw [seed.cutSection_of s hz vis, seed.cutSection_of l hz vis]
  exact p a b z A (inc a b hz) vis v

open Filter Topology

private abbrev RawContactLineValues (ι : Type) := Bool → Bool → (ℂ × ℂ) → ι → ℂ
private abbrev RawLeviCovectorValues (ι : Type) := Bool → Bool → (ℂ × ℂ) → ι → Module.Dual ℂ (ℂ × ℂ)

/-- Scalar holomorphic functions in the four charts of the indicated open sky.
The values outside the open play no role in the action on sections. -/
private def RawSkyScalarOn (W : SkyOpenPatch) (g : Bool → Bool → (ℂ × ℂ) → ℂ) : Prop :=
  (∀ a b z, z ∈ W.domain a b → DifferentiableAt ℂ (g a b) z) ∧
  ∀ a b z a' b' z', z ∈ W.domain a b → P1P1Same a b z a' b' z' → g a' b' z' = g a b z

private theorem rawSkyScalar_const (W : SkyOpenPatch) (k : ℂ) : RawSkyScalarOn W (fun _ _ _ => k) :=
  ⟨fun _ _ _ _ => differentiableAt_const _, fun _ _ _ _ _ _ _ _ => rfl⟩

private theorem RawCentralContactSeed.normalZero
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch) :
    IsSkyNormalOn seed.O seed.phi seed.sky W (0 : RawSkyNormalValues seed) := by
  refine ⟨fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro a b z A hz vis
    refine ⟨fun _ => 0, ?_⟩
    filter_upwards [(W.isOpen a b).mem_nhds hz, seed.visibleNear rechart a b z A vis] with y hy hv
    exact ⟨hy, differentiableAt_const _, hv, map_zero _⟩
  · intro a b z a' b' z' A B _ same vis vis' v hv
    obtain ⟨_,_,_,_,⟨F,hF⟩,_,_⟩ := (normal ι seed).2 a b a' b' z z' A B same vis vis'
    rw [← hF v, hv]
    exact map_zero F

private theorem RawCentralContactSeed.normalCombine
    (normal : T_d_7_raw_central_contact_normal)
    {ι : Type} (seed : RawCentralContactSeed ι) {W : SkyOpenPatch}
    {g : Bool → Bool → (ℂ × ℂ) → ℂ} (hg : RawSkyScalarOn W g)
    {s t : RawSkyNormalValues seed} (hs : IsSkyNormalOn seed.O seed.phi seed.sky W s)
    (ht : IsSkyNormalOn seed.O seed.phi seed.sky W t) :
    IsSkyNormalOn seed.O seed.phi seed.sky W (fun a b z A => g a b z • s a b z A + t a b z A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b z A hn
    change g a b z • s a b z A + t a b z A = 0
    rw [hs.1 a b z A hn, ht.1 a b z A hn, smul_zero, add_zero]
  · intro a b z A hz vis
    obtain ⟨U,hU⟩ := hs.2.1 a b z A hz vis
    obtain ⟨V,hV⟩ := ht.2.1 a b z A hz vis
    refine ⟨fun y => g a b y • U y + V y, ?_⟩
    filter_upwards [hU,hV] with y hy hy'
    refine ⟨hy.1, ((hg.1 a b y hy.1).smul hy.2.1).add hy'.2.1, hy.2.2.1, ?_⟩
    rw [map_add, map_smul, hy.2.2.2, hy'.2.2.2]
  · intro a b z a' b' z' A B hz same vis vis' v hv
    obtain ⟨_,_,_,_,⟨F,hF⟩,_,_⟩ := (normal ι seed).2 a b a' b' z z' A B same vis vis'
    obtain ⟨u,hu⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (s a b z A)
    obtain ⟨w,hw⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (t a b z A)
    have fU := (hF u).trans (hs.2.2 a b z a' b' z' A B hz same vis vis' u hu)
    have fW := (hF w).trans (ht.2.2 a b z a' b' z' A B hz same vis vis' w hw)
    change (skyTangentRange seed.phi seed.sky a b z A).mkQ v =
      g a b z • s a b z A + t a b z A at hv
    change _ = g a' b' z' • s a' b' z' B + t a' b' z' B
    rw [← hF v, hv, map_add, map_smul, ← hu, ← hw, fU, fW, hg.2 a b z a' b' z' hz same]

private theorem RawCentralContactSeed.contactZero {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch) :
    seed.IsContactLineOn W (0 : RawContactLineValues ι) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => differentiableAt_const _, ?_⟩
  intro a b z a' b' z' A B _ _ _ _
  exact (mul_zero _).symm

private theorem RawCentralContactSeed.contactCombine {ι : Type} (seed : RawCentralContactSeed ι) {W : SkyOpenPatch}
    {g : Bool → Bool → (ℂ × ℂ) → ℂ} (hg : RawSkyScalarOn W g)
    {s t : RawContactLineValues ι} (hs : seed.IsContactLineOn W s) (ht : seed.IsContactLineOn W t) :
    seed.IsContactLineOn W (fun a b z A => g a b z • s a b z A + t a b z A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b z A hn
    change g a b z • s a b z A + t a b z A = 0
    rw [hs.1 a b z A hn, ht.1 a b z A hn, smul_zero, add_zero]
  · intro a b z A hz vis
    exact ((hg.1 a b z hz).smul (hs.2.1 a b z A hz vis)).add (ht.2.1 a b z A hz vis)
  · intro a b z a' b' z' A B hz same vis vis'
    change g a' b' z' * s a' b' z' B + t a' b' z' B =
      seed.c A B (seed.skyCoord a b A z) * (g a b z * s a b z A + t a b z A)
    rw [hg.2 a b z a' b' z' hz same, hs.2.2 a b z a' b' z' A B hz same vis vis',
      ht.2.2 a b z a' b' z' A B hz same vis vis']
    ring

private theorem RawCentralContactSeed.leviZero {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch) :
    seed.IsLeviCovectorOn W (0 : RawLeviCovectorValues ι) := by
  refine ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => differentiableAt_const _, ?_⟩
  intro a b z a' b' z' A B _ _ _ _
  dsimp only
  intro t
  exact (mul_zero _).symm

private theorem RawCentralContactSeed.leviCombine {ι : Type} (seed : RawCentralContactSeed ι) {W : SkyOpenPatch}
    {g : Bool → Bool → (ℂ × ℂ) → ℂ} (hg : RawSkyScalarOn W g)
    {s t : RawLeviCovectorValues ι} (hs : seed.IsLeviCovectorOn W s) (ht : seed.IsLeviCovectorOn W t) :
    seed.IsLeviCovectorOn W (fun a b z A => g a b z • s a b z A + t a b z A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b z A hn
    change g a b z • s a b z A + t a b z A = 0
    rw [hs.1 a b z A hn, ht.1 a b z A hn, smul_zero, add_zero]
  · intro a b z A hz vis u
    change DifferentiableAt ℂ (fun y => g a b y * s a b y A u + t a b y A u) z
    exact ((hg.1 a b z hz).mul (hs.2.1 a b z A hz vis u)).add (ht.2.1 a b z A hz vis u)
  · intro a b z a' b' z' A B hz same vis vis'
    dsimp only
    intro u
    let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
    let u' := fderiv ℂ h z u
    change g a' b' z' * s a' b' z' B u' + t a' b' z' B u' =
      seed.c A B (seed.skyCoord a b A z) * (g a b z * s a b z A u + t a b z A u)
    rw [hg.2 a b z a' b' z' hz same,
      show s a' b' z' B u' = _ from hs.2.2 a b z a' b' z' A B hz same vis vis' u,
      show t a' b' z' B u' = _ from ht.2.2 a b z a' b' z' A B hz same vis vis' u]
    ring

private def RawCentralContactSeed.normalModule
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch) : Submodule ℂ (RawSkyNormalValues seed) where
  carrier := {s | IsSkyNormalOn seed.O seed.phi seed.sky W s}
  zero_mem' := seed.normalZero normal rechart W
  add_mem' := by
    intro s t hs ht
    change IsSkyNormalOn seed.O seed.phi seed.sky W (fun a b z A => s a b z A + t a b z A)
    simpa only [one_smul] using seed.normalCombine normal (rawSkyScalar_const W 1) hs ht
  smul_mem' := by
    intro k s hs
    change IsSkyNormalOn seed.O seed.phi seed.sky W (fun a b z A => k • s a b z A)
    simpa only [Pi.zero_apply, add_zero] using
      seed.normalCombine normal (rawSkyScalar_const W k) hs (seed.normalZero normal rechart W)

private def RawCentralContactSeed.contactModule {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch) :
    Submodule ℂ (RawContactLineValues ι) where
  carrier := {s | seed.IsContactLineOn W s}
  zero_mem' := seed.contactZero W
  add_mem' := by
    intro s t hs ht
    change seed.IsContactLineOn W (fun a b z A => s a b z A + t a b z A)
    simpa only [one_smul] using seed.contactCombine (rawSkyScalar_const W 1) hs ht
  smul_mem' := by
    intro k s hs
    change seed.IsContactLineOn W (fun a b z A => k • s a b z A)
    simpa only [Pi.zero_apply, add_zero] using seed.contactCombine (rawSkyScalar_const W k) hs (seed.contactZero W)

private def RawCentralContactSeed.leviModule {ι : Type} (seed : RawCentralContactSeed ι) (W : SkyOpenPatch) :
    Submodule ℂ (RawLeviCovectorValues ι) where
  carrier := {s | seed.IsLeviCovectorOn W s}
  zero_mem' := seed.leviZero W
  add_mem' := by
    intro s t hs ht
    change seed.IsLeviCovectorOn W (fun a b z A => s a b z A + t a b z A)
    simpa only [one_smul] using seed.leviCombine (rawSkyScalar_const W 1) hs ht
  smul_mem' := by
    intro k s hs
    change seed.IsLeviCovectorOn W (fun a b z A => k • s a b z A)
    simpa only [Pi.zero_apply, add_zero] using seed.leviCombine (rawSkyScalar_const W k) hs (seed.leviZero W)

/-- The pointwise zero-extended restriction, with its linearity on raw values. -/
private def RawCentralContactSeed.cutLinear {ι : Type} (seed : RawCentralContactSeed ι) (V : SkyOpenPatch)
    {E : Bool → Bool → (ℂ × ℂ) → ι → Type}
    [∀ a b z A, AddCommGroup (E a b z A)] [∀ a b z A, Module ℂ (E a b z A)] :
    (∀ a b z A, E a b z A) →ₗ[ℂ] (∀ a b z A, E a b z A) where
  toFun := seed.cutSection V
  map_add' := by
    intro s t
    funext a b z A
    by_cases h : z ∈ V.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A
    · simp only [Pi.add_apply, seed.cutSection_of _ h.1 h.2]
    · simp only [Pi.add_apply, seed.cutSection_off _ h, add_zero]
  map_smul' := by
    intro k s
    funext a b z A
    by_cases h : z ∈ V.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A
    · simp only [Pi.smul_apply, seed.cutSection_of _ h.1 h.2, RingHom.id_apply]
    · simp only [Pi.smul_apply, seed.cutSection_off _ h, smul_zero]

private def RawCentralContactSeed.restrictNormalLinear
    [rawRestriction : Fact T_4_2_sky_normal_section_restriction]
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) {W V : SkyOpenPatch}
    (inc : ∀ a b, V.domain a b ⊆ W.domain a b) :
    seed.normalModule normal rechart W →ₗ[ℂ] seed.normalModule normal rechart V :=
  ((seed.cutLinear V).domRestrict (seed.normalModule normal rechart W)).codRestrict
    (seed.normalModule normal rechart V) (fun s => by
      change IsSkyNormalOn seed.O seed.phi seed.sky V (seed.cutSection V s.val)
      exact seed.restrictNormal inc s.property)

private def RawCentralContactSeed.restrictContactLinear (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) {W V : SkyOpenPatch}
    (inc : ∀ a b, V.domain a b ⊆ W.domain a b) :
    seed.contactModule W →ₗ[ℂ] seed.contactModule V :=
  ((seed.cutLinear V).domRestrict (seed.contactModule W)).codRestrict
    (seed.contactModule V) (fun s => by
      change seed.IsContactLineOn V (seed.cutSection V s.val)
      exact seed.restrictContact rechart inc s.property)

private def RawCentralContactSeed.restrictLeviLinear (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) {W V : SkyOpenPatch}
    (inc : ∀ a b, V.domain a b ⊆ W.domain a b) :
    seed.leviModule W →ₗ[ℂ] seed.leviModule V :=
  ((seed.cutLinear V).domRestrict (seed.leviModule W)).codRestrict
    (seed.leviModule V) (fun s => by
      change seed.IsLeviCovectorOn V (seed.cutSection V s.val)
      exact seed.restrictLevi rechart inc s.property)

private theorem RawCentralContactSeed.section_ext {ι : Type} (seed : RawCentralContactSeed ι)
    {E : Bool → Bool → (ℂ × ℂ) → ι → Type} [∀ a b z A, Zero (E a b z A)]
    {W : SkyOpenPatch} {s t : ∀ a b z A, E a b z A}
    (hs : ∀ a b z A, ¬ (z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A) → s a b z A = 0)
    (ht : ∀ a b z A, ¬ (z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A) → t a b z A = 0)
    (agree : ∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A → s a b z A = t a b z A) :
    s = t := by
  funext a b z A
  by_cases h : z ∈ W.domain a b ∧ AtlasInChart seed.O (seed.sky a b z) A
  · exact agree a b z A h.1 h.2
  · exact (hs a b z A h).trans (ht a b z A h).symm

section

variable (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
variable {ι : Type} (seed : RawCentralContactSeed ι)

private def RawCentralContactSeed.projectSection (W : SkyOpenPatch) (s : seed.normalModule normal rechart W) :
    seed.contactModule W :=
  let e := (seed.projectNormalSection normal rechart W s.val s.property).exists
  ⟨e.choose, e.choose_spec.1⟩

private theorem RawCentralContactSeed.projectSection_read (W : SkyOpenPatch) (s : seed.normalModule normal rechart W) :
    seed.ProjectsTo W s.val (seed.projectSection normal rechart W s).val :=
  (seed.projectNormalSection normal rechart W s.val s.property).exists.choose_spec.2

variable (localLift : T_4_2_normal_local_lift)

private def RawCentralContactSeed.includeSection (W : SkyOpenPatch) (l : seed.leviModule W) :
    seed.normalModule normal rechart W :=
  let e := (seed.injectLeviSection normal rechart localLift W l.val l.property).exists
  ⟨e.choose, e.choose_spec.1⟩

private theorem RawCentralContactSeed.includeSection_read (W : SkyOpenPatch) (l : seed.leviModule W) :
    seed.HasLeviRead W (seed.includeSection normal rechart localLift W l).val l.val :=
  (seed.injectLeviSection normal rechart localLift W l.val l.property).exists.choose_spec.2

variable (chain : T_4_2_sky_levi_chain) (smooth : T_4_2_holo_map_smooth_germ)

private def RawCentralContactSeed.jetSection (W : SkyOpenPatch) (l : seed.contactModule W) :
    seed.normalModule normal rechart W :=
  let e := (seed.liftContactLineSection normal rechart localLift chain smooth W l.val l.property).exists
  ⟨e.choose, e.choose_spec.1⟩

private theorem RawCentralContactSeed.jetSection_read (W : SkyOpenPatch) (l : seed.contactModule W) :
    seed.HasJetRead W (seed.jetSection normal rechart localLift chain smooth W l).val l.val :=
  (seed.liftContactLineSection normal rechart localLift chain smooth W l.val l.property).exists.choose_spec.2

private theorem RawCentralContactSeed.projectSection_restrict [rawRestriction : Fact T_4_2_sky_normal_section_restriction] {W V : SkyOpenPatch}
    (inc : ∀ a b, V.domain a b ⊆ W.domain a b) (s : seed.normalModule normal rechart W) :
    seed.restrictContactLinear rechart inc (seed.projectSection normal rechart W s) =
      seed.projectSection normal rechart V (seed.restrictNormalLinear normal rechart inc s) := by
  let e := seed.restrictNormalLinear normal rechart inc s
  let l := seed.restrictContactLinear rechart inc (seed.projectSection normal rechart W s)
  let k := seed.projectSection normal rechart V e
  obtain ⟨p,_,unique⟩ := seed.projectNormalSection normal rechart V e.val e.property
  exact Subtype.ext ((unique l.val ⟨l.property,
    seed.restrictProjectsTo inc (seed.projectSection_read normal rechart W s)⟩).trans
    (unique k.val ⟨k.property, seed.projectSection_read normal rechart V e⟩).symm)

private theorem RawCentralContactSeed.includeSection_restrict [rawRestriction : Fact T_4_2_sky_normal_section_restriction] {W V : SkyOpenPatch}
    (inc : ∀ a b, V.domain a b ⊆ W.domain a b) (l : seed.leviModule W) :
    seed.restrictNormalLinear normal rechart inc (seed.includeSection normal rechart localLift W l) =
      seed.includeSection normal rechart localLift V (seed.restrictLeviLinear rechart inc l) := by
  let e := seed.restrictLeviLinear rechart inc l
  let s := seed.restrictNormalLinear normal rechart inc (seed.includeSection normal rechart localLift W l)
  let t := seed.includeSection normal rechart localLift V e
  obtain ⟨p,_,unique⟩ := seed.injectLeviSection normal rechart localLift V e.val e.property
  exact Subtype.ext ((unique s.val ⟨s.property,
    seed.restrictHasLeviRead inc (seed.includeSection_read normal rechart localLift W l)⟩).trans
    (unique t.val ⟨t.property, seed.includeSection_read normal rechart localLift V e⟩).symm)

private theorem RawCentralContactSeed.projectSection_jet (W : SkyOpenPatch) (l : seed.contactModule W) :
    seed.projectSection normal rechart W (seed.jetSection normal rechart localLift chain smooth W l) = l := by
  let s := seed.jetSection normal rechart localLift chain smooth W l
  let p := seed.projectSection normal rechart W s
  apply Subtype.ext
  refine seed.section_ext (W := W) p.property.1 l.property.1 ?_
  intro a b z A hz vis
  obtain ⟨v,hv⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (s.val a b z A)
  exact (seed.projectSection_read normal rechart W s a b z A hz vis v hv).trans
    ((seed.jetSection_read normal rechart localLift chain smooth W l a b z A hz vis v).mp hv).1

private theorem RawCentralContactSeed.projectSection_zero (W : SkyOpenPatch) :
    seed.projectSection normal rechart W 0 = 0 := by
  let p := seed.projectSection normal rechart W 0
  apply Subtype.ext
  refine seed.section_ext (W := W) p.property.1 (seed.contactZero W).1 ?_
  intro a b z A hz vis
  exact (seed.projectSection_read normal rechart W 0 a b z A hz vis 0 (map_zero _)).trans (map_zero _)

/-- The projection commutes with multiplication by any local holomorphic
function of the sky, as well as with addition. -/
private theorem RawCentralContactSeed.projectSection_combine {W : SkyOpenPatch}
    {g : Bool → Bool → (ℂ × ℂ) → ℂ} (hg : RawSkyScalarOn W g)
    (s t : seed.normalModule normal rechart W) :
    let u : seed.normalModule normal rechart W :=
      ⟨fun a b z A => g a b z • s.val a b z A + t.val a b z A,
        seed.normalCombine normal hg s.property t.property⟩
    (seed.projectSection normal rechart W u).val =
      fun a b z A => g a b z • (seed.projectSection normal rechart W s).val a b z A +
        (seed.projectSection normal rechart W t).val a b z A := by
  let u : seed.normalModule normal rechart W :=
    ⟨_, seed.normalCombine normal hg s.property t.property⟩
  let p := seed.projectSection normal rechart W u
  let ps := seed.projectSection normal rechart W s
  let pt := seed.projectSection normal rechart W t
  change p.val = _
  refine seed.section_ext (W := W) p.property.1 (seed.contactCombine hg ps.property pt.property).1 ?_
  intro a b z A hz vis
  let Q := (skyTangentRange seed.phi seed.sky a b z A).mkQ
  obtain ⟨v,hv⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (s.val a b z A)
  obtain ⟨w,hw⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (t.val a b z A)
  have h : Q (g a b z • v + w) = u.val a b z A := by
    change Q (g a b z • v + w) = g a b z • s.val a b z A + t.val a b z A
    rw [map_add, map_smul, hv, hw]
  have hs := seed.projectSection_read normal rechart W s a b z A hz vis v hv
  have ht := seed.projectSection_read normal rechart W t a b z A hz vis w hw
  change p.val a b z A = g a b z • ps.val a b z A + pt.val a b z A
  rw [seed.projectSection_read normal rechart W u a b z A hz vis _ h, map_add, map_smul,
    show ps.val a b z A = _ from hs, show pt.val a b z A = _ from ht]

private def RawCentralContactSeed.contactProjection (W : SkyOpenPatch) :
    seed.normalModule normal rechart W →ₗ[ℂ] seed.contactModule W where
  toFun := seed.projectSection normal rechart W
  map_add' := by
    intro s t
    let u : seed.normalModule normal rechart W :=
      ⟨_, seed.normalCombine normal (rawSkyScalar_const W 1) s.property t.property⟩
    have same : u = s + t := by
      apply Subtype.ext
      funext a b z A
      change (1 : ℂ) • s.val a b z A + t.val a b z A = s.val a b z A + t.val a b z A
      rw [one_smul]
    have e := seed.projectSection_combine normal rechart (rawSkyScalar_const W 1) s t
    change (seed.projectSection normal rechart W u).val = _ at e
    rw [same] at e
    apply Subtype.ext
    change _ = fun a b z A => (seed.projectSection normal rechart W s).val a b z A +
      (seed.projectSection normal rechart W t).val a b z A
    simpa only [one_smul] using e
  map_smul' := by
    intro k s
    let u : seed.normalModule normal rechart W :=
      ⟨_, seed.normalCombine normal (rawSkyScalar_const W k) s.property
        (seed.normalZero normal rechart W)⟩
    have same : u = k • s := by
      apply Subtype.ext
      funext a b z A
      change k • s.val a b z A + 0 = k • s.val a b z A
      exact add_zero _
    have e := seed.projectSection_combine normal rechart (rawSkyScalar_const W k) s 0
    change (seed.projectSection normal rechart W u).val = _ at e
    rw [same, seed.projectSection_zero normal rechart W] at e
    apply Subtype.ext
    change _ = fun a b z A => k • (seed.projectSection normal rechart W s).val a b z A
    simpa only [Submodule.coe_zero, Pi.zero_apply, add_zero] using e

private theorem rawLeviCombineAt (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (k : ℂ) (v w : Fin 5 → ℂ) :
    seed.leviCovector a b z A (k • v + w) =
      k • seed.leviCovector a b z A v + seed.leviCovector a b z A w := by
  have h := (seed.normalCoordinates a b z A).map_add (k • v) w
  rw [map_smul] at h
  simp only [seed.normalCoordinates_apply] at h
  exact rawSkyDual_ext (congrFun h 1) (congrFun h 2)

private theorem RawCentralContactSeed.includeSection_zero (W : SkyOpenPatch) :
    seed.includeSection normal rechart localLift W 0 = 0 := by
  let n := seed.includeSection normal rechart localLift W 0
  have r := seed.includeSection_read normal rechart localLift W 0
  apply Subtype.ext
  refine seed.section_ext (W := W) n.property.1 (seed.normalZero normal rechart W).1 ?_
  intro a b z A hz vis
  have h := (r a b z A hz vis 0).mpr ⟨map_zero _, by simp [RawCentralContactSeed.leviCovector]⟩
  exact h.symm.trans (map_zero _)

/-- The inclusion of the contact kernel commutes with addition and
multiplication by local holomorphic functions. -/
private theorem RawCentralContactSeed.includeSection_combine {W : SkyOpenPatch}
    {g : Bool → Bool → (ℂ × ℂ) → ℂ} (hg : RawSkyScalarOn W g)
    (s t : seed.leviModule W) :
    let l : seed.leviModule W :=
      ⟨fun a b z A => g a b z • s.val a b z A + t.val a b z A,
        seed.leviCombine hg s.property t.property⟩
    (seed.includeSection normal rechart localLift W l).val =
      fun a b z A => g a b z • (seed.includeSection normal rechart localLift W s).val a b z A +
        (seed.includeSection normal rechart localLift W t).val a b z A := by
  let l : seed.leviModule W := ⟨_, seed.leviCombine hg s.property t.property⟩
  let n := seed.includeSection normal rechart localLift W l
  let ns := seed.includeSection normal rechart localLift W s
  let nt := seed.includeSection normal rechart localLift W t
  change n.val = _
  refine seed.section_ext (W := W) n.property.1 (seed.normalCombine normal hg ns.property nt.property).1 ?_
  intro a b z A hz vis
  let Q := (skyTangentRange seed.phi seed.sky a b z A).mkQ
  obtain ⟨v,hv⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (ns.val a b z A)
  obtain ⟨w,hw⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (nt.val a b z A)
  obtain ⟨hαv,hcv⟩ := (seed.includeSection_read normal rechart localLift W s a b z A hz vis v).mp hv
  obtain ⟨hαw,hcw⟩ := (seed.includeSection_read normal rechart localLift W t a b z A hz vis w).mp hw
  have hα : seed.alpha A (seed.skyCoord a b A z) (g a b z • v + w) = 0 := by
    rw [map_add, map_smul, hαv, hαw, smul_zero, add_zero]
  have hc : seed.leviCovector a b z A (g a b z • v + w) = l.val a b z A := by
    change seed.leviCovector a b z A (g a b z • v + w) = g a b z • s.val a b z A + t.val a b z A
    rw [rawLeviCombineAt seed, hcv, hcw]
  calc
    n.val a b z A = Q (g a b z • v + w) :=
      ((seed.includeSection_read normal rechart localLift W l a b z A hz vis _).mpr ⟨hα,hc⟩).symm
    _ = g a b z • ns.val a b z A + nt.val a b z A := by rw [map_add, map_smul, hv, hw]

private def RawCentralContactSeed.leviInclusion (W : SkyOpenPatch) :
    seed.leviModule W →ₗ[ℂ] seed.normalModule normal rechart W where
  toFun := seed.includeSection normal rechart localLift W
  map_add' := by
    intro s t
    let l : seed.leviModule W :=
      ⟨_, seed.leviCombine (rawSkyScalar_const W 1) s.property t.property⟩
    have same : l = s + t := by
      apply Subtype.ext
      funext a b z A
      change (1 : ℂ) • s.val a b z A + t.val a b z A = s.val a b z A + t.val a b z A
      rw [one_smul]
    have e := seed.includeSection_combine normal rechart localLift (rawSkyScalar_const W 1) s t
    change (seed.includeSection normal rechart localLift W l).val = _ at e
    rw [same] at e
    apply Subtype.ext
    change _ = fun a b z A => (seed.includeSection normal rechart localLift W s).val a b z A +
      (seed.includeSection normal rechart localLift W t).val a b z A
    simpa only [one_smul] using e
  map_smul' := by
    intro k s
    let l : seed.leviModule W :=
      ⟨_, seed.leviCombine (rawSkyScalar_const W k) s.property (seed.leviZero W)⟩
    have same : l = k • s := by
      apply Subtype.ext
      funext a b z A
      change k • s.val a b z A + 0 = k • s.val a b z A
      exact add_zero _
    have e := seed.includeSection_combine normal rechart localLift (rawSkyScalar_const W k) s 0
    change (seed.includeSection normal rechart localLift W l).val = _ at e
    rw [same, seed.includeSection_zero normal rechart localLift W] at e
    apply Subtype.ext
    change _ = fun a b z A => k • (seed.includeSection normal rechart localLift W s).val a b z A
    simpa only [Submodule.coe_zero, Pi.zero_apply, add_zero] using e

private theorem RawCentralContactSeed.leviInclusion_injective (W : SkyOpenPatch) :
    Function.Injective (seed.leviInclusion normal rechart localLift W) := by
  intro l k hk
  change seed.includeSection normal rechart localLift W l = seed.includeSection normal rechart localLift W k at hk
  apply Subtype.ext
  refine seed.section_ext (W := W) l.property.1 k.property.1 ?_
  intro a b z A hz vis
  obtain ⟨v,hv⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective
    ((seed.includeSection normal rechart localLift W l).val a b z A)
  have h1 := ((seed.includeSection_read normal rechart localLift W l a b z A hz vis v).mp hv).2
  rw [hk] at hv
  exact h1.symm.trans ((seed.includeSection_read normal rechart localLift W k a b z A hz vis v).mp hv).2

private theorem RawCentralContactSeed.contactProjection_exact (W : SkyOpenPatch) (s : seed.normalModule normal rechart W) :
    seed.contactProjection normal rechart W s = 0 ↔ ∃ l : seed.leviModule W,
      seed.leviInclusion normal rechart localLift W l = s := by
  constructor
  · intro hp
    change seed.projectSection normal rechart W s = 0 at hp
    have vanish a b z A (hz : z ∈ W.domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A) v
        (hv : (skyTangentRange seed.phi seed.sky a b z A).mkQ v = s.val a b z A) :
        seed.alpha A (seed.skyCoord a b A z) v = 0 := by
      have h := seed.projectSection_read normal rechart W s a b z A hz vis v hv
      rw [hp] at h
      exact h.symm
    obtain ⟨l,⟨hl,read⟩,_⟩ := seed.readLeviSection normal W s.val s.property vanish
    let m : seed.leviModule W := ⟨l,hl⟩
    let n := seed.includeSection normal rechart localLift W m
    refine ⟨m, Subtype.ext (seed.section_ext (W := W) n.property.1 s.property.1 ?_)⟩
    intro a b z A hz vis
    obtain ⟨v,hv⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (s.val a b z A)
    have h := (seed.includeSection_read normal rechart localLift W m a b z A hz vis v).mpr
      ⟨vanish a b z A hz vis v hv, (read a b z A hz vis v hv).symm⟩
    exact h.symm.trans hv
  · rintro ⟨l,hl⟩
    rw [← hl]
    change seed.projectSection normal rechart W (seed.includeSection normal rechart localLift W l) = 0
    let n := seed.includeSection normal rechart localLift W l
    let p := seed.projectSection normal rechart W n
    apply Subtype.ext
    refine seed.section_ext (W := W) p.property.1 (seed.contactZero W).1 ?_
    intro a b z A hz vis
    obtain ⟨v,hv⟩ := (skyTangentRange seed.phi seed.sky a b z A).mkQ_surjective (n.val a b z A)
    exact (seed.projectSection_read normal rechart W n a b z A hz vis v hv).trans
      ((seed.includeSection_read normal rechart localLift W l a b z A hz vis v).mp hv).1

end

open CategoryTheory TopologicalSpace Opposite

private theorem rawSkyPatchLE {V W : Opens SkySpinPoint} (h : V ≤ W) :
    ∀ a b, (skyOpenPatchOfOpen V).domain a b ⊆ (skyOpenPatchOfOpen W).domain a b :=
  fun _ _ _ hv => h hv

section

variable (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
variable {ι : Type} (seed : RawCentralContactSeed ι)

private def RawCentralContactSeed.normalPresheaf [rawRestriction : Fact T_4_2_sky_normal_section_restriction] : (Opens SkySpinPoint)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj V := AddCommGrpCat.of (seed.normalModule normal rechart (skyOpenPatchOfOpen V.unop))
  map {V W} f := AddCommGrpCat.ofHom
    ((seed.restrictNormalLinear normal rechart (rawSkyPatchLE (leOfHom f.unop))).toAddMonoidHom)
  map_id V := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    apply Subtype.ext
    exact (rawRestriction.out ι seed.O seed.phi seed.sky).2.1 _ s.val s.property
  map_comp := by
    intro V W Z f g
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro s
    apply Subtype.ext
    exact ((rawRestriction.out ι seed.O seed.phi seed.sky).2.2.1 _ _
      s.val (rawSkyPatchLE (leOfHom g.unop))).symm

/-- The normal-section sheaf on the central sky, with its original
quotient fibres and the original open-section predicate. -/
private theorem RawCentralContactSeed.normalPresheaf_isSheaf [rawRestriction : Fact T_4_2_sky_normal_section_restriction]
    [rawGluing : Fact T_4_2_sky_normal_section_gluing] [rawSieve : Fact T_4_2_additive_open_sieve_gluing] :
    Presheaf.IsSheaf (Opens.grothendieckTopology SkySpinPoint) (seed.normalPresheaf normal rechart) := by
  let P := seed.normalPresheaf normal rechart
  let patch := skyOpenPatchOfOpen
  apply rawSieve.out SkySpinPoint P
  intro W κ U inc cover s agree
  have patchCover a b z : z ∈ (patch W).domain a b ↔ ∃ i, z ∈ (patch (U i)).domain a b :=
    ⟨fun hz => cover (skySpinChart a b z) hz, fun ⟨i,hi⟩ => inc i hi⟩
  have localAgree i j a b z (hi : z ∈ (patch (U i)).domain a b)
      (hj : z ∈ (patch (U j)).domain a b) (A : ι) :
      (s i).val a b z A = (s j).val a b z A := by
    by_cases vis : AtlasInChart seed.O (seed.sky a b z) A
    · have v := congrArg (fun u : P.obj (op (U i ⊓ U j)) => u.val a b z A) (agree i j)
      change seed.cutSection (patch (U i ⊓ U j)) (s i).val a b z A =
        seed.cutSection (patch (U i ⊓ U j)) (s j).val a b z A at v
      have hz : z ∈ (patch (U i ⊓ U j)).domain a b := ⟨hi,hj⟩
      rw [seed.cutSection_of (s i).val hz vis, seed.cutSection_of (s j).val hz vis] at v
      exact v
    · exact ((s i).property.1 a b z A fun h => vis h.2).trans
        ((s j).property.1 a b z A fun h => vis h.2).symm
  obtain ⟨u,⟨hu,hloc⟩,unique⟩ := rawGluing.out ι κ seed.O seed.phi seed.sky
    (patch W) (fun i => patch (U i)) patchCover (fun i => (s i).val) (fun i => (s i).property) localAgree
  refine ⟨⟨u,hu⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    refine seed.section_ext (W := patch (U i))
      (fun _ _ _ _ h => seed.cutSection_off u h) (s i).property.1 ?_
    intro a b z A hz vis
    exact (seed.cutSection_of u hz vis).trans (hloc i a b z hz A)
  · intro v hv
    apply Subtype.ext
    refine unique v.val ⟨v.property, ?_⟩
    intro i a b z hz A
    by_cases vis : AtlasInChart seed.O (seed.sky a b z) A
    · have e := congrArg (fun u : P.obj (op (U i)) => u.val a b z A) (hv i)
      change seed.cutSection (patch (U i)) v.val a b z A = (s i).val a b z A at e
      exact (seed.cutSection_of v.val hz vis).symm.trans e
    · exact (v.property.1 a b z A fun h => vis h.2).trans
        ((s i).property.1 a b z A fun h => vis h.2).symm

private def RawCentralContactSeed.normalSheaf [rawRestriction : Fact T_4_2_sky_normal_section_restriction]
    [rawGluing : Fact T_4_2_sky_normal_section_gluing] [rawSieve : Fact T_4_2_additive_open_sieve_gluing] :
    Sheaf (Opens.grothendieckTopology SkySpinPoint) AddCommGrpCat.{0} :=
  ⟨seed.normalPresheaf normal rechart, seed.normalPresheaf_isSheaf normal rechart⟩

private theorem RawCentralContactSeed.normalSheaf_restrict_value [rawRestriction : Fact T_4_2_sky_normal_section_restriction]
    [rawGluing : Fact T_4_2_sky_normal_section_gluing] [rawSieve : Fact T_4_2_additive_open_sieve_gluing] {V W : Opens SkySpinPoint}
    (h : V ≤ W) (s : (seed.normalSheaf normal rechart).obj.obj (op W)) (a b : Bool) (z : ℂ × ℂ) (A : ι) :
    ((seed.normalSheaf normal rechart).obj.map (homOfLE h).op s).val a b z A =
      seed.cutSection (skyOpenPatchOfOpen V) s.val a b z A :=
  rfl

end

open Filter Topology

private def rawAngularJac (a b : Bool) (t : ℂ) : ℂ := if a = b then 1 else -(t ^ 2)⁻¹

private def rawSpinJac (x y a b a' b' : Bool) (z : ℂ × ℂ) : ℂ :=
  (if x then rawAngularJac a a' z.1 else 1) * (if y then rawAngularJac b b' z.2 else 1)

private def rawSpinWeight (covector : Bool) (t : ℂ) : ℂ := if covector then -t⁻¹ else t

private abbrev RawSpinValues := Bool → Bool → (ℂ × ℂ) → ℂ

/-- The degree-one weights of the contact line, and the signed weights
of its tensor product with either angular cotangent line. -/
private def RawSpinCoefficientOn (W : SkyOpenPatch) (x y : Bool) (f : RawSpinValues) : Prop :=
  (∀ a b z, z ∈ W.domain a b → DifferentiableAt ℂ (f a b) z) ∧
  (∀ b (z : ℂ × ℂ), z ∈ W.domain false b → z.1 ≠ 0 →
    f false b z = rawSpinWeight x z.1 * f true b (z.1⁻¹,z.2)) ∧
  ∀ a (z : ℂ × ℂ), z ∈ W.domain a false → z.2 ≠ 0 →
    f a false z = rawSpinWeight y z.2 * f a true (z.1,z.2⁻¹)

/-- One component read in ambient contact frames and in the actual angle
charts. The Boolean flags indicate the cotangent directions in the reading. -/
private def RawCentralContactSeed.IsAmbientSpinOn {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (x y : Bool) (g : RawContactLineValues ι) : Prop :=
  (∀ a b z A, z ∈ W.domain a b → AtlasInChart seed.O (seed.sky a b z) A →
    DifferentiableAt ℂ (fun w => g a b w A) z) ∧
  ∀ a b z a' b' z' A B, z ∈ W.domain a b → P1P1Same a b z a' b' z' →
    AtlasInChart seed.O (seed.sky a b z) A → AtlasInChart seed.O (seed.sky a' b' z') B →
    rawSpinJac x y a b a' b' z * g a' b' z' B =
      seed.c A B (seed.skyCoord a b A z) * g a b z A

private theorem rawSpinSame_self (a b : Bool) (z : ℂ × ℂ) : P1P1Same a b z a b z :=
  ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem rawSpinSame_fst (b : Bool) (z : ℂ × ℂ) (h : z.1 ≠ 0) :
    P1P1Same false b z true b (z.1⁻¹,z.2) :=
  ⟨Or.inr ⟨by decide,h,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩

private theorem rawSpinSame_snd (a : Bool) (z : ℂ × ℂ) (h : z.2 ≠ 0) :
    P1P1Same a false z a true (z.1,z.2⁻¹) :=
  ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,h,rfl⟩⟩

private theorem RawCentralContactSeed.homeVisible {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) : AtlasInChart seed.O (seed.sky a b z) (seed.sky a b z).1 :=
  (seed.compatible a b z a b z (rawSpinSame_self a b z)).1

private theorem RawCentralContactSeed.visibleOfSpinSame {ι : Type} (seed : RawCentralContactSeed ι)
    {a b a' b' : Bool} {z z' : ℂ × ℂ} {A : ι} (h : P1P1Same a b z a' b' z')
    (vis : AtlasInChart seed.O (seed.sky a' b' z') A) :
    AtlasInChart seed.O (seed.sky a b z) A := by
  let p := seed.sky a b z
  let q := seed.sky a' b' z'
  have eq : AtlasSame seed.O seed.phi p q := seed.compatible a b z a' b' z' h
  exact (seed.atlas.2.2.2.2.2.2.1 p.1 q.1 A p.2 eq.1 (by rwa [eq.2])).1

private theorem rawContactScaleSelf {ι : Type} (seed : RawCentralContactSeed ι)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    seed.c A A (seed.skyCoord a b A z) = 1 :=
  seed.contact.1.2.1 A _ ((seed.atlas.2.1 A (seed.sky a b z).1).2
    (seed.atlas.2.2.2.2.1 (seed.sky a b z).1 A vis))

private theorem rawSpinWeight_twist (x : Bool) {t : ℂ} (ht : t ≠ 0) :
    t⁻¹ * rawSpinWeight x t = if x then -(t ^ 2)⁻¹ else 1 := by
  cases x
  · exact inv_mul_cancel₀ ht
  · change t⁻¹ * -t⁻¹ = -(t ^ 2)⁻¹
    field_simp [ht]

private theorem rawSpin_divide (x : Bool) {t μ₀ μ₁ g₀ g₁ : ℂ} (ht : t ≠ 0) (h₁ : μ₁ ≠ 0)
    (hμ : μ₀ = t⁻¹ * μ₁) (hg : g₀ = (if x then -(t ^ 2)⁻¹ else 1) * g₁) :
    g₀ / μ₀ = rawSpinWeight x t * (g₁ / μ₁) := by
  rw [hg,hμ, ← rawSpinWeight_twist x ht]
  field_simp [ht,h₁]

private def RawCentralContactSeed.spinRead {ι : Type} (seed : RawCentralContactSeed ι)
    (μ g : RawContactLineValues ι) (a b : Bool) (z : ℂ × ℂ) : ℂ :=
  g a b z (seed.sky a b z).1 / μ a b z (seed.sky a b z).1

private theorem RawCentralContactSeed.spinRead_at {ι : Type} (seed : RawCentralContactSeed ι)
    {μ : RawContactLineValues ι} (frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) μ)
    (nz : SkyNowhereZero seed.O seed.sky μ)
    {W : SkyOpenPatch} {x y : Bool} {g : RawContactLineValues ι} (hg : seed.IsAmbientSpinOn W x y g)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (hW : z ∈ W.domain a b)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    seed.spinRead μ g a b z = g a b z A / μ a b z A := by
  let B := (seed.sky a b z).1
  have visB := seed.homeVisible a b z
  have m := frame.2.1 a b z B A visB vis
  have h := hg.2 a b z a b z B A hW (rawSpinSame_self a b z) visB vis
  have e : g a b z A = seed.c B A (seed.skyCoord a b B z) * g a b z B := by
    simpa [rawSpinJac,rawAngularJac] using h
  have hc : seed.c B A (seed.skyCoord a b B z) ≠ 0 := by
    intro hzero
    apply nz a b z A vis
    change μ a b z A = seed.c B A (seed.skyCoord a b B z) * μ a b z B at m
    rw [m,hzero,zero_mul]
  change g a b z B / μ a b z B = _
  rw [e,m,mul_div_mul_left _ _ hc]

private theorem RawCentralContactSeed.spinRead_on (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι)
    {μ : RawContactLineValues ι} (frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) μ)
    (nz : SkyNowhereZero seed.O seed.sky μ)
    {W : SkyOpenPatch} {x y : Bool} {g : RawContactLineValues ι} (hg : seed.IsAmbientSpinOn W x y g) :
    RawSpinCoefficientOn W x y (seed.spinRead μ g) := by
  refine ⟨?_,?_,?_⟩
  · intro a b z hz
    let A := (seed.sky a b z).1
    have vis := seed.homeVisible a b z
    have inv := (hasDerivAt_inv (nz a b z A vis)).differentiableAt.comp z
      ((frame.1 a b A).differentiableAt (seed.visibleNear rechart a b z A vis))
    apply ((hg.1 a b z A hz vis).mul inv).congr_of_eventuallyEq
    filter_upwards [(W.isOpen a b).mem_nhds hz,seed.visibleNear rechart a b z A vis] with w hw hv
    exact (seed.spinRead_at frame nz hg a b w A hw hv).trans (div_eq_mul_inv _ _)
  · intro b z hz ht
    let w : ℂ × ℂ := (z.1⁻¹,z.2)
    let A := (seed.sky true b w).1
    have same := rawSpinSame_fst b z ht
    have vb := seed.homeVisible true b w
    have va := seed.visibleOfSpinSame same vb
    change seed.spinRead μ g false b z = _ * seed.spinRead μ g true b w
    rw [seed.spinRead_at frame nz hg false b z A hz va,
      seed.spinRead_at frame nz hg true b w A ((W.invariant same).mp hz) vb]
    apply rawSpin_divide x ht (nz true b w A vb)
    · simpa only [zpow_neg_one] using frame.2.2.1 b z A ht va vb
    · simpa [rawSpinJac,rawAngularJac,rawContactScaleSelf seed false b z A va] using
        (hg.2 false b z true b w A A hz same va vb).symm
  · intro a z hz ht
    let w : ℂ × ℂ := (z.1,z.2⁻¹)
    let A := (seed.sky a true w).1
    have same := rawSpinSame_snd a z ht
    have vb := seed.homeVisible a true w
    have va := seed.visibleOfSpinSame same vb
    change seed.spinRead μ g a false z = _ * seed.spinRead μ g a true w
    rw [seed.spinRead_at frame nz hg a false z A hz va,
      seed.spinRead_at frame nz hg a true w A ((W.invariant same).mp hz) vb]
    apply rawSpin_divide y ht (nz a true w A vb)
    · simpa only [zpow_neg_one] using frame.2.2.2 a z A ht va vb
    · simpa [rawSpinJac,rawAngularJac,rawContactScaleSelf seed a false z A va] using
        (hg.2 a false z a true w A A hz same va vb).symm

private theorem rawP1Covariant {P : Bool → ℂ → Prop} {g : Bool → ℂ → ℂ} (active : Bool)
    (flip : ∀ t : ℂ, t ≠ 0 → P false t → P true t⁻¹ →
      g false t = (if active then -(t ^ 2)⁻¹ else 1) * g true t⁻¹)
    {a b : Bool} {t u : ℂ} (same : P1Same a t b u) (hp : P a t) (hq : P b u) :
    g a t = (if active then rawAngularJac a b t else 1) * g b u := by
  rcases same with ⟨rfl,rfl⟩ | ⟨ne,nz,rfl⟩
  · simp [rawAngularJac]
  · cases a <;> cases b
    · exact (ne rfl).elim
    · simpa [rawAngularJac] using flip t nz hp hq
    · have h := flip t⁻¹ (inv_ne_zero nz) hq (by simpa using hp)
      simp only [inv_inv] at h
      rw [h]
      cases active <;> simp [rawAngularJac,nz]
    · exact (ne rfl).elim

private def RawCentralContactSeed.spinRestore {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (μ : RawContactLineValues ι) (f : RawSpinValues) : RawContactLineValues ι :=
  seed.cutSection W (fun a b z A => μ a b z A * f a b z)

private theorem RawCentralContactSeed.spinRestore_on (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι)
    {μ : RawContactLineValues ι} (frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) μ)
    {W : SkyOpenPatch} {x y : Bool} {f : RawSpinValues} (hf : RawSpinCoefficientOn W x y f) :
    seed.IsAmbientSpinOn W x y (seed.spinRestore W μ f) := by
  constructor
  · intro a b z A hz vis
    exact (((frame.1 a b A).differentiableAt (seed.visibleNear rechart a b z A vis)).mul
      (hf.1 a b z hz)).congr_of_eventuallyEq
      (seed.cutSection_near rechart (fun a b z A => μ a b z A * f a b z) hz vis)
  · intro a b z a' b' z' A B hz same va vb
    let w : ℂ × ℂ := (z'.1,z.2)
    have s₁ : P1P1Same a b z a' b w := ⟨same.1,Or.inl ⟨rfl,rfl⟩⟩
    have s₂ : P1P1Same a' b w a' b' z' := ⟨Or.inl ⟨rfl,rfl⟩,same.2⟩
    have vB := seed.visibleOfSpinSame same vb
    have vM := seed.visibleOfSpinSame s₂ vb
    have hw := (W.invariant s₁).mp hz
    have hz' := (W.invariant same).mp hz
    let g a b z := μ a b z B * f a b z
    have e₁ : g a b z = (if x then rawAngularJac a a' z.1 else 1) * g a' b w := by
      apply rawP1Covariant (P := fun u t => (t,z.2) ∈ W.domain u b ∧ AtlasInChart seed.O (seed.sky u b (t,z.2)) B)
        (g := fun u t => g u b (t,z.2)) x _ same.1 ⟨hz,vB⟩ ⟨hw,vM⟩
      intro t hn h₀ h₁
      have m := frame.2.2.1 b (t,z.2) B hn h₀.2 h₁.2
      have c := hf.2.1 b (t,z.2) h₀.1 hn
      simp only [zpow_neg_one] at m
      dsimp only [g]
      rw [m,c, mul_mul_mul_comm,rawSpinWeight_twist x hn]
    have e₂ : g a' b w = (if y then rawAngularJac b b' z.2 else 1) * g a' b' z' := by
      apply rawP1Covariant (P := fun u t => (z'.1,t) ∈ W.domain a' u ∧ AtlasInChart seed.O (seed.sky a' u (z'.1,t)) B)
        (g := fun u t => g a' u (z'.1,t)) y _ same.2 ⟨hw,vM⟩ ⟨hz',vb⟩
      intro t hn h₀ h₁
      have m := frame.2.2.2 a' (z'.1,t) B hn h₀.2 h₁.2
      have c := hf.2.2 a' (z'.1,t) h₀.1 hn
      simp only [zpow_neg_one] at m
      dsimp only [g]
      rw [m,c,mul_mul_mul_comm,rawSpinWeight_twist y hn]
    unfold RawCentralContactSeed.spinRestore
    rw [seed.cutSection_of _ hz va, seed.cutSection_of _ hz' vb]
    have amb : g a b z = seed.c A B (seed.skyCoord a b A z) * (μ a b z A * f a b z) := by
      dsimp only [g]
      rw [frame.2.1 a b z A B va vB,mul_assoc]
    change rawSpinJac x y a b a' b' z * g a' b' z' = _
    rw [← amb, e₁,e₂,rawSpinJac,mul_assoc]

private theorem rawAngularJac_hasDeriv {a b : Bool} {t u : ℂ} (h : P1Same a t b u) :
    HasDerivAt (fun y => if a = b then y else y⁻¹) (rawAngularJac a b t) t := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,nz,rfl⟩
  · simpa [rawAngularJac] using hasDerivAt_id' t
  · simpa [rawAngularJac,ne] using hasDerivAt_inv nz

private def rawLeviAxis (r : Bool) : ℂ × ℂ := if r then (1,0) else (0,1)

private theorem rawAngular_onAxis (r : Bool) {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (same : P1P1Same a b z a' b' z') :
    fderiv ℂ (fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)) z
      (rawLeviAxis r) = rawSpinJac r (!r) a b a' b' z • rawLeviAxis r := by
  have dx := rawAngularJac_hasDeriv same.1
  have dy := rawAngularJac_hasDeriv same.2
  have D := ((dx.hasFDerivAt.comp z (hasFDerivAt_fst : HasFDerivAt Prod.fst _ z)).prodMk
      (dy.hasFDerivAt.comp z (hasFDerivAt_snd : HasFDerivAt Prod.snd _ z))).fderiv
  simp only [Function.comp_apply] at D
  rw [D]
  cases r <;> ext <;> simp [rawLeviAxis,rawSpinJac]

private theorem RawCentralContactSeed.contactAmbient {ι : Type} (seed : RawCentralContactSeed ι)
    {W : SkyOpenPatch} {l : RawContactLineValues ι} (hl : seed.IsContactLineOn W l) :
    seed.IsAmbientSpinOn W false false l := by
  refine ⟨hl.2.1,?_⟩
  intro a b z a' b' z' A B hz same va vb
  simpa [rawSpinJac] using hl.2.2 a b z a' b' z' A B hz same va vb

private theorem RawCentralContactSeed.spinRestore_contact (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) {W : SkyOpenPatch}
    {μ : RawContactLineValues ι} (frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) μ)
    {f : RawSpinValues} (hf : RawSpinCoefficientOn W false false f) :
    seed.IsContactLineOn W (seed.spinRestore W μ f) := by
  have h := seed.spinRestore_on rechart frame hf
  refine ⟨fun _ _ _ _ hn => seed.cutSection_off _ hn,h.1,?_⟩
  intro a b z a' b' z' A B hz same va vb
  simpa [rawSpinJac] using h.2 a b z a' b' z' A B hz same va vb

private def rawLeviComponent {ι : Type} (r : Bool) (l : RawLeviCovectorValues ι) : RawContactLineValues ι :=
  fun a b z A => l a b z A (rawLeviAxis r)

private theorem RawCentralContactSeed.leviAmbient {ι : Type} (seed : RawCentralContactSeed ι)
    {W : SkyOpenPatch} {l : RawLeviCovectorValues ι} (hl : seed.IsLeviCovectorOn W l) (r : Bool) :
    seed.IsAmbientSpinOn W r (!r) (rawLeviComponent r l) := by
  refine ⟨fun a b z A hz vis => hl.2.1 a b z A hz vis (rawLeviAxis r),?_⟩
  intro a b z a' b' z' A B hz same va vb
  have law := hl.2.2 a b z a' b' z' A B hz same va vb (rawLeviAxis r)
  rw [rawAngular_onAxis r same, map_smul, smul_eq_mul] at law
  exact law

private def RawCentralContactSeed.spinRestoreLevi {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (μ : RawContactLineValues ι) (f : Bool → RawSpinValues) : RawLeviCovectorValues ι :=
  fun a b z A => (seed.spinRestore W μ (f true) a b z A) • LinearMap.fst ℂ ℂ ℂ +
    (seed.spinRestore W μ (f false) a b z A) • LinearMap.snd ℂ ℂ ℂ

private theorem RawCentralContactSeed.spinRestoreLevi_at {ι : Type} (seed : RawCentralContactSeed ι)
    (W : SkyOpenPatch) (μ : RawContactLineValues ι) (f : Bool → RawSpinValues)
    (a b : Bool) (z : ℂ × ℂ) (A : ι) (r : Bool) :
    seed.spinRestoreLevi W μ f a b z A (rawLeviAxis r) = seed.spinRestore W μ (f r) a b z A := by
  cases r <;> simp [RawCentralContactSeed.spinRestoreLevi,rawLeviAxis]

private theorem RawCentralContactSeed.spinRestore_levi (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) {W : SkyOpenPatch}
    {μ : RawContactLineValues ι} (frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) μ)
    {f : Bool → RawSpinValues} (hf : ∀ r, RawSpinCoefficientOn W r (!r) (f r)) :
    seed.IsLeviCovectorOn W (seed.spinRestoreLevi W μ f) := by
  let l := seed.spinRestoreLevi W μ f
  have localComp (r) := seed.spinRestore_on rechart frame (hf r)
  refine ⟨?_,?_,?_⟩
  · intro a b z A hn
    change l a b z A = 0
    apply rawSkyDual_ext
    · change seed.spinRestoreLevi W μ f a b z A (rawLeviAxis true) = 0
      rw [seed.spinRestoreLevi_at W μ f a b z A true]
      exact seed.cutSection_off _ hn
    · change seed.spinRestoreLevi W μ f a b z A (rawLeviAxis false) = 0
      rw [seed.spinRestoreLevi_at W μ f a b z A false]
      exact seed.cutSection_off _ hn
  · intro a b z A hz vis t
    change DifferentiableAt ℂ (fun w => seed.spinRestore W μ (f true) a b w A * t.1 +
      seed.spinRestore W μ (f false) a b w A * t.2) z
    exact (((localComp true).1 a b z A hz vis).mul_const t.1).add
      (((localComp false).1 a b z A hz vis).mul_const t.2)
  · intro a b z a' b' z' A B hz same va vb
    dsimp only
    intro t
    let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
    have comp (r : Bool) :
        l a' b' z' B (fderiv ℂ h z (rawLeviAxis r)) =
          seed.c A B (seed.skyCoord a b A z) * l a b z A (rawLeviAxis r) := by
      have D : fderiv ℂ h z (rawLeviAxis r) = rawSpinJac r (!r) a b a' b' z • rawLeviAxis r :=
        rawAngular_onAxis r same
      rw [D,map_smul,smul_eq_mul]
      change rawSpinJac r (!r) a b a' b' z * seed.spinRestoreLevi W μ f a' b' z' B (rawLeviAxis r) =
        seed.c A B (seed.skyCoord a b A z) * seed.spinRestoreLevi W μ f a b z A (rawLeviAxis r)
      rw [seed.spinRestoreLevi_at W μ f a' b' z' B r, seed.spinRestoreLevi_at W μ f a b z A r]
      exact (localComp r).2 a b z a' b' z' A B hz same va vb
    have eq : (l a' b' z' B).comp (fderiv ℂ h z).toLinearMap =
        seed.c A B (seed.skyCoord a b A z) • l a b z A :=
      rawSkyDual_ext (comp true) (comp false)
    exact DFunLike.congr_fun eq t

private def rawSkyPatchInter (W V : SkyOpenPatch) : SkyOpenPatch where
  domain a b := W.domain a b ∩ V.domain a b
  isOpen a b := (W.isOpen a b).inter (V.isOpen a b)
  invariant h := (W.invariant h).and (V.invariant h)

/-- A contact-line cocycle in the actual ambient frames is solved on the
same cover, using the supplied polarization of this central sky. -/
private theorem RawCentralContactSeed.contactPrimitives
    (rechart : T_4_2_ray_atlas_chart) (solve : T_4_2_sky_contact_line_arbitrary_cover_h1)
    {ι κ : Type} (seed : RawCentralContactSeed ι)
    {μ : RawContactLineValues ι} (frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) μ)
    (nz : SkyNowhereZero seed.O seed.sky μ)
    (W : κ → SkyOpenPatch) (cover : ∀ a b z, ∃ i, z ∈ (W i).domain a b)
    (C : κ → κ → RawContactLineValues ι)
    (sections : ∀ i j, seed.IsContactLineOn (rawSkyPatchInter (W i) (W j)) (C i j))
    (sum : ∀ i j k a b z A, z ∈ (W i).domain a b → z ∈ (W j).domain a b → z ∈ (W k).domain a b →
      AtlasInChart seed.O (seed.sky a b z) A → C i j a b z A + C j k a b z A = C i k a b z A) :
    ∃ L : κ → RawContactLineValues ι, (∀ i, seed.IsContactLineOn (W i) (L i)) ∧
      ∀ i j a b z A, z ∈ (W i).domain a b → z ∈ (W j).domain a b →
        AtlasInChart seed.O (seed.sky a b z) A → C i j a b z A = L j a b z A - L i a b z A := by
  let F (i j : κ) := seed.spinRead μ (C i j)
  have reg i j : RawSpinCoefficientOn (rawSkyPatchInter (W i) (W j)) false false (F i j) :=
    seed.spinRead_on rechart frame nz (seed.contactAmbient (sections i j))
  have coc i j k a b z (hi : z ∈ (W i).domain a b) (hj : z ∈ (W j).domain a b)
      (hk : z ∈ (W k).domain a b) : F i j a b z + F j k a b z = F i k a b z := by
    let A := (seed.sky a b z).1
    change C i j a b z A / μ a b z A + C j k a b z A / μ a b z A = C i k a b z A / μ a b z A
    rw [← add_div, sum i j k a b z A hi hj hk (seed.homeVisible a b z)]
  obtain ⟨d,hd,boundary,hy,hx⟩ := solve κ (fun a b i => (W i).domain a b)
    (fun a b i j => F i j a b) (fun a b i => (W i).isOpen a b)
    (fun a b t z => cover a b (t,z))
    (fun a i t z hn => (W i).invariant (rawSpinSame_snd a (t,z) hn))
    (fun b i t z hn => (W i).invariant (rawSpinSame_fst b (t,z) hn))
    (fun a b i j z h => ((reg i j).1 a b z h).differentiableWithinAt)
    (fun a b i j k z h => coc i j k a b z h.1.1 h.1.2 h.2)
    (fun a i j t z hn h₁ h₂ => by
      simpa [rawSpinWeight] using (reg i j).2.2 a (t,z) ⟨h₁,h₂⟩ hn)
    (fun b i j t z hn h₁ h₂ => by
      simpa [rawSpinWeight] using (reg i j).2.1 b (t,z) ⟨h₁,h₂⟩ hn)
  let f i a b := d a b i
  have fr i : RawSpinCoefficientOn (W i) false false (f i) :=
    ⟨fun a b z hz => (hd a b i).differentiableAt (((W i).isOpen a b).mem_nhds hz),
      fun b z hz hn => by simpa [rawSpinWeight] using hx b i z.1 z.2 hn hz,
      fun a z hz hn => by simpa [rawSpinWeight] using hy a i z.1 z.2 hn hz⟩
  refine ⟨fun i => seed.spinRestore (W i) μ (f i),fun i => seed.spinRestore_contact rechart frame (fr i),?_⟩
  intro i j a b z A hi hj vis
  have h := seed.spinRead_at frame nz (seed.contactAmbient (sections i j)) a b z A ⟨hi,hj⟩ vis
  change F i j a b z = _ at h
  have hC := (div_eq_iff (nz a b z A vis)).mp (h.symm.trans (boundary a b i j z ⟨hi,hj⟩))
  let q (k : κ) (a b : Bool) (z : ℂ × ℂ) (A : ι) := μ a b z A * f k a b z
  change C i j a b z A = seed.cutSection (W j) (q j) a b z A - seed.cutSection (W i) (q i) a b z A
  rw [seed.cutSection_of (q j) hj vis,seed.cutSection_of (q i) hi vis,hC]
  change (d a b j z - d a b i z) * μ a b z A =
    μ a b z A * d a b j z - μ a b z A * d a b i z
  ring

/-- The two actual Levi directions are solved with the signed weights of
`Ω¹ ⊗ L`, then reassembled in the same contact frames. -/
private theorem RawCentralContactSeed.leviPrimitives
    (rechart : T_4_2_ray_atlas_chart) (solve : T_4_2_levi_signed_cech_primitive)
    {ι κ : Type} (seed : RawCentralContactSeed ι)
    {μ : RawContactLineValues ι} (frame : IsSkyLineSection seed.O seed.phi seed.c seed.sky (-1) (-1) μ)
    (nz : SkyNowhereZero seed.O seed.sky μ)
    (W : κ → SkyOpenPatch) (cover : ∀ a b z, ∃ i, z ∈ (W i).domain a b)
    (C : κ → κ → RawLeviCovectorValues ι)
    (sections : ∀ i j, seed.IsLeviCovectorOn (rawSkyPatchInter (W i) (W j)) (C i j))
    (sum : ∀ i j k a b z A, z ∈ (W i).domain a b → z ∈ (W j).domain a b → z ∈ (W k).domain a b →
      AtlasInChart seed.O (seed.sky a b z) A → C i j a b z A + C j k a b z A = C i k a b z A) :
    ∃ L : κ → RawLeviCovectorValues ι, (∀ i, seed.IsLeviCovectorOn (W i) (L i)) ∧
      ∀ i j a b z A, z ∈ (W i).domain a b → z ∈ (W j).domain a b →
        AtlasInChart seed.O (seed.sky a b z) A → C i j a b z A = L j a b z A - L i a b z A := by
  let F (r : Bool) (i j : κ) := seed.spinRead μ (rawLeviComponent r (C i j))
  have reg r i j : RawSpinCoefficientOn (rawSkyPatchInter (W i) (W j)) r (!r) (F r i j) :=
    seed.spinRead_on rechart frame nz (seed.leviAmbient (sections i j) r)
  have coc r i j k a b z (hi : z ∈ (W i).domain a b) (hj : z ∈ (W j).domain a b)
      (hk : z ∈ (W k).domain a b) : F r i j a b z + F r j k a b z = F r i k a b z := by
    let A := (seed.sky a b z).1
    let t := rawLeviAxis r
    have e := DFunLike.congr_fun (sum i j k a b z A hi hj hk (seed.homeVisible a b z)) t
    change C i j a b z A t + C j k a b z A t = C i k a b z A t at e
    change C i j a b z A t / μ a b z A + C j k a b z A t / μ a b z A = C i k a b z A t / μ a b z A
    rw [← add_div,e]
  have primitive (r : Bool) := solve κ r W cover
    (fun a b i j => F r i j a b)
    (fun a b i j z h => ((reg r i j).1 a b z h).differentiableWithinAt)
    (fun a b i j k z hi hj hk => coc r i j k a b z hi hj hk)
    (fun b i j z hn h₁ h₂ => by
      simpa [rawSpinWeight] using (reg r i j).2.1 b z ⟨h₁,h₂⟩ hn)
    (fun a i j z hn h₁ h₂ => by
      have h := (reg r i j).2.2 a z ⟨h₁,h₂⟩ hn
      cases r <;> simpa [rawSpinWeight] using h)
  choose d hd hb hx hy using primitive
  let f (i : κ) (r : Bool) a b := d r a b i
  have fr i r : RawSpinCoefficientOn (W i) r (!r) (f i r) :=
    ⟨fun a b z hz => (hd r a b i).differentiableAt (((W i).isOpen a b).mem_nhds hz),
      fun b z hz hn => by simpa [rawSpinWeight] using hx r b i z hn hz,
      fun a z hz hn => by
        have h := hy r a i z hn hz
        cases r <;> simpa [rawSpinWeight] using h⟩
  refine ⟨fun i => seed.spinRestoreLevi (W i) μ (f i),fun i => seed.spinRestore_levi rechart frame (fr i),?_⟩
  intro i j a b z A hi hj vis
  have comp (r : Bool) :
      C i j a b z A (rawLeviAxis r) =
        (seed.spinRestoreLevi (W j) μ (f j) a b z A - seed.spinRestoreLevi (W i) μ (f i) a b z A)
          (rawLeviAxis r) := by
    have h := seed.spinRead_at frame nz (seed.leviAmbient (sections i j) r) a b z A ⟨hi,hj⟩ vis
    change F r i j a b z = C i j a b z A (rawLeviAxis r) / μ a b z A at h
    have hC := (div_eq_iff (nz a b z A vis)).mp (h.symm.trans (hb r a b i j z hi hj))
    change C i j a b z A (rawLeviAxis r) =
      seed.spinRestoreLevi (W j) μ (f j) a b z A (rawLeviAxis r) -
        seed.spinRestoreLevi (W i) μ (f i) a b z A (rawLeviAxis r)
    rw [seed.spinRestoreLevi_at (W j) μ (f j) a b z A r,
      seed.spinRestoreLevi_at (W i) μ (f i) a b z A r]
    unfold RawCentralContactSeed.spinRestore
    rw [seed.cutSection_of _ hj vis,seed.cutSection_of _ hi vis,hC]
    change (d r a b j z - d r a b i z) * μ a b z A =
      μ a b z A * d r a b j z - μ a b z A * d r a b i z
    ring
  exact rawSkyDual_ext (comp true) (comp false)

open CategoryTheory TopologicalSpace Opposite

private theorem rawCentralRes_comp
    [rawRestriction : Fact T_4_2_sky_normal_section_restriction]
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) {V W Z : Opens SkySpinPoint}
    (h : V ≤ W) (k : W ≤ Z) (s : seed.normalModule normal rechart (skyOpenPatchOfOpen Z)) :
    seed.restrictNormalLinear normal rechart (rawSkyPatchLE h)
      (seed.restrictNormalLinear normal rechart (rawSkyPatchLE k) s) =
        seed.restrictNormalLinear normal rechart (rawSkyPatchLE (h.trans k)) s := by
  apply Subtype.ext
  exact (rawRestriction.out ι seed.O seed.phi seed.sky).2.2.1
    _ _ s.val (rawSkyPatchLE h)

/-- Every categorical normal cocycle on an arbitrary open cover of the
original central sky has a primitive on that cover. The supplied analytic
solvers are the existing weighted scalar arbitrary-cover theorems. -/
private theorem RawCentralContactSeed.normalCoverPrimitives
    [rawRestriction : Fact T_4_2_sky_normal_section_restriction]
    [rawGluing : Fact T_4_2_sky_normal_section_gluing] [rawSieve : Fact T_4_2_additive_open_sieve_gluing]
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    (localLift : T_4_2_normal_local_lift) (chain : T_4_2_sky_levi_chain)
    (smooth : T_4_2_holo_map_smooth_germ)
    (solveLine : T_4_2_sky_contact_line_arbitrary_cover_h1) (solveLevi : T_4_2_levi_signed_cech_primitive)
    {ι : Type} (seed : RawCentralContactSeed ι) :
    HasOpenCoverPrimitives (seed.normalSheaf normal rechart).obj := by
  classical
  intro κ U cover C cocycle
  obtain ⟨μ,frame,nz⟩ := seed.polarized
  let patch := skyOpenPatchOfOpen
  let V (i j : κ) := U i ⊓ U j
  let Z (i j k : κ) := V i j ⊓ U k
  let h₁ (i j k : κ) : Z i j k ≤ V i j := inf_le_left
  let h₂ (i j k : κ) : Z i j k ≤ V j k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
  let h₃ (i j k : κ) : Z i j k ≤ V i k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  let left (i j : κ) : V i j ≤ U i := inf_le_left
  let right (i j : κ) : V i j ≤ U j := inf_le_right
  let N (V : Opens SkySpinPoint) := seed.normalModule normal rechart (patch V)
  let L (V : Opens SkySpinPoint) := seed.contactModule (patch V)
  let K (V : Opens SkySpinPoint) := seed.leviModule (patch V)
  let rN {V W : Opens SkySpinPoint} (h : V ≤ W) : N W →ₗ[ℂ] N V :=
    seed.restrictNormalLinear normal rechart (rawSkyPatchLE h)
  let rL {V W : Opens SkySpinPoint} (h : V ≤ W) : L W →ₗ[ℂ] L V :=
    seed.restrictContactLinear rechart (rawSkyPatchLE h)
  let rK {V W : Opens SkySpinPoint} (h : V ≤ W) : K W →ₗ[ℂ] K V :=
    seed.restrictLeviLinear rechart (rawSkyPatchLE h)
  let proj (V : Opens SkySpinPoint) : N V →ₗ[ℂ] L V :=
    seed.contactProjection normal rechart (patch V)
  let incl (V : Opens SkySpinPoint) : K V →ₗ[ℂ] N V :=
    seed.leviInclusion normal rechart localLift (patch V)
  let jet (V : Opens SkySpinPoint) : L V → N V :=
    seed.jetSection normal rechart localLift chain smooth (patch V)
  let D (i j : κ) : N (V i j) := C i j
  have naturalProj {V W : Opens SkySpinPoint} (h : V ≤ W) (s : N W) :
      proj V (rN h s) = rL h (proj W s) :=
    (seed.projectSection_restrict normal rechart (rawSkyPatchLE h) s).symm
  have naturalIncl {V W : Opens SkySpinPoint} (h : V ≤ W) (s : K W) :
      incl V (rK h s) = rN h (incl W s) :=
    (seed.includeSection_restrict normal rechart localLift (rawSkyPatchLE h) s).symm
  have rightInv (V : Opens SkySpinPoint) (s : L V) : proj V (jet V s) = s :=
    seed.projectSection_jet normal rechart localLift chain smooth (patch V) s
  have chainRes {V W Z : Opens SkySpinPoint} (h : V ≤ W) (k : W ≤ Z) (s : N Z) :
      rN h (rN k s) = rN (h.trans k) s :=
    rawCentralRes_comp normal rechart seed h k s
  have coc i j k :
      rN (h₁ i j k) (D i j) + rN (h₂ i j k) (D j k) = rN (h₃ i j k) (D i k) :=
    cocycle i j k
  let W (i : κ) := patch (U i)
  have coverPatch a b z : ∃ i, z ∈ (W i).domain a b := cover (skySpinChart a b z)

  let contact (i j : κ) : L (V i j) := proj (V i j) (D i j)
  have contactCoc i j k a b z A (hi : z ∈ (W i).domain a b) (hj : z ∈ (W j).domain a b)
      (hk : z ∈ (W k).domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
      (contact i j).val a b z A + (contact j k).val a b z A = (contact i k).val a b z A := by
    have h := congrArg (proj (Z i j k)) (coc i j k)
    rw [map_add,naturalProj (h₁ i j k) (D i j),naturalProj (h₂ i j k) (D j k),
      naturalProj (h₃ i j k) (D i k)] at h
    have e := congrArg (fun f : L (Z i j k) => f.val a b z A) h
    have hz : z ∈ (patch (Z i j k)).domain a b := ⟨⟨hi,hj⟩,hk⟩
    change seed.cutSection (patch (Z i j k)) (contact i j).val a b z A +
      seed.cutSection (patch (Z i j k)) (contact j k).val a b z A =
        seed.cutSection (patch (Z i j k)) (contact i k).val a b z A at e
    simpa only [seed.cutSection_of _ hz vis] using e
  obtain ⟨ell,hEll,ellEq⟩ := seed.contactPrimitives rechart solveLine frame nz W coverPatch
    (fun i j => (contact i j).val) (fun i j => (contact i j).property) contactCoc
  let l (i : κ) : L (U i) := ⟨ell i,hEll i⟩
  have projDifference i j : contact i j = rL (right i j) (l j) - rL (left i j) (l i) := by
    let d := rL (right i j) (l j) - rL (left i j) (l i)
    apply Subtype.ext
    refine seed.section_ext (W := patch (V i j)) (contact i j).property.1 d.property.1 ?_
    intro a b z A hz vis
    change (contact i j).val a b z A = seed.cutSection (patch (V i j)) (ell j) a b z A -
      seed.cutSection (patch (V i j)) (ell i) a b z A
    rw [seed.cutSection_of (ell j) hz vis,seed.cutSection_of (ell i) hz vis]
    exact ellEq i j a b z A hz.1 hz.2 vis
  let J (i : κ) := jet (U i) (l i)

  let R (i j : κ) : N (V i j) := D i j - (rN (right i j) (J j) - rN (left i j) (J i))
  have zeroProj i j : proj (V i j) (R i j) = 0 := by
    dsimp only [R]
    rw [map_sub (proj (V i j)) (D i j) _,
      map_sub (proj (V i j)) (rN (right i j) (J j)) (rN (left i j) (J i)),
      naturalProj (right i j) (J j),naturalProj (left i j) (J i)]
    change contact i j - (rL (right i j) (proj (U j) (jet (U j) (l j))) -
      rL (left i j) (proj (U i) (jet (U i) (l i)))) = 0
    rw [rightInv (U j) (l j),rightInv (U i) (l i),← projDifference i j]
    exact sub_self (contact i j)
  have remainsCoc i j k :
      rN (h₁ i j k) (R i j) + rN (h₂ i j k) (R j k) = rN (h₃ i j k) (R i k) := by
    have distribute (u v : κ) (f : N (V u v) →ₗ[ℂ] N (Z i j k)) :
        f (R u v) = f (D u v) - (f (rN (right u v) (J v)) - f (rN (left u v) (J u))) := by
      change f (D u v - (rN (right u v) (J v) - rN (left u v) (J u))) = _
      rw [map_sub f (D u v) _,map_sub f (rN (right u v) (J v)) (rN (left u v) (J u))]
    rw [distribute i j (rN (h₁ i j k)),distribute j k (rN (h₂ i j k)),distribute i k (rN (h₃ i j k)),
      chainRes (h₁ i j k) (right i j) (J j),chainRes (h₁ i j k) (left i j) (J i),
      chainRes (h₂ i j k) (right j k) (J k),chainRes (h₂ i j k) (left j k) (J j),
      chainRes (h₃ i j k) (right i k) (J k),chainRes (h₃ i j k) (left i k) (J i)]
    rw [← coc i j k]
    abel
  choose lam lamEq using fun i j =>
    (seed.contactProjection_exact normal rechart localLift (patch (V i j)) (R i j)).mp (zeroProj i j)
  have kernelCoc i j k :
      rK (h₁ i j k) (lam i j) + rK (h₂ i j k) (lam j k) = rK (h₃ i j k) (lam i k) := by
    apply seed.leviInclusion_injective normal rechart localLift (patch (Z i j k))
    change incl (Z i j k) _ = incl (Z i j k) _
    rw [map_add,naturalIncl (h₁ i j k) (lam i j),naturalIncl (h₂ i j k) (lam j k),
      naturalIncl (h₃ i j k) (lam i k)]
    rw [show incl (V i j) (lam i j) = R i j from lamEq i j,
      show incl (V j k) (lam j k) = R j k from lamEq j k,
      show incl (V i k) (lam i k) = R i k from lamEq i k]
    exact remainsCoc i j k
  have leviCoc i j k a b z A (hi : z ∈ (W i).domain a b) (hj : z ∈ (W j).domain a b)
      (hk : z ∈ (W k).domain a b) (vis : AtlasInChart seed.O (seed.sky a b z) A) :
      (lam i j).val a b z A + (lam j k).val a b z A = (lam i k).val a b z A := by
    have h := congrArg (fun f : K (Z i j k) => f.val a b z A) (kernelCoc i j k)
    have hz : z ∈ (patch (Z i j k)).domain a b := ⟨⟨hi,hj⟩,hk⟩
    change seed.cutSection (patch (Z i j k)) (lam i j).val a b z A +
      seed.cutSection (patch (Z i j k)) (lam j k).val a b z A =
        seed.cutSection (patch (Z i j k)) (lam i k).val a b z A at h
    simpa only [seed.cutSection_of _ hz vis] using h
  obtain ⟨kv,hKv,boundary⟩ := seed.leviPrimitives rechart solveLevi frame nz W coverPatch
    (fun i j => (lam i j).val) (fun i j => (lam i j).property) leviCoc
  let k (i : κ) : K (U i) := ⟨kv i,hKv i⟩
  have leviDifference i j : lam i j = rK (right i j) (k j) - rK (left i j) (k i) := by
    let d := rK (right i j) (k j) - rK (left i j) (k i)
    apply Subtype.ext
    refine seed.section_ext (W := patch (V i j)) (lam i j).property.1 d.property.1 ?_
    intro a b z A hz vis
    change (lam i j).val a b z A = seed.cutSection (patch (V i j)) (kv j) a b z A -
      seed.cutSection (patch (V i j)) (kv i) a b z A
    rw [seed.cutSection_of (kv j) hz vis,seed.cutSection_of (kv i) hz vis]
    exact boundary i j a b z A hz.1 hz.2 vis
  have remDifference i j : R i j = rN (right i j) (incl (U j) (k j)) - rN (left i j) (incl (U i) (k i)) := by
    rw [← show incl (V i j) (lam i j) = R i j from lamEq i j,
      leviDifference i j,map_sub,naturalIncl (right i j) (k j),naturalIncl (left i j) (k i)]
  refine ⟨fun i => J i + incl (U i) (k i),?_⟩
  intro i j
  change D i j = rN (right i j) (J j + incl (U j) (k j)) - rN (left i j) (J i + incl (U i) (k i))
  rw [map_add,map_add]
  calc
    D i j = R i j + (rN (right i j) (J j) - rN (left i j) (J i)) := by
      exact (sub_add_cancel (D i j) (rN (right i j) (J j) - rN (left i j) (J i))).symm
    _ = _ := by rw [remDifference i j]; abel


end

open CategoryTheory TopologicalSpace Opposite

theorem S_d_7_raw_central_normal_cover_primitives_v1
    (normal : T_d_7_raw_central_contact_normal) (rechart : T_4_2_ray_atlas_chart)
    (localLift : T_4_2_normal_local_lift) (chain : T_4_2_sky_levi_chain)
    (smooth : T_4_2_holo_map_smooth_germ) (restrict : T_4_2_sky_normal_section_restriction)
    (glue : T_4_2_sky_normal_section_gluing) (sieve : T_4_2_additive_open_sieve_gluing)
    (solveLine : T_4_2_sky_contact_line_arbitrary_cover_h1) (solveLevi : T_4_2_levi_signed_cech_primitive) :
    T_d_7_raw_central_normal_cover_primitives := by
  let : Fact T_4_2_sky_normal_section_restriction := ⟨restrict⟩
  let : Fact T_4_2_sky_normal_section_gluing := ⟨glue⟩
  let : Fact T_4_2_additive_open_sieve_gluing := ⟨sieve⟩
  intro ι seed
  let N := seed.normalSheaf normal rechart
  let M (V : Opens SkySpinPoint) := seed.normalModule normal rechart (skyOpenPatchOfOpen V)
  refine ⟨N, M, fun V => AddEquiv.refl (M V), fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro V W h s a b z A
    exact seed.normalSheaf_restrict_value normal rechart h s a b z A
  · exact seed.normalCoverPrimitives normal rechart localLift chain smooth solveLine solveLevi

end ProjectiveTwistorEinsteinGerms.Cards
