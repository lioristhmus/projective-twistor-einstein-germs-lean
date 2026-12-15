module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_global_normal_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_contact_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_normal_local_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_levi_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_negative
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
private theorem RawCentralContactSeed.visibleNear (rechart : T_4_2_ray_atlas_chart) {ι : Type}
    (seed : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    ∀ᶠ y in 𝓝 z, AtlasInChart seed.O (seed.sky a b y) A := by
  obtain ⟨B,hB⟩ := seed.holomorphic a b z (Set.mem_univ z)
  exact (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z A B seed.atlas hB vis).1.1

private abbrev RawContactLineValues (ι : Type) := Bool → Bool → (ℂ × ℂ) → ι → ℂ
private abbrev RawLeviCovectorValues (ι : Type) := Bool → Bool → (ℂ × ℂ) → ι → Module.Dual ℂ (ℂ × ℂ)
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

private theorem h3global {ι : Type} (s : RawCentralContactSeed ι)
    (rechart : T_4_2_ray_atlas_chart) (l : RawCentralContactValues ι) :
    s.IsContactH0 l ↔ s.IsContactLineOn (skyOpenPatchOfOpen ⊤) l := by
  constructor
  · rintro ⟨hoff,hD,hch,hf,hs⟩
    refine ⟨fun a b z A h => hoff _ _ _ _ fun v => h ⟨trivial,v⟩,?_,?_⟩
    · intro a b z A _ v
      exact (hD _ _ _ z v).differentiableAt (s.visibleNear rechart a b z A v)
    intro a b z a' b' z' A B _ h va vb
    have vc := s.visibleOfSpinSame h vb
    have vd := s.visibleOfSpinSame (a := a') (b := b) (z := (z'.1,z.2))
      (a' := a') (b' := b') (z' := z') (A := B) ⟨.inl ⟨rfl,rfl⟩,h.2⟩ vb
    have e₁ := rawP1Covariant (P := fun i t => AtlasInChart s.O (s.sky i b (t,z.2)) B)
      (g := fun i t => l i b (t,z.2) B) false
      (fun t ht hu hw => by simpa using hf b (t,z.2) B ht hu hw) h.1 vc vd
    have e₂ := rawP1Covariant (P := fun i t => AtlasInChart s.O (s.sky a' i (z'.1,t)) B)
      (g := fun i t => l a' i (z'.1,t) B) false
      (fun t ht hu hw => by simpa using hs a' (z'.1,t) B ht hu hw) h.2 vd vb
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul,Prod.mk.eta] at e₁ e₂
    rw [← e₂,← e₁]
    exact hch a b z A B va vc
  · intro h
    refine ⟨fun a b z A h' => h.1 a b z A fun x => h' x.2,
      fun a b i z hz => (h.2.1 a b z i trivial hz).differentiableWithinAt,
      fun a b z i j hi hj => h.2.2 a b z a b z i j trivial (rawSpinSame_self a b z) hi hj,?_,?_⟩
    · intro b z i hn hv hv'
      simpa [rawContactScaleSelf s false b z i hv] using
        (h.2.2 _ _ _ _ _ _ i i trivial (rawSpinSame_fst b z hn) hv hv').symm
    · intro a z i hn hv hv'
      simpa [rawContactScaleSelf s a false z i hv] using
        (h.2.2 _ _ _ _ _ _ i i trivial (rawSpinSame_snd a z hn) hv hv').symm

private theorem h3negative (neg : T_p1p1_section_negative) {r : Bool} {f : RawSpinValues}
    (hf : RawSpinCoefficientOn (skyOpenPatchOfOpen ⊤) r (!r) f) :
    ∀ a b z, f a b z = 0 := by
  cases r
  · let g : RawSpinValues := fun a b z => if b then -f a b z else f a b z
    have h := neg 1 (-1) g (Or.inr (by decide))
      (fun a b z => by cases b; exact hf.1 _ _ _ trivial; exact (hf.1 _ _ _ trivial).neg)
      (fun b p hn => by cases b <;> simp [g,hf.2.1 _ p trivial hn,rawSpinWeight])
      (fun a p hn => by simp [g,hf.2.2 _ p trivial hn,rawSpinWeight])
    intro a b z
    cases b
    · exact h a false z
    · simpa [g] using h a true z
  · let g : RawSpinValues := fun a b z => if a then -f a b z else f a b z
    have h := neg (-1) 1 g (Or.inl (by decide))
      (fun a b z => by cases a; exact hf.1 _ _ _ trivial; exact (hf.1 _ _ _ trivial).neg)
      (fun b p hn => by simp [g,hf.2.1 _ p trivial hn,rawSpinWeight])
      (fun a p hn => by cases a <;> simp [g,hf.2.2 _ p trivial hn,rawSpinWeight])
    intro a b z
    cases a
    · exact h false b z
    · simpa [g] using h true b z

end

theorem S_h_3_raw_global_normal_v4_v1
    (hn : T_d_7_raw_central_contact_normal) (hr : T_4_2_ray_atlas_chart)
    (hl : T_4_2_normal_local_lift) (hc : T_4_2_sky_levi_chain)
    (hs : T_4_2_holo_map_smooth_germ) (neg : T_p1p1_section_negative) :
    T_h_3_raw_global_normal_v4 := by
  intro ι s N normal reads
  let W := skyOpenPatchOfOpen ⊤
  refine ⟨?_,?_,?_⟩
  · intro l h
    obtain ⟨n,⟨ha,hb⟩,_⟩ := s.liftContactLineSection hn hr hl hc hs W l ((h3global s hr l).mp h)
    exact ⟨n,ha,fun a b z A hv v hv' => ((hb _ _ _ _ trivial hv v).mp hv').1,
      fun a b z A hv v hv' t => DFunLike.congr_fun ((hb _ _ _ _ trivial hv v).mp hv').2 t⟩
  · intro n h
    obtain ⟨l,⟨h₁,h₂⟩,_⟩ := s.projectNormalSection hn hr W n h
    exact ⟨l,(h3global s hr l).mpr h₁,fun a b z A hv v hv' => (h₂ _ _ _ _ trivial hv v hv').symm⟩
  · intro n h h0
    obtain ⟨mu,hm,hne⟩ := s.polarized
    obtain ⟨l,⟨h₁,h₂⟩,_⟩ := s.readLeviSection hn W n h
      (fun a b z A _ hv v hv' => h0 a b z A hv v hv')
    funext a b z A
    by_cases hv : AtlasInChart s.O (s.sky a b z) A
    · obtain ⟨v,hv'⟩ := (skyTangentRange s.phi s.sky a b z A).mkQ_surjective (n a b z A)
      have hc' : s.alpha A (s.skyCoord a b A z) v = 0 := h0 _ _ _ _ hv _ hv'
      have hz (r : Bool) : s.leviCovector a b z A v (rawLeviAxis r) = 0 := by
        have hh := s.leviAmbient h₁ r
        have hzero := h3negative neg (s.spinRead_on hr hm hne hh) a b z
        rw [s.spinRead_at hm hne hh a b z A trivial hv] at hzero
        rw [← h₂ a b z A trivial hv v hv']
        exact (div_eq_zero_iff.mp hzero).resolve_right (hne a b z A hv)
      change n a b z A = 0
      rw [← hv',← map_zero (skyTangentRange s.phi s.sky a b z A).mkQ,
        s.normalClass_eq_iff hn a b z A hv,map_zero,s.normalCoordinates_apply]
      change ![_,s.leviCovector a b z A v (rawLeviAxis true),
        s.leviCovector a b z A v (rawLeviAxis false)] = 0
      rw [hc',hz true,hz false]
      funext i
      fin_cases i <;> rfl
    · exact h.1 a b z A fun x => hv x.2
end ProjectiveTwistorEinsteinGerms.Cards
end
