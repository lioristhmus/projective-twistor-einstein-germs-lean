module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMapRigidity
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinTransportProduct
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_fibrewise_cochain_forms_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_fibre_chart_forms_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_cousin_from_fibres_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_selected_normal_frame_germ_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_second_spin_germ_v4
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
open scoped Classical

private theorem biq_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem biq_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hqp := biq_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 i := by rw [hqp.2]; exact hi
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 i q.2 hqp.1 h1
  exact ⟨h2.1, by dsimp only [atlasCoord]; rw [← h2.2, hqp.2]⟩

private theorem biq_atlasInChart_transition {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  have h2 := biq_atlasSame_inChart hA h1 hj
  exact ⟨h2.1, h2.2⟩

private abbrev OJPoint (k : ℕ) := GenerationParam k × MPt
private abbrev OJTri := Fin 3 → ℂ
private abbrev OJMat := Matrix Index Index ℂ

private theorem ojApply {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {L : X → (E →L[ℂ] F)} {u : X → E}
    (hl : AnalyticAt ℂ L x) (hu : AnalyticAt ℂ u x) :
    AnalyticAt ℂ (fun t => L t (u t)) x :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear (L x,u x)).comp
    (f := fun t => (L t, u t)) (hl.prod hu)

private def ojF {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (i : ι) (y : OJPoint k × ℂ) : OJTri :=
  atlasCoord (W y.1.1).φ ((W y.1.1).ℓ y.1.2 a y.2) i


private abbrev JJ (k : ℕ) := OJPoint k × ℂ

private theorem ojAny {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι) (h : IsOrdinaryRepresentativeFamilyV4 Ω W)
    {p : GenerationParam k} (hp : p ∈ Ω) (a : Bool) (z : ℂ) (i : ι)
    (hi : AtlasInChart (W p).O ((W p).ℓ 0 a z) i) :
    let u : JJ k := ((p,0),z)
    (∀ᶠ t in 𝓝 u, AtlasInChart (W t.1.1).O ((W t.1.1).ℓ t.1.2 a t.2) i) ∧
      AnalyticAt ℂ (ojF W a i) u := by
  intro u
  obtain ⟨j,he,hj,_,_⟩ := h.1.2.2 p hp a z
  have hj' : AnalyticAt ℂ (ojF W a j) u := hj
  let g (t : JJ k) := (t.1.1,ojF W a j t)
  have hg : AnalyticAt ℂ g u := (analyticAt_fst.comp analyticAt_fst).prod hj'
  have hi' := (biq_atlasInChart_transition (h.1.2.1 p hp).1.1 he.self_of_nhds hi).1
  have hmem : g u ∈ {v : GenerationParam k × OJTri | v.1 ∈ Ω ∧ v.2 ∈ (W v.1).O j i} :=
    ⟨hp,hi'⟩
  have hf : ∀ᶠ t in 𝓝 u, AtlasInChart (W t.1.1).O ((W t.1.1).ℓ t.1.2 a t.2) i ∧
      (W t.1.1).φ j i (ojF W a j t) = ojF W a i t := by
    filter_upwards [he,hg.continuousAt.eventually ((h.2.2.1 j i).1.eventually_mem hmem)] with t ht hv
    exact ((h.1.2.1 _ hv.1).1.1).2.2.2.2.2.2.1 _ j i _ ht hv.2
  exact ⟨hf.mono fun _ ht => ht.1,
    ((h.2.2.1 j i).2.1 _ hmem |>.comp (f := g) hg).congr (hf.mono fun _ ht => ht.2)⟩

private def wInv {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (i : ι) (t : JJ k) :=
  let Z := W t.1.1
  ((if a then (1:ℂ) else -1) * Z.τ i (ojF W a i t)
    (curveVel Z.φ (Z.ℓ t.1.2) a t.2 i)) ^ 3

private theorem wInv_an {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι) (h : IsOrdinaryRepresentativeFamilyV4 Ω W)
    {p : GenerationParam k} (hp : p ∈ Ω) (a : Bool) (z : ℂ) (i : ι)
    (hi : AtlasInChart (W p).O ((W p).ℓ 0 a z) i) :
    AnalyticAt ℂ (wInv W a i) ((p,0),z) := by
  let u : JJ k := ((p,0),z)
  have han := (ojAny W h hp a z i hi).2
  have hv : AnalyticAt ℂ (fun t : JJ k =>
      curveVel (W t.1.1).φ ((W t.1.1).ℓ t.1.2) a t.2 i) u := by
    refine (ojApply han.fderiv (analyticAt_const (v := ((0 : OJPoint k),(1 : ℂ))))).congr ?_
    filter_upwards [han.eventually_analyticAt] with y hy
    exact ((hy.differentiableAt.hasFDerivAt.comp y.2
      (hasFDerivAt_prodMk_right y.1 y.2)).hasDerivAt.deriv).symm
  have hu : ojF W a i u ∈ (W p).U i :=
    ((h.1.2.1 p hp).1.1.2.1 i _).2 ((h.1.2.1 p hp).1.1.2.2.2.2.1 _ _ hi)
  have hτ₀ : AnalyticAt ℂ (fun z : GenerationParam k × (Fin 3 → ℂ) => (W z.1).τ i z.2)
      (p,ojF W a i u) := (h.2.1 i).2.2 (p,ojF W a i u) ⟨hp,hu⟩
  have hτ₁ : AnalyticAt ℂ (fun t : JJ k => (t.1.1,ojF W a i t)) u :=
    (analyticAt_fst.comp analyticAt_fst).prod han
  have hτ : AnalyticAt ℂ (fun t : JJ k => (W t.1.1).τ i (ojF W a i t)) u :=
    hτ₀.comp_of_eq hτ₁ rfl
  exact (analyticAt_const.mul (ojApply hτ hv)).pow 3

private theorem wInv_eval {k : ℕ} {ι : Type} (W : GenerationParam k → OrdinaryTuple ι)
    (a : Bool) (i : ι) (t : JJ k) (l : Bool → ℂ → ι → ℂ)
    (h : IsLineCentralCalibration (W t.1.1).O (W t.1.1).φ (W t.1.1).lam (W t.1.1).τ
      ((W t.1.1).ℓ t.1.2) l)
    (hi : AtlasInChart (W t.1.1).O ((W t.1.1).ℓ t.1.2 a t.2) i) :
    wInv W a i t = (l a t.2 i)⁻¹ ^ 6 := by
  have hn := h.2.2.2.1 a t.2 i hi
  let s := if a then (1:ℂ) else -1
  have hs : s * s = 1 := by dsimp only [s]; split <;> norm_num
  let v := (W t.1.1).τ i (ojF W a i t) (curveVel (W t.1.1).φ ((W t.1.1).ℓ t.1.2) a t.2 i)
  have h' : l a t.2 i ^ 2 * v = s := h.2.2.2.2 a t.2 i hi
  have e : s * v = (l a t.2 i)⁻¹ ^ 2 := by
    rw [inv_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [inv_mul_cancel₀ (pow_ne_zero 2 hn),mul_assoc,mul_comm v,h',hs]
  change (s*v)^3 = _
  rw [e,← pow_mul]

private theorem swap_arg (B : Matrix SpinIndex SpinIndex ℂ) (z : ℂ)
    (hn : z ≠ 0) (ha : spinMobiusMult B false z ≠ 0) (hb : spinMobiusMult B true z⁻¹ ≠ 0) :
    spinMobius B false z ≠ 0 ∧ (spinMobius B false z)⁻¹ = spinMobius B true z⁻¹ ∧
    spinMobiusMult B false z * spinMobius B false z = z * spinMobiusMult B true z⁻¹ := by
  have hf : spinMobius B false z = z * spinMobiusMult B true z⁻¹ / spinMobiusMult B false z := by
    rw [spinMobius]
    congr 1
    simp only [spinMobiusMult, Bool.false_eq_true,↓reduceIte]
    field_simp
  have hg : spinMobius B true z⁻¹ = z⁻¹ * spinMobiusMult B false z / spinMobiusMult B true z⁻¹ := by
    rw [spinMobius]
    congr 1
    simp only [spinMobiusMult, Bool.false_eq_true,↓reduceIte]
    field_simp
  rw [hf,hg]
  exact ⟨div_ne_zero (mul_ne_zero hn hb) ha,by field_simp,by field_simp⟩

private theorem liftedSplit32
    (splitC : T_7_1_cousin_from_fibres_v4) :
    
  ∀ {k : ℕ} {ι : Type} {Ω : Set (GenerationParam k)}
    (W : GenerationParam k → OrdinaryTuple ι), IsOrdinaryRepresentativeFamilyV4 Ω W →
    ∀ p ∈ Ω, ∀ (χ : GenerationParam k × MPt → MPt)
      (B : GenerationParam k × MPt → Matrix SpinIndex SpinIndex ℂ)
      (l : GenerationParam k → MPt → Bool → ℂ → ι → ℂ),
      AnalyticAt ℂ χ (p,0) → (∀ i j, AnalyticAt ℂ (fun t => B t i j) (p,0)) →
      (∀ᶠ q in 𝓝 p, let Z := W q
        χ (q,0) = 0 ∧ B (q,0) = 1 ∧
        ∀ᶠ x in 𝓝 (0 : MPt),
          IsLineEmbedding Z.O Z.φ (Z.ℓ (χ (q,x))) ∧
          IsLineCentralCalibration Z.O Z.φ Z.lam Z.τ (Z.ℓ (χ (q,x))) (l q x)) →
      let L := fun (a : Bool) (t : GenerationParam k × MPt) (z : ℂ) =>
        (W t.1).ℓ (χ t) a (spinMobius (B t) a z)
      let K := fun (a : Bool) (i : ι) (t : GenerationParam k × MPt) (z : ℂ) =>
        spinMobiusMult (B t) a z * l t.1 t.2 a (spinMobius (B t) a z) i
      let C := fun a i j (t : GenerationParam k × MPt) z =>
        (K a i t z)⁻¹ ^ 6 * (W t.1).β i j (atlasCoord (W t.1).φ (L a t z) i)
      ∃ (r : ℝ) (F : (GenerationParam k × MPt) × ℂ → ℂ)
        (b : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ)
        (V : Bool → ι → Set ((GenerationParam k × MPt) × ℂ)),
        0 < r ∧ (∀ a i, IsOpen (V a i) ∧
          ∀ u ∈ V a i, AtlasInChart (W u.1.1).O (L a u.1 u.2) i) ∧
        (∀ a t, t ∈ ball (p,(0 : MPt)) r → ∀ z : ℂ, ‖z‖ < 4/3 → ∃ i, (t,z) ∈ V a i) ∧
        DifferentiableOn ℂ F (ball (p,(0 : MPt)) r ×ˢ {z : ℂ | (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3}) ∧
        (∀ a i, DifferentiableOn ℂ (b a i) (V a i)) ∧
        ∃ R : Bool → ι → (GenerationParam k × MPt) × ℂ → ℂ,
        (∀ a i, AnalyticOnNhd ℂ
            (fun u : (GenerationParam k × MPt) × ℂ => atlasCoord (W u.1.1).φ (L a u.1 u.2) i)
              (V a i) ∧ AnalyticOnNhd ℂ (R a i) (V a i)) ∧
        (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ a i z, ((q,x),z) ∈ V a i →
          R a i ((q,x),z) = (K a i (q,x) z)⁻¹ ^ 6) ∧
        ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
          (∀ a i j z, ((q,x),z) ∈ V a i → ((q,x),z) ∈ V a j →
            C a i j (q,x) z = b a j ((q,x),z) - b a i ((q,x),z)) ∧
          ∀ i j z, (4/3 : ℝ)⁻¹ < ‖z‖ → ‖z‖ < 4/3 →
            ((q,x),z) ∈ V false i → ((q,x),z⁻¹) ∈ V true j →
            C false i j (q,x) z - F ((q,x),z) =
              z ^ (-6 : ℤ) * b true j ((q,x),z⁻¹) - b false i ((q,x),z) := by
  intro k ι Ω W h p hp χ B l hχ hB h0 L K C
  let y (a : Bool) (u : JJ k) := ((u.1.1,χ u.1),spinMobius (B u.1) a u.2)
  let m (a : Bool) (u : JJ k) := spinMobiusMult (B u.1) a u.2
  let f (a : Bool) (i : ι) (u : JJ k) := ojF W a i (y a u)
  let r (a : Bool) (i : ι) (u : JJ k) := ((m a u)⁻¹ ^ 6) * wInv W a i (y a u)
  let c (a : Bool) (i j : ι) (u : JJ k) := r a i u * (W u.1.1).β i j (f a i u)
  let D (a : Bool) (i : ι) := interior {u : JJ k | u.1.1 ∈ Ω ∧
    AtlasInChart (W u.1.1).O (L a u.1 u.2) i ∧ m a u ≠ 0 ∧
    AnalyticAt ℂ (f a i) u ∧ AnalyticAt ℂ (r a i) u}
  have props (a i u) (hu : u ∈ D a i) : u.1.1 ∈ Ω ∧
      AtlasInChart (W u.1.1).O (L a u.1 u.2) i ∧ m a u ≠ 0 ∧
      AnalyticAt ℂ (f a i) u ∧ AnalyticAt ℂ (r a i) u := by
    unfold D at hu
    exact (interior_subset (s := _) hu : u ∈ {u : JJ k | u.1.1 ∈ Ω ∧
      AtlasInChart (W u.1.1).O (L a u.1 u.2) i ∧ m a u ≠ 0 ∧
      AnalyticAt ℂ (f a i) u ∧ AnalyticAt ℂ (r a i) u})
  have hcen (a z i) (hi : AtlasInChart (W p).O ((W p).ℓ 0 a z) i) :
      ((p,0),z) ∈ D a i := by
    let u : JJ k := ((p,0),z)
    have hc : χ (p,0) = 0 := h0.self_of_nhds.1
    have hb : B (p,0) = 1 := h0.self_of_nhds.2.1
    have my : m a u ≠ 0 := by
      cases a <;> simp [m,u,hb,spinMobiusMult]
    have ey : y a u = u := by
      cases a <;> simp [y,u,hb,hc,spinMobius,spinMobiusMult]
    have ha (i j) : AnalyticAt ℂ (fun u : JJ k => B u.1 i j) u :=
      (hB i j).comp (f := fun u : JJ k => u.1) (x := u) analyticAt_fst
    have hm : AnalyticAt ℂ (m a) u := by
      cases a
      · exact (ha 1 1).sub ((ha 1 0).mul analyticAt_snd)
      · exact (ha 0 0).sub ((ha 0 1).mul analyticAt_snd)
    have hn : AnalyticAt ℂ (fun t : JJ k => spinMobius (B t.1) a t.2) u := by
      cases a
      · exact (((ha 0 0).mul analyticAt_snd).sub (ha 0 1)).div hm my
      · exact (((ha 1 1).mul analyticAt_snd).sub (ha 1 0)).div hm my
    have hy : AnalyticAt ℂ (y a) u :=
      ((analyticAt_fst.comp analyticAt_fst).prod (hχ.comp (f := fun u : JJ k => u.1)
        (x := u) analyticAt_fst)).prod hn
    have hv : AnalyticAt ℂ (r a i) u := ((hm.inv my).pow 6).mul
      ((wInv_an W h hp a z i hi).comp_of_eq hy ey)
    obtain ⟨hvis,hf⟩ := ojAny W h hp a z i hi
    have hf' : AnalyticAt ℂ (f a i) u := hf.comp_of_eq hy ey
    have ht : Tendsto (y a) (𝓝 u) (𝓝 u) := by simpa only [ey] using hy.continuousAt.tendsto
    have hP : Tendsto (fun t : JJ k => t.1.1) (𝓝 u) (𝓝 p) :=
      (continuous_fst.comp continuous_fst).continuousAt
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hP.eventually (h.1.1.eventually_mem hp),ht.eventually hvis,
      hm.continuousAt.eventually_ne my,hf'.eventually_analyticAt,hv.eventually_analyticAt]
      with t h1 h2 h3 h4 h5
    exact ⟨h1,h2,h3,h4,h5⟩
  have hcov : ∀ a z, ‖z‖ ≤ 2 → ∃ i, ((p,0),z) ∈ D a i ∧
      (1 / 2 ≤ ‖z‖ → ((p,0),z⁻¹) ∈ D (!a) i) := by
    intro a z _
    obtain ⟨i,hi,_⟩ := h.1.2.2 p hp a z
    refine ⟨i,hcen a z i hi.self_of_nhds,fun hz => ?_⟩
    have hz' : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have he : IsLineEmbedding (W p).O (W p).φ ((W p).ℓ 0) := by
      have hh := h0.self_of_nhds.2.2.self_of_nhds.1
      rw [h0.self_of_nhds.1] at hh
      exact hh
    have hs := he.1 a z (!a) z⁻¹ (Or.inr ⟨by cases a <;> decide,hz',rfl⟩)
    exact hcen _ _ _ (biq_atlasSame_inChart (h.1.2.1 p hp).1.1 hs hi.self_of_nhds).1
  have han (a i j) : AnalyticOnNhd ℂ (c a i j) (D a i ∩ D a j) := by
    intro t ht
    obtain ⟨ho,hi,_,hf,hr⟩ := props _ _ _ ht.1
    have hij := biq_atlasInChart_transition (h.1.2.1 _ ho).1.1 hi (props _ _ _ ht.2).2.1
    let g (t : JJ k) := (t.1.1,f a i t)
    have hg : AnalyticAt ℂ g t := (analyticAt_fst.comp analyticAt_fst).prod hf
    exact hr.mul (((h.2.2.1 i j).2.2.2 (g t) ⟨ho,hij.1⟩).comp (f := g) hg)
  have eval (q : GenerationParam k) (x : MPt)
      (hcal : IsLineCentralCalibration (W q).O (W q).φ (W q).lam
        (W q).τ ((W q).ℓ (χ (q,x))) (l q x)) (a i j z)
      (hi : ((q,x),z) ∈ D a i) : c a i j ((q,x),z) = C a i j (q,x) z := by
    have hk := wInv_eval W a i (y a ((q,x),z)) (l q x) hcal (props _ _ _ hi).2.1
    dsimp only [c,r,C,K]
    rw [hk,mul_inv,mul_pow]
    rfl
  have hident : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt),
      (∀ a i j l z, ((q,x),z) ∈ D a i → ((q,x),z) ∈ D a j → ((q,x),z) ∈ D a l →
        c a i j ((q,x),z) + c a j l ((q,x),z) = c a i l ((q,x),z)) ∧
      ∀ a i j z, z ≠ 0 → ((q,x),z) ∈ D a i → ((q,x),z) ∈ D a j →
        ((q,x),z⁻¹) ∈ D (!a) i → ((q,x),z⁻¹) ∈ D (!a) j →
        c a i j ((q,x),z) = z ^ (-6 : ℤ) * c (!a) i j ((q,x),z⁻¹) := by
    filter_upwards [h0,h.1.1.mem_nhds hp] with q hq hq'
    have hA := (h.1.2.1 q hq').1.1
    filter_upwards [hq.2.2] with x hx
    have ev := eval q x hx.2
    refine ⟨?_,?_⟩
    · intro a i j l' z hi hj hl
      rw [ev a i j z hi,ev a j l' z hj,ev a i l' z hi]
      have hi' := (props _ _ _ hi).2.1
      have hj' := (props _ _ _ hj).2.1
      have hij := biq_atlasInChart_transition hA hi' hj'
      have hjl := biq_atlasInChart_transition hA hj' (props _ _ _ hl).2.1
      have h3 := (h.1.2.1 q hq').1.2.2.2.2.2.2.2.2.2.2.1 i j l' _ hij.1
        (by rw [hij.2]; exact hjl.1)
      rw [hij.2] at h3
      have hk : K a j (q,x) z = ((W q).lam i j (atlasCoord (W q).φ (L a (q,x) z) i))⁻¹ *
          K a i (q,x) z := by
        dsimp only [K]
        rw [hx.2.2.1 a _ i j hi' hj']
        ring
      dsimp only [C]
      rw [h3,hk,mul_inv ((W q).lam i j (atlasCoord (W q).φ (L a (q,x) z) i))⁻¹ (K a i (q,x) z),inv_inv,mul_pow]
      ring
    · have swap (i j z) (hz : z ≠ 0) (hi : ((q,x),z) ∈ D false i)
          (hi' : ((q,x),z⁻¹) ∈ D true i) :
          c false i j ((q,x),z) = z ^ (-6 : ℤ) * c true i j ((q,x),z⁻¹) := by
        have h1 := props _ _ _ hi
        have h2 := props _ _ _ hi'
        obtain ⟨hn,he,hm⟩ := swap_arg (B (q,x)) z hz h1.2.2.1 h2.2.2.1
        have same : AtlasSame (W q).O (W q).φ (L false (q,x) z) (L true (q,x) z⁻¹) :=
          hx.1.1 _ _ _ _ (Or.inr ⟨by decide,hn,he.symm⟩)
        have hc := (biq_atlasSame_inChart hA same h1.2.1).2
        have htw := hx.2.2.2.1 (spinMobius (B (q,x)) false z) i hn h1.2.1 (by
          rw [he]; exact h2.2.1)
        rw [he] at htw
        have hk : K false i (q,x) z = z * K true i (q,x) z⁻¹ := by
          dsimp only [K];rw [htw,← mul_assoc,hm];ring
        rw [ev _ _ _ _ hi,ev _ _ _ _ hi']
        dsimp only [C]
        rw [← hc,hk,mul_inv,mul_pow,mul_assoc]
        simp [zpow_neg,inv_pow]
      intro a i j z hz hi _ hi' _
      cases a
      · exact swap _ _ _ hz hi hi'
      · have hg := swap i j z⁻¹ (inv_ne_zero hz) hi' (by rw [inv_inv];exact hi)
        rw [inv_inv] at hg
        change c true i j ((q,x),z) = z ^ (-6 : ℤ) * c false i j ((q,x),z⁻¹)
        rw [hg,← mul_assoc,← mul_zpow,mul_inv_cancel₀ hz,one_zpow,one_mul]
  obtain ⟨dr,F,b,V,hr,hV,hcv,hF,hb,hc,hg⟩ := splitC p D c (fun _ _ => isOpen_interior)
    hcov han hident
  refine ⟨dr,F,b,V,hr,fun a i => ⟨(hV a i).1,fun u hu =>
    (props _ _ _ ((hV a i).2 hu)).2.1⟩,hcv,hF,hb,r,?_,?_,?_⟩
  · intro a i
    exact ⟨fun u hu => (props _ _ _ ((hV a i).2 hu)).2.2.2.1,
      fun u hu => (props _ _ _ ((hV a i).2 hu)).2.2.2.2⟩
  · filter_upwards [h0] with q hq
    filter_upwards [hq.2.2] with x hx
    intro a i z hi
    have hk := wInv_eval W a i (y a ((q,x),z)) (l q x) hx.2
      (props _ _ _ ((hV a i).2 hi)).2.1
    dsimp only [r,K]
    rw [hk,mul_inv,mul_pow]
  have hp' : Tendsto (fun q => (q,(0:MPt))) (𝓝 p) (𝓝 (p,0)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [h0,hp'.eventually (isOpen_ball.eventually_mem (mem_ball_self hr))] with q hq hq'
  have hx' : ContinuousAt (fun x : MPt => (q,x)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hq.2.2,hx'.eventually (isOpen_ball.eventually_mem hq')] with x hx hx'
  refine ⟨?_,?_⟩
  · intro a i j z hi hj
    rw [← eval q x hx.2 _ _ _ _ ((hV a i).2 hi)]
    exact hc _ _ _ _ ⟨hi,hj⟩
  · intro i j z hlo hhi hi hj
    rw [← eval q x hx.2 _ _ _ _ ((hV false i).2 hi)]
    exact hg i j (q,x) z hx' hlo hhi hi hj

private lemma qpoSphere (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
    (4/3 : ℝ)⁻¹ < ‖z‖ ∧ ‖z‖ < 4/3 := by
  rw [mem_sphere, dist_zero_right] at hz
  rw [hz]
  norm_num

private theorem sec_cont32 (a : Bool) : Continuous (e1AlphaSection a) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi ?_
    rintro ⟨i,j⟩
    cases a <;> fin_cases i <;> fin_cases j <;>
      first | exact continuous_const | exact continuous_apply 0 | exact continuous_apply 1
  · cases a <;> exact continuous_apply 2

private theorem sec_zero32 (a : Bool) (z : ℂ) :
    e1AlphaSection a ![0,0,z] = (0,z) := by
  apply Prod.ext
  · funext ⟨i,j⟩
    cases a <;> fin_cases i <;> fin_cases j <;> rfl
  · cases a <;> rfl

private theorem secfree32 (a : Bool) (y : Fin 3 → ℂ) :
    e1AlphaFree a (e1AlphaSection a y).1 = 0 := by
  funext i
  cases a <;> fin_cases i <;> rfl


open ActualNonlinearMetricPullback ActualMetricCovariantSlotCommutator
open ActualFullRiemannJets ActualPointMarkedScalarProjection

open ActualIsometryGeodesicLaw

private theorem nfMarkedTaylor (g : MetricField)
    (hg : ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0)
    (hs : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i)
    (h0 : g 0 = FixedTangent.metric) :
    FormalNormalMetric.IsMarkedMetric (ActualMarkedMetricTaylor.matrixTaylor g hg) := by
  refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric g hg hs, ?_⟩
  rw [ActualMarkedMetricTaylor.matrixTaylor_value, h0]
  rfl

private theorem back (g : MetricField) (χ ψ : Point → Point)
    (hχ : AnalyticAt ℂ χ 0) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = 0)
    (hD : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) 0)
    (hRight : (fun x => χ (ψ x)) =ᶠ[𝓝 (0 : Point)] (fun x => x)) :
    IsFixedMarkIsometryVia ψ g (pullback χ g) := by
  have hDχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ Point) (ψ 0) := by rwa [hψ0]
  have hf := (hDχ.comp 0 hψ.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun x => χ (ψ x)) 0 =
    (ContinuousLinearMap.id ℂ Point).comp (fderiv ℂ ψ 0) at hf
  have hId : fderiv ℂ (fun x : Point => x) 0 = ContinuousLinearMap.id ℂ Point :=
    (hasFDerivAt_id (0 : Point)).fderiv
  rw [ContinuousLinearMap.id_comp, hRight.fderiv_eq, hId] at hf
  have hDψ : HasFDerivAt ψ (ContinuousLinearMap.id ℂ Point) 0 := by
    rw [hf]
    exact hψ.differentiableAt.hasFDerivAt
  exact ⟨hψ, hψ0, hDψ,
    (OriginalAnalyticFormalRealization.pullback_comp_germ ψ χ g hψ hψ0 hχ).symm.trans
      (OriginalAnalyticFormalRealization.pullback_eventually_eq_of_id (fun x => χ (ψ x)) g hRight)⟩


set_option backward.isDefEq.respectTransparency false in
private theorem normal_same {Λ : ℂ} {ρ : ℝ} {g h : MetricField}
    {χ X : Point → Point} (hn : IsMarkedNormalEinsteinOn Λ h ρ)
    (c : IsFixedMarkIsometryVia χ h g)
    (d : IsFixedMarkIsometryVia X h g) : X =ᶠ[𝓝 (0 : Point)] χ := by
  obtain ⟨hc,hc0,hcd,hcp⟩ := c
  obtain ⟨ha,h0,hd,hp⟩ := d
  let E := ContinuousLinearEquiv.refl ℂ Point
  have hd' : HasFDerivAt X E.toContinuousLinearMap 0 := hd
  have sd : HasStrictFDerivAt X E.toContinuousLinearMap 0 :=
    hd'.fderiv ▸ ha.hasStrictFDerivAt
  let u := sd.toOpenPartialHomeomorph X
  have hX : (0 : Point) ∈ u.source := sd.mem_toOpenPartialHomeomorph_source
  let Y := (u.symm : Point → Point)
  have hy : AnalyticAt ℂ Y 0 := h0 ▸ u.analyticAt_symm' hX ha hd'.fderiv
  have hy0 : Y 0 = 0 := (congrArg Y h0.symm).trans (u.left_inv hX)
  have hi : (fun x => X (Y x)) =ᶠ[𝓝 (0 : Point)] (fun x => x) :=
    eventually_of_mem (u.open_target.mem_nhds (h0 ▸ (show X 0 ∈ u.target from u.map_source hX)))
      fun _ h => u.right_inv h
  obtain ⟨-,-,hyd,hyp⟩ := back g X Y ha hy hy0 hd hi
  let F := fun x => Y (χ x)
  have hF : AnalyticAt ℂ F 0 := hy.comp_of_eq hc hc0
  have hF0 : F 0 = 0 := by simp only [F,hc0,hy0]
  have hD : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) 0 := by
    have d : HasFDerivAt Y (ContinuousLinearMap.id ℂ Point) (χ 0) := by rw [hc0]; exact hyd
    have e := d.comp 0 hcd
    rw [ContinuousLinearMap.id_comp] at e
    exact e
  have peq : pullback F h =ᶠ[𝓝 (0 : Point)] h :=
    (OriginalAnalyticFormalRealization.pullback_congr_germ F _ _ hF hF0 hp.symm).trans
      ((OriginalAnalyticFormalRealization.pullback_comp_germ χ Y _ hc hc0 hy).trans
        ((OriginalAnalyticFormalRealization.pullback_congr_germ χ _ _ hc hc0 hyp).trans hcp))
  have hnh := hn.2.2 0 (mem_ball_self hn.1)
  have hs' : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, h x i j = h x j i :=
    eventually_of_mem (ball_mem_nhds _ hn.1) fun x hx => (hn.2.2 x hx).2.2.1
  have hr' : ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection h (ordinaryMetricInverse h) x a b m * x a * x b) = 0 :=
    eventually_of_mem (ball_mem_nhds _ hn.1) fun x hx => (hn.2.2 x hx).2.2.2.2
  have hz := ActualNormalMetricFirstJet.actual_connection_zero h hnh.1 hnh.2.1 hs'
      (nfMarkedTaylor h hnh.1 hs' hn.2.1)
      (ActualRadialNormalBridge.geodesicNormal_of_actual_radial h hnh.1 hnh.2.1 hs' hr')
  have eq := ActualNormalMapRigidity.normal_map_identity F h h hF hF0 hD hnh.1 hnh.1
    hnh.2.1 hnh.2.1 hs' hz hz (hr'.mono fun _ e => funext e) (hr'.mono fun _ e => funext e) peq.symm
  have ht : Tendsto χ (𝓝 (0 : Point)) (𝓝 0) := by simpa [hc0] using hc.continuousAt.tendsto
  filter_upwards [ht.eventually hi,eq] with x hx he
  exact (congrArg X he.symm).trans hx

theorem S_7_4_fibrewise_cochain_forms_v5_v1
    (hFibre : T_7_4_fibre_chart_forms_v5)
    (hsp : T_7_1_second_spin_germ_v4)
    (hspl : T_7_1_cousin_from_fibres_v4)
    (hfr : T_7_1_selected_normal_frame_germ_v4) :
    T_7_4_fibrewise_cochain_forms_v5 := by
  classical
  intro k ι Ω U W l g hW hU hsub hg hd hw Z hn E' ρ' R' r' ε' H' Γ' ψ hnZ hcomp hψ G p hp X hX hfix
  choose! g₀ h ρ E χ A B E₁ u l' Ψ hf using
    fun q (hq : q ∈ U) => hFibre (W q) (hw q hq).1
  have read (q) (hq : q ∈ U) :=
    (hf q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Z q) (hn q) ρ' (E' q) R' r' ε' (H' q) (Γ' q)
      (hnZ q hq).2.2 (hnZ q hq).1 (hnZ q hq).2.1 (hcomp q hq)
  obtain ⟨X₀,M,-,hM,eq₀⟩ := hfr p g h l ρ E χ (hg p hp) (hd p hp) (by
    filter_upwards [hU.mem_nhds hp] with q hq
    obtain ⟨hs,_,hN,hR,_,_,ha,z,d,b,_⟩ := hf q hq
    have he := (hw q hq).2.2 _ hs
    exact ⟨(hw q hq).2.1.2.2.1,hN,hR,ha,z,d,
      (OriginalAnalyticFormalRealization.pullback_congr_germ _ _ _ ha z he.symm).trans b⟩)
  have eq : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), X (q,x) = χ q x ∧ M (q,x) =
        ActualNonlinearMetricPullback.jacobian (χ q) x * E q x := by
    filter_upwards [hU.eventually_mem hp,hfix,eq₀] with q hq hfixq eq₁
    obtain ⟨hs,_,hN,_,_,_,ha,z,d,b,_⟩ := hf q hq
    have he := (hw q hq).2.2 _ hs
    have hχ : IsFixedMarkIsometryVia (χ q) (h q) (g q) := ⟨ha,z,d,
      (OriginalAnalyticFormalRealization.pullback_congr_germ _ _ _ ha z he.symm).trans b⟩
    have hXq : IsFixedMarkIsometryVia (fun x => X (q,x)) (h q) (g q) :=
      ⟨hfixq.1,hfixq.2.1,hfixq.2.2.1,hfixq.2.2.2.trans (read q hq).1.1.symm⟩
    filter_upwards [normal_same hN hχ hXq,eq₁] with x hx hx'
    exact ⟨hx,hx'.2⟩
  obtain ⟨b,hb,eb⟩ := hsp W hW.1 p (hsub hp) X M B hX hM (by
    filter_upwards [hU.mem_nhds hp,eq] with q hq e
    obtain ⟨_,_,_,_,_,_,ha,z,_,_,b0,ba,ab,hmark,_⟩ := hf q hq
    refine ⟨e.self_of_nhds.1.trans z,b0,fun i j => (ba i j).continuousAt,?_⟩
    have ht := ha.continuousAt.tendsto
    rw [z] at ht
    filter_upwards [e,ab,ht.eventually hmark] with x ex ax mx
    refine ⟨E₁ q (χ q x),A q x,u q (χ q x),l' q (χ q x),ax.1,ax.2.1,ex.2.trans ax.2.2,?_⟩
    rw [ex.1]
    exact mx.2)
  obtain ⟨r,F,d,V,hr,hv,hc,hdF,hdB,R,hRa,hRe,hs⟩ := liftedSplit32 hspl W hW p (hsub hp) X b
    (fun q x => l' q (χ q x)) hX hb (by
      filter_upwards [hU.mem_nhds hp,eq,eb] with q hq e e'
      obtain ⟨_,_,_,_,_,_,ha,z,_,_,b0,_,_,hmark,_⟩ := hf q hq
      refine ⟨e.self_of_nhds.1.trans z,e'.self_of_nhds.trans b0,?_⟩
      have ht := ha.continuousAt.tendsto
      rw [z] at ht
      filter_upwards [e,ht.eventually hmark] with x ex mx
      rw [ex.1]
      exact ⟨mx.1,mx.2.2.1⟩)
  have hread : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (0 : MPt), ∀ i,
      ψ q x i = e1Spin4Contour (fun u => F ((q,x),u.2)) x i := by
    filter_upwards [hU.mem_nhds hp,eq,eb,hs,ball_mem_nhds p hr] with q hq e e' he hqp
    have hx := (read q hq).2.1
    have hsync := (hψ q hq).trans (read q hq).1.2.2.symm
    filter_upwards [e,e',he,hx,hsync,ball_mem_nhds (0 : MPt) hr] with x ex bx de hx' hE hxr
    have hqx : (q,x) ∈ ball (p,(0 : MPt)) r := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt hqp hxr
    intro J
    rw [hE]
    apply hx' (fun z => F ((q,x),z)) (fun a i z => d a i ((q,x),z))
      (fun a i => (fun z => ((q,x),z)) ⁻¹' V a i)
    · intro a i
      refine ⟨(hv a i).1.preimage (continuous_const.prodMk continuous_id),fun z hz => ?_⟩
      have hn := (hv a i).2 ((q,x),z) hz
      dsimp only at hn ⊢
      rw [ex.1,bx] at hn
      exact hn
    · exact fun a z hz => hc a _ hqx z hz
    · exact hdF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨hqx,qpoSphere _ hz⟩)
    · exact fun a i => (hdB a i).comp ((differentiableOn_const (q,x)).prodMk differentiableOn_id)
        (fun _ hz => hz)
    · intro a i j z hi hj
      have h₁ := de.1 a i j z hi hj
      dsimp only at h₁ ⊢
      rw [ex.1,bx] at h₁
      exact h₁
    · intro i j z hz hz' hi hj
      have h₂ := de.2 i j z hz hz' hi hj
      dsimp only at h₂ ⊢
      rw [ex.1,bx] at h₂
      exact h₂
  refine ⟨b,(fun q x => l' q (χ q x)),hX,hb,?_,r,F,d,V,hr,hv,hc,hdF,hdB,R,hRa,hRe,hs,hread,?_⟩
  · filter_upwards [hU.mem_nhds hp,eq,eb] with q hq e e'
    obtain ⟨_,_,_,_,_,_,ha,z,_,_,b0,_,_,hmark,_⟩ := hf q hq
    refine ⟨e.self_of_nhds.1.trans z,e'.self_of_nhds.trans b0,?_⟩
    have ht := ha.continuousAt.tendsto
    rw [z] at ht
    filter_upwards [e,ht.eventually hmark] with x ex mx
    rw [ex.1]
    exact ⟨mx.1,mx.2.2.1⟩
  intro hit Y Yc N
  filter_upwards [hU.mem_nhds hp,eq,eb,hs,hRe,ball_mem_nhds p hr] with q hq e e' he hre hqp
  intro v hsplit d₀
  obtain ⟨δ,P,R₀,D,hδ,hR₀,hRP,hR6,hbox,_,hLines,hForms,htrans,hdesc⟩ := (read q hq).2.2
  let L₀ (a : Bool) (y : Fin 3 → ℂ) := (W q).ℓ (χ q (e1AlphaSection a y).1)
    a (spinMobius (B q (e1AlphaSection a y).1) a (e1AlphaSection a y).2)
  let M₀ (a : Bool) (i : ι) (y : Fin 3 → ℂ) := (spinMobiusMult
    (B q (e1AlphaSection a y).1) a (e1AlphaSection a y).2 *
    l' q (χ q (e1AlphaSection a y).1) a
      (spinMobius (B q (e1AlphaSection a y).1) a (e1AlphaSection a y).2) i)⁻¹ ^ 6
  let N₀ := fun a i y => (spinMobiusMult (B q (e1AlphaSection a y).1) a (e1AlphaSection a y).2 *
    l' q (χ q (e1AlphaSection a y).1) a
      (spinMobius (B q (e1AlphaSection a y).1) a (e1AlphaSection a y).2) i)⁻¹
  have gEq (a : Bool) (z : ℂ) : ∀ᶠ y in 𝓝 (![0,0,z] : Fin 3 → ℂ),
      Y a q y = L₀ a y ∧ ∀ i, N a i q y = N₀ a i y := by
    have hcont : Tendsto (e1AlphaSection a) (𝓝 (![0,0,z] : Fin 3 → ℂ)) (𝓝 (0,z)) :=
      (sec_zero32 a z) ▸ (sec_cont32 a).continuousAt.tendsto
    rw [nhds_prod_eq] at hcont
    filter_upwards [hcont.fst.eventually e,hcont.fst.eventually e'] with y ey by'
    dsimp only [Y,hit,L₀,N,N₀]
    rw [ey.1,by']
    exact ⟨rfl,fun _ => rfl⟩
  have h6 : (5/6 : ℝ) ≤ R₀⁻¹ := by
    have hx := one_div_le_one_div_of_le (by linarith : 0 < R₀) hR6
    rw [one_div,one_div] at hx
    exact (show (5/6 : ℝ) = (6/5 : ℝ)⁻¹ by norm_num).le.trans hx
  have hD : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a i z, z ∈ ball (0 : ℂ) R₀ → ((q,x),z) ∈ V a i →
      v a ((q,x),z) - d a i ((q,x),z) =
        e1ParallelFactor6 (hn q) (E' q) (Γ' q) a (e1AlphaFree a x) (H' q a (x,z)) *
          D a i (H' q a (x,z)) := by
    filter_upwards [e,e',he,hdesc,hsplit,ball_mem_nhds (0 : MPt) hr] with x ex bx de hd sp hxr
    have hqx : (q,x) ∈ ball (p,(0 : MPt)) r := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt hqp hxr
    refine hd (fun z => F ((q,x),z)) (fun a i z => d a i ((q,x),z))
      (fun a i => (fun z => ((q,x),z)) ⁻¹' V a i)
      ?_ ?_ ?_ ?_ ?_ (fun a z => v a ((q,x),z)) ?_ ?_
    · intro a i
      refine ⟨(hv a i).1.preimage (continuous_const.prodMk continuous_id),fun z hz => ?_⟩
      have hv' := (hv a i).2 ((q,x),z) hz
      dsimp only at hv' ⊢
      rw [ex.1,bx] at hv'
      exact hv'
    · exact fun a z hz => hc a _ hqx z hz
    · exact fun a i => (hdB a i).comp ((differentiableOn_const (q,x)).prodMk differentiableOn_id)
        (fun _ hz => hz)
    · intro a i j z hi hj
      have h₁ := de.1 a i j z hi hj
      dsimp only at h₁ ⊢
      rw [ex.1,bx] at h₁
      exact h₁
    · intro i j z hz hz' hi hj
      have h₂ := de.2 i j z hz hz' hi hj
      dsimp only at h₂ ⊢
      rw [ex.1,bx] at h₂
      exact h₂
    · exact fun a => (sp.1 a).mono (ball_subset_ball hR6)
    · exact fun z l₁ l₂ => sp.2 z (h6.trans_lt l₁) (l₂.trans_le hR6)
  have ht a (z : ℂ) (hz : ‖z‖ ≤ 1) :
      ∀ᶠ y in 𝓝 (![0,0,z] : Fin 3 → ℂ),
        y ∈ e1QuotientBox δ P → ∀ i, hit a q y ∈ V a i →
          AtlasInChart (W q).O (L₀ a y) i ∧
          Yc a i q y = atlasCoord (W q).φ (L₀ a y) i ∧ R a i (hit a q y) = M₀ a i y ∧
          v a (hit a q y) - d a i (hit a q y) = D a i y := by
    have hcont : Tendsto (e1AlphaSection a) (𝓝 (![0,0,z] : Fin 3 → ℂ)) (𝓝 (0,z)) :=
      (sec_zero32 a z) ▸ (sec_cont32 a).continuousAt.tendsto
    rw [nhds_prod_eq] at hcont
    have hx := hcont.fst
    have hz' := hcont.snd.eventually (isOpen_ball.eventually_mem
      (show z ∈ ball (0 : ℂ) R₀ from mem_ball_zero_iff.mpr (hz.trans_lt hR₀)))
    filter_upwards [hx.eventually hD, hx.eventually hre,hx.eventually e,hx.eventually e',hz']
      with y hDy hry ey ey' hy
    intro hboxy i hi
    have hY : Y a q y = L₀ a y := by
      dsimp only [Y,hit,L₀]
      rw [ey.1,ey']
    have hyi := (hv a i).2 (hit a q y) hi
    change AtlasInChart (W q).O (Y a q y) i at hyi
    rw [hY] at hyi
    refine ⟨hyi, congrArg (fun w => atlasCoord (W q).φ w i) hY,?_,?_⟩
    · have ee := hry a i (e1AlphaSection a y).2 hi
      dsimp only [M₀,hit] at ee ⊢
      rw [ey'] at ee
      exact ee
    · have eqD := hDy a i (e1AlphaSection a y).2 hy hi
      rw [Prod.mk.eta,secfree32,(((((hnZ q hq).2.2.2.2.2.2.1).2.2.2.2.2.1 a).2.2.1 y
        (hbox a hboxy))).2.2.2] at eqD
      simpa only [hit,e1ParallelFactor6,e1ParallelFactor1,e1ParallelLog,Pi.zero_apply,
        zero_mul,zero_add,intervalIntegral.integral_zero,neg_zero,Complex.exp_zero,one_pow,one_mul] using eqD
  have hE := (hnZ q hq).2.2.2.2.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro a z hz
    have h4 : z ∈ ball (0 : ℂ) (4/3) := mem_ball_zero_iff.mpr (by linarith)
    have hzc := (hE.2.2.2.2.2.2.2.2.2.1 a z h4).1
    have hH := ((hE.2.2.2.2.2.1 a).2.1 (0,z)
      ⟨mem_ball_self (hE.2.1.trans hE.2.2.1),ball_subset_ball (by norm_num) h4⟩).continuousAt
    have hh : Tendsto (fun x => H' q a (x,z)) (𝓝 (0 : MPt)) (𝓝 (![0,0,z] : Fin 3 → ℂ)) :=
      hzc ▸ (show Tendsto (fun x => H' q a (x,z)) (𝓝 (0 : MPt)) (𝓝 (H' q a (0,z))) from
        hH.tendsto.comp (continuousAt_id.prodMk continuousAt_const).tendsto)
    filter_upwards [hLines,e,e',hh.eventually (gEq a z)] with x hx ex bx gx
    rw [gx.1,ex.1,bx]
    exact hx a z hz
  · intro a i z hz hi
    let y₀ : Fin 3 → ℂ := ![0,0,z]
    have hbx : y₀ ∈ e1QuotientBox δ P := by
      have hzz : ‖z‖ < P := hz.trans_lt (hR₀.trans hRP)
      simp [y₀,e1QuotientBox,hδ,hzz]
    have hopen : IsOpen (e1QuotientBox δ P) :=
      (isOpen_lt (continuous_apply (0 : Fin 3)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (1 : Fin 3)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (2 : Fin 3)).norm continuous_const))
    have hι := ((ht a z hz).self_of_nhds hbx i hi).1
    have hqf := hForms a i z hz hι
    obtain ⟨_,_,_,_,_,_,_,hz₀,_,_,hb₀,_,_,_,hk,_⟩ := hf q hq
    have he₀ : L₀ a y₀ = (W q).ℓ 0 a z := by
      dsimp only [L₀,y₀]
      rw [sec_zero32]
      simp [hz₀,hb₀,spinMobius,spinMobiusMult]
    have hi₀ : AtlasInChart (W q).O ((W q).ℓ 0 a z) i := by rw [← he₀]; exact hι
    refine ⟨(gEq a z).self_of_nhds.1.trans he₀,?_,?_⟩
    · rw [(gEq a z).self_of_nhds.2 i]
      dsimp only [N₀]
      rw [sec_zero32]
      simp [hz₀,hb₀,spinMobius,spinMobiusMult,hk a z i hi₀]
    have ht₀ : Continuous (hit a q) :=
      (continuous_const.prodMk (sec_cont32 a).fst).prodMk (sec_cont32 a).snd
    filter_upwards [hqf,ht a z hz,hopen.eventually_mem hbx,
      ht₀.continuousAt.tendsto.eventually ((hv a i).1.eventually_mem hi),
      (eventually_eventually_nhds.mpr (gEq a z))] with y hf' ht' hby hvy ge
    have hn₀ : N a i q =ᶠ[𝓝 y] N₀ a i := ge.mono fun _ h => h.2 i
    have hc₀ : Yc a i q =ᶠ[𝓝 y] fun w => atlasCoord (W q).φ (L₀ a w) i :=
      ge.mono fun _ h => congrArg (fun p => atlasCoord (W q).φ p i) h.1
    obtain ⟨-,hy,hr₀,hdi⟩ := ht' hby i hvy
    refine ⟨hf'.2.1.congr_of_eventuallyEq hn₀,?_,?_,?_,?_,?_⟩
    · rw [hn₀.eq_of_nhds]; exact hf'.2.2.1
    · rw [hn₀.eq_of_nhds]; exact hr₀
    · unfold transJac
      rw [hc₀.fderiv_eq,hy,hn₀.eq_of_nhds]
      exact hf'.2.2.2.1
    · rw [hc₀.fderiv_eq,hy,hn₀.eq_of_nhds]
      exact hf'.2.2.2.2.1
    · intro j hj
      obtain ⟨hj',-, -,hdj⟩ := ht' hby j hj
      dsimp only [d₀]
      rw [ge.self_of_nhds.2 j,hy,hn₀.eq_of_nhds,hdi,hdj]
      exact hf'.2.2.2.2.2 j hj'
  intro z hz
  have hz' := hE.2.2.2.2.2.2.2.2.2.2 z (by rw [hz];norm_num) (by rw [hz];norm_num)
  have hφ := (hE.2.2.2.2.1.2.2.2.1 false true).continuousOn.continuousAt
    ((hE.2.2.2.2.1.2.1 false true).1.mem_nhds hz'.1)
  have hθ := hφ.tendsto
  rw [hz'.2] at hθ
  filter_upwards [ht false z hz.le, hθ.eventually (ht true z⁻¹ (by rw [norm_inv,hz,inv_one])),
    gEq false z,hθ.eventually (gEq true z⁻¹),
    htrans z (by rw [hz];exact inv_lt_one_of_one_lt₀ hR₀) (hz.trans_lt hR₀)] with y a₀ a₁ g₀ g₁ ay
  refine ⟨ay.2.1,?_⟩
  intro i j hi hj y'
  obtain ⟨hi',fi,ri,di⟩ := a₀ ay.1 i hi
  obtain ⟨hj',fj,_,dj⟩ := a₁ ay.2.2.1 j hj
  dsimp only [y']
  rw [ri,fi,fj,di,dj,g₀.2 i,g₁.2 j]
  exact ay.2.2.2 i j hi' hj'

end ProjectiveTwistorEinsteinGerms.Cards
end
