module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_ordinary_parameter_data_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_1_spin_gauge_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_joint_incidence_split_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_cousin_from_fibres_v4

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix


set_option maxHeartbeats 1250000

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

theorem S_7_1_joint_incidence_split_v4_v1
    (splitC : T_7_1_cousin_from_fibres_v4) :
    T_7_1_joint_incidence_split_v4 := by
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
  obtain ⟨r,F,b,V,hr,hV,hcv,hF,hb,hc,hg⟩ := splitC p D c (fun _ _ => isOpen_interior)
    hcov han hident
  refine ⟨r,F,b,V,hr,fun a i => ⟨(hV a i).1,fun u hu =>
    (props _ _ _ ((hV a i).2 hu)).2.1⟩,hcv,hF,hb,?_⟩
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

end ProjectiveTwistorEinsteinGerms.Cards
