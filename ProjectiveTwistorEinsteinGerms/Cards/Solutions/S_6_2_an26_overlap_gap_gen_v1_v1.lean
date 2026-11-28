module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an26_overlap_gap_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
# Proof of `T_6_2_an26_overlap_gap` (Section 6.2, block AN26)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped Topology

/-! ### Private overlap-core gap helpers -/

private def og_launchHitRelation {E : Type*} (M : E → K5Chart → P9Pt → P9Pt)
    (O₀ : E → K5Chart → K5Chart → Set P9Pt) (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    (i j : K5Chart) : Set (E × P9Pt × P9Pt) :=
  {q | M q.1 i q.2.1 ∈ O₀ q.1 i j ∧ φ₀ q.1 i j (M q.1 i q.2.1) = M q.1 j q.2.2}

private def og_launchSkyBox (a b : ℝ) : Set P9Pt :=
  Set.pi Set.univ (![{0}, {0}, closedBall 0 a, {0}, closedBall 0 b] : Fin 5 → Set ℂ)

private theorem og_launchSkyBox_isCompact (a b : ℝ) : IsCompact (og_launchSkyBox a b) := by
  refine isCompact_univ_pi fun k => ?_
  fin_cases k <;> first | exact isCompact_singleton | exact isCompact_closedBall _ _

private theorem og_launchSkyBox_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    og_launchSkyBox a b ⊆ og_launchSkyBox a' b' := by
  refine Set.pi_mono fun k _ => ?_
  fin_cases k <;>
    first
    | exact subset_rfl
    | exact closedBall_subset_closedBall ha
    | exact closedBall_subset_closedBall hb

private theorem og_launchSkyBox_bounds {a b : ℝ} {s : P9Pt} (hs : s ∈ og_launchSkyBox a b) :
    ‖s 2‖ ≤ a ∧ ‖s 4‖ ≤ b := by
  rw [og_launchSkyBox, Set.mem_univ_pi] at hs
  have h2 : s 2 ∈ closedBall (0 : ℂ) a := hs 2
  have h4 : s 4 ∈ closedBall (0 : ℂ) b := hs 4
  exact ⟨mem_closedBall_zero_iff.1 h2, mem_closedBall_zero_iff.1 h4⟩

private theorem og_launchSkyBox_sky {a b : ℝ} {s : P9Pt} (hs : s ∈ og_launchSkyBox a b) : s ∈ k5Sky := by
  rw [og_launchSkyBox, Set.mem_univ_pi] at hs
  have h0 : s 0 ∈ ({0} : Set ℂ) := hs 0
  have h1 : s 1 ∈ ({0} : Set ℂ) := hs 1
  have h3 : s 3 ∈ ({0} : Set ℂ) := hs 3
  exact ⟨h0, h1, h3⟩

private theorem og_launchSkyBox_mem {a b : ℝ} {x : P9Pt} (h2 : ‖x 2‖ ≤ a) (h4 : ‖x 4‖ ≤ b) :
    (![0, 0, x 2, 0, x 4] : P9Pt) ∈ og_launchSkyBox a b := by
  rw [og_launchSkyBox, Set.mem_univ_pi]
  intro k
  fin_cases k <;>
    first
    | exact Set.mem_singleton 0
    | exact mem_closedBall_zero_iff.2 h2
    | exact mem_closedBall_zero_iff.2 h4

private theorem og_launchSkyBox_dist {δ R : ℝ} {x : P9Pt} (hx : x ∈ k5Tube δ R) :
    dist x (![0, 0, x 2, 0, x 4] : P9Pt) < δ := by
  obtain ⟨h0, h1, h3, -, -⟩ := hx
  have hδ : 0 < δ := (norm_nonneg _).trans_lt h0
  rw [dist_pi_lt_iff hδ]
  intro k
  fin_cases k <;>
    first
    | simpa using h0
    | simpa using h1
    | simpa using h3
    | simpa using hδ

private theorem og_launchUniformHitGap {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {Zs Vs : Set P9Pt} (hZ : IsCompact Zs) (hV : IsCompact Vs) (Bad : Set (E × P9Pt × P9Pt))
    (sep : ∀ p ∈ K, ∀ s ∈ Zs, ∀ t ∈ Vs, (p, s, t) ∉ closure Bad) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ z s : P9Pt, s ∈ Zs → dist z s < δ →
      ∀ v t : P9Pt, t ∈ Vs → dist v t < δ → (p, z, v) ∉ Bad := by
  obtain ⟨u, w, -, ow, Ku, ZVw, uw⟩ := generalized_tube_lemma hK (hZ.prod hV)
    (isClosed_closure (s := Bad)).isOpen_compl (fun q hq => sep q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2)
  obtain ⟨δ, hδ, thick⟩ := (hZ.prod hV).exists_thickening_subset_open ow ZVw
  refine ⟨δ, hδ, fun p hp z s hs hzs v t ht hvt hbad => ?_⟩
  have hmem : (z, v) ∈ w := thick (mem_thickening_iff.2
    ⟨(s, t), ⟨hs, ht⟩, by rw [Prod.dist_eq]; exact max_lt hzs hvt⟩)
  exact uw (show (p, z, v) ∈ u ×ˢ w from ⟨Ku hp, hmem⟩) (subset_closure hbad)

private theorem og_launchOverlapCore_of_hitGap {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) (M : E → K5Chart → P9Pt → P9Pt)
    (O₀ : E → K5Chart → K5Chart → Set P9Pt) (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    {η₀ R₀ : ℝ} (hη₀ : 0 ≤ η₀) (hηR : η₀ ≤ R₀) (hgap : η₀ * R₀ < 1) (i j : K5Chart)
    (closedAt : ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      (p, s, t) ∈ closure (og_launchHitRelation M O₀ φ₀ i j) →
        (p, s, t) ∈ og_launchHitRelation M O₀ φ₀ i j)
    (model : ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      (p, s, t) ∈ og_launchHitRelation M O₀ φ₀ i j →
        (i.2 ≠ j.2 → s 2 * t 2 = 1) ∧ (i.1 ≠ j.1 → s 4 * t 4 = 1)) :
    ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ R₀ → η ≤ η₀ → ∀ p ∈ K,
      moserConjugateOverlap (fun _ => k5Tube δ Rd) (O₀ p i) (φ₀ p i j) (M p i) i j (M p j) ⊆
        launchOverlapCore δ Rd η i j := by
  have sepOf : ∀ a b : ℝ, a ≤ R₀ → b ≤ R₀ →
      (∀ p ∈ K, ∀ s ∈ og_launchSkyBox a b, ∀ t ∈ og_launchSkyBox R₀ R₀,
        (p, s, t) ∈ og_launchHitRelation M O₀ φ₀ i j → False) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, ∀ z s : P9Pt, s ∈ og_launchSkyBox a b → dist z s < δ →
        ∀ v t : P9Pt, t ∈ og_launchSkyBox R₀ R₀ → dist v t < δ →
          (p, z, v) ∉ og_launchHitRelation M O₀ φ₀ i j := by
    intro a b ha hb excl
    refine og_launchUniformHitGap hK (og_launchSkyBox_isCompact a b) (og_launchSkyBox_isCompact R₀ R₀)
      _ ?_
    intro p hp s hs t ht hcl
    exact excl p hp s hs t ht (closedAt p hp s (og_launchSkyBox_mono ha hb hs) t ht hcl)
  have gap2 : ∃ δ : ℝ, 0 < δ ∧ (i.2 ≠ j.2 → ∀ p ∈ K, ∀ z s : P9Pt,
      s ∈ og_launchSkyBox η₀ R₀ → dist z s < δ → ∀ v t : P9Pt, t ∈ og_launchSkyBox R₀ R₀ →
        dist v t < δ → (p, z, v) ∉ og_launchHitRelation M O₀ φ₀ i j) := by
    by_cases ne : i.2 ≠ j.2
    · obtain ⟨δ, hδ, h⟩ := sepOf η₀ R₀ hηR le_rfl (fun p hp s hs t ht hit => by
        have e := (model p hp s (og_launchSkyBox_mono hηR le_rfl hs) t ht hit).1 ne
        have hb : ‖s 2 * t 2‖ ≤ η₀ * R₀ := by
          rw [norm_mul]
          exact mul_le_mul (og_launchSkyBox_bounds hs).1 (og_launchSkyBox_bounds ht).1
            (norm_nonneg _) hη₀
        rw [e, norm_one] at hb
        linarith)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h ne⟩
  have gap4 : ∃ δ : ℝ, 0 < δ ∧ (i.1 ≠ j.1 → ∀ p ∈ K, ∀ z s : P9Pt,
      s ∈ og_launchSkyBox R₀ η₀ → dist z s < δ → ∀ v t : P9Pt, t ∈ og_launchSkyBox R₀ R₀ →
        dist v t < δ → (p, z, v) ∉ og_launchHitRelation M O₀ φ₀ i j) := by
    by_cases ne : i.1 ≠ j.1
    · obtain ⟨δ, hδ, h⟩ := sepOf R₀ η₀ le_rfl hηR (fun p hp s hs t ht hit => by
        have e := (model p hp s (og_launchSkyBox_mono le_rfl hηR hs) t ht hit).2 ne
        have hb : ‖s 4 * t 4‖ ≤ η₀ * R₀ := by
          rw [norm_mul]
          exact mul_le_mul (og_launchSkyBox_bounds hs).2 (og_launchSkyBox_bounds ht).2
            (norm_nonneg _) hη₀
        rw [e, norm_one] at hb
        linarith)
      exact ⟨δ, hδ, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h ne⟩
  obtain ⟨δ₂, hδ₂, g2⟩ := gap2
  obtain ⟨δ₄, hδ₄, g4⟩ := gap4
  refine ⟨min δ₂ δ₄, lt_min hδ₂ hδ₄, fun δ Rd η hδ hRd hη p hp x hx => ?_⟩
  obtain ⟨hxV, hO, v, hvV, hv⟩ := hx
  have hxt : x ∈ k5Tube δ Rd := hxV
  have hvt : v ∈ k5Tube δ Rd := hvV
  have hit : (p, x, v) ∈ og_launchHitRelation M O₀ φ₀ i j := ⟨hO, hv.symm⟩
  obtain ⟨-, -, -, x2, x4⟩ := hxt
  obtain ⟨-, -, -, v2, v4⟩ := hvt
  have dx₂ := (og_launchSkyBox_dist hxV).trans_le (hδ.trans (min_le_left δ₂ δ₄))
  have dv₂ := (og_launchSkyBox_dist hvV).trans_le (hδ.trans (min_le_left δ₂ δ₄))
  have dx₄ := (og_launchSkyBox_dist hxV).trans_le (hδ.trans (min_le_right δ₂ δ₄))
  have dv₄ := (og_launchSkyBox_dist hvV).trans_le (hδ.trans (min_le_right δ₂ δ₄))
  have tbox := og_launchSkyBox_mem (v2.le.trans hRd) (v4.le.trans hRd)
  refine ⟨hxV, fun ne => ?_, fun ne => ?_⟩
  · by_contra hle
    exact g2 ne p hp x _ (og_launchSkyBox_mem ((not_lt.1 hle).trans hη) (x4.le.trans hRd)) dx₂
      v _ tbox dv₂ hit
  · by_contra hle
    exact g4 ne p hp x _ (og_launchSkyBox_mem (x2.le.trans hRd) ((not_lt.1 hle).trans hη)) dx₄
      v _ tbox dv₄ hit

private theorem og_launchConjugateOverlap_core {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) (Y : E → StoredRayTuple ℂ)
    (O₀ : E → K5Chart → K5Chart → Set P9Pt) (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    {η₀ R₀ : ℝ} (hη₀ : 0 ≤ η₀) (hηR : η₀ ≤ R₀) (hgap : η₀ * R₀ < 1)
    (closedAt : ∀ i j, ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      (p, s, t) ∈ closure
          (og_launchHitRelation (fun p i => storedMoser (Y p) i false) O₀ φ₀ i j) →
        (p, s, t) ∈ og_launchHitRelation (fun p i => storedMoser (Y p) i false) O₀ φ₀ i j)
    (model : ∀ i j, ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      (p, s, t) ∈ og_launchHitRelation (fun p i => storedMoser (Y p) i false) O₀ φ₀ i j →
        (i.2 ≠ j.2 → s 2 * t 2 = 1) ∧ (i.1 ≠ j.1 → s 4 * t 4 = 1)) :
    ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ R₀ → η ≤ η₀ → ∀ p ∈ K, ∀ i j,
      launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd) (O₀ p) (φ₀ p) i j ⊆
        launchOverlapCore δ Rd η i j := by
  have each : ∀ ij : K5Chart × K5Chart, ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh →
      Rd ≤ R₀ → η ≤ η₀ → ∀ p ∈ K,
        launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd) (O₀ p) (φ₀ p) ij.1 ij.2 ⊆
          launchOverlapCore δ Rd η ij.1 ij.2 :=
    fun ij => og_launchOverlapCore_of_hitGap hK (fun p i => storedMoser (Y p) i false) O₀ φ₀
      hη₀ hηR hgap ij.1 ij.2 (closedAt ij.1 ij.2) (model ij.1 ij.2)
  choose δf hδf hf using each
  obtain ⟨m, -, hm⟩ := Set.exists_min_image Set.univ δf Set.finite_univ Set.univ_nonempty
  refine ⟨δf m, hδf m, fun δ Rd η hδ hRd hη p hp i j => ?_⟩
  exact hf (i, j) δ Rd η (hδ.trans (hm (i, j) (Set.mem_univ _))) hRd hη p hp

private theorem og_launchFlatOrigin (c : Bool × Bool) (z : P9Pt) (hz : z ∈ k5Sky) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  funext t
  obtain ⟨h₀, h₁, h₃⟩ := hz
  simp [hitBase, generationFlatToPhysical, h₀, h₁, h₃]

private theorem og_launchP1HatInj : ∀ {x y : Bool}, p1Hat x = p1Hat y → x = y := by
  decide

private theorem og_launchNullDirFlipOne {c d : Bool × Bool} {a b : ℂ × ℂ} {σ : ℂ}
    (h : nullDir c a = σ • nullDir d b) (ne : c.1 ≠ d.1) : a.1 * b.1 = 1 := by
  have hne : p1Hat d.1 ≠ p1Hat c.1 := fun e => ne (og_launchP1HatInj e).symm
  have e1 : p1Spinor c.1 a.1 (p1Hat c.1) * p1Spinor c.2 a.2 (p1Hat c.2) =
      σ * (p1Spinor d.1 b.1 (p1Hat c.1) * p1Spinor d.2 b.2 (p1Hat c.2)) :=
    congrFun h (p1Hat c.1, p1Hat c.2)
  have e2 : p1Spinor c.1 a.1 (p1Hat d.1) * p1Spinor c.2 a.2 (p1Hat c.2) =
      σ * (p1Spinor d.1 b.1 (p1Hat d.1) * p1Spinor d.2 b.2 (p1Hat c.2)) :=
    congrFun h (p1Hat d.1, p1Hat c.2)
  have s1 : p1Spinor c.1 a.1 (p1Hat c.1) = 1 := by simp [p1Spinor]
  have s2 : p1Spinor c.2 a.2 (p1Hat c.2) = 1 := by simp [p1Spinor]
  have s3 : p1Spinor c.1 a.1 (p1Hat d.1) = a.1 := by simp [p1Spinor, hne]
  have s4 : p1Spinor d.1 b.1 (p1Hat d.1) = 1 := by simp [p1Spinor]
  have s5 : p1Spinor d.1 b.1 (p1Hat c.1) = b.1 := by simp [p1Spinor, hne.symm]
  rw [s1, s2, s5] at e1
  rw [s3, s2, s4] at e2
  linear_combination b.1 * e2 - e1

private theorem og_launchNullDirFlipTwo {c d : Bool × Bool} {a b : ℂ × ℂ} {σ : ℂ}
    (h : nullDir c a = σ • nullDir d b) (ne : c.2 ≠ d.2) : a.2 * b.2 = 1 := by
  have hne : p1Hat d.2 ≠ p1Hat c.2 := fun e => ne (og_launchP1HatInj e).symm
  have e1 : p1Spinor c.1 a.1 (p1Hat c.1) * p1Spinor c.2 a.2 (p1Hat c.2) =
      σ * (p1Spinor d.1 b.1 (p1Hat c.1) * p1Spinor d.2 b.2 (p1Hat c.2)) :=
    congrFun h (p1Hat c.1, p1Hat c.2)
  have e2 : p1Spinor c.1 a.1 (p1Hat c.1) * p1Spinor c.2 a.2 (p1Hat d.2) =
      σ * (p1Spinor d.1 b.1 (p1Hat c.1) * p1Spinor d.2 b.2 (p1Hat d.2)) :=
    congrFun h (p1Hat c.1, p1Hat d.2)
  have s1 : p1Spinor c.1 a.1 (p1Hat c.1) = 1 := by simp [p1Spinor]
  have s2 : p1Spinor c.2 a.2 (p1Hat c.2) = 1 := by simp [p1Spinor]
  have s3 : p1Spinor c.2 a.2 (p1Hat d.2) = a.2 := by simp [p1Spinor, hne]
  have s4 : p1Spinor d.2 b.2 (p1Hat d.2) = 1 := by simp [p1Spinor]
  have s5 : p1Spinor d.2 b.2 (p1Hat c.2) = b.2 := by simp [p1Spinor, hne.symm]
  rw [s1, s2, s5] at e1
  rw [s1, s3, s4] at e2
  linear_combination b.2 * e2 - e1

private theorem og_launchFrameMulVecInj {F₀ : Matrix Index Index ℂ}
    (hF : ∀ a b : Index, ‖F₀⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100)
    {u v : Point} (h : F₀.mulVec u = F₀.mulVec v) : u = v := by
  have hu : IsUnit F₀.det := by
    by_contra hn
    have h00 := hF (0, 0) (0, 0)
    rw [Matrix.nonsing_inv_apply_not_isUnit F₀ hn] at h00
    norm_num at h00
  calc u = F₀⁻¹.mulVec (F₀.mulVec u) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul F₀ hu, Matrix.one_mulVec]
    _ = F₀⁻¹.mulVec (F₀.mulVec v) := by rw [h]
    _ = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul F₀ hu, Matrix.one_mulVec]

private theorem og_launchModelHitProduct (est : T_4_2_hit_estimates)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt) (data : IsHitFlowData g F γ ρ R K T)
    (choice : IsHitTransition F γ T R P.physicalChart φ) (i j : K5Chart) {s t : P9Pt}
    (hs : s ∈ k5Sky) (ht : t ∈ k5Sky)
    (hw : generationFlatToPhysical s ∈
      hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j))
    (heq : φ i j (generationFlatToPhysical s) = generationFlatToPhysical t) :
    (i.2 ≠ j.2 → s 2 * t 2 = 1) ∧ (i.1 ≠ j.1 → s 4 * t 4 = 1) := by
  have x0 := og_launchFlatOrigin (P.physicalChart i) s hs
  have y0 := og_launchFlatOrigin (P.physicalChart j) t ht
  have estimates := est g F γ ρ R K T data
  obtain ⟨-, s', τ, hit, -⟩ := choice i j _ hw
  rw [heq] at hit
  obtain ⟨hτ, hpos, hder⟩ := hit
  rw [x0, y0] at hpos
  rw [x0] at hder
  obtain ⟨⟨-, w3, w4⟩, -⟩ := hw
  obtain ⟨hR, hT, -, -, -, -, flow, -, -, -, hFb, -, inj⟩ := data
  have hb : ‖hitBase (P.physicalChart i) (generationFlatToPhysical s)‖ < R := by
    rw [x0, norm_zero]
    exact hR
  obtain ⟨-, kc, kK⟩ := estimates.1 _ _ hb w3 w4
  have big : 1 / 50 < ‖canonDir F (P.physicalChart i) (generationFlatToPhysical s)
      (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2)‖ := by
    have hn := norm_sub_norm_le (1 : ℂ) (canonDir F (P.physicalChart i)
      (generationFlatToPhysical s) (p1Hat (P.physicalChart i).1, p1Hat (P.physicalChart i).2))
    rw [norm_sub_rev, norm_one] at hn
    linarith
  have h00 : ‖(0 : Point)‖ < R := by
    rw [norm_zero]
    exact hR
  have init := flow.2 0 _ h00 kK
  have hT0 : ‖(0 : ℂ)‖ < T := by
    rw [norm_zero]
    linarith
  have τ0 : τ = 0 := inj _ 0 _ h00 kK big τ 0 hτ hT0 (by rw [hpos, init.1])
  rw [τ0, init.2.1] at hder
  simp only [canonDir, x0, y0] at hder
  rw [← Matrix.mulVec_smul] at hder
  have N := og_launchFrameMulVecInj (fun a b => (hFb 0 h00 a b).2) hder
  have a1 : (hitDir (generationFlatToPhysical s)).1 = -s 2 := by
    simp [hitDir, generationFlatToPhysical]
  have a2 : (hitDir (generationFlatToPhysical s)).2 = -s 4 := by
    simp [hitDir, generationFlatToPhysical]
  have b1 : (hitDir (generationFlatToPhysical t)).1 = -t 2 := by
    simp [hitDir, generationFlatToPhysical]
  have b2 : (hitDir (generationFlatToPhysical t)).2 = -t 4 := by
    simp [hitDir, generationFlatToPhysical]
  have pc := present.2.2.2.1
  refine ⟨fun ne => ?_, fun ne => ?_⟩
  · have ne' : (P.physicalChart i).1 ≠ (P.physicalChart j).1 := by
      rw [pc i, pc j]
      intro e
      apply ne
      have e' : (!i.2) = !j.2 := e
      simpa using congrArg Bool.not e'
    have prod := og_launchNullDirFlipOne N ne'
    rw [a1, b1] at prod
    linear_combination prod
  · have ne' : (P.physicalChart i).2 ≠ (P.physicalChart j).2 := by
      rw [pc i, pc j]
      intro e
      apply ne
      have e' : (!i.1) = !j.1 := e
      simpa using congrArg Bool.not e'
    have prod := og_launchNullDirFlipTwo N ne'
    rw [a2, b2] at prod
    linear_combination prod

private theorem og_launchHitModel_of_flat (est : T_4_2_hit_estimates) {E : Type*} {K : Set E}
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (g : E → MetricField) (F : E → Point → Matrix Index Index ℂ)
    (γ : E → Point → Point → ℂ → Point) (ρ R Kc T : E → ℝ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    (data : ∀ p ∈ K, IsHitFlowData (g p) (F p) (γ p) (ρ p) (R p) (Kc p) (T p))
    (choice : ∀ p ∈ K, IsHitTransition (F p) (γ p) (T p) (R p) P.physicalChart (φ₀ p))
    (M : E → K5Chart → P9Pt → P9Pt) {R₀ : ℝ}
    (flat : ∀ p ∈ K, ∀ i, ∀ s ∈ og_launchSkyBox R₀ R₀, M p i s = generationFlatToPhysical s)
    (i j : K5Chart) :
    ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      (p, s, t) ∈ og_launchHitRelation M
          (fun p i j => hitOverlap (F p) (γ p) (T p) (R p) (P.physicalChart i)
            (P.physicalChart j)) φ₀ i j →
        (i.2 ≠ j.2 → s 2 * t 2 = 1) ∧ (i.1 ≠ j.1 → s 4 * t 4 = 1) := by
  intro p hp s hs t ht hit
  have hO : M p i s ∈ hitOverlap (F p) (γ p) (T p) (R p) (P.physicalChart i)
      (P.physicalChart j) := hit.1
  have hφ : φ₀ p i j (M p i s) = M p j t := hit.2
  rw [flat p hp i s hs] at hO hφ
  rw [flat p hp j t ht] at hφ
  exact og_launchModelHitProduct est P present (φ₀ p) (data p hp) (choice p hp) i j
    (og_launchSkyBox_sky hs) (og_launchSkyBox_sky ht) hO hφ

private theorem og_launchHcore (est : T_4_2_hit_estimates) {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (g : E → MetricField) (F : E → Point → Matrix Index Index ℂ)
    (γ : E → Point → Point → ℂ → Point) (ρ R Kc T : E → ℝ)
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    (data : ∀ p ∈ K, IsHitFlowData (g p) (F p) (γ p) (ρ p) (R p) (Kc p) (T p))
    (choice : ∀ p ∈ K, IsHitTransition (F p) (γ p) (T p) (R p) P.physicalChart (φ₀ p))
    (Y : E → StoredRayTuple ℂ) {η₀ R₀ : ℝ} (hη₀ : 0 ≤ η₀) (hηR : η₀ ≤ R₀)
    (hgap : η₀ * R₀ < 1)
    (flat : ∀ p ∈ K, ∀ i, ∀ s ∈ og_launchSkyBox R₀ R₀,
      storedMoser (Y p) i false s = generationFlatToPhysical s)
    (closedAt : ∀ i j, ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      (p, s, t) ∈ closure (og_launchHitRelation (fun p i => storedMoser (Y p) i false)
          (fun p i j => hitOverlap (F p) (γ p) (T p) (R p) (P.physicalChart i)
            (P.physicalChart j)) φ₀ i j) →
        (p, s, t) ∈ og_launchHitRelation (fun p i => storedMoser (Y p) i false)
          (fun p i j => hitOverlap (F p) (γ p) (T p) (R p) (P.physicalChart i)
            (P.physicalChart j)) φ₀ i j) :
    ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ R₀ → η ≤ η₀ → ∀ p ∈ K, ∀ i j,
      launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd)
          (fun i j => hitOverlap (F p) (γ p) (T p) (R p) (P.physicalChart i)
            (P.physicalChart j)) (φ₀ p) i j ⊆
        launchOverlapCore δ Rd η i j :=
  og_launchConjugateOverlap_core hK Y _ φ₀ hη₀ hηR hgap closedAt
    (fun i j => og_launchHitModel_of_flat est P present g F γ ρ R Kc T φ₀ data choice
      (fun p i => storedMoser (Y p) i false) flat i j)

/-! ### Private hit-closedness and regularity helpers -/

private theorem og_launchClosure_fiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set Y} (hC : IsCompact C) {H : Set (X × Y)} {Bad : Set X}
    (lift : ∀ q ∈ Bad, ∃ y ∈ C, (q, y) ∈ H) {x : X} (hx : x ∈ closure Bad) :
    ∃ y ∈ C, (x, y) ∈ closure H := by
  by_contra hno
  have sub : ({x} : Set X) ×ˢ C ⊆ (closure H)ᶜ := by
    rintro ⟨x', y⟩ ⟨hx', hy⟩
    have e : x' = x := hx'
    subst e
    exact fun h => hno ⟨y, hy, h⟩
  obtain ⟨u, v, ou, -, xu, Cv, uv⟩ := generalized_tube_lemma isCompact_singleton hC
    (isClosed_closure (s := H)).isOpen_compl sub
  obtain ⟨q, hqu, hq⟩ := _root_.mem_closure_iff.1 hx u ou (xu (Set.mem_singleton x))
  obtain ⟨y, hy, hH⟩ := lift q hq
  exact uv (show (q, y) ∈ u ×ˢ v from ⟨hqu, Cv hy⟩) (subset_closure hH)

private theorem og_launchClosure_eq {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] [T2Space W]
    {H : Set Z} {z : Z} (hz : z ∈ closure H) {f g : Z → W} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) (heq : ∀ q ∈ H, f q = g q) : f z = g z := by
  have hc : ContinuousWithinAt (fun q => (f q, g q)) H z :=
    (hf.prodMk hg).continuousWithinAt
  have sub : closure ((fun q => (f q, g q)) '' H) ⊆ Set.diagonal W := by
    refine closure_minimal ?_ isClosed_diagonal
    rintro _ ⟨q, hq, rfl⟩
    exact heq q hq
  exact sub (hc.mem_closure_image hz)

private def og_launchHitFlowEnd {E : Type*} (F : E → Point → Matrix Index Index ℂ)
    (γ : E → Point → Point → ℂ → Point) (M : E → K5Chart → P9Pt → P9Pt) (c : Bool × Bool)
    (i : K5Chart) : (E × P9Pt × P9Pt) × ℂ × ℂ → Point :=
  fun q => γ q.1.1 (hitBase c (M q.1.1 i q.1.2.1)) (canonDir (F q.1.1) c (M q.1.1 i q.1.2.1))
    q.2.1

private def og_launchHitFlowVel {E : Type*} (F : E → Point → Matrix Index Index ℂ)
    (γ : E → Point → Point → ℂ → Point) (M : E → K5Chart → P9Pt → P9Pt) (c : Bool × Bool)
    (i : K5Chart) : (E × P9Pt × P9Pt) × ℂ × ℂ → Point :=
  fun q => deriv (γ q.1.1 (hitBase c (M q.1.1 i q.1.2.1))
    (canonDir (F q.1.1) c (M q.1.1 i q.1.2.1))) q.2.1

private def og_launchHitTargetBase {E : Type*} (M : E → K5Chart → P9Pt → P9Pt) (d : Bool × Bool)
    (j : K5Chart) : (E × P9Pt × P9Pt) × ℂ × ℂ → Point :=
  fun q => hitBase d (M q.1.1 j q.1.2.2)

private def og_launchHitTargetVel {E : Type*} (F : E → Point → Matrix Index Index ℂ)
    (M : E → K5Chart → P9Pt → P9Pt) (d : Bool × Bool) (j : K5Chart) :
    (E × P9Pt × P9Pt) × ℂ × ℂ → Point :=
  fun q => q.2.2 • canonDir (F q.1.1) d (M q.1.1 j q.1.2.2)

private theorem og_launchHitClosedAt (est : T_4_2_hit_estimates) {E : Type*} [TopologicalSpace E]
    {A : Set E} (oA : IsOpen A) (P : GenerationPresentation)
    (g : E → MetricField) (F : E → Point → Matrix Index Index ℂ)
    (γ : E → Point → Point → ℂ → Point) (ρ : E → ℝ) {R Kc T : ℝ}
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    (data : ∀ p ∈ A, IsHitFlowData (g p) (F p) (γ p) (ρ p) R Kc T)
    (choice : ∀ p ∈ A, IsHitTransition (F p) (γ p) T R P.physicalChart (φ₀ p))
    (M : E → K5Chart → P9Pt → P9Pt) (i j : K5Chart) {p : E} (hp : p ∈ A) {s t : P9Pt}
    (hs : M p i s ∈ canonChart R (P.physicalChart i))
    (ht : M p j t ∈ canonChart R (P.physicalChart j))
    (cont : ∀ τ σ : ℂ, ‖τ‖ ≤ 5 / 4 * R → ‖σ‖ ≤ 5 →
      ContinuousAt (og_launchHitFlowEnd F γ M (P.physicalChart i) i) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitFlowVel F γ M (P.physicalChart i) i) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitTargetBase M (P.physicalChart j) j) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitTargetVel F M (P.physicalChart j) j) ((p, s, t), (τ, σ)))
    (hcl : (p, s, t) ∈ closure (og_launchHitRelation M
      (fun p i j => hitOverlap (F p) (γ p) T R (P.physicalChart i) (P.physicalChart j))
      φ₀ i j)) :
    (p, s, t) ∈ og_launchHitRelation M
      (fun p i j => hitOverlap (F p) (γ p) T R (P.physicalChart i) (P.physicalChart j))
      φ₀ i j := by
  have hx : (p, s, t) ∈ closure ((Prod.fst ⁻¹' A) ∩ og_launchHitRelation M
      (fun p i j => hitOverlap (F p) (γ p) T R (P.physicalChart i) (P.physicalChart j))
      φ₀ i j) :=
    (oA.preimage continuous_fst).inter_closure ⟨hp, hcl⟩
  have hC : IsCompact (Metric.closedBall (0 : ℂ) (5 / 4 * R) ×ˢ Metric.closedBall (0 : ℂ) 5) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have lift : ∀ q ∈ (Prod.fst ⁻¹' A) ∩ og_launchHitRelation M
      (fun p i j => hitOverlap (F p) (γ p) T R (P.physicalChart i) (P.physicalChart j))
      φ₀ i j,
      ∃ y ∈ Metric.closedBall (0 : ℂ) (5 / 4 * R) ×ˢ Metric.closedBall (0 : ℂ) 5,
        (q, y) ∈ {z : (E × P9Pt × P9Pt) × ℂ × ℂ |
          og_launchHitFlowEnd F γ M (P.physicalChart i) i z =
              og_launchHitTargetBase M (P.physicalChart j) j z ∧
            og_launchHitFlowVel F γ M (P.physicalChart i) i z =
              og_launchHitTargetVel F M (P.physicalChart j) j z} := by
    intro q hq
    obtain ⟨hqA, hO₀, hφ⟩ := hq
    have hO : M q.1 i q.2.1 ∈
        hitOverlap (F q.1) (γ q.1) T R (P.physicalChart i) (P.physicalChart j) := hO₀
    obtain ⟨hin, σ, τ, hit, -⟩ := choice q.1 hqA i j _ hO
    rw [hφ] at hin hit
    obtain ⟨hτ, e1, e2⟩ := hit
    obtain ⟨τb, -, σb, -⟩ := (est _ _ _ _ _ _ _ (data q.1 hqA)).2.2 R T le_rfl le_rfl _ _ _ _
      σ τ hO.1 hin ⟨hτ, e1, e2⟩
    exact ⟨(τ, σ), ⟨mem_closedBall_zero_iff.2 τb.le, mem_closedBall_zero_iff.2 σb⟩, e1, e2⟩
  obtain ⟨⟨τ, σ⟩, ⟨hτC, hσC⟩, hzcl⟩ := og_launchClosure_fiber hC lift hx
  have τb : ‖τ‖ ≤ 5 / 4 * R := mem_closedBall_zero_iff.1 hτC
  have σb : ‖σ‖ ≤ 5 := mem_closedBall_zero_iff.1 hσC
  obtain ⟨c₁, c₂, c₃, c₄⟩ := cont τ σ τb σb
  have E1 := og_launchClosure_eq hzcl c₁ c₃ (fun z hz => hz.1)
  have E2 := og_launchClosure_eq hzcl c₂ c₄ (fun z hz => hz.2)
  obtain ⟨hR, hT, -⟩ := data p hp
  have hτT : ‖τ‖ < T := by linarith
  have hitL : canonHitAt (F p) (γ p) T (hitBase (P.physicalChart i) (M p i s))
      (canonDir (F p) (P.physicalChart i) (M p i s)) (P.physicalChart j) (M p j t) σ τ :=
    ⟨hτT, E1, E2⟩
  have hO' : M p i s ∈ hitOverlap (F p) (γ p) T R (P.physicalChart i) (P.physicalChart j) :=
    ⟨hs, M p j t, ht, σ, τ, hitL⟩
  obtain ⟨-, σ₀, τ₀, -, uniq⟩ := choice p hp i j _ hO'
  exact ⟨hO', ((uniq _ σ τ ht hitL).1).symm⟩

private theorem og_launchFlat_mem_canonChart {a R : ℝ} (ha : a < 2) (hR : 0 < R) (c : Bool × Bool)
    {s : P9Pt} (hs : s ∈ og_launchSkyBox a a) :
    generationFlatToPhysical s ∈ canonChart R c := by
  obtain ⟨h0, h1, h3⟩ := og_launchSkyBox_sky hs
  obtain ⟨b2, b4⟩ := og_launchSkyBox_bounds hs
  have base : hitBase c (generationFlatToPhysical s) = 0 := by
    funext q
    simp [hitBase, generationFlatToPhysical, h0, h1, h3]
  refine ⟨by rw [base, norm_zero]; exact hR, ?_, ?_⟩
  · have e : generationFlatToPhysical s 3 = -s 2 := by simp [generationFlatToPhysical]
    rw [e, norm_neg]
    linarith
  · have e : generationFlatToPhysical s 4 = -s 4 := by simp [generationFlatToPhysical]
    rw [e, norm_neg]
    linarith

private theorem og_launchHcore_of_continuity (est : T_4_2_hit_estimates) {E : Type*}
    [TopologicalSpace E] {K A : Set E} (hK : IsCompact K) (oA : IsOpen A) (hKA : K ⊆ A)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (g : E → MetricField) (F : E → Point → Matrix Index Index ℂ)
    (γ : E → Point → Point → ℂ → Point) (ρ : E → ℝ) {R Kc T : ℝ}
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    (data : ∀ p ∈ A, IsHitFlowData (g p) (F p) (γ p) (ρ p) R Kc T)
    (choice : ∀ p ∈ A, IsHitTransition (F p) (γ p) T R P.physicalChart (φ₀ p))
    (Y : E → StoredRayTuple ℂ) {η₀ R₀ : ℝ} (hη₀ : 0 ≤ η₀) (hηR : η₀ ≤ R₀) (hR₀ : R₀ < 2)
    (hgap : η₀ * R₀ < 1)
    (flat : ∀ p ∈ K, ∀ i, ∀ s ∈ og_launchSkyBox R₀ R₀,
      storedMoser (Y p) i false s = generationFlatToPhysical s)
    (cont : ∀ i j, ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      ∀ τ σ : ℂ, ‖τ‖ ≤ 5 / 4 * R → ‖σ‖ ≤ 5 →
      ContinuousAt (og_launchHitFlowEnd F γ (fun p i => storedMoser (Y p) i false)
          (P.physicalChart i) i) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitFlowVel F γ (fun p i => storedMoser (Y p) i false)
          (P.physicalChart i) i) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitTargetBase (fun p i => storedMoser (Y p) i false)
          (P.physicalChart j) j) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitTargetVel F (fun p i => storedMoser (Y p) i false)
          (P.physicalChart j) j) ((p, s, t), (τ, σ))) :
    ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ R₀ → η ≤ η₀ → ∀ p ∈ K, ∀ i j,
      launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd)
          (fun i j => hitOverlap (F p) (γ p) T R (P.physicalChart i) (P.physicalChart j))
          (φ₀ p) i j ⊆
        launchOverlapCore δ Rd η i j := by
  refine og_launchHcore est hK P present g F γ ρ (fun _ => R) (fun _ => Kc) (fun _ => T) φ₀
    (fun p hp => data p (hKA hp)) (fun p hp => choice p (hKA hp)) Y hη₀ hηR hgap flat ?_
  intro i j p hp s hs t ht hcl
  have hR : 0 < R := (data p (hKA hp)).1
  have ms := og_launchFlat_mem_canonChart hR₀ hR (P.physicalChart i) hs
  have mt := og_launchFlat_mem_canonChart hR₀ hR (P.physicalChart j) ht
  rw [← flat p hp i s hs] at ms
  rw [← flat p hp j t ht] at mt
  exact og_launchHitClosedAt est oA P g F γ ρ φ₀ data choice
    (fun p i => storedMoser (Y p) i false) i j (hKA hp) ms mt
    (cont i j p hp s hs t ht) hcl

private theorem og_hitBase_continuous (c : Bool × Bool) : Continuous (hitBase c) := by
  refine continuous_pi fun p => ?_
  unfold hitBase
  split_ifs
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2

private theorem og_nullDir_continuous (c : Bool × Bool) (p : Index) :
    Continuous fun v : P9Pt => nullDir c (hitDir v) p := by
  unfold nullDir hitDir p1Spinor
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul (continuous_apply 4)
  · exact (continuous_apply 3).mul continuous_const
  · exact (continuous_apply 3).mul (continuous_apply 4)

private theorem og_mulVec_continuousAt {X : Type*} [TopologicalSpace X] {x : X}
    {A : X → Matrix Index Index ℂ} {u : X → Point}
    (hA : ∀ a b, ContinuousAt (fun y => A y a b) x) (hu : ContinuousAt u x) :
    ContinuousAt (fun y => (A y).mulVec (u y)) x := by
  refine continuousAt_pi.2 fun a => ?_
  have h : ∀ b ∈ (Finset.univ : Finset Index),
      ContinuousAt (fun y => A y a b * u y b) x := fun b _ =>
    (hA a b).mul ((continuous_apply b).continuousAt.comp hu)
  exact tendsto_finsetSum _ h

private theorem og_canonDir_continuousAt {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (F : E → Point → Matrix Index Index ℂ) (c : Bool × Bool) {x : X} {e : X → E}
    {w : X → P9Pt} (he : ContinuousAt e x) (hw : ContinuousAt w x)
    (h0 : hitBase c (w x) = 0)
    (hF : ∀ a b, ContinuousAt (fun v : E × Point => F v.1 v.2 a b) (e x, 0)) :
    ContinuousAt (fun y => canonDir (F (e y)) c (w y)) x := by
  have hB : ContinuousAt (fun y => hitBase c (w y)) x :=
    (og_hitBase_continuous c).continuousAt.comp hw
  have hA : ∀ a b, ContinuousAt (fun y => F (e y) (hitBase c (w y)) a b) x := fun a b =>
    (hF a b).comp_of_eq (he.prodMk hB) (by
      show (e x, hitBase c (w x)) = (e x, 0)
      rw [h0])
  have hu : ContinuousAt (fun y => nullDir c (hitDir (w y))) x :=
    (continuous_pi fun a => og_nullDir_continuous c a).continuousAt.comp hw
  exact og_mulVec_continuousAt hA hu

private theorem og_launchPartialDeriv_continuousAt {X Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    {f : X × ℂ → Z} {q : X × ℂ} (hf : AnalyticAt ℂ f q) :
    ContinuousAt (fun v : X × ℂ => deriv (fun t => f (v.1, t)) v.2) q := by
  have key : ∀ v : X × ℂ, AnalyticAt ℂ f v →
      deriv (fun t => f (v.1, t)) v.2 = fderiv ℂ f v ((0 : X), (1 : ℂ)) := by
    intro v hv
    have h1 : HasDerivAt (fun t : ℂ => (v.1, t)) ((0 : X), (1 : ℂ)) v.2 :=
      (hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id' v.2)
    have h2 : HasFDerivAt f (fderiv ℂ f v) v := hv.differentiableAt.hasFDerivAt
    exact (h2.comp_hasDerivAt v.2 h1).deriv
  have hc : ContinuousAt (fun v : X × ℂ => fderiv ℂ f v ((0 : X), (1 : ℂ))) q :=
    hf.fderiv.continuousAt.clm_apply continuousAt_const
  refine hc.congr ?_
  filter_upwards [hf.eventually_analyticAt] with v hv
  exact (key v hv).symm

private theorem og_flatBase {R₀ : ℝ} (c : Bool × Bool) {s : P9Pt}
    (hs : s ∈ og_launchSkyBox R₀ R₀) : hitBase c (generationFlatToPhysical s) = 0 := by
  obtain ⟨h0, h1, h3⟩ := og_launchSkyBox_sky hs
  funext q
  simp [hitBase, generationFlatToPhysical, h0, h1, h3]

private theorem og_flatDir {R₀ : ℝ} (hR₀ : R₀ < 2) {s : P9Pt}
    (hs : s ∈ og_launchSkyBox R₀ R₀) :
    ‖(hitDir (generationFlatToPhysical s)).1‖ < 2 ∧
      ‖(hitDir (generationFlatToPhysical s)).2‖ < 2 := by
  obtain ⟨b2, b4⟩ := og_launchSkyBox_bounds hs
  have e3 : generationFlatToPhysical s 3 = -s 2 := by simp [generationFlatToPhysical]
  have e4 : generationFlatToPhysical s 4 = -s 4 := by simp [generationFlatToPhysical]
  refine ⟨?_, ?_⟩
  · change ‖generationFlatToPhysical s 3‖ < 2
    rw [e3, norm_neg]
    linarith
  · change ‖generationFlatToPhysical s 4‖ < 2
    rw [e4, norm_neg]
    linarith

private theorem og_launchHitCont_of_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K : Set E} (P : GenerationPresentation) (g : E → MetricField)
    (F : E → Point → Matrix Index Index ℂ) (γ : E → Point → Point → ℂ → Point) (ρ : E → ℝ)
    (M : E → K5Chart → P9Pt → P9Pt) {R Kc T R₀ : ℝ} (hR₀ : R₀ < 2)
    (data : ∀ p ∈ K, IsHitFlowData (g p) (F p) (γ p) (ρ p) R Kc T)
    (hγ : ∀ p ∈ K, ∀ (k : Point) (τ : ℂ), ‖k‖ < Kc → ‖τ‖ < T →
      AnalyticAt ℂ (fun u : (E × Point × Point) × ℂ => γ u.1.1 u.1.2.1 u.1.2.2 u.2)
        ((p, 0, k), τ))
    (hF : ∀ p ∈ K, ∀ a b, ContinuousAt (fun v : E × Point => F v.1 v.2 a b) (p, 0))
    (hM : ∀ i, ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀,
      ContinuousAt (fun v : E × P9Pt => M v.1 i v.2) (p, s))
    (flat : ∀ p ∈ K, ∀ i, ∀ s ∈ og_launchSkyBox R₀ R₀, M p i s = generationFlatToPhysical s) :
    ∀ i j, ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀, ∀ t ∈ og_launchSkyBox R₀ R₀,
      ∀ τ σ : ℂ, ‖τ‖ ≤ 5 / 4 * R → ‖σ‖ ≤ 5 →
      ContinuousAt (og_launchHitFlowEnd F γ M (P.physicalChart i) i) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitFlowVel F γ M (P.physicalChart i) i) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitTargetBase M (P.physicalChart j) j) ((p, s, t), (τ, σ)) ∧
      ContinuousAt (og_launchHitTargetVel F M (P.physicalChart j) j) ((p, s, t), (τ, σ)) := by
  intro i j p hp s hs t ht τ σ hτ hσ
  obtain ⟨hR, h3T, -, -, -, -, -, hdirb, -⟩ := data p hp
  have hτT : ‖τ‖ < T := by linarith
  have hR0 : ‖(0 : Point)‖ < R := by
    rw [norm_zero]
    exact hR
  have hpar : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ => q.1.1) ((p, s, t), (τ, σ)) :=
    continuous_fst.fst.continuousAt
  have hps : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ => (q.1.1, q.1.2.1))
      ((p, s, t), (τ, σ)) :=
    (continuous_fst.fst.prodMk continuous_fst.snd.fst).continuousAt
  have hpt : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ => (q.1.1, q.1.2.2))
      ((p, s, t), (τ, σ)) :=
    (continuous_fst.fst.prodMk continuous_fst.snd.snd).continuousAt
  have hMs' := (hM i p hp s hs).comp_of_eq hps rfl
  have hMt' := (hM j p hp t ht).comp_of_eq hpt rfl
  have hMs : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ => M q.1.1 i q.1.2.1)
      ((p, s, t), (τ, σ)) := hMs'
  have hMt : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ => M q.1.1 j q.1.2.2)
      ((p, s, t), (τ, σ)) := hMt'
  have bs : hitBase (P.physicalChart i) (M p i s) = 0 := by
    rw [flat p hp i s hs]
    exact og_flatBase _ hs
  have bt : hitBase (P.physicalChart j) (M p j t) = 0 := by
    rw [flat p hp j t ht]
    exact og_flatBase _ ht
  have hBs : ContinuousAt
      (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ => hitBase (P.physicalChart i) (M q.1.1 i q.1.2.1))
      ((p, s, t), (τ, σ)) :=
    (og_hitBase_continuous _).continuousAt.comp hMs
  have hDs : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ =>
      canonDir (F q.1.1) (P.physicalChart i) (M q.1.1 i q.1.2.1)) ((p, s, t), (τ, σ)) :=
    og_canonDir_continuousAt F _ hpar hMs bs (hF p hp)
  have hDt : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ =>
      canonDir (F q.1.1) (P.physicalChart j) (M q.1.1 j q.1.2.2)) ((p, s, t), (τ, σ)) :=
    og_canonDir_continuousAt F _ hpar hMt bt (hF p hp)
  have hh : ContinuousAt (fun q : (E × P9Pt × P9Pt) × ℂ × ℂ =>
      ((q.1.1, hitBase (P.physicalChart i) (M q.1.1 i q.1.2.1),
        canonDir (F q.1.1) (P.physicalChart i) (M q.1.1 i q.1.2.1)), q.2.1))
      ((p, s, t), (τ, σ)) :=
    (hpar.prodMk (hBs.prodMk hDs)).prodMk continuous_snd.fst.continuousAt
  have hk : ‖canonDir (F p) (P.physicalChart i) (M p i s)‖ < Kc := by
    rw [flat p hp i s hs]
    obtain ⟨d1, d2⟩ := og_flatDir hR₀ hs
    unfold canonDir
    rw [og_flatBase _ hs]
    exact hdirb _ 0 _ hR0 d1 d2
  have heq : ((p, hitBase (P.physicalChart i) (M p i s),
      canonDir (F p) (P.physicalChart i) (M p i s)), τ) =
      ((p, (0 : Point), canonDir (F p) (P.physicalChart i) (M p i s)), τ) := by
    rw [bs]
  have hG := hγ p hp _ τ hk hτT
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hG.continuousAt.comp_of_eq hh heq
  · exact (og_launchPartialDeriv_continuousAt hG).comp_of_eq hh heq
  · exact (og_hitBase_continuous _).continuousAt.comp hMt
  · exact continuous_snd.snd.continuousAt.smul hDt

private theorem og_launchHcore_of_analytic (est : T_4_2_hit_estimates) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {K A : Set E} (hK : IsCompact K) (oA : IsOpen A)
    (hKA : K ⊆ A) (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (g : E → MetricField) (F : E → Point → Matrix Index Index ℂ)
    (γ : E → Point → Point → ℂ → Point) (ρ : E → ℝ) {R Kc T : ℝ}
    (φ₀ : E → K5Chart → K5Chart → P9Pt → P9Pt)
    (data : ∀ p ∈ A, IsHitFlowData (g p) (F p) (γ p) (ρ p) R Kc T)
    (choice : ∀ p ∈ A, IsHitTransition (F p) (γ p) T R P.physicalChart (φ₀ p))
    (Y : E → StoredRayTuple ℂ) {η₀ R₀ : ℝ} (hη₀ : 0 ≤ η₀) (hηR : η₀ ≤ R₀) (hR₀ : R₀ < 2)
    (hgap : η₀ * R₀ < 1)
    (hγ : ∀ p ∈ K, ∀ (k : Point) (τ : ℂ), ‖k‖ < Kc → ‖τ‖ < T →
      AnalyticAt ℂ (fun u : (E × Point × Point) × ℂ => γ u.1.1 u.1.2.1 u.1.2.2 u.2)
        ((p, 0, k), τ))
    (hF : ∀ p ∈ K, ∀ a b, ContinuousAt (fun v : E × Point => F v.1 v.2 a b) (p, 0))
    (hM : ∀ i, ∀ p ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀,
      ContinuousAt (fun v : E × P9Pt => storedMoser (Y v.1) i false v.2) (p, s))
    (flat : ∀ p ∈ K, ∀ i, ∀ s ∈ og_launchSkyBox R₀ R₀,
      storedMoser (Y p) i false s = generationFlatToPhysical s) :
    ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ R₀ → η ≤ η₀ → ∀ p ∈ K, ∀ i j,
      launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd)
          (fun i j => hitOverlap (F p) (γ p) T R (P.physicalChart i) (P.physicalChart j))
          (φ₀ p) i j ⊆
        launchOverlapCore δ Rd η i j :=
  og_launchHcore_of_continuity est hK oA hKA P present g F γ ρ φ₀ data choice Y hη₀ hηR hR₀ hgap
    flat (og_launchHitCont_of_analytic P g F γ ρ (fun p i => storedMoser (Y p) i false) hR₀
      (fun p hp => data p (hKA hp)) hγ hF hM flat)

private theorem og_launchHcore_of_witness (est : T_4_2_hit_estimates) {k : ℕ}
    {P : GenerationPresentation}
    (present : IsGenerationPresentation P) {a : GenerationInput k} (ha : IsGenerationInput a)
    {W : CartanGenerationWitness k} (hW : IsCartanGenerationWitness P a W)
    (hgeo : AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
        ((a.base ×ˢ ball (0 : ℂ) W.Tin) ×ˢ
          flowDom W.chartRadius W.velocityBound W.timeRadius))
    {K : Set (GenerationParam k × ℂ)} (hK : IsCompact K)
    (hKA : K ⊆ a.base ×ˢ ball (0 : ℂ) W.Tb)
    (Y : GenerationParam k × ℂ → StoredRayTuple ℂ) {η₀ R₀ : ℝ} (hη₀ : 0 ≤ η₀) (hηR : η₀ ≤ R₀)
    (hR₀ : R₀ < 2) (hgap : η₀ * R₀ < 1)
    (hM : ∀ i, ∀ e ∈ K, ∀ s ∈ og_launchSkyBox R₀ R₀,
      ContinuousAt (fun v : (GenerationParam k × ℂ) × P9Pt => storedMoser (Y v.1) i false v.2)
        (e, s))
    (flat : ∀ e ∈ K, ∀ i, ∀ s ∈ og_launchSkyBox R₀ R₀,
      storedMoser (Y e) i false s = generationFlatToPhysical s) :
    ∃ δh : ℝ, 0 < δh ∧ ∀ δ Rd η : ℝ, δ ≤ δh → Rd ≤ R₀ → η ≤ η₀ → ∀ e ∈ K, ∀ i j,
      launchConjugateOverlap (Y e) (fun _ => k5Tube δ Rd)
          (fun i j => hitOverlap (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.timeRadius
            W.chartRadius (P.physicalChart i) (P.physicalChart j))
          (hitTransition (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.timeRadius W.chartRadius
            P.physicalChart) i j ⊆
        launchOverlapCore δ Rd η i j := by
  obtain ⟨_hTb, hTin, hrad, _hmet, hfr, hall⟩ := hW
  have oA : IsOpen (a.base ×ˢ ball (0 : ℂ) W.Tb) := ha.1.prod isOpen_ball
  have data : ∀ e ∈ a.base ×ˢ ball (0 : ℂ) W.Tb,
      IsHitFlowData (W.metric e.1 e.2) (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.radius
        W.chartRadius W.velocityBound W.timeRadius := fun e he =>
    (hall e.1 he.1 e.2 (ball_subset_closedBall he.2)).2.2.2.1
  have choice : ∀ e ∈ a.base ×ˢ ball (0 : ℂ) W.Tb,
      IsHitTransition (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.timeRadius W.chartRadius
        P.physicalChart (hitTransition (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.timeRadius
          W.chartRadius P.physicalChart) := fun e he =>
    (hall e.1 he.1 e.2 (ball_subset_closedBall he.2)).2.2.2.2.2.1
  have hTinball : ∀ e ∈ K, e.2 ∈ ball (0 : ℂ) W.Tin := fun e he =>
    mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 (hKA he).2).trans hTin)
  have hγ : ∀ e ∈ K, ∀ (x : Point) (τ : ℂ), ‖x‖ < W.velocityBound → ‖τ‖ < W.timeRadius →
      AnalyticAt ℂ (fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ =>
        W.geodesic u.1.1.1 u.1.1.2 u.1.2.1 u.1.2.2 u.2) ((e, 0, x), τ) := by
    intro e he x τ hx hτ
    have hR : 0 < W.chartRadius := (data e (hKA he)).1
    have h0 : ‖(0 : Point)‖ < W.chartRadius := by
      rw [norm_zero]
      exact hR
    have mem : (e, ((0 : Point), x, τ)) ∈ (a.base ×ˢ ball (0 : ℂ) W.Tin) ×ˢ
        flowDom W.chartRadius W.velocityBound W.timeRadius :=
      ⟨⟨(hKA he).1, hTinball e he⟩, h0, hx, hτ⟩
    have h1 : AnalyticAt ℂ (fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1)
        ((e, 0, x), τ) := analyticAt_fst
    have h11 : AnalyticAt ℂ (fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1.1)
        ((e, 0, x), τ) :=
      analyticAt_fst.comp (g := fun v : (GenerationParam k × ℂ) × Point × Point => v.1)
        (f := fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1) h1
    have h12 : AnalyticAt ℂ (fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1.2)
        ((e, 0, x), τ) :=
      analyticAt_snd.comp (g := fun v : (GenerationParam k × ℂ) × Point × Point => v.2)
        (f := fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1) h1
    have h121 : AnalyticAt ℂ
        (fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1.2.1) ((e, 0, x), τ) :=
      analyticAt_fst.comp (g := fun v : Point × Point => v.1)
        (f := fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1.2) h12
    have h122 : AnalyticAt ℂ
        (fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1.2.2) ((e, 0, x), τ) :=
      analyticAt_snd.comp (g := fun v : Point × Point => v.2)
        (f := fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.1.2) h12
    have h2 : AnalyticAt ℂ (fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ => u.2)
        ((e, 0, x), τ) := analyticAt_snd
    exact (hgeo _ mem).comp
      (g := fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
        W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      (f := fun u : ((GenerationParam k × ℂ) × Point × Point) × ℂ =>
        (u.1.1, u.1.2.1, u.1.2.2, u.2)) (h11.prod (h121.prod (h122.prod h2)))
  have hF : ∀ e ∈ K, ∀ x y, ContinuousAt
      (fun v : (GenerationParam k × ℂ) × Point => W.frame v.1.1 v.1.2 v.2 x y) (e, 0) := by
    intro e he x y
    have mem : (e.1, e.2, (0 : Point)) ∈
        a.base ×ˢ (ball (0 : ℂ) W.Tin ×ˢ ball (0 : Point) W.radius) :=
      ⟨(hKA he).1, hTinball e he, mem_ball_self hrad⟩
    exact (hfr x y _ mem).continuousAt.comp_of_eq
      (f := fun v : (GenerationParam k × ℂ) × Point => (v.1.1, v.1.2, v.2))
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).continuousAt rfl
  exact og_launchHcore_of_analytic est hK oA hKA P present (fun e => W.metric e.1 e.2)
    (fun e => W.frame e.1 e.2) (fun e => W.geodesic e.1 e.2) (fun _ => W.radius)
    (fun e => hitTransition (W.frame e.1 e.2) (W.geodesic e.1 e.2) W.timeRadius W.chartRadius
      P.physicalChart) data choice Y hη₀ hηR hR₀ hgap hγ hF hM flat

private def og_an26Y {E : Type} (M : K5Chart → E × P9Pt → P9Pt) (e : E) : StoredRayTuple ℂ
  | .moser i false q => fun z => M i (e, z) q
  | _ => fun _ => 0

private theorem og_an26Y_moser {E : Type} (M : K5Chart → E × P9Pt → P9Pt) (e : E) (i : K5Chart)
    (z : P9Pt) : storedMoser (og_an26Y M e) i false z = M i (e, z) := rfl

theorem S_6_2_an26_overlap_gap_gen_v1_v1
    (est : T_4_2_hit_estimates) :
    T_6_2_an26_overlap_gap_gen_v1 := by
  intro Tm Tb Tin _h1Tm hTmTb _hTbTin P present k a ha W hW hTb _hTin hgeo Ω nR dR M oΩ hCΩ hΩ hnR _hdR anM flat
  have hC : IsCompact (a.retained ×ˢ Metric.closedBall (0 : ℂ) Tm) :=
    ha.2.1.prod (isCompact_closedBall _ _)
  have oV : IsOpen (Ω ∩ a.base ×ˢ Metric.ball (0 : ℂ) Tb) := oΩ.inter (ha.1.prod isOpen_ball)
  have hCV : a.retained ×ˢ Metric.closedBall (0 : ℂ) Tm ⊆
      Ω ∩ a.base ×ˢ Metric.ball (0 : ℂ) Tb := by
    intro e he
    refine ⟨hCΩ he, (hΩ (hCΩ he)).1, ?_⟩
    have h := he.2
    rw [Metric.mem_closedBall, dist_zero_right] at h
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨L, cL, hCL, hLV⟩ := exists_compact_between hC oV hCV
  refine ⟨interior L, isOpen_interior, hCL,
    fun e he => (hLV (interior_subset he)).1, fun ρ hρ hρ1 hρd => ?_⟩
  have hR₀ : 1 + ρ / 4 < dR := by linarith
  have hKA : L ⊆ a.base ×ˢ Metric.ball (0 : ℂ) W.Tb := by
    rw [hTb]
    exact fun e he => (hLV he).2
  have box : ∀ s ∈ og_launchSkyBox (1 + ρ / 4) (1 + ρ / 4), s ∈ k5Tube nR dR ∩ k5Sky := by
    intro s hs
    obtain ⟨h0, h1, h3⟩ := og_launchSkyBox_sky hs
    obtain ⟨b2, b4⟩ := og_launchSkyBox_bounds hs
    refine ⟨⟨?_, ?_, ?_, b2.trans_lt hR₀, b4.trans_lt hR₀⟩, h0, h1, h3⟩
    · rw [h0, norm_zero]
      exact hnR
    · rw [h1, norm_zero]
      exact hnR
    · rw [h3, norm_zero]
      exact hnR
  obtain ⟨δh, hδh, H⟩ := og_launchHcore_of_witness est present ha hW hgeo cL hKA (og_an26Y M)
    (η₀ := 1 - ρ / 2) (R₀ := 1 + ρ / 4) (by linarith) (by linarith) (by linarith)
    (by nlinarith)
    (fun i e he s hs => by
      have h : (fun v : (GenerationParam k × ℂ) × P9Pt =>
          storedMoser (og_an26Y M v.1) i false v.2) = M i := rfl
      rw [h]
      exact (anM i (e, s) ⟨(hLV he).1, (box s hs).1⟩).continuousAt)
    (fun e he i s hs => flat i e (hLV he).1 s (box s hs))
  refine ⟨δh, hδh, fun δ Rd η hδ hRd hη Y hY e he i j => ?_⟩
  have hm : ∀ l, storedMoser (Y e) l false = storedMoser (og_an26Y M e) l false :=
    fun l => funext fun z => (hY e l z).trans (og_an26Y_moser M e l z).symm
  have key := H δ Rd η hδ hRd hη e (interior_subset he) i j
  simp only [launchConjugateOverlap, hm] at key ⊢
  exact key

end ProjectiveTwistorEinsteinGerms.Cards
