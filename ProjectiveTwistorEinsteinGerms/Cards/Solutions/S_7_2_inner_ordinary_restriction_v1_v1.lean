module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_inner_ordinary_restriction_v1
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix
open scoped Classical

private theorem slb_bool_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem slb_norm_le_l2 (x : Point) :
    ‖x‖ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℂ Index) i

private theorem slb_l2_le_two_norm (x : Point) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ ≤ 2 * ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  calc
    Real.sqrt (∑ i : Index, ‖x i‖ ^ 2)
        ≤ Real.sqrt (∑ _i : Index, ‖x‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2)
    _ = Real.sqrt ((2 * ‖x‖) ^ 2) := by
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hc : Fintype.card Index = 4 := by decide
          rw [hc]; push_cast; ring
    _ = 2 * ‖x‖ := Real.sqrt_sq (by positivity)

private theorem slb_alphaFree_norm_le (a : Bool) (x : Point) :
    ‖alphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  cases a <;> dsimp only [alphaFree, alphaU, alphaV] <;> exact norm_le_pi_norm x _

private theorem slb_alphaSection_zero_fst (a : Bool) (ζ : ℂ) :
    (alphaSection a ![0, 0, ζ]).1 = 0 := by
  cases a <;> ext ⟨i₁, i₂⟩ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [alphaSection, alphaMkPoint]

private theorem slb_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem slb_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem slb_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  exact ⟨h2.1, by rw [← h2.2, hpq.2, hqr.2]⟩

private theorem slb_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hqp := slb_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 i := by rw [hqp.2]; exact hi
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 i q.2 hqp.1 h1
  exact ⟨h2.1, by dsimp only [atlasCoord]; rw [← h2.2, hqp.2]⟩

private theorem slb_atlasInChart_transition {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hsame : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  exact slb_atlasSame_inChart hA hsame hj

private theorem slb_isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {f : E → ι × (Fin n → ℂ)} {x : E} {i j : ι}
    (hA : IsHoloAtlas n U O φ) (hf : IsAtlasHolAt O φ f x j) (hi : AtlasInChart O (f x) i) :
    IsAtlasHolAt O φ f x i := by
  have hxj : AtlasInChart O (f x) j := hf.1.self_of_nhds
  have hji : atlasCoord φ (f x) j ∈ O j i := (slb_atlasInChart_transition hA hxj hi).1
  have hmem : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) j ∈ O j i :=
    hf.2.continuousAt.eventually ((hA.2.1 j i).1.mem_nhds hji)
  have hni : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) i ∧
      atlasCoord φ (f y) i = φ j i (atlasCoord φ (f y) j) := by
    filter_upwards [hf.1, hmem] with y hyj hyji
    have htr := hA.2.2.2.2.2.2.1 (f y).1 j i (f y).2 hyj hyji
    exact ⟨htr.1, by dsimp only [atlasCoord]; exact htr.2.symm⟩
  refine ⟨hni.mono fun _ h => h.1, ?_⟩
  have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (f x) j) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hji)
  exact (hφ_diff.comp x hf.2).congr_of_eventuallyEq (hni.mono fun _ h => h.2)

private theorem slb_phys_scale_transfer
    (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r ε : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ))
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (hU'_open_sub : ∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a)
    (hO'_def : ∀ a b, O' a b = {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b})
    (hAtlas' : IsHoloAtlas 3 U' O' φ_q)
    (hε_pos : 0 < ε)
    (hℓ'_same_Q : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ,
      (e1QuotientSkyLine H_q x a ζ).2 ∈ U' (e1QuotientSkyLine H_q x a ζ).1 ∧
      AtlasSame O_q φ_q (ℓ_q x a ζ) (e1QuotientSkyLine H_q x a ζ))
    (g : MetricField)
    (hg : IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q g) :
    IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q g := by
  classical
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  let ℓ' := e1QuotientSkyLine H_q
  refine ⟨hg.1, ?_⟩
  filter_upwards [hg.2, isOpen_ball.mem_nhds (mem_ball_self hε_pos)] with x hx hx_ball
  rcases hx with ⟨E, m, k, u, hE_iso, ⟨Wm, hWm_nhds, hm_hol⟩, hm_same, hm_emb, hm_mark, hm_cal, hm_root⟩
  have hEV : ∀ᶠ y in 𝓝 (0 : Point), x + E y ∈ ball (0 : Point) ε :=
    (continuousAt_const.add E.continuous.continuousAt).eventually
      (isOpen_ball.mem_nhds (by simpa using hx_ball))
  have hW₁_nhds : {y : Point | y ∈ Wm ∧ x + E y ∈ ball (0 : Point) ε ∧
      ∀ a ζ, ∃ a' ζ', AtlasSame O_q φ_q (m y a ζ) (ℓ_q (x + E y) a' ζ')} ∈ 𝓝 (0 : Point) :=
    Filter.inter_mem hWm_nhds (Filter.inter_mem hEV hm_same)
  obtain ⟨W₁, hW₁_sub, hW₁_open, h0W₁⟩ := _root_.mem_nhds_iff.mp hW₁_nhds
  let m' : Point → Bool → ℂ → Bool × (Fin 3 → ℂ) := fun y a ζ =>
    if (m y a ζ).2 ∈ U' (m y a ζ).1 then m y a ζ
    else (!(m y a ζ).1, φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2)
  have hm'_prop : ∀ y ∈ W₁, ∀ a ζ,
      (m' y a ζ).2 ∈ U' (m' y a ζ).1 ∧
      AtlasSame O_q φ_q (m' y a ζ) (m y a ζ) ∧
      ∃ a' ζ', AtlasSame O' φ_q (m' y a ζ) (ℓ' (x + E y) a' ζ') := by
    intro y hy a ζ
    obtain ⟨_, hyBall, hySame⟩ := hW₁_sub hy
    obtain ⟨a', ζ', hsame_q⟩ := hySame a ζ
    have hsame_ℓ' := hℓ'_same_Q (x + E y) hyBall a' ζ'
    have hsame_pq : AtlasSame O_q φ_q (m y a ζ) (ℓ' (x + E y) a' ζ') :=
      slb_atlasSame_trans hAtlasQ hsame_q hsame_ℓ'.2
    dsimp only [m']
    split_ifs with hmem
    · refine ⟨hmem, slb_atlasSame_refl hAtlasQ ((hU'_open_sub _).2 hmem), a', ζ',
        by rw [hO'_def]; exact ⟨hsame_pq.1, hmem, by rw [hsame_pq.2]; exact hsame_ℓ'.1⟩, hsame_pq.2⟩
    · have hne : (ℓ' (x + E y) a' ζ').1 = !(m y a ζ).1 := by
        apply slb_bool_ne
        intro heq
        have hcoord : (m y a ζ).2 = (ℓ' (x + E y) a' ζ').2 := by
          have h2 := hsame_pq.2
          rw [← heq, (hAtlasQ.2.2.1 (m y a ζ).1).2 _ ((hAtlasQ.2.1 _ _).2 hsame_pq.1)] at h2
          exact h2
        exact hmem (by rw [hcoord, heq]; exact hsame_ℓ'.1)
      have hO_pq : (m y a ζ).2 ∈ O_q (m y a ζ).1 (!(m y a ζ).1) := by rw [← hne]; exact hsame_pq.1
      have hφ_eq : φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2 = (ℓ' (x + E y) a' ζ').2 := by
        rw [← hne]; exact hsame_pq.2
      have hU'_val : φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2 ∈ U' (!(m y a ζ).1) := by
        rw [hφ_eq, ← hne]; exact hsame_ℓ'.1
      refine ⟨hU'_val, ⟨hAtlasQ.2.2.2.2.1 _ _ hO_pq, hAtlasQ.2.2.2.2.2.1 _ _ _ hO_pq⟩, a', ζ', ?_⟩
      have hself : (!(m y a ζ).1, φ_q (m y a ζ).1 (!(m y a ζ).1) (m y a ζ).2) =
          ℓ' (x + E y) a' ζ' := Prod.ext hne.symm hφ_eq
      rw [hself]
      exact slb_atlasSame_refl hAtlas' hsame_ℓ'.1
  have hm'_loc : ∀ (a : Bool) (y₀ : Point) (ζ₀ : ℂ) (j : Bool),
      y₀ ∈ W₁ → AtlasInChart O' (m' y₀ a ζ₀) j →
      (∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀),
        y.1 ∈ W₁ ∧ AtlasInChart O' (m' y.1 a y.2) j ∧
        atlasCoord φ_q (m' y.1 a y.2) j = atlasCoord φ_q (m y.1 a y.2) j) ∧
      IsAtlasHolAt O' φ_q (fun y : Point × ℂ => m' y.1 a y.2) (y₀, ζ₀) j := by
    intro a y₀ ζ₀ j hy₀ hj'
    have hp0 := hm'_prop y₀ hy₀ a ζ₀
    have hj'_mem : (m' y₀ a ζ₀).2 ∈ O_q (m' y₀ a ζ₀).1 j ∧ (m' y₀ a ζ₀).2 ∈ U' (m' y₀ a ζ₀).1 ∧
        φ_q (m' y₀ a ζ₀).1 j (m' y₀ a ζ₀).2 ∈ U' j := by
      change (m' y₀ a ζ₀).2 ∈ O' (m' y₀ a ζ₀).1 j at hj'; rwa [hO'_def] at hj'
    have hjQ := slb_atlasSame_inChart hAtlasQ hp0.2.1 hj'_mem.1
    obtain ⟨j₀, hj₀⟩ := hm_hol a (y₀, ζ₀) ⟨(hW₁_sub hy₀).1, trivial⟩
    have hm_hol_j := slb_isAtlasHolAt_change_chart hAtlasQ hj₀ hjQ.1
    have hcoord_U' : atlasCoord φ_q (m y₀ a ζ₀) j ∈ U' j := by rw [hjQ.2]; exact hj'_mem.2.2
    have hmem_U' : ∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀), atlasCoord φ_q (m y.1 a y.2) j ∈ U' j :=
      hm_hol_j.2.continuousAt.eventually ((hU'_open_sub j).1.mem_nhds hcoord_U')
    have hW₁_ev : ∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀), y.1 ∈ W₁ :=
      continuous_fst.continuousAt.eventually (hW₁_open.mem_nhds hy₀)
    have hev : ∀ᶠ y : Point × ℂ in 𝓝 (y₀, ζ₀),
        y.1 ∈ W₁ ∧ AtlasInChart O' (m' y.1 a y.2) j ∧
        atlasCoord φ_q (m' y.1 a y.2) j = atlasCoord φ_q (m y.1 a y.2) j := by
      filter_upwards [hW₁_ev, hm_hol_j.1, hmem_U'] with y hyW₁ hyQ hyU'
      have hpy := hm'_prop y.1 hyW₁ a y.2
      have htr := slb_atlasSame_inChart hAtlasQ (slb_atlasSame_symm hAtlasQ hpy.2.1) hyQ
      refine ⟨hyW₁, ?_, htr.2⟩
      change (m' y.1 a y.2).2 ∈ O' (m' y.1 a y.2).1 j
      rw [hO'_def]
      refine ⟨htr.1, hpy.1, ?_⟩
      change atlasCoord φ_q (m' y.1 a y.2) j ∈ U' j
      rw [htr.2]; exact hyU'
    exact ⟨hev, hev.mono fun _ h => h.2.1,
      hm_hol_j.2.congr_of_eventuallyEq (hev.mono fun _ h => h.2.2)⟩
  have hm'_in_to_Q : ∀ a ζ j, AtlasInChart O' (m' 0 a ζ) j →
      AtlasInChart O_q (m 0 a ζ) j ∧ atlasCoord φ_q (m' 0 a ζ) j = atlasCoord φ_q (m 0 a ζ) j := by
    intro a ζ j hj'
    have hj'_q : (m' 0 a ζ).2 ∈ O_q (m' 0 a ζ).1 j := by
      change (m' 0 a ζ).2 ∈ O' (m' 0 a ζ).1 j at hj'; rw [hO'_def] at hj'; exact hj'.1
    have h1 := slb_atlasSame_inChart hAtlasQ (hm'_prop 0 h0W₁ a ζ).2.1 hj'_q
    exact ⟨h1.1, h1.2.symm⟩
  have hm'_vel : ∀ a ζ j, AtlasInChart O' (m' 0 a ζ) j →
      curveVel φ_q (m' 0) a ζ j = curveVel φ_q (m 0) a ζ j := by
    intro a ζ j hj'
    have hev := (hm'_loc a 0 ζ j h0W₁ hj').1
    have hcont : ContinuousAt (fun ζ' : ℂ => ((0 : Point), ζ')) ζ :=
      continuousAt_const.prodMk continuousAt_id
    have heq : (fun ζ' : ℂ => atlasCoord φ_q (m' 0 a ζ') j) =ᶠ[𝓝 ζ]
        fun ζ' : ℂ => atlasCoord φ_q (m 0 a ζ') j :=
      (hcont.eventually hev).mono fun _ h => h.2.2
    exact heq.deriv_eq
  have hm'_var : ∀ (v : Point) a ζ j, AtlasInChart O' (m' 0 a ζ) j →
      deriv (fun s : ℂ => atlasCoord φ_q (m' (s • v) a ζ) j) 0 =
        deriv (fun s : ℂ => atlasCoord φ_q (m (s • v) a ζ) j) 0 := by
    intro v a ζ j hj'
    have hev := (hm'_loc a 0 ζ j h0W₁ hj').1
    have hcont : ContinuousAt (fun s : ℂ => (s • v, ζ)) 0 :=
      (continuousAt_id.smul continuousAt_const).prodMk continuousAt_const
    have h0 : ((0 : ℂ) • v, ζ) = ((0 : Point), ζ) := by simp
    rw [← h0] at hev
    have heq : (fun s : ℂ => atlasCoord φ_q (m' (s • v) a ζ) j) =ᶠ[𝓝 0]
        fun s : ℂ => atlasCoord φ_q (m (s • v) a ζ) j :=
      (hcont.eventually hev).mono fun _ h => h.2.2
    exact heq.deriv_eq
  refine ⟨E, m', k, u, hE_iso, ⟨W₁, hW₁_open.mem_nhds h0W₁, fun a ⟨y₀, ζ₀⟩ ⟨hy₀, _⟩ => ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hj : AtlasInChart O' (m' y₀ a ζ₀) (m' y₀ a ζ₀).1 := by
      change (m' y₀ a ζ₀).2 ∈ O' (m' y₀ a ζ₀).1 (m' y₀ a ζ₀).1
      rw [(hAtlas'.2.2.1 _).1]; exact (hm'_prop y₀ hy₀ a ζ₀).1
    exact ⟨(m' y₀ a ζ₀).1, (hm'_loc a y₀ ζ₀ _ hy₀ hj).2⟩
  · filter_upwards [hW₁_open.mem_nhds h0W₁] with y hy a ζ
    exact (hm'_prop y hy a ζ).2.2
  · refine ⟨?_, ?_, ?_⟩
    · intro a ζ a' ζ' hp1
      have hp := hm'_prop 0 h0W₁ a ζ
      have hq := hm'_prop 0 h0W₁ a' ζ'
      have htr := slb_atlasSame_trans hAtlasQ hp.2.1 (slb_atlasSame_trans hAtlasQ
        (hm_emb.1 a ζ a' ζ' hp1) (slb_atlasSame_symm hAtlasQ hq.2.1))
      exact ⟨by rw [hO'_def]; exact ⟨htr.1, hp.1, by rw [htr.2]; exact hq.1⟩, htr.2⟩
    · intro a ζ a' ζ' hsame'
      have hp := hm'_prop 0 h0W₁ a ζ
      have hq := hm'_prop 0 h0W₁ a' ζ'
      have hsame_q : AtlasSame O_q φ_q (m' 0 a ζ) (m' 0 a' ζ') :=
        ⟨by have h1 := hsame'.1; rw [hO'_def] at h1; exact h1.1, hsame'.2⟩
      exact hm_emb.2.1 a ζ a' ζ' (slb_atlasSame_trans hAtlasQ
        (slb_atlasSame_symm hAtlasQ hp.2.1) (slb_atlasSame_trans hAtlasQ hsame_q hq.2.1))
    · intro a ζ j hj
      rw [hm'_vel a ζ j hj]; exact hm_emb.2.2 a ζ j (hm'_in_to_Q a ζ j hj).1
  · refine ⟨fun A => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact fun a j => (hm_mark.1 A).1 a j |>.mono fun ζ hζ => (hm'_in_to_Q a ζ j hζ).1
    · intro a ζ i j hi hj
      have hiQ := hm'_in_to_Q a ζ i hi
      rw [hiQ.2]; exact (hm_mark.1 A).2.1 a ζ i j hiQ.1 (hm'_in_to_Q a ζ j hj).1
    · intro ζ j hζ0 hF hT
      exact (hm_mark.1 A).2.2 ζ j hζ0 (hm'_in_to_Q false ζ j hF).1 (hm'_in_to_Q true ζ⁻¹ j hT).1
    · intro a ζ j hj; rw [hm'_vel a ζ j hj]; exact hm_mark.2.1 a ζ j (hm'_in_to_Q a ζ j hj).1
    · intro v a ζ j hj
      rw [hm'_var v a ζ j hj, hm'_vel a ζ j hj]
      exact hm_mark.2.2 v a ζ j (hm'_in_to_Q a ζ j hj).1
  · refine ⟨fun a j => (hm_cal.1 a j).mono fun ζ hζ => (hm'_in_to_Q a ζ j hζ).1, ?_, ?_, ?_, ?_⟩
    · intro a ζ i j hi hj
      have hiQ := hm'_in_to_Q a ζ i hi
      rw [hiQ.2]; exact hm_cal.2.1 a ζ i j hiQ.1 (hm'_in_to_Q a ζ j hj).1
    · intro ζ j hζ0 hF hT
      exact hm_cal.2.2.1 ζ j hζ0 (hm'_in_to_Q false ζ j hF).1 (hm'_in_to_Q true ζ⁻¹ j hT).1
    · exact fun a ζ j hj => hm_cal.2.2.2.1 a ζ j (hm'_in_to_Q a ζ j hj).1
    · intro a ζ j hj
      have hjQ := hm'_in_to_Q a ζ j hj
      rw [hjQ.2, hm'_vel a ζ j hj]; exact hm_cal.2.2.2.2 a ζ j hjQ.1
  · intro a ζ j hj
    have hjQ := hm'_in_to_Q a ζ j hj
    rw [hjQ.2, hm'_vel a ζ j hj]; exact hm_root a ζ j hjQ.1

private theorem slb_restrict_ordinary_object
    (Λ : ℂ) (h : MetricField) (E_q : Point → Matrix Index Index ℂ) (R₀ r ε : ℝ)
    (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
    (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ_q : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ_q : Point → Bool → ℂ → Bool × (Fin 3 → ℂ))
    (lam_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
    (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (U' : Bool → Set (Fin 3 → ℂ)) (O' : Bool → Bool → Set (Fin 3 → ℂ))
    (hSLQ : IsShortLeafQuotient h E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q)
    (hU'_def : U' = fun a => {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2})
    (hO'_def : O' = fun a b => {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b})
    (hU'_open_sub : ∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a)
    (hAtlas' : IsHoloAtlas 3 U' O' φ_q)
    (hE2 : IsE2ShortLeafData h E_q R₀ (r / 2) ε U' O' φ_q H_q Γ_q)
    (κ_q : Bool → ℂ → Bool → ℂ) (β₀ β' : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (hObj : IsOrdinaryObject Λ U_q O_q φ_q ℓ_q lam_q aK_q τ_q β₀ κ_q)
    (hPhys : IsOrdinaryPhysicalScale O_q φ_q ℓ_q lam_q aK_q τ_q h)
    (hβ'_diff : ∀ i j, DifferentiableOn ℂ (β' i j) (O' i j))
    (hβ'_coc : ∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
      β' i l z = β' i j z + lam_q i j z ^ 6 * β' j l (φ_q i j z)) :
    IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q β' κ_q ∧
    IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q) lam_q aK_q τ_q h := by
  have hr_pos : 0 < r := hSLQ.1
  have hAtlasQ : IsHoloAtlas 3 U_q O_q φ_q := hSLQ.2.2.1
  obtain ⟨rH, hr_lt_rH, _, hHSpec⟩ := hSLQ.2.2.2.2.2.2.1
  have hΓSpec := hSLQ.2.2.2.2.2.2.2.1
  have hOvlSpec := hSLQ.2.2.2.2.2.2.2.2.1
  have hℓHol := hSLQ.2.2.2.2.2.2.2.2.2.1
  have hℓHit := hSLQ.2.2.2.2.2.2.2.2.2.2.1
  have hℓEmb := hSLQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hCentralH := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hO_crit := hSLQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hε_pos : 0 < ε := hE2.2.1
  have hε_lt : ε < r / 2 := hE2.2.2.1
  have hH_U' : ∀ a, ∀ x ∈ ball (0 : Point) ε, ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ), H_q a (x, ζ) ∈ U' a :=
    fun a x hx ζ hζ => (hE2.2.2.2.2.2.2.2.2.1 a x hx ζ hζ).1
  have hO'_sub : ∀ a b, O' a b ⊆ O_q a b := fun a b z hz => by rw [hO'_def] at hz; exact hz.1
  let ℓ' := e1QuotientSkyLine H_q
  have hℓ'_same_Q : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ,
      (ℓ' x a ζ).2 ∈ U' (ℓ' x a ζ).1 ∧ AtlasSame O_q φ_q (ℓ_q x a ζ) (ℓ' x a ζ) := by
    intro x hx a ζ
    have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x
      have h2 := mem_ball_zero_iff.mp hx; linarith
    dsimp only [ℓ', e1QuotientSkyLine]
    split_ifs with hle
    · have hζ_lt : ‖ζ‖ < 4 / 3 := by linarith
      have hHit := hℓHit x a ζ hx_l2 hζ_lt
      exact ⟨hH_U' a x hx ζ (mem_ball_zero_iff.mpr hζ_lt), hHit.2.1, hHit.2.2⟩
    · have hgt : 1 < ‖ζ‖ := not_le.mp hle
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
      have hHit := hℓHit x (!a) ζ⁻¹ hx_l2 hinv_lt
      have hp1 : P1Same a ζ (!a) ζ⁻¹ := Or.inr ⟨by cases a <;> decide, hζ0, rfl⟩
      have h1 := ((hℓEmb x hx_l2).1 a ζ (!a) ζ⁻¹).1 hp1
      exact ⟨hH_U' (!a) x hx ζ⁻¹ (mem_ball_zero_iff.mpr hinv_lt),
        slb_atlasSame_trans hAtlasQ h1 ⟨hHit.2.1, hHit.2.2⟩⟩
  have hℓ'_inChart_to_Q : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ j,
      AtlasInChart O' (ℓ' x a ζ) j →
      AtlasInChart O_q (ℓ_q x a ζ) j ∧
      atlasCoord φ_q (ℓ' x a ζ) j = atlasCoord φ_q (ℓ_q x a ζ) j := by
    intro x hx a ζ j hj
    have h1 := slb_atlasSame_inChart hAtlasQ
      (slb_atlasSame_symm hAtlasQ (hℓ'_same_Q x hx a ζ).2) (hO'_sub _ _ hj)
    exact ⟨h1.1, h1.2.symm⟩
  have hℓ'_inChart0_iff : ∀ a ζ j,
      AtlasInChart O' (ℓ' 0 a ζ) j ↔ AtlasInChart O_q (ℓ_q 0 a ζ) j := by
    intro a ζ j
    constructor
    · exact fun hj => (hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ j hj).1
    · intro hjQ
      have hsame0 := (hℓ'_same_Q 0 (mem_ball_self hε_pos) a ζ).2
      have hU'0 := (hℓ'_same_Q 0 (mem_ball_self hε_pos) a ζ).1
      have h1 := (slb_atlasSame_inChart hAtlasQ hsame0 hjQ).1
      change (ℓ' 0 a ζ).2 ∈ O' (ℓ' 0 a ζ).1 j
      rw [hO'_def]
      refine ⟨h1, hU'0, ?_⟩
      set q := ℓ' 0 a ζ
      by_cases hch : q.1 = j
      · subst hch; rw [(hAtlasQ.2.2.1 q.1).2 q.2 ((hU'_open_sub _).2 hU'0)]; exact hU'0
      · have hne : j = !q.1 := slb_bool_ne hch
        subst hne
        have hsec0 : (alphaSection q.1 q.2).1 = 0 := by
          dsimp only [q, ℓ', e1QuotientSkyLine]
          split_ifs with hle
          · rw [(hCentralH a ζ (by rw [mem_ball_zero_iff]; linarith)).1]
            exact slb_alphaSection_zero_fst a ζ
          · have hgt : 1 < ‖ζ‖ := not_le.mp hle
            have hinv_lt : ‖ζ⁻¹‖ < 4 / 3 := by
              rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
            rw [(hCentralH (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)).1]
            exact slb_alphaSection_zero_fst (!a) ζ⁻¹
        have hOvl := (hOvlSpec q.1 q.2 h1).1 0 (mem_ball_self (by linarith))
          (by rw [((hΓSpec q.1).2.1 q.2 ((hU'_open_sub _).2 hU'0)).1, hsec0]; simpa using hr_pos)
        rw [((hΓSpec q.1).2.1 q.2 ((hU'_open_sub _).2 hU'0)).1] at hOvl
        have hφ_eq : φ_q q.1 (!q.1) q.2 = ![0, 0, (alphaSection q.1 q.2).2⁻¹] := by
          rw [← hOvl.2.2]; dsimp only [alphaChartSwap]; rw [hsec0, (hCentralH (!q.1) _ hOvl.2.1).1]
        rw [hU'_def]
        refine ⟨(hAtlasQ.2.1 (!q.1) q.1).2 (hAtlasQ.2.2.2.2.1 q.1 (!q.1) h1), ?_⟩
        rw [hφ_eq, slb_alphaSection_zero_fst]; simpa using half_pos hr_pos
  have hℓ'_hol_loc : ∀ (a : Bool) (x₀ : Point) (ζ₀ : ℂ) (j : Bool),
      x₀ ∈ ball (0 : Point) ε → AtlasInChart O' (ℓ' x₀ a ζ₀) j →
      (∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀),
        y.1 ∈ ball (0 : Point) ε ∧ AtlasInChart O' (ℓ' y.1 a y.2) j ∧
        atlasCoord φ_q (ℓ' y.1 a y.2) j = atlasCoord φ_q (ℓ_q y.1 a y.2) j) ∧
      IsAtlasHolAt O' φ_q (fun y : Point × ℂ => ℓ' y.1 a y.2) (x₀, ζ₀) j := by
    intro a x₀ ζ₀ j hx₀ hj'
    have hx₀_l2 : ‖(WithLp.toLp 2 x₀ : EuclideanSpace ℂ Index)‖ < r := by
      have h1 := slb_l2_le_two_norm x₀
      have h2 := mem_ball_zero_iff.mp hx₀; linarith
    have hjQ := hℓ'_inChart_to_Q x₀ hx₀ a ζ₀ j hj'
    obtain ⟨j₀, hj₀⟩ := hℓHol a (x₀, ζ₀) ⟨hx₀_l2, trivial⟩
    have hℓq_hol_j := slb_isAtlasHolAt_change_chart hAtlasQ hj₀ hjQ.1
    have hcoord_U' : atlasCoord φ_q (ℓ_q x₀ a ζ₀) j ∈ U' j := by
      rw [← hjQ.2]; change (ℓ' x₀ a ζ₀).2 ∈ O' (ℓ' x₀ a ζ₀).1 j at hj'; rw [hO'_def] at hj'; exact hj'.2.2
    have hmem_U' : ∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀), atlasCoord φ_q (ℓ_q y.1 a y.2) j ∈ U' j :=
      hℓq_hol_j.2.continuousAt.eventually ((hU'_open_sub j).1.mem_nhds hcoord_U')
    have hball_ev : ∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀), y.1 ∈ ball (0 : Point) ε :=
      continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hx₀)
    have hev : ∀ᶠ y : Point × ℂ in 𝓝 (x₀, ζ₀),
        y.1 ∈ ball (0 : Point) ε ∧ AtlasInChart O' (ℓ' y.1 a y.2) j ∧
        atlasCoord φ_q (ℓ' y.1 a y.2) j = atlasCoord φ_q (ℓ_q y.1 a y.2) j := by
      filter_upwards [hball_ev, hℓq_hol_j.1, hmem_U'] with y hy_ball hyQ hyU'
      have hsame := (hℓ'_same_Q y.1 hy_ball a y.2).2
      have hU'y := (hℓ'_same_Q y.1 hy_ball a y.2).1
      have htr := slb_atlasSame_inChart hAtlasQ hsame hyQ
      refine ⟨hy_ball, ?_, htr.2⟩
      change (ℓ' y.1 a y.2).2 ∈ O' (ℓ' y.1 a y.2).1 j
      rw [hO'_def]; refine ⟨htr.1, hU'y, ?_⟩
      change atlasCoord φ_q (ℓ' y.1 a y.2) j ∈ U' j
      rw [htr.2]; exact hyU'
    exact ⟨hev, hev.mono fun _ h => h.2.1,
      hℓq_hol_j.2.congr_of_eventuallyEq (hev.mono fun _ h => h.2.2)⟩
  have hℓ'_curveVel_eq : ∀ x ∈ ball (0 : Point) ε, ∀ a ζ j, AtlasInChart O' (ℓ' x a ζ) j →
      curveVel φ_q (ℓ' x) a ζ j = curveVel φ_q (ℓ_q x) a ζ j := by
    intro x hx a ζ j hj
    have hcont : ContinuousAt (fun ζ' : ℂ => (x, ζ')) ζ := continuousAt_const.prodMk continuousAt_id
    have heq : (fun ζ' : ℂ => atlasCoord φ_q (ℓ' x a ζ') j) =ᶠ[𝓝 ζ]
        fun ζ' : ℂ => atlasCoord φ_q (ℓ_q x a ζ') j :=
      (hcont.eventually (hℓ'_hol_loc a x ζ j hx hj).1).mono fun _ h => h.2.2
    exact heq.deriv_eq
  have hℓ'_var_eq : ∀ x ∈ ball (0 : Point) ε, ∀ (v : Point) a ζ j, AtlasInChart O' (ℓ' x a ζ) j →
      deriv (fun s : ℂ => atlasCoord φ_q (ℓ' (x + s • v) a ζ) j) 0 =
        deriv (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j) 0 := by
    intro x hx v a ζ j hj
    have hev := (hℓ'_hol_loc a x ζ j hx hj).1
    have hcont : ContinuousAt (fun s : ℂ => (x + s • v, ζ)) 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
    have h0 : (x + (0 : ℂ) • v, ζ) = (x, ζ) := by simp
    rw [← h0] at hev
    have heq : (fun s : ℂ => atlasCoord φ_q (ℓ' (x + s • v) a ζ) j) =ᶠ[𝓝 0]
        fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j :=
      (hcont.eventually hev).mono fun _ h => h.2.2
    exact heq.deriv_eq
  have hD := hObj.1.1
  obtain ⟨u_mark, hu_mark, hu_root⟩ := hObj.1.2
  obtain ⟨g_lbl, hg_phys, hg_lam⟩ := hObj.2
  have hLam' : IsHoloLineBundle U' O' φ_q lam_q :=
    ⟨fun i j => (hD.2.1.1 i j).mono (hO'_sub i j),
     fun i z hz => hD.2.1.2.1 i z ((hU'_open_sub i).2 hz),
     fun i j l z hij hjl => hD.2.1.2.2 i j l z (hO'_sub _ _ hij) (hO'_sub _ _ hjl)⟩
  have hObj' : IsOrdinaryObject Λ U' O' φ_q ℓ' lam_q aK_q τ_q β' κ_q := by
    refine ⟨⟨⟨hAtlas', hLam',
      ⟨ball (0 : Point) ε, isOpen_ball.mem_nhds (mem_ball_self hε_pos), fun a ⟨x₀, ζ₀⟩ ⟨hx₀, _⟩ => by
        have hj : AtlasInChart O' (ℓ' x₀ a ζ₀) (ℓ' x₀ a ζ₀).1 := by
          change (ℓ' x₀ a ζ₀).2 ∈ O' (ℓ' x₀ a ζ₀).1 (ℓ' x₀ a ζ₀).1
          rw [(hAtlas'.2.2.1 _).1]; exact (hℓ'_same_Q x₀ hx₀ a ζ₀).1
        exact ⟨(ℓ' x₀ a ζ₀).1, (hℓ'_hol_loc a x₀ ζ₀ _ hx₀ hj).2⟩⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, hβ'_diff, hβ'_coc, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨u_mark, ?_, ?_⟩⟩,
      ⟨g_lbl, slb_phys_scale_transfer h E_q R₀ r ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q lam_q aK_q τ_q
        U' O' hSLQ hU'_open_sub (fun a b => by rw [hO'_def]) hAtlas' hε_pos hℓ'_same_Q g_lbl hg_phys,
       hg_lam⟩⟩
    · filter_upwards [hD.2.2.2.1, isOpen_ball.mem_nhds (mem_ball_self hε_pos)] with x hx hx_ball
      rcases hx with ⟨hEmbQ, hInjQ, hSurjQ⟩
      have hx_l2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ Index)‖ < r := by
        have h1 := slb_l2_le_two_norm x
        have h2 := mem_ball_zero_iff.mp hx_ball; linarith
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · intro a ζ a' ζ' hp1
        have hP := hℓ'_same_Q x hx_ball a ζ
        have hQ := hℓ'_same_Q x hx_ball a' ζ'
        have htr := slb_atlasSame_trans hAtlasQ (slb_atlasSame_symm hAtlasQ hP.2)
          (slb_atlasSame_trans hAtlasQ (hEmbQ.1 a ζ a' ζ' hp1) hQ.2)
        exact ⟨by rw [hO'_def]; exact ⟨htr.1, hP.1, by rw [htr.2]; exact hQ.1⟩, htr.2⟩
      · intro a ζ a' ζ' hsame'
        have hP := hℓ'_same_Q x hx_ball a ζ
        have hQ := hℓ'_same_Q x hx_ball a' ζ'
        exact hEmbQ.2.1 a ζ a' ζ' (slb_atlasSame_trans hAtlasQ hP.2
          (slb_atlasSame_trans hAtlasQ ⟨hO'_sub _ _ hsame'.1, hsame'.2⟩
            (slb_atlasSame_symm hAtlasQ hQ.2)))
      · intro a ζ j hj
        rw [hℓ'_curveVel_eq x hx_ball a ζ j hj]
        exact hEmbQ.2.2 a ζ j (hℓ'_inChart_to_Q x hx_ball a ζ j hj).1
      · intro v hv
        refine hInjQ v fun a ζ j hjQ => ?_
        let i := (ℓ' x a ζ).1
        have hi' : AtlasInChart O' (ℓ' x a ζ) i := by
          change (ℓ' x a ζ).2 ∈ O' i i
          rw [(hAtlas'.2.2.1 i).1]; exact (hℓ'_same_Q x hx_ball a ζ).1
        obtain ⟨t, ht⟩ := hv a ζ i hi'
        rw [hℓ'_var_eq x hx_ball v a ζ i hi', hℓ'_curveVel_eq x hx_ball a ζ i hi'] at ht
        have hiQ := (hℓ'_inChart_to_Q x hx_ball a ζ i hi').1
        have htr_ij := slb_atlasInChart_transition hAtlasQ hiQ hjQ
        obtain ⟨j₀, hj₀⟩ := hℓHol a (x, ζ) ⟨hx_l2, trivial⟩
        have hhol_i := slb_isAtlasHolAt_change_chart hAtlasQ hj₀ hiQ
        have hφ_diff : DifferentiableAt ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i) :=
          (hAtlasQ.2.2.2.1 i j).differentiableAt ((hAtlasQ.2.1 i j).1.mem_nhds htr_ij.1)
        have hev_coord : ∀ᶠ y : Point × ℂ in 𝓝 (x, ζ),
            atlasCoord φ_q (ℓ_q y.1 a y.2) j = φ_q i j (atlasCoord φ_q (ℓ_q y.1 a y.2) i) := by
          have hmem := hhol_i.2.continuousAt.eventually ((hAtlasQ.2.1 i j).1.mem_nhds htr_ij.1)
          filter_upwards [hhol_i.1, hmem] with y hyi hyij
          exact (hAtlasQ.2.2.2.2.2.2.1 (ℓ_q y.1 a y.2).1 i j (ℓ_q y.1 a y.2).2 hyi hyij).2.symm
        have hvar_j : deriv (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j) 0 =
            fderiv ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)
              (deriv (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) i) 0) := by
          have hcont : ContinuousAt (fun s : ℂ => (x + s • v, ζ)) 0 :=
            (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).prodMk continuousAt_const
          have h0 : (x + (0 : ℂ) • v, ζ) = (x, ζ) := by simp
          have hev_s : (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) j) =ᶠ[𝓝 0]
              fun s : ℂ => φ_q i j (atlasCoord φ_q (ℓ_q (x + s • v) a ζ) i) := by
            rw [← h0] at hev_coord; exact hcont.eventually hev_coord
          have hpath : DifferentiableAt ℂ (fun s : ℂ => (x + s • v, ζ)) (0 : ℂ) :=
            ((differentiableAt_const x).add
              (differentiableAt_id.smul_const v)).prodMk (differentiableAt_const ζ)
          have hdiff_s : DifferentiableAt ℂ (fun s : ℂ => atlasCoord φ_q (ℓ_q (x + s • v) a ζ) i) 0 :=
            DifferentiableAt.comp
              (g := fun y : Point × ℂ => atlasCoord φ_q (ℓ_q y.1 a y.2) i)
              (0 : ℂ) (h0 ▸ hhol_i.2) hpath
          rw [hev_s.deriv_eq]
          have hφ0 : HasFDerivAt (φ_q i j) (fderiv ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i))
              (atlasCoord φ_q (ℓ_q (x + (0 : ℂ) • v) a ζ) i) := by
            simpa using hφ_diff.hasFDerivAt
          exact (hφ0.comp_hasDerivAt 0 hdiff_s.hasDerivAt).deriv
        have hvel_j : curveVel φ_q (ℓ_q x) a ζ j =
            fderiv ℂ (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i) (curveVel φ_q (ℓ_q x) a ζ i) := by
          have hcont : ContinuousAt (fun ζ' : ℂ => (x, ζ')) ζ :=
            continuousAt_const.prodMk continuousAt_id
          have hev_z : (fun ζ' : ℂ => atlasCoord φ_q (ℓ_q x a ζ') j) =ᶠ[𝓝 ζ]
              fun ζ' : ℂ => φ_q i j (atlasCoord φ_q (ℓ_q x a ζ') i) := hcont.eventually hev_coord
          have hdiff_z : DifferentiableAt ℂ (fun ζ' : ℂ => atlasCoord φ_q (ℓ_q x a ζ') i) ζ :=
            hhol_i.2.comp ζ ((differentiableAt_const x).prodMk differentiableAt_id)
          unfold curveVel
          rw [hev_z.deriv_eq]
          exact (hφ_diff.hasFDerivAt.comp_hasDerivAt ζ hdiff_z.hasDerivAt).deriv
        exact ⟨t, by rw [hvar_j, hvel_j, ht, map_smul]⟩
      · intro u hu
        let u_ext : Bool → ℂ → Bool → (Fin 3 → ℂ) := fun a ζ j =>
          (transJac (φ_q (ℓ' x a ζ).1 j) (ℓ' x a ζ).2).mulVec (u a ζ (ℓ' x a ζ).1)
        have htransJac_mul : ∀ i j k (y : Fin 3 → ℂ), y ∈ O_q i j → φ_q i j y ∈ O_q j k →
            transJac (φ_q j k) (φ_q i j y) * transJac (φ_q i j) y = transJac (φ_q i k) y := by
          intro i j k y hij hjk
          have hφ1 : DifferentiableAt ℂ (φ_q i j) y :=
            (hAtlasQ.2.2.2.1 i j).differentiableAt ((hAtlasQ.2.1 i j).1.mem_nhds hij)
          have hφ2 : DifferentiableAt ℂ (φ_q j k) (φ_q i j y) :=
            (hAtlasQ.2.2.2.1 j k).differentiableAt ((hAtlasQ.2.1 j k).1.mem_nhds hjk)
          have hev : (φ_q j k ∘ φ_q i j) =ᶠ[𝓝 y] φ_q i k := by
            filter_upwards [(hAtlasQ.2.1 i j).1.mem_nhds hij,
              hφ1.continuousAt.eventually ((hAtlasQ.2.1 j k).1.mem_nhds hjk)] with w hw1 hw2
            exact (hAtlasQ.2.2.2.2.2.2.1 i j k w hw1 hw2).2
          have hfd := (hφ2.hasFDerivAt.comp y hφ1.hasFDerivAt).fderiv
          rw [hev.fderiv_eq] at hfd
          unfold transJac; rw [← LinearMap.toMatrix'_comp]; congr 1
          refine LinearMap.ext fun v => ?_
          simpa using congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L v) hfd.symm
        have hu_ext_eq : ∀ a ζ j, AtlasInChart O' (ℓ' x a ζ) j → u_ext a ζ j = u a ζ j := by
          intro a ζ j hj
          have hi : AtlasInChart O' (ℓ' x a ζ) (ℓ' x a ζ).1 := by
            change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 (ℓ' x a ζ).1
            rw [(hAtlas'.2.2.1 _).1]; exact (hℓ'_same_Q x hx_ball a ζ).1
          have hcoord : atlasCoord φ_q (ℓ' x a ζ) (ℓ' x a ζ).1 = (ℓ' x a ζ).2 :=
            (hAtlas'.2.2.1 _).2 _ (hℓ'_same_Q x hx_ball a ζ).1
          have h1 := hu.2.1 a ζ (ℓ' x a ζ).1 j hi hj
          rw [hcoord] at h1; exact h1.symm
        have hu_ext_trans : ∀ a ζ i j, AtlasInChart O_q (ℓ_q x a ζ) i →
            AtlasInChart O_q (ℓ_q x a ζ) j →
            u_ext a ζ j = (transJac (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)).mulVec (u_ext a ζ i) := by
          intro a ζ i j hiQ hjQ
          have hsame := (hℓ'_same_Q x hx_ball a ζ).2
          have hi := slb_atlasSame_inChart hAtlasQ hsame hiQ
          have hj := slb_atlasSame_inChart hAtlasQ hsame hjQ
          have hij := slb_atlasInChart_transition hAtlasQ hi.1 hj.1
          dsimp only [u_ext]
          rw [Matrix.mulVec_mulVec, ← hi.2]
          change _ = (transJac (φ_q i j) (φ_q (ℓ' x a ζ).1 i (ℓ' x a ζ).2) *
            transJac (φ_q (ℓ' x a ζ).1 i) (ℓ' x a ζ).2).mulVec (u a ζ (ℓ' x a ζ).1)
          rw [htransJac_mul (ℓ' x a ζ).1 i j (ℓ' x a ζ).2 hi.1 hij.1]
        have hu_ext_sec : IsCurveVecSection O_q φ_q (fun i j => transJac (φ_q i j)) (ℓ_q x) 0 u_ext := by
          refine ⟨?_, hu_ext_trans, ?_⟩
          · intro a j ζ₀ hζ₀
            have hchoose : ∃ i : Bool, (∀ᶠ ζ in 𝓝 ζ₀, AtlasInChart O' (ℓ' x a ζ) i) ∧
                AtlasInChart O_q (ℓ_q x a ζ₀) i := by
              by_cases hle : ‖ζ₀‖ ≤ 1
              · refine ⟨a, ?_, (hℓHit x a ζ₀ hx_l2 (by linarith)).2.1⟩
                filter_upwards [isOpen_ball.mem_nhds (show ζ₀ ∈ ball (0 : ℂ) (4 / 3 : ℝ) by
                  rw [mem_ball_zero_iff]; linarith)] with ζ hζ
                have hH := hH_U' a x hx_ball ζ hζ
                by_cases h1 : ‖ζ‖ ≤ 1
                · change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 a
                  dsimp only [ℓ', e1QuotientSkyLine]; simp only [h1, ↓reduceIte]
                  rw [(hAtlas'.2.2.1 a).1]; exact hH
                · have hgt : 1 < ‖ζ‖ := not_le.mp h1
                  have hhi : ‖ζ‖ < 4 / 3 := mem_ball_zero_iff.mp hζ
                  have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
                  have hζinv : ‖ζ⁻¹‖ < 4 / 3 := by
                    rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
                  have hT := hH_U' (!a) x hx_ball ζ⁻¹ (mem_ball_zero_iff.mpr hζinv)
                  have hcrit := hO_crit (!a) (x, ζ⁻¹) hx_l2
                    (by rw [mem_ball_zero_iff]; linarith) (inv_ne_zero hζ0)
                    (by rw [inv_inv, mem_ball_zero_iff]; linarith) ((hU'_open_sub _).2 hT)
                    (by simp only [Bool.not_not, alphaChartSwap, inv_inv]; exact (hU'_open_sub _).2 hH)
                  simp only [Bool.not_not, alphaChartSwap, inv_inv] at hcrit
                  change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 a
                  dsimp only [ℓ', e1QuotientSkyLine]; simp only [h1, ↓reduceIte]
                  rw [hO'_def]
                  exact ⟨hcrit.1, hT, by rw [hcrit.2]; exact hH⟩
              · have hgt : 1 < ‖ζ₀‖ := not_le.mp hle
                have hζ₀0 : ζ₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
                have hinv0 : ‖ζ₀⁻¹‖ < 4 / 3 := by
                  rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hgt]
                refine ⟨!a, ?_, ?_⟩
                · filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Ioi.mem_nhds hgt)] with ζ hζ
                  have hinv : ‖ζ⁻¹‖ < 4 / 3 := by
                    rw [norm_inv]; linarith [(inv_lt_one₀ (by linarith)).2 hζ]
                  change (ℓ' x a ζ).2 ∈ O' (ℓ' x a ζ).1 (!a)
                  dsimp only [ℓ', e1QuotientSkyLine]; simp only [not_le.mpr hζ, ↓reduceIte]
                  rw [(hAtlas'.2.2.1 (!a)).1]
                  exact hH_U' (!a) x hx_ball ζ⁻¹ (mem_ball_zero_iff.mpr hinv)
                · have hHit := hℓHit x (!a) ζ₀⁻¹ hx_l2 hinv0
                  have h1 := ((hℓEmb x hx_l2).1 a ζ₀ (!a) ζ₀⁻¹).1
                    (Or.inr ⟨by cases a <;> decide, hζ₀0, rfl⟩)
                  exact (slb_atlasSame_inChart hAtlasQ (slb_atlasSame_symm hAtlasQ h1) hHit.2.1).1
            obtain ⟨i, hi_ev, hiQ0⟩ := hchoose
            obtain ⟨j₁, hj₁⟩ := hℓHol a (x, ζ₀) ⟨hx_l2, trivial⟩
            have hhol_i := slb_isAtlasHolAt_change_chart hAtlasQ hj₁ hiQ0
            have hhol_j := slb_isAtlasHolAt_change_chart hAtlasQ hj₁ hζ₀
            have htr_ij := slb_atlasInChart_transition hAtlasQ hiQ0 hζ₀
            have hev_eq : (fun ζ => u_ext a ζ j) =ᶠ[𝓝 ζ₀]
                fun ζ => (transJac (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)).mulVec (u a ζ i) := by
              have hcont : ContinuousAt (fun ζ : ℂ => (x, ζ)) ζ₀ :=
                continuousAt_const.prodMk continuousAt_id
              filter_upwards [hi_ev, hcont.eventually hhol_i.1, hcont.eventually hhol_j.1] with ζ hζi' hζiQ hζjQ
              rw [hu_ext_trans a ζ i j hζiQ hζjQ, hu_ext_eq a ζ i hζi']
            have hu_diff : DifferentiableAt ℂ (fun ζ => u a ζ i) ζ₀ :=
              (hu.1 a i).differentiableAt hi_ev
            have hcoord_diff : DifferentiableAt ℂ (fun ζ => atlasCoord φ_q (ℓ_q x a ζ) i) ζ₀ :=
              hhol_i.2.comp ζ₀ ((differentiableAt_const x).prodMk differentiableAt_id)
            have hφ_c2 : ContDiffAt ℂ 2 (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ₀) i) := by
              set y₀ := atlasCoord φ_q (ℓ_q x a ζ₀) i
              by_cases hij : i = j
              · subst hij
                have hev : φ_q i i =ᶠ[𝓝 y₀] id :=
                  Filter.eventuallyEq_of_mem ((hAtlasQ.1 i).mem_nhds ((hAtlasQ.2.1 i i).2 htr_ij.1))
                    (fun w hw => (hAtlasQ.2.2.1 i).2 w hw)
                exact contDiffAt_id.congr_of_eventuallyEq hev
              · have hne : j = !i := slb_bool_ne hij
                subst hne
                obtain ⟨p, hp1_l2, hp2_2, hp2_ne, hp2_inv, hpH, _⟩ := (hOvlSpec i y₀ htr_ij.1).2
                let lam := alphaFree i p.1
                have hlam_2r : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
                  rw [mem_ball_zero_iff]
                  have h1 := slb_alphaFree_norm_le i p.1
                  have h2 := slb_norm_le_l2 p.1; linarith
                have hΓy₀ : Γ_q i lam y₀ = p := by
                  rw [← hpH]; exact (hHSpec i).2.2.2.1 p hp1_l2 hp2_2
                have hy₀U : y₀ ∈ U_q i := (hAtlasQ.2.1 i (!i)).2 htr_ij.1
                have hΓ_c2 : ContDiffAt ℂ 2 (fun z' => Γ_q i lam z') y₀ :=
                  (((hΓSpec i).1 (lam, y₀) ⟨hlam_2r, hy₀U⟩).contDiffAt.of_le (by norm_cast)).comp
                    y₀ (contDiffAt_const.prodMk contDiffAt_id)
                have hSwap_c2 : ContDiffAt ℂ 2 (fun z' => alphaChartSwap (Γ_q i lam z')) y₀ :=
                  (contDiffAt_fst.comp y₀ hΓ_c2).prodMk
                    ((contDiffAt_snd.comp y₀ hΓ_c2).inv (by
                      change (Γ_q i lam y₀).2 ≠ 0; rw [hΓy₀]; exact hp2_ne))
                have hp1_rH : p.1 ∈ ball (0 : Point) rH := by
                  rw [mem_ball_zero_iff]
                  have h2 := slb_norm_le_l2 p.1; linarith
                have hH_c2 : ContDiffAt ℂ 2 (H_q (!i)) (alphaChartSwap (Γ_q i lam y₀)) := by
                  rw [hΓy₀]
                  exact ((hHSpec (!i)).1 (alphaChartSwap p) ⟨hp1_rH, hp2_inv⟩).contDiffAt.of_le
                    (by norm_cast)
                have hcomp_c2 : ContDiffAt ℂ 2
                    (fun z' => H_q (!i) (alphaChartSwap (Γ_q i lam z'))) y₀ :=
                  hH_c2.comp y₀ hSwap_c2
                have hcont_l2 : ContinuousAt
                    (fun z' => ‖(WithLp.toLp 2 (Γ_q i lam z').1 : EuclideanSpace ℂ Index)‖) y₀ :=
                  (((PiLp.continuous_toLp (p := 2) (β := fun _ : Index => ℂ)).continuousAt.comp
                    (continuous_fst.continuousAt.comp hΓ_c2.continuousAt)).norm)
                have hev_l2 : ∀ᶠ z' in 𝓝 y₀,
                    ‖(WithLp.toLp 2 (Γ_q i lam z').1 : EuclideanSpace ℂ Index)‖ < r :=
                  hcont_l2.eventually (isOpen_Iio.mem_nhds (by
                    change ‖(WithLp.toLp 2 (Γ_q i lam y₀).1 : EuclideanSpace ℂ Index)‖ < r
                    rw [hΓy₀]; exact hp1_l2))
                have hev_φ : φ_q i (!i) =ᶠ[𝓝 y₀] fun z' => H_q (!i) (alphaChartSwap (Γ_q i lam z')) := by
                  filter_upwards [(hAtlasQ.2.1 i (!i)).1.mem_nhds htr_ij.1, hev_l2] with z' hz' hl2
                  exact ((hOvlSpec i z' hz').1 lam hlam_2r hl2).2.2.symm
                exact hcomp_c2.congr_of_eventuallyEq hev_φ
            have hφ_fd_diff : DifferentiableAt ℂ (fderiv ℂ (φ_q i j)) (atlasCoord φ_q (ℓ_q x a ζ₀) i) :=
              (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
            have hjac_diff : ∀ r c : Fin 3, DifferentiableAt ℂ
                (fun y => transJac (φ_q i j) y r c) (atlasCoord φ_q (ℓ_q x a ζ₀) i) := by
              intro r c
              let L : ((Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) →L[ℂ] ℂ :=
                (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) r).comp
                  (ContinuousLinearMap.apply ℂ (Fin 3 → ℂ) (Pi.single c (1 : ℂ)))
              have h1 : (fun y => transJac (φ_q i j) y r c) = fun y => L (fderiv ℂ (φ_q i j) y) := by
                funext y; simp [L, transJac, LinearMap.toMatrix'_apply]
              rw [h1]
              exact L.differentiableAt.comp (atlasCoord φ_q (ℓ_q x a ζ₀) i) hφ_fd_diff
            have hrhs_diff : DifferentiableAt ℂ
                (fun ζ => (transJac (φ_q i j) (atlasCoord φ_q (ℓ_q x a ζ) i)).mulVec (u a ζ i)) ζ₀ := by
              rw [differentiableAt_pi]
              intro r; simp only [Matrix.mulVec, dotProduct]
              exact DifferentiableAt.fun_sum fun c _ =>
                ((hjac_diff r c).comp ζ₀ hcoord_diff).mul (differentiableAt_pi.mp hu_diff c)
            exact (hrhs_diff.congr_of_eventuallyEq hev_eq).differentiableWithinAt
          · intro ζ j hζ0 hF hT
            simp only [zpow_zero, one_smul]
            have hchoose_k : ∃ k : Bool, AtlasInChart O' (ℓ' x false ζ) k ∧
                AtlasInChart O' (ℓ' x true ζ⁻¹) k := by
              by_cases hlt : ‖ζ‖ < 1
              · have hgt : 1 < ‖ζ⁻¹‖ := by
                  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hζ0)).mpr hlt
                refine ⟨false, ?_, ?_⟩
                · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_lt hlt, ↓reduceIte]
                  change H_q false (x, ζ) ∈ O' false false
                  rw [(hAtlas'.2.2.1 false).1]
                  exact hH_U' false x hx_ball ζ (by rw [mem_ball_zero_iff]; linarith)
                · dsimp only [ℓ', e1QuotientSkyLine]; simp only [not_le.mpr hgt, ↓reduceIte, inv_inv]
                  change H_q false (x, ζ) ∈ O' false false
                  rw [(hAtlas'.2.2.1 false).1]
                  exact hH_U' false x hx_ball ζ (by rw [mem_ball_zero_iff]; linarith)
              · by_cases hgt : 1 < ‖ζ‖
                · have hlt' : ‖ζ⁻¹‖ < 1 := by
                    rw [norm_inv]; exact (inv_lt_one₀ (by linarith)).2 hgt
                  refine ⟨true, ?_, ?_⟩
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [not_le.mpr hgt, ↓reduceIte]
                    change H_q true (x, ζ⁻¹) ∈ O' true true
                    rw [(hAtlas'.2.2.1 true).1]
                    exact hH_U' true x hx_ball ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_lt hlt', ↓reduceIte]
                    change H_q true (x, ζ⁻¹) ∈ O' true true
                    rw [(hAtlas'.2.2.1 true).1]
                    exact hH_U' true x hx_ball ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
                · have heq1 : ‖ζ‖ = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
                  have hinv1 : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, heq1, inv_one]
                  refine ⟨true, ?_, ?_⟩
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_eq heq1, ↓reduceIte]
                    exact (hE2.2.2.2.2.2.2.2.1 x hx_ball ζ (by linarith) (by linarith)).1
                  · dsimp only [ℓ', e1QuotientSkyLine]; simp only [le_of_eq hinv1, ↓reduceIte]
                    change H_q true (x, ζ⁻¹) ∈ O' true true
                    rw [(hAtlas'.2.2.1 true).1]
                    exact hH_U' true x hx_ball ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
            obtain ⟨k, hkF, hkT⟩ := hchoose_k
            have hkFQ := hℓ'_inChart_to_Q x hx_ball false ζ k hkF
            have hkTQ := hℓ'_inChart_to_Q x hx_ball true ζ⁻¹ k hkT
            have hsameFT := hEmbQ.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
            have hcoord_eq := (slb_atlasSame_inChart hAtlasQ hsameFT hkFQ.1).2.symm
            rw [hu_ext_trans false ζ k j hkFQ.1 hF, hu_ext_trans true ζ⁻¹ k j hkTQ.1 hT,
              hu_ext_eq false ζ k hkF, hu_ext_eq true ζ⁻¹ k hkT, hcoord_eq]
            have hu_eq := hu.2.2 ζ k hζ0 hkF hkT
            simp only [zpow_zero, one_smul] at hu_eq
            rw [hu_eq]
        obtain ⟨v, hv⟩ := hSurjQ u_ext hu_ext_sec
        refine ⟨v, fun a ζ j hj => ?_⟩
        rw [← hu_ext_eq a ζ j hj, hℓ'_var_eq x hx_ball v a ζ j hj, hℓ'_curveVel_eq x hx_ball a ζ j hj]
        exact hv a ζ j (hℓ'_inChart_to_Q x hx_ball a ζ j hj).1
    · obtain ⟨u₁, u₂, hu₁, hu₂, hlin⟩ := hD.2.2.2.2.1
      refine ⟨u₁, u₂, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact fun a j => (hu₁.1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
      · intro a ζ i j hi hj
        have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
        rw [hiQ.2]; exact hu₁.2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
      · exact fun ζ j hζ0 hF hT =>
          hu₁.2.2 ζ j hζ0 ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
      · exact fun a j => (hu₂.1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
      · intro a ζ i j hi hj
        have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
        rw [hiQ.2]; exact hu₂.2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
      · exact fun ζ j hζ0 hF hT =>
          hu₂.2.2 ζ j hζ0 ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
      · intro a ζ j hj
        rw [hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
        exact hlin a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
    · exact fun i => ⟨(hD.2.2.2.2.2.1 i).1.mono (hU'_open_sub i).2,
        fun y hy => (hD.2.2.2.2.2.1 i).2 y ((hU'_open_sub i).2 hy)⟩
    · exact fun i j y hy => hD.2.2.2.2.2.2.1 i j y (hO'_sub i j hy)
    · exact fun i => (hD.2.2.2.2.2.2.2.1 i).mono (hU'_open_sub i).2
    · exact fun i j y hy w => hD.2.2.2.2.2.2.2.2.1 i j y (hO'_sub i j hy) w
    · exact fun a j => (hD.2.2.2.2.2.2.2.2.2.2.2.1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
    · intro a ζ i j hi hj
      have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
      rw [hiQ.2]; exact hD.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
    · exact fun ζ j hζ0 hF hT => hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ζ j hζ0
        ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
    · exact fun a ζ j hj => hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
    · intro a ζ j hj
      have hjQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ j hj
      rw [hjQ.2, hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
      exact hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a ζ j hjQ.1
    · refine ⟨fun A => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact fun a j => ((hu_mark.1 A).1 a j).mono fun ζ hζ => (hℓ'_inChart0_iff a ζ j).1 hζ
      · intro a ζ i j hi hj
        have hiQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ i hi
        rw [hiQ.2]; exact (hu_mark.1 A).2.1 a ζ i j hiQ.1 ((hℓ'_inChart0_iff a ζ j).1 hj)
      · exact fun ζ j hζ0 hF hT => (hu_mark.1 A).2.2 ζ j hζ0
          ((hℓ'_inChart0_iff false ζ j).1 hF) ((hℓ'_inChart0_iff true ζ⁻¹ j).1 hT)
      · intro a ζ j hj
        rw [hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
        exact hu_mark.2.1 a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
      · intro v a ζ j hj
        have hvar := hℓ'_var_eq 0 (mem_ball_self hε_pos) v a ζ j hj
        simp only [zero_add] at hvar
        rw [hvar, hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
        exact hu_mark.2.2 v a ζ j ((hℓ'_inChart0_iff a ζ j).1 hj)
    · intro a ζ j hj
      have hjQ := hℓ'_inChart_to_Q 0 (mem_ball_self hε_pos) a ζ j hj
      rw [hjQ.2, hℓ'_curveVel_eq 0 (mem_ball_self hε_pos) a ζ j hj]
      exact hu_root a ζ j hjQ.1
  exact ⟨hObj',
    slb_phys_scale_transfer h E_q R₀ r ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q lam_q aK_q τ_q
      U' O' hSLQ hU'_open_sub (fun a b => by rw [hO'_def]) hAtlas' hε_pos hℓ'_same_Q h hPhys⟩

private theorem reg_atlasInChart_mem_O {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) = p.2 := hAtlas.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by rw [h2]; exact hj
  exact (hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h3).1

private theorem reg_isLineCentralCalibration_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {σ : Bool → ℂ → ι × (Fin 3 → ℂ)} {k : Bool → ℂ → ι → ℂ}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hk : IsLineCentralCalibration O φ lam₁ τ σ k) :
    IsLineCentralCalibration O φ lam₂ τ σ k :=
  ⟨hk.1, fun a ζ i j hi hj => by
    rw [← hlam i j _ (reg_atlasInChart_mem_O hAtlas hi hj)]
    exact hk.2.1 a ζ i j hi hj,
    hk.2.2⟩

private theorem reg_isOrdinaryPhysicalScale_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {h : MetricField}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hPhys : IsOrdinaryPhysicalScale O φ ℓ lam₁ aK τ h) :
    IsOrdinaryPhysicalScale O φ ℓ lam₂ aK τ h := by
  refine ⟨hPhys.1, hPhys.2.mono fun x hx => ?_⟩
  obtain ⟨Ex, m, k, u, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  exact ⟨Ex, m, k, u, h1, h2, h3, h4, h5,
    reg_isLineCentralCalibration_lam_congr hAtlas hlam h6, h7⟩

private theorem reg_isOrdinaryObject_lam_congr {ι : Type} {Λ : ℂ}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hObj : IsOrdinaryObject Λ U O φ ℓ lam₁ aK τ β κ) :
    IsOrdinaryObject Λ U O φ ℓ lam₂ aK τ β κ := by
  have hAtlas : IsHoloAtlas 3 U O φ := hObj.1.1.1
  have hL1 : IsHoloLineBundle U O φ lam₁ := hObj.1.1.2.1
  have hL2 : IsHoloLineBundle U O φ lam₂ := by
    refine ⟨fun i j => (hL1.1 i j).congr (fun z hz => (hlam i j z hz).symm),
      fun i z hz => ?_, fun i j l z hij hjl => ?_⟩
    · have hzO : z ∈ O i i := by rw [(hAtlas.2.2.1 i).1]; exact hz
      rw [← hlam i i z hzO]; exact hL1.2.1 i z hz
    · have hil : z ∈ O i l := (hAtlas.2.2.2.2.2.2.1 i j l z hij hjl).1
      rw [← hlam i j z hij, ← hlam j l _ hjl, ← hlam i l z hil]
      exact hL1.2.2 i j l z hij hjl
  have hP := hObj.1.1
  refine ⟨⟨⟨hAtlas, hL2, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1,
    fun i j y hy => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.1 i j y hy,
    hP.2.2.2.2.2.2.2.1,
    fun i j y hy w => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.2.2.1 i j y hy w,
    hP.2.2.2.2.2.2.2.2.2.1,
    fun i j l y hij hjl => by rw [← hlam i j y hij]; exact hP.2.2.2.2.2.2.2.2.2.2.1 i j l y hij hjl,
    hP.2.2.2.2.2.2.2.2.2.2.2.1,
    fun a ζ i j hi hj => by
      rw [← hlam i j _ (reg_atlasInChart_mem_O hAtlas hi hj)]
      exact hP.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i j hi hj,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, hObj.1.2⟩, ?_⟩
  obtain ⟨g, hgPhys, hgΛ⟩ := hObj.2
  exact ⟨g, reg_isOrdinaryPhysicalScale_lam_congr hAtlas hlam hgPhys, hgΛ⟩


/-- Pass the Kodaira isomorphism, marked section data and scale through
restriction, then replace transitions using their equality on the overlaps. -/
theorem S_7_2_inner_ordinary_restriction_v1_v1 : T_7_2_inner_ordinary_restriction_v1 := by
  intro Λ h E_q R₀ r ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q lam_q aK_q τ_q κ_q β₀ β'
    hSLQ hObj hPhys
  let U' : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z ∈ U_q a | ‖(WithLp.toLp 2 (alphaSection a z).1 : EuclideanSpace ℂ Index)‖ < r / 2}
  let O' : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    {z ∈ O_q a b | z ∈ U' a ∧ φ_q a b z ∈ U' b}
  intro _ _ hE2 hLam hDiff hCoc
  have hAtlas' : IsHoloAtlas 3 U' O' φ_q := hE2.2.2.2.2.1
  have hSub : ∀ a, IsOpen (U' a) ∧ U' a ⊆ U_q a :=
    fun a => ⟨hAtlas'.1 a, fun _ hz => hz.1⟩
  have hRes := slb_restrict_ordinary_object Λ h E_q R₀ r ε U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q
    lam_q aK_q τ_q U' O' hSLQ rfl rfl hSub hAtlas' hE2 κ_q β₀ β' hObj hPhys hDiff hCoc
  exact ⟨reg_isOrdinaryObject_lam_congr hLam hRes.1,
    reg_isOrdinaryPhysicalScale_lam_congr hAtlas' hLam hRes.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
