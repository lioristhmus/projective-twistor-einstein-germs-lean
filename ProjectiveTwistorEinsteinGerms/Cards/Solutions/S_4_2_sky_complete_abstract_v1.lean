module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_complete_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology Matrix

/-- `AtlasSame` preserves membership in a chart. -/
theorem S_4_2_sky_complete_abstract_v1.inChart_same {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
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
theorem S_4_2_sky_complete_abstract_v1.isOpen_inChart {ι : Type} {U : ι → Set (Fin 5 → ℂ)}
    {O : ι → ι → Set (Fin 5 → ℂ)} {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)}
    (hA : IsHoloAtlas 5 U O φ) (σ : ℂ × ℂ → ι × (Fin 5 → ℂ))
    (hσ : ∀ z, ∃ j, IsAtlasHolAt O φ σ z j) (i : ι) :
    IsOpen {z | AtlasInChart O (σ z) i} := by
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  obtain ⟨j, hev, hd⟩ := hσ z₀
  have hj0 : AtlasInChart O (σ z₀) j := hev.self_of_nhds
  have hmem : atlasCoord φ (σ z₀) j ∈ O j i :=
    S_4_2_sky_complete_abstract_v1.inChart_same hA hz₀ (p := σ z₀)
      (q := (j, atlasCoord φ (σ z₀) j)) ⟨hj0, rfl⟩
  have hopen : IsOpen (O j i) := (hA.2.1 j i).1
  have hev2 : (fun z => atlasCoord φ (σ z) j) ⁻¹' O j i ∈ 𝓝 z₀ :=
    hd.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  filter_upwards [hev, hev2] with z h1 h2
  exact (hA.2.2.2.2.2.2.1 (σ z).1 j i (σ z).2 h1 h2).1

/-- The ratio of two sections of the same line bundle does not depend on the chart. -/
theorem S_4_2_sky_complete_abstract_v1.ratio {ι : Type} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} {c : ι → ι → (Fin 5 → ℂ) → ℂ}
    {σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {k l k' l' : ℤ}
    {s t : Bool → Bool → ℂ × ℂ → ι → ℂ}
    (hs : IsSkyLineSection O φ c σ k l s) (ht : IsSkyLineSection O φ c σ k' l' t)
    (hnz : SkyNowhereZero O σ t) (a b : Bool) (z : ℂ × ℂ) (i j : ι)
    (hi : AtlasInChart O (σ a b z) i) (hj : AtlasInChart O (σ a b z) j) :
    s a b z j / t a b z j = s a b z i / t a b z i := by
  have hsj := hs.2.1 a b z i j hi hj
  have htj := ht.2.1 a b z i j hi hj
  have hl : c i j (atlasCoord φ (σ a b z) i) ≠ 0 := by
    intro h
    apply hnz a b z j hj
    rw [htj, h, zero_mul]
  rw [hsj, htj, mul_div_mul_left _ _ hl]

/-- The pairing of `λ ⊗ π` with a vector, in the four product charts. -/
theorem S_4_2_sky_complete_abstract_v1.pair_eval (α β γ δ : ℂ) (w : Point)
    (hw : w = fun q : Index => if q = (0, 0) then δ else if q = (1, 0) then -γ
      else if q = (0, 1) then -β else α) (p : ℂ × ℂ) :
    metricPair metric (nullDir (false, false) p) w = α + β * p.1 + γ * p.2 + δ * (p.1 * p.2) ∧
    metricPair metric (nullDir (true, false) p) w = β + α * p.1 + δ * p.2 + γ * (p.1 * p.2) ∧
    metricPair metric (nullDir (false, true) p) w = γ + δ * p.1 + α * p.2 + β * (p.1 * p.2) ∧
    metricPair metric (nullDir (true, true) p) w = δ + γ * p.1 + β * p.2 + α * (p.1 * p.2) := by
  subst hw
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [metricPair, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, metric,
      epsilonLower, nullDir, p1Spinor, p1Hat]
    ring

/-- `G(A n, v) = n · (Aᵀ G v)`. -/
theorem S_4_2_sky_complete_abstract_v1.pair_transpose (G A : Matrix Index Index ℂ)
    (n v : Point) : metricPair G (A.mulVec n) v = dotProduct n (Aᵀ.mulVec (G.mulVec v)) := by
  unfold metricPair
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem S_4_2_sky_complete_abstract_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- A vector orthogonal to `λ ⊗ π` (chart `(false, false)`) for all `z` is zero. -/
theorem S_4_2_sky_complete_abstract_v1.dot_null_zero (y : Point)
    (h : ∀ z : ℂ × ℂ, dotProduct (nullDir (false, false) z) y = 0) : y = 0 := by
  have hz : ∀ z₁ z₂ : ℂ,
      y (0, 0) + z₁ * y (1, 0) + z₂ * y (0, 1) + z₁ * z₂ * y (1, 1) = 0 := by
    intro z₁ z₂
    have := h (z₁, z₂)
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, nullDir, p1Spinor, p1Hat] at this
    linear_combination this
  have e00 : y (0, 0) = 0 := by linear_combination hz 0 0
  have e10 : y (1, 0) = 0 := by linear_combination hz 1 0 - hz 0 0
  have e01 : y (0, 1) = 0 := by linear_combination hz 0 1 - hz 0 0
  have e11 : y (1, 1) = 0 := by linear_combination hz 1 1 - hz 1 0 - hz 0 1 + hz 0 0
  funext q
  obtain ⟨q₁, q₂⟩ := q
  fin_cases q₁ <;> fin_cases q₂ <;> simp [e00, e10, e01, e11]

theorem S_4_2_sky_complete_abstract_v1 (hO11 : T_p1p1_section_O11) :
    T_4_2_sky_complete_abstract := by
  unfold T_4_2_sky_complete_abstract
  intro ι U O φ α c Q x G A t hA hU hhol hcomp ht hnz hframe hkod
  have hOii : ∀ i, O i i = U i := fun i => (hA.2.2.1 i).1
  have hown : ∀ a b z, AtlasInChart O (Q x a b z) (Q x a b z).1 := by
    intro a b z
    show (Q x a b z).2 ∈ O (Q x a b z).1 (Q x a b z).1
    rw [hOii]
    exact hU a b z
  have hopen : ∀ a b i, IsOpen {z | AtlasInChart O (Q x a b z) i} := fun a b i =>
    S_4_2_sky_complete_abstract_v1.isOpen_inChart hA (Q x a b) (hhol a b) i
  have hdetM : (metric : Matrix Index Index ℂ).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  refine ⟨?_, ?_⟩
  · -- injectivity
    intro v hv
    have hpair : ∀ z : ℂ × ℂ, metricPair G (A.mulVec (nullDir (false, false) z)) v = 0 := by
      intro z
      have h1 := hv false false z _ (hown false false z)
      rw [hkod v false false z _ (hown false false z)] at h1
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (hnz false false z _ (hown false false z))
      · exact h
    have hy := S_4_2_sky_complete_abstract_v1.dot_null_zero (Aᵀ.mulVec (G.mulVec v))
      (fun z => by rw [← S_4_2_sky_complete_abstract_v1.pair_transpose]; exact hpair z)
    rw [Matrix.mulVec_mulVec] at hy
    have hdet : (Aᵀ * G).det ≠ 0 := by
      intro h0
      apply hdetM
      rw [← hframe, Matrix.det_mul, h0, zero_mul]
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hy
  · -- surjectivity
    intro s hs
    let u : Bool → Bool → ℂ × ℂ → ℂ := fun a b z =>
      s a b z (Q x a b z).1 / t a b z (Q x a b z).1
    have hu : ∀ a b z j, AtlasInChart O (Q x a b z) j → u a b z = s a b z j / t a b z j :=
      fun a b z j hj => (S_4_2_sky_complete_abstract_v1.ratio hs ht hnz a b z _ j
        (hown a b z) hj).symm
    have hdiff : ∀ a b : Bool, Differentiable ℂ (u a b) := by
      intro a b z₀
      set i := (Q x a b z₀).1
      have hN : {z | AtlasInChart O (Q x a b z) i} ∈ 𝓝 z₀ :=
        (hopen a b i).mem_nhds (hown a b z₀)
      have hsd : DifferentiableAt ℂ (fun z => s a b z i) z₀ :=
        (hs.1 a b i).differentiableAt hN
      have htd : DifferentiableAt ℂ (fun z => t a b z i) z₀ :=
        (ht.1 a b i).differentiableAt hN
      have hq : DifferentiableAt ℂ (fun z => s a b z i * (t a b z i)⁻¹) z₀ :=
        hsd.mul (htd.inv (hnz a b z₀ i (hown a b z₀)))
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [hN] with z hz
      rw [hu a b z i hz, div_eq_mul_inv]
    have hm1 : ∀ (b : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
        u false b p = p.1 * u true b (p.1⁻¹, p.2) := by
      intro b p hp
      have hi := hown false b p
      have hsame : AtlasSame O φ (Q x false b p) (Q x true b (p.1⁻¹, p.2)) :=
        hcomp false b p true b (p.1⁻¹, p.2) ⟨Or.inr ⟨by decide, hp, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      have hi' := S_4_2_sky_complete_abstract_v1.inChart_same hA hi hsame
      rw [hu true b _ _ hi']
      show s false b p _ / t false b p _ = _
      rw [hs.2.2.1 b p _ hp hi hi', ht.2.2.1 b p _ hp hi hi', zpow_zero, one_mul, zpow_neg_one,
        mul_comm p.1⁻¹, div_mul_eq_div_div, div_inv_eq_mul, mul_comm]
    have hm2 : ∀ (a : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
        u a false p = p.2 * u a true (p.1, p.2⁻¹) := by
      intro a p hp
      have hi := hown a false p
      have hsame : AtlasSame O φ (Q x a false p) (Q x a true (p.1, p.2⁻¹)) :=
        hcomp a false p a true (p.1, p.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hp, rfl⟩⟩
      have hi' := S_4_2_sky_complete_abstract_v1.inChart_same hA hi hsame
      rw [hu a true _ _ hi']
      show s a false p _ / t a false p _ = _
      rw [hs.2.2.2 a p _ hp hi hi', ht.2.2.2 a p _ hp hi hi', zpow_zero, one_mul, zpow_neg_one,
        mul_comm p.2⁻¹, div_mul_eq_div_div, div_inv_eq_mul, mul_comm]
    obtain ⟨α₀, β₀, γ₀, δ₀, hform⟩ := hO11 u hdiff hm1 hm2
    obtain ⟨w, hw⟩ : ∃ w : Point, w = fun q : Index => if q = (0, 0) then δ₀
        else if q = (1, 0) then -γ₀ else if q = (0, 1) then -β₀ else α₀ := ⟨_, rfl⟩
    have heval : ∀ a b z, metricPair metric (nullDir (a, b) z) w = u a b z := by
      intro a b z
      obtain ⟨e1, e2, e3, e4⟩ := S_4_2_sky_complete_abstract_v1.pair_eval α₀ β₀ γ₀ δ₀ w hw z
      obtain ⟨f1, f2, f3, f4⟩ := hform z
      cases a <;> cases b
      · rw [e1, f1]
      · rw [e3, f3]
      · rw [e2, f2]
      · rw [e4, f4]
    refine ⟨A.mulVec w, fun a b z j hj => ?_⟩
    rw [hkod _ a b z j hj, ← S_4_2_sky_complete_abstract_v1.pair_frame, hframe, heval,
      hu a b z j hj, mul_div_assoc', mul_div_cancel_left₀ _ (hnz a b z j hj)]

end ProjectiveTwistorEinsteinGerms.Cards
