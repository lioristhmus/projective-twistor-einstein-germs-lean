module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_parallel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_pairing
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_2_tractor_transport_parallel_v1.entry (M : Matrix (Fin 6) (Fin 6) ℂ) (l l' : Fin 6) :
    M l l' = bundleForm M (Pi.single l 1) (Pi.single l' 1) := by
  rw [bundleForm, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]

theorem S_4_2_tractor_transport_parallel_v1.congr (A H : Matrix (Fin 6) (Fin 6) ℂ)
    (u v : Fin 6 → ℂ) :
    bundleForm (A.transpose * H * A) u v = bundleForm H (A.mulVec u) (A.mulVec v) := by
  unfold bundleForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_tractor_transport_parallel_v1.flowDom_open (R K T : ℝ) :
    IsOpen (flowDom R K T) := by
  unfold flowDom
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

theorem S_4_2_tractor_transport_parallel_v1 (hL : T_4_2_tractor_linear)
    (hC : T_4_2_tractor_const_data) (hPa : T_4_2_tractor_pairing) :
    T_4_2_tractor_transport_parallel := by
  unfold T_4_2_tractor_transport_parallel
  intro Λ g γ P ρ₀ R K T hball hflow hP hρ x k hx hk
  obtain ⟨hlin, hB, -⟩ := hL
  obtain ⟨-, -, -, -, hdetH, -⟩ := hC
  have hPa' := hPa
  unfold T_4_2_tractor_pairing at hPa'
  obtain ⟨hflowD, hgeo⟩ := hflow
  obtain ⟨-, hPgeo⟩ := hP
  obtain ⟨hγ0, -, -⟩ := hgeo x k hx hk
  obtain ⟨hP0, hPeq⟩ := hPgeo x k hx hk
  have hγd : ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ (γ x k) t := by
    intro t ht
    have hm : ((x, k, t) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, ht⟩
    have h := (hflowD _ hm).differentiableAt
      ((S_4_2_tractor_transport_parallel_v1.flowDom_open R K T).mem_nhds hm)
    have hc : DifferentiableAt ℂ (fun s : ℂ => ((x, k, s) : Point × Point × ℂ)) t :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
    exact DifferentiableAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun s : ℂ => ((x, k, s) : Point × Point × ℂ)) t h hc
  have hconst : ∀ (D : Set ℂ) (a b : ℂ → (Fin 6 → ℂ)), IsOpen D → Convex ℝ D → (0 : ℂ) ∈ D →
      (∀ t ∈ D, ‖t‖ < T) →
      (∀ t ∈ D, HasDerivAt a (-trConn Λ g (γ x k t) (deriv (γ x k) t) (a t)) t) →
      (∀ t ∈ D, HasDerivAt b (-trConn Λ g (γ x k t) (deriv (γ x k) t) (b t)) t) →
      ∀ t ∈ D, trFormAt (g (γ x k t)) (a t) (b t) = trFormAt (g x) (a 0) (b 0) := by
    intro D a b hDo hDc hD0 hDT ha hb
    have hd : ∀ s ∈ D, HasDerivAt (fun s => trFormAt (g (γ x k s)) (a s) (b s)) 0 s := by
      intro s hs
      have hy := hρ x k s hx hk (hDT s hs)
      obtain ⟨hgan, -, hdet⟩ := hball _ hy
      have hsym : ∀ᶠ y in 𝓝 (γ x k s), ∀ p q, g y p q = g y q p := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with y hy'
        exact (hball y (mem_ball_zero_iff.mp hy')).2.1
      exact hPa' Λ g (γ x k) a b s hdet hsym (fun p q => (hgan p q).differentiableAt)
        (hγd s (hDT s hs)) (ha s hs) (hb s hs)
    intro t ht
    have h : trFormAt (g (γ x k t)) (a t) (b t) = trFormAt (g (γ x k 0)) (a 0) (b 0) :=
      hDo.is_const_of_deriv_eq_zero hDc.isPreconnected
        (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => (hd s hs).deriv) ht hD0
    rw [h, hγ0]
  have hpres : ∀ t : ℂ, ‖t‖ < T → ∀ v w : Fin 6 → ℂ,
      trFormAt (g (γ x k t)) ((P x k t).mulVec v) ((P x k t).mulVec w) = trFormAt (g x) v w := by
    intro t ht v w
    have hT0 : 0 < T := lt_of_le_of_lt (norm_nonneg t) ht
    have h := hconst (Metric.ball 0 T) (fun s => (P x k s).mulVec v)
      (fun s => (P x k s).mulVec w) Metric.isOpen_ball (convex_ball 0 T) (Metric.mem_ball_self hT0)
      (fun s hs => mem_ball_zero_iff.mp hs) (fun s hs => hPeq s (mem_ball_zero_iff.mp hs) v)
      (fun s hs => hPeq s (mem_ball_zero_iff.mp hs) w) t (mem_ball_zero_iff.mpr ht)
    rw [h, hP0, Matrix.one_mulVec, Matrix.one_mulVec]
  have hmat : ∀ t : ℂ, ‖t‖ < T →
      (P x k t).transpose * trFormMatAt (g (γ x k t)) * P x k t = trFormMatAt (g x) := by
    intro t ht
    refine Matrix.ext fun l l' => ?_
    rw [S_4_2_tractor_transport_parallel_v1.entry
        ((P x k t).transpose * trFormMatAt (g (γ x k t)) * P x k t) l l',
      S_4_2_tractor_transport_parallel_v1.entry (trFormMatAt (g x)) l l',
      S_4_2_tractor_transport_parallel_v1.congr, hB, hB]
    exact hpres t ht _ _
  refine ⟨hmat, ?_⟩
  intro D u hDo hDc hD0 hDT hu t ht
  have hT := hDT t ht
  have hT0 : 0 < T := lt_of_le_of_lt (norm_nonneg t) hT
  have hxρ : ‖x‖ < ρ₀ := by
    have h := hρ x k 0 hx hk (by rw [norm_zero]; exact hT0)
    rwa [hγ0] at h
  have hgdet : (g (γ x k t)).det ≠ 0 := (hball _ (hρ x k t hx hk hT)).2.2
  have hxdet : (g x).det ≠ 0 := (hball x hxρ).2.2
  have hPdet : (P x k t).det ≠ 0 := by
    intro h0
    have hz : (trFormMatAt (g x)).det = 0 := by
      rw [← hmat t hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
      ring
    exact hdetH _ hxdet hz
  have hsurj : Function.Surjective (P x k t).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (A := P x k t)).mpr (isUnit_iff_ne_zero.mpr hPdet))
  have hpu : ∀ v : Fin 6 → ℂ,
      trFormAt (g (γ x k t)) ((P x k t).mulVec v) (u t) = trFormAt (g x) v (u 0) := by
    intro v
    have h := hconst D (fun s => (P x k s).mulVec v) u hDo hDc hD0 hDT
      (fun s hs => hPeq s (hDT s hs) v) hu t ht
    rw [h, hP0, Matrix.one_mulVec]
  have hzero : ∀ w : Fin 6 → ℂ,
      trFormAt (g (γ x k t)) w (u t - (P x k t).mulVec (u 0)) = 0 := by
    intro w
    obtain ⟨v, rfl⟩ := hsurj w
    rw [sub_eq_add_neg, (hlin _ _ _ _ 1).2.2.1, ← neg_one_smul ℂ ((P x k t).mulVec (u 0)),
      (hlin _ _ 0 _ (-1)).2.2.2, hpu, hpres t hT]
    ring
  have hHz : (trFormMatAt (g (γ x k t))).mulVec (u t - (P x k t).mulVec (u 0)) = 0 := by
    funext l
    have h := hzero (Pi.single l 1)
    rw [← hB, bundleForm, single_dotProduct, one_mul] at h
    exact h
  have hinj : Function.Injective (trFormMatAt (g (γ x k t))).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (A := trFormMatAt (g (γ x k t)))).mpr
        (isUnit_iff_ne_zero.mpr (hdetH _ hgdet)))
  have hz : u t - (P x k t).mulVec (u 0) = 0 := hinj (by rw [hHz, Matrix.mulVec_zero])
  exact (sub_eq_zero.mp hz).symm

end ProjectiveTwistorEinsteinGerms.Cards
