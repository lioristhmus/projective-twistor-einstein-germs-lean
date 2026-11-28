module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_jet_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_ray_contraction_hasDerivAt

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The `k`-th framed ray contraction `Σ_w v^w (∇^k R)(s v)(w; F_a, F_b, F_c, F_d)`. -/
def S_4_1_ray_jet_identity_v1.Q (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (v : Point) (a b c d : Index) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ w : Fin k → Index, (∏ i : Fin k, v (w i)) *
    ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      ActualFullRiemannJets.riemannJet g k (s • v) (Sum.elim w ![a', b', c', d']) *
        F (s • v) a' a * F (s • v) b' b * F (s • v) c' c * F (s • v) d' d

/-- At the mark the frame is the identity, so the four frame sums collapse. -/
theorem S_4_1_ray_jet_identity_v1.collapse (X : Index → Index → Index → Index → ℂ)
    (a b c d : Index) :
    ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
      X a' b' c' d' * (1 : Matrix Index Index ℂ) a' a * (1 : Matrix Index Index ℂ) b' b *
        (1 : Matrix Index Index ℂ) c' c * (1 : Matrix Index Index ℂ) d' d = X a b c d := by
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

theorem S_4_1_ray_jet_identity_v1.iterated (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (v : Point) (a b c d : Index) (U : Set ℂ) (hU : IsOpen U)
    (hD : ∀ k : ℕ, ∀ t ∈ U, HasDerivAt (Q g F v a b c d k) (Q g F v a b c d (k + 1) t) t) :
    ∀ n k : ℕ, Set.EqOn (iteratedDeriv n (Q g F v a b c d k)) (Q g F v a b c d (k + n)) U := by
  intro n
  induction n with
  | zero =>
    intro k t _
    simp
  | succ n ih =>
    intro k t ht
    have hEq : Set.EqOn (deriv (Q g F v a b c d k)) (Q g F v a b c d (k + 1)) U :=
      fun s hs => (hD k s hs).deriv
    rw [iteratedDeriv_succ', ← iteratedDerivWithin_of_isOpen hU ht,
      iteratedDerivWithin_congr hEq ht, iteratedDerivWithin_of_isOpen hU ht, ih (k + 1) ht,
      show k + 1 + n = k + (n + 1) by omega]

theorem S_4_1_ray_jet_identity_v1 (hD : T_4_1_ray_contraction_hasDerivAt) :
    T_4_1_ray_jet_identity := by
  unfold T_4_1_ray_jet_identity
  intro Λ g ρ F hg hF v r a b c d
  have hρ : 0 < ρ := hg.1
  let U : Set ℂ := {t | ‖t • v‖ < ρ}
  have hU : IsOpen U :=
    isOpen_lt (continuous_norm.comp (continuous_id.smul continuous_const)) continuous_const
  have h0 : (0 : ℂ) ∈ U := by
    show ‖(0 : ℂ) • v‖ < ρ
    rw [zero_smul, norm_zero]
    exact hρ
  have hDk : ∀ k : ℕ, ∀ t ∈ U, HasDerivAt (S_4_1_ray_jet_identity_v1.Q g F v a b c d k)
      (S_4_1_ray_jet_identity_v1.Q g F v a b c d (k + 1) t) t :=
    fun k t ht => hD Λ g ρ F hg hF v k a b c d t ht
  have hQ0 : (fun t : ℂ =>
      ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        ActualFullRiemannJets.riemannJet g 0 (t • v) (Sum.elim Fin.elim0 ![a', b', c', d']) *
          F (t • v) a' a * F (t • v) b' b * F (t • v) c' c * F (t • v) d' d) =
      S_4_1_ray_jet_identity_v1.Q g F v a b c d 0 := by
    funext t
    unfold S_4_1_ray_jet_identity_v1.Q
    rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Index)
      (fun w hw => (hw (funext fun i => i.elim0)).elim)]
    simp
  rw [hQ0, S_4_1_ray_jet_identity_v1.iterated g F v a b c d U hU hDk r 0 h0, zero_add]
  unfold S_4_1_ray_jet_identity_v1.Q
  rw [zero_smul, hF.1]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [S_4_1_ray_jet_identity_v1.collapse
    (fun a' b' c' d' => ActualFullRiemannJets.riemannJet g r 0 (Sum.elim w ![a', b', c', d']))]

end ProjectiveTwistorEinsteinGerms.Cards
