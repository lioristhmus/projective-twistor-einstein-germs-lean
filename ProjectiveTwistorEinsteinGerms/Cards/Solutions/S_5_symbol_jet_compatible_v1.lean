module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_symbol_jet_compatible
public import Mathlib.Data.List.FinRange

/-!
For `𝖱(h) = 0` the Schouten tensor vanishes, so `C⁽¹⁾(h) = R⁽¹⁾(h)`. With
`H_{xyzw} = ∂_x∂_y h_zw`, `R⁽¹⁾_abcd = ½(H_acbd + H_bdac − H_adbc − H_bcad)`; the algebraic
symmetries and the first Bianchi identity follow from `H_xyzw = H_yxzw = H_xywz`, the
differential Bianchi identity from commuting the outer derivatives. These polynomial identities
pass to the jet through the linear map `P ↦ constantCoeff (∂_{v_1} ⋯ ∂_{v_r} P)`; the derivative
slots commute because the order of the derivatives can be permuted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

def S_5_symbol_jet_compatible_v1.iterL : List Index → D5Poly →ₗ[ℂ] D5Poly
  | [] => LinearMap.id
  | b :: l => d5PD b ∘ₗ S_5_symbol_jet_compatible_v1.iterL l

theorem S_5_symbol_jet_compatible_v1.iter_cons (b : Index) (l : List Index) (P : D5Poly) :
    d5IterPD (b :: l) P = pderiv b (d5IterPD l P) := rfl

theorem S_5_symbol_jet_compatible_v1.iter_comm (a : Index) (l : List Index) (P : D5Poly) :
    d5IterPD l (pderiv a P) = pderiv a (d5IterPD l P) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [S_5_symbol_jet_compatible_v1.iter_cons, S_5_symbol_jet_compatible_v1.iter_cons, ih,
      pderiv_comm]

theorem S_5_symbol_jet_compatible_v1.iterL_eq (l : List Index) (P : D5Poly) :
    d5IterPD l P = S_5_symbol_jet_compatible_v1.iterL l P := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [S_5_symbol_jet_compatible_v1.iter_cons, ih]
    rfl

theorem S_5_symbol_jet_compatible_v1.iter_perm {l₁ l₂ : List Index} (hp : l₁.Perm l₂)
    (P : D5Poly) : d5IterPD l₁ P = d5IterPD l₂ P := by
  induction hp with
  | nil => rfl
  | cons x _ ih => exact congrArg (pderiv x) ih
  | swap x y l =>
    show pderiv y (pderiv x (d5IterPD l P)) = pderiv x (pderiv y (d5IterPD l P))
    exact pderiv_comm y x _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem S_5_symbol_jet_compatible_v1.move (s : ℕ) (i : Fin (s + 1)) (v : Fin (s + 1) → Index)
    (x : Index) (P : D5Poly) :
    d5IterPD (List.ofFn (Function.update v i x)) P =
      d5IterPD (List.ofFn (fun j : Fin s => v (Equiv.swap 0 i j.succ))) (pderiv x P) := by
  have hf : Function.update v i x ∘ (Equiv.swap 0 i) =
      (Fin.cons x (fun j : Fin s => v (Equiv.swap 0 i j.succ)) : Fin (s + 1) → Index) := by
    funext j
    refine Fin.cases ?_ ?_ j
    · rw [Function.comp_apply, Equiv.swap_apply_left, Function.update_self, Fin.cons_zero]
    · intro k
      have hne : Equiv.swap 0 i k.succ ≠ i := by
        intro hk
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at hk
        exact Fin.succ_ne_zero k hk
      rw [Function.comp_apply, Function.update_of_ne hne, Fin.cons_succ]
  rw [← S_5_symbol_jet_compatible_v1.iter_perm
    ((Equiv.swap 0 i).ofFn_comp_perm (Function.update v i x)) P, hf, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [S_5_symbol_jet_compatible_v1.iter_cons, ← S_5_symbol_jet_compatible_v1.iter_comm]

/-- `H_{xyzw} = ∂_x ∂_y h_zw`. -/
def S_5_symbol_jet_compatible_v1.H (h : D5Tensor) (x y z w : Index) : D5Poly :=
  pderiv x (pderiv y (h z w))

theorem S_5_symbol_jet_compatible_v1.riem_H (h : D5Tensor) (a b c d : Index) :
    d5LinRiemann h a b c d = (1 / 2 : ℂ) •
      (S_5_symbol_jet_compatible_v1.H h a c b d + S_5_symbol_jet_compatible_v1.H h b d a c -
        S_5_symbol_jet_compatible_v1.H h a d b c - S_5_symbol_jet_compatible_v1.H h b c a d) :=
  rfl

theorem S_5_symbol_jet_compatible_v1.Hc (h : D5Tensor) (x y z w : Index) :
    S_5_symbol_jet_compatible_v1.H h x y z w = S_5_symbol_jet_compatible_v1.H h y x z w :=
  pderiv_comm x y (h z w)

theorem S_5_symbol_jet_compatible_v1.Hh (h : D5Tensor) (hs : ∀ a b, h a b = h b a)
    (x y z w : Index) :
    S_5_symbol_jet_compatible_v1.H h x y z w = S_5_symbol_jet_compatible_v1.H h x y w z := by
  unfold S_5_symbol_jet_compatible_v1.H
  rw [hs z w]

theorem S_5_symbol_jet_compatible_v1.Hsw (h : D5Tensor) (hs : ∀ a b, h a b = h b a)
    (x y z w : Index) :
    S_5_symbol_jet_compatible_v1.H h x y z w = S_5_symbol_jet_compatible_v1.H h y x w z := by
  rw [S_5_symbol_jet_compatible_v1.Hc h x y z w, S_5_symbol_jet_compatible_v1.Hh h hs y x z w]

theorem S_5_symbol_jet_compatible_v1.rm_fs (h : D5Tensor) (a b c d : Index) :
    d5LinRiemann h b a c d = -d5LinRiemann h a b c d := by
  rw [S_5_symbol_jet_compatible_v1.riem_H h b a c d, S_5_symbol_jet_compatible_v1.riem_H h a b c d]
  module

theorem S_5_symbol_jet_compatible_v1.rm_ls (h : D5Tensor) (a b c d : Index) :
    d5LinRiemann h a b d c = -d5LinRiemann h a b c d := by
  rw [S_5_symbol_jet_compatible_v1.riem_H h a b d c, S_5_symbol_jet_compatible_v1.riem_H h a b c d]
  module

theorem S_5_symbol_jet_compatible_v1.rm_ps (h : D5Tensor) (hs : ∀ a b, h a b = h b a)
    (a b c d : Index) : d5LinRiemann h c d a b = d5LinRiemann h a b c d := by
  rw [S_5_symbol_jet_compatible_v1.riem_H h c d a b, S_5_symbol_jet_compatible_v1.riem_H h a b c d,
    S_5_symbol_jet_compatible_v1.Hsw h hs c a d b, S_5_symbol_jet_compatible_v1.Hsw h hs d b c a,
    S_5_symbol_jet_compatible_v1.Hsw h hs c b d a, S_5_symbol_jet_compatible_v1.Hsw h hs d a c b]
  module

theorem S_5_symbol_jet_compatible_v1.rm_b1 (h : D5Tensor) (hs : ∀ a b, h a b = h b a)
    (a b c d : Index) :
    d5LinRiemann h a b c d + d5LinRiemann h b c a d + d5LinRiemann h c a b d = 0 := by
  rw [S_5_symbol_jet_compatible_v1.riem_H h a b c d, S_5_symbol_jet_compatible_v1.riem_H h b c a d,
    S_5_symbol_jet_compatible_v1.riem_H h c a b d,
    S_5_symbol_jet_compatible_v1.Hc h c a b d, S_5_symbol_jet_compatible_v1.Hh h hs b d c a,
    S_5_symbol_jet_compatible_v1.Hh h hs a d c b, S_5_symbol_jet_compatible_v1.Hc h c b a d,
    S_5_symbol_jet_compatible_v1.Hc h b a c d, S_5_symbol_jet_compatible_v1.Hh h hs c d b a]
  module

theorem S_5_symbol_jet_compatible_v1.rm_db (h : D5Tensor) (a b c d e : Index) :
    pderiv a (d5LinRiemann h b c d e) + pderiv b (d5LinRiemann h c a d e) +
      pderiv c (d5LinRiemann h a b d e) = 0 := by
  rw [S_5_symbol_jet_compatible_v1.riem_H h b c d e, S_5_symbol_jet_compatible_v1.riem_H h c a d e,
    S_5_symbol_jet_compatible_v1.riem_H h a b d e]
  unfold S_5_symbol_jet_compatible_v1.H
  simp only [Derivation.map_smul, map_add, map_sub]
  rw [pderiv_comm b a (pderiv d (h c e)), pderiv_comm c a (pderiv e (h b d)),
    pderiv_comm b a (pderiv e (h c d)), pderiv_comm c a (pderiv d (h b e)),
    pderiv_comm c b (pderiv d (h a e)), pderiv_comm c b (pderiv e (h a d))]
  module

theorem S_5_symbol_jet_compatible_v1.ricci_apply (h : D5Tensor) (b c : Index) :
    d5LinRicci h b c = ∑ a, ∑ d, metricInverse a d • d5LinRiemann h a b c d := by
  simp [d5LinRicci, d5Ev4, d5Ev2, d5Ev1]

theorem S_5_symbol_jet_compatible_v1.weyl_eq (h : D5Tensor) (hRic : d5LinRicci h = 0) :
    d5LinWeyl h = d5LinRiemann h := by
  have hS0 : d5Schouten h = 0 := by
    rw [show d5Schouten = (1 / 2 : ℂ) • (d5LinRicci - (1 / 6 : ℂ) •
      (d5EtaMul ∘ₗ d5Trace ∘ₗ d5LinRicci)) from rfl]
    simp [hRic]
  rw [show d5LinWeyl = d5LinRiemann - d5KN ∘ₗ d5Schouten from rfl, LinearMap.sub_apply,
    LinearMap.comp_apply, hS0, map_zero, sub_zero]

theorem S_5_symbol_jet_compatible_v1.jet_eq (h : D5Tensor) (hW : d5LinWeyl h = d5LinRiemann h)
    (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    d5RecordJet r h v a b c d =
      constantCoeff (S_5_symbol_jet_compatible_v1.iterL (List.ofFn v) (d5LinRiemann h a b c d)) := by
  show constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl h a b c d)) = _
  rw [hW, S_5_symbol_jet_compatible_v1.iterL_eq]

theorem S_5_symbol_jet_compatible_v1.lift_neg (l : List Index) (P Q : D5Poly) (hPQ : P = -Q) :
    constantCoeff (S_5_symbol_jet_compatible_v1.iterL l P) =
      -constantCoeff (S_5_symbol_jet_compatible_v1.iterL l Q) := by
  rw [hPQ, map_neg, map_neg]

theorem S_5_symbol_jet_compatible_v1.lift3 (l : List Index) (P Q R : D5Poly)
    (hz : P + Q + R = 0) :
    constantCoeff (S_5_symbol_jet_compatible_v1.iterL l P) +
        constantCoeff (S_5_symbol_jet_compatible_v1.iterL l Q) +
      constantCoeff (S_5_symbol_jet_compatible_v1.iterL l R) = 0 := by
  have h := congrArg (fun x => constantCoeff (S_5_symbol_jet_compatible_v1.iterL l x)) hz
  simp only [map_add, map_zero] at h
  exact h

theorem S_5_symbol_jet_compatible_v1.bianchi (s : ℕ) (h : D5Tensor) (hRic : d5LinRicci h = 0)
    (i : Fin (s + 1)) (v : Fin (s + 1) → Index) :
    OrderZeroCurvature.DifferentialBianchi
      (fun a => d5RecordJet (s + 1) h (Function.update v i a)) := by
  have hW := S_5_symbol_jet_compatible_v1.weyl_eq h hRic
  unfold OrderZeroCurvature.DifferentialBianchi
  intro a b c d e
  show constantCoeff (d5IterPD (List.ofFn (Function.update v i a)) (d5LinWeyl h b c d e)) +
      constantCoeff (d5IterPD (List.ofFn (Function.update v i b)) (d5LinWeyl h c a d e)) +
      constantCoeff (d5IterPD (List.ofFn (Function.update v i c)) (d5LinWeyl h a b d e)) = 0
  rw [hW, S_5_symbol_jet_compatible_v1.move, S_5_symbol_jet_compatible_v1.move,
    S_5_symbol_jet_compatible_v1.move, S_5_symbol_jet_compatible_v1.iterL_eq,
    S_5_symbol_jet_compatible_v1.iterL_eq, S_5_symbol_jet_compatible_v1.iterL_eq]
  exact S_5_symbol_jet_compatible_v1.lift3 _ _ _ _ (S_5_symbol_jet_compatible_v1.rm_db h a b c d e)

theorem S_5_symbol_jet_compatible_v1.compat (r : ℕ) (h : D5Tensor) (hs : ∀ a b, h a b = h b a)
    (hRic : d5LinRicci h = 0) : HighestCurvature.Compatible (d5RecordJet r h) where
  algebraic v := by
    have hW := S_5_symbol_jet_compatible_v1.weyl_eq h hRic
    refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩
    · rw [S_5_symbol_jet_compatible_v1.jet_eq h hW, S_5_symbol_jet_compatible_v1.jet_eq h hW]
      exact S_5_symbol_jet_compatible_v1.lift_neg _ _ _ (S_5_symbol_jet_compatible_v1.rm_fs h a b c d)
    · rw [S_5_symbol_jet_compatible_v1.jet_eq h hW, S_5_symbol_jet_compatible_v1.jet_eq h hW]
      exact S_5_symbol_jet_compatible_v1.lift_neg _ _ _ (S_5_symbol_jet_compatible_v1.rm_ls h a b c d)
    · rw [S_5_symbol_jet_compatible_v1.jet_eq h hW, S_5_symbol_jet_compatible_v1.jet_eq h hW,
        S_5_symbol_jet_compatible_v1.rm_ps h hs a b c d]
    · rw [S_5_symbol_jet_compatible_v1.jet_eq h hW, S_5_symbol_jet_compatible_v1.jet_eq h hW,
        S_5_symbol_jet_compatible_v1.jet_eq h hW]
      exact S_5_symbol_jet_compatible_v1.lift3 _ _ _ _ (S_5_symbol_jet_compatible_v1.rm_b1 h hs a b c d)
  ricci_zero v b c := by
    have hW := S_5_symbol_jet_compatible_v1.weyl_eq h hRic
    show ∑ a, ∑ d, metricInverse a d * d5RecordJet r h v a b c d = 0
    simp only [S_5_symbol_jet_compatible_v1.jet_eq h hW]
    have hRc : ∑ a, ∑ d, metricInverse a d • d5LinRiemann h a b c d = 0 :=
      (S_5_symbol_jet_compatible_v1.ricci_apply h b c).symm.trans (congrFun (congrFun hRic b) c)
    have hz := congrArg
      (fun x => constantCoeff (S_5_symbol_jet_compatible_v1.iterL (List.ofFn v) x)) hRc
    simp only [map_sum, map_smul, constantCoeff_smul, smul_eq_mul, map_zero] at hz
    exact hz
  derivative_perm σ v := by
    funext a b c d
    show constantCoeff (d5IterPD (List.ofFn (v ∘ σ)) (d5LinWeyl h a b c d)) =
      constantCoeff (d5IterPD (List.ofFn v) (d5LinWeyl h a b c d))
    rw [S_5_symbol_jet_compatible_v1.iter_perm (σ.ofFn_comp_perm v)]
  bianchi i v := by
    cases r with
    | zero => exact i.elim0
    | succ s => exact S_5_symbol_jet_compatible_v1.bianchi s h hRic i v

theorem S_5_symbol_jet_compatible_v1 : T_5_symbol_jet_compatible :=
  fun r h hs hRic => S_5_symbol_jet_compatible_v1.compat r h hs hRic

end ProjectiveTwistorEinsteinGerms.Cards
