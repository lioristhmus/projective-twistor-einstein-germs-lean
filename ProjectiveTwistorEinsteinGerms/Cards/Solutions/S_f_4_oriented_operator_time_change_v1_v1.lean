module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_oriented_operator_time_change_v1
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

private lemma time_partial_smul (D : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (hD : ∀ (c : ℂ) (f : F1PhasePt → ℂ), D (c • f) = c • D f) (n : ℕ) (c : ℂ) (f : F1PhasePt → ℂ) :
    D^[n] (c • f) = c • D^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hD]

private lemma time_iterY_smul (a : Fin 3 → ℕ) (c : ℂ) (f : F1PhasePt → ℂ) :
    f1IterY a (c • f) = c • f1IterY a f := by
  have hD (i : Fin 3) (d : ℂ) (g : F1PhasePt → ℂ) :
      f1DY i (d • g) = d • f1DY i g := by
    funext q
    simp only [f1DY, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]
  unfold f1IterY
  rw [time_partial_smul _ (hD 0), time_partial_smul _ (hD 1), time_partial_smul _ (hD 2)]

private lemma time_iterP_smul (a : Fin 3 → ℕ) (c : ℂ) (f : F1PhasePt → ℂ) :
    f1IterP a (c • f) = c • f1IterP a f := by
  have hD (i : Fin 3) (d : ℂ) (g : F1PhasePt → ℂ) :
      f1DP i (d • g) = d • f1DP i g := by
    funext q
    simp only [f1DP, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]
  unfold f1IterP
  rw [time_partial_smul _ (hD 0), time_partial_smul _ (hD 1), time_partial_smul _ (hD 2)]

private lemma time_piece_smul (e : ℂ) (P : F1DropSym) (r : ℕ) :
    f1Piece (e • P) r = e • f1Piece P r := rfl

private lemma time_conv_smul (c e : ℂ) (P : F1DropSym) :
    f1DropWeylConv c (e • P) = e • f1DropWeylConv c P := by
  funext k y p
  simp only [f1DropWeylConv, time_piece_smul, time_iterY_smul, time_iterP_smul,
    Pi.smul_apply, smul_eq_mul, f1MultiSum, Finset.mul_sum]
  congr 1
  ext r
  congr 1
  ext a0
  congr 1
  ext a1
  ring

private lemma time_adjoint_smul (e : ℂ) (P : F1DropSym) :
    f1DropAdjoint (e • P) = e • f1DropAdjoint P := by
  funext k y p
  have hNeg (r : ℕ) : f1NegMom (f1Piece (e • P) r) = e • f1NegMom (f1Piece P r) := rfl
  simp only [f1DropAdjoint, hNeg, time_iterY_smul, time_iterP_smul, Pi.smul_apply,
    smul_eq_mul, f1MultiSum, Finset.mul_sum]
  congr 1
  ext r
  congr 1
  ext a0
  congr 1
  ext a1
  ring

private lemma time_skew_smul (e : ℂ) (H : F1PhasePt → ℂ) :
    f1SkewLift (fun q => e * H q) = e • f1SkewLift H := by
  have hQ : f1DropQ0 (fun q => e * H q) = e • f1DropQ0 H := by
    funext k y p
    by_cases hk : k = 0 <;> simp [f1DropQ0, hk, smul_eq_mul]
  funext k y p
  simp only [f1SkewLift, hQ, time_adjoint_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma time_toDrop_smul (m : ℤ) (e : ℂ) (P : F1ZSym) :
    f1ToDrop m (f1ZSmul e P) = e • f1ToDrop m P := rfl

private lemma time_ofDrop_smul (m : ℤ) (e : ℂ) (P : F1DropSym) :
    f1OfDrop m (e • P) = f1ZSmul e (f1OfDrop m P) := by
  funext k y p
  by_cases hk : k ≤ m <;> simp [f1OfDrop, f1ZSmul, hk, smul_eq_mul]

private lemma time_product_smul_left (e : ℂ) (P Q : F1DropSym) :
    f1DropProd (e • P) Q = e • f1DropProd P Q := by
  funext k y p
  simp only [f1DropProd, time_piece_smul, time_iterP_smul, Pi.smul_apply, smul_eq_mul,
    f1MultiSum, Finset.mul_sum]
  congr 1
  ext r
  congr 1
  ext s
  congr 1
  ext a0
  congr 1
  ext a1
  ring

private lemma time_sum6 (e : ℂ) (k : ℕ) (g : (Fin 3 → ℕ) → (Fin 3 → ℕ) → ℂ) :
    f4MultiSum6 k (fun a b => e * g a b) = e * f4MultiSum6 k g := by
  simp only [f4MultiSum6, f1MultiSum, Finset.mul_sum]

private lemma time_weyl_smul_left (e : ℂ) (B : F1DropSym)
    (Φ Ψ : F1PhasePt → F1PhasePt) (Δ : ℕ) (f : F1PhasePt → ℂ) :
    f4ConjDropOp (e • B) Φ Ψ Δ f = e • f4ConjDropOp B Φ Ψ Δ f := by
  have hCoeff l a b q :
      f4WeylCommCoeff (e • B) l a b q = e * f4WeylCommCoeff B l a b q := by
    unfold f4WeylCommCoeff
    split_ifs
    · simp only [time_piece_smul, time_iterY_smul, time_iterP_smul, Pi.smul_apply, smul_eq_mul]
      ring
    · exact (mul_zero e).symm
  have hDiff (l k : ℕ) (g : F1PhasePt → ℂ) (q : F1PhasePt) :
      f4WeylDiffOp (e • B) l k g q = e * f4WeylDiffOp B l k g q := by
    unfold f4WeylDiffOp
    rw [← time_sum6]
    apply congrArg (f4MultiSum6 k)
    funext a b
    rw [hCoeff, mul_assoc]
  funext q
  simp only [f4ConjDropOp, f4WeylDropOp, hDiff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma time_weyl_smul_right (e : ℂ) (B : F1DropSym)
    (Φ Ψ : F1PhasePt → F1PhasePt) (Δ : ℕ) (f : F1PhasePt → ℂ) :
    f4ConjDropOp B Φ Ψ Δ (e • f) = e • f4ConjDropOp B Φ Ψ Δ f := by
  have hDiff (l k : ℕ) (g : F1PhasePt → ℂ) (q : F1PhasePt) :
      f4WeylDiffOp B l k (e • g) q = e * f4WeylDiffOp B l k g q := by
    unfold f4WeylDiffOp
    rw [← time_sum6]
    apply congrArg (f4MultiSum6 k)
    funext a b
    simp only [f4IterYP, time_iterY_smul, time_iterP_smul, Pi.smul_apply, smul_eq_mul]
    ring
  funext q
  change f4WeylDropOp B Δ (e • (fun z => f (Φ z))) (Ψ q) =
    e * f4WeylDropOp B Δ (fun z => f (Φ z)) (Ψ q)
  simp only [f4WeylDropOp, hDiff, Finset.mul_sum]

private lemma time_prefix (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (e : ℂ) (r : ℕ) (t : ℂ) :
    f4WeylInteractPrefix (fun u => e • B (u * e)) (fun u => Φ (u * e)) (fun u => Ψ (u * e)) P r t =
      f4WeylInteractPrefix B Φ Ψ P r (t * e) := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih =>
    funext k y p
    simp only [f4WeylInteractPrefix]
    split_ifs with hle he
    · rw [ih]
    · congr 1
      apply congrArg (fun f : ℝ → ℂ => ∫ u in (0 : ℝ)..1, f u)
      funext u
      simp only [ih, time_weyl_smul_left, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    · rfl

private lemma time_prefix_smul (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (P : F1DropSym) (e : ℂ) (r : ℕ) (t : ℂ) :
    f4WeylInteractPrefix B Φ Ψ (e • P) r t = e • f4WeylInteractPrefix B Φ Ψ P r t := by
  induction r generalizing t with
  | zero =>
    funext k y p
    by_cases hk : k = 0 <;> simp [f4WeylInteractPrefix, hk, smul_eq_mul]
  | succ r ih =>
    funext k y p
    simp only [f4WeylInteractPrefix, Pi.smul_apply, smul_eq_mul]
    split_ifs with hle he
    · rw [ih]
      rfl
    · rw [mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      apply congrArg (fun f : ℝ → ℂ => ∫ u in (0 : ℝ)..1, f u)
      funext u
      simp only [ih, time_piece_smul, time_weyl_smul_right, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    · exact (mul_zero e).symm

private lemma time_weyl_transport (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (e : ℂ) (P : F1DropSym) (s : ℂ) :
    f4WeylTransport (fun u => e • B (u * e)) (fun u => Φ (u * e)) (fun u => Ψ (u * e)) P s =
      f4WeylTransport B Φ Ψ P (s * e) := by
  funext r y p
  change f4WeylInteractPrefix _ _ _ P r s r (Φ (s*e) (y,p)).1 (Φ (s*e) (y,p)).2 =
    f4WeylInteractPrefix B Φ Ψ P r (s*e) r (Φ (s*e) (y,p)).1 (Φ (s*e) (y,p)).2
  rw [time_prefix B Φ Ψ P e r s]

private lemma time_weyl_transport_smul (B : ℂ → F1DropSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (e : ℂ) (P : F1DropSym) (s : ℂ) :
    f4WeylTransport B Φ Ψ (e • P) s = e • f4WeylTransport B Φ Ψ P s := by
  funext r y p
  change f4WeylInteractPrefix B Φ Ψ (e • P) r s r (Φ s (y,p)).1 (Φ s (y,p)).2 =
    (e • f4WeylInteractPrefix B Φ Ψ P r s) r (Φ s (y,p)).1 (Φ s (y,p)).2
  rw [time_prefix_smul]

private lemma time_normal (B : ℂ → F1ZSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (e : ℂ) (m : ℤ) (P : F1ZSym) (s : ℂ) :
    f4NormalTransportZ (fun u => f1ZSmul e (B (u * e))) (fun u => Φ (u * e)) (fun u => Ψ (u * e)) m P s =
      f4NormalTransportZ B Φ Ψ m P (s * e) := by
  simp only [f4NormalTransportZ, f4NormalTransportDrop, time_toDrop_smul, f1NormalToWeyl, time_conv_smul]
  rw [time_weyl_transport (fun τ => f1DropWeylConv (-(1/2)) (f1ToDrop 1 (B τ))) Φ Ψ]

private lemma time_normal_smul (B : ℂ → F1ZSym) (Φ Ψ : ℂ → F1PhasePt → F1PhasePt)
    (e : ℂ) (m : ℤ) (P : F1ZSym) (s : ℂ) :
    f4NormalTransportZ B Φ Ψ m (f1ZSmul e P) s = f1ZSmul e (f4NormalTransportZ B Φ Ψ m P s) := by
  simp only [f4NormalTransportZ, f4NormalTransportDrop, f1NormalToWeyl, f1WeylToNormal,
    time_toDrop_smul, time_conv_smul, time_weyl_transport_smul, time_ofDrop_smul]

private lemma time_negative_prefix (R : ℂ → F1DropSym) (e : ℂ) (r : ℕ) (s : ℂ) :
    f4NegUnitPrefix (fun u => e • R (u * e)) r s = f4NegUnitPrefix R r (s * e) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    funext k y p
    simp only [f4NegUnitPrefix]
    split_ifs with hle he
    · rw [ih]
    · apply congrArg (fun f : ℝ → ℂ => ∫ u in (0 : ℝ)..1, f u)
      funext u
      simp only [ih, time_product_smul_left, Pi.smul_apply, smul_eq_mul, mul_assoc]
    · rfl

private lemma time_negative (R : ℂ → F1ZSym) (e s : ℂ) :
    f4NegUnitZ (fun u => f1ZSmul e (R (u * e))) s = f4NegUnitZ R (s * e) := by
  simp only [f4NegUnitZ, time_toDrop_smul]
  congr 1
  funext r y p
  change f4NegUnitPrefix (fun τ => e • f1ToDrop (-1) (R (τ * e))) r s r y p =
    f4NegUnitPrefix (fun τ => f1ToDrop (-1) (R τ)) r (s * e) r y p
  rw [time_negative_prefix (fun τ => f1ToDrop (-1) (R τ))]

private lemma time_oriented_smul {ι : Type} [DecidableEq ι] (isFwd : ι → ι → Bool)
    (ref : ι → ι → F1ZSym → F1ZSym)
    (hRef : ∀ i j e P, ref i j (f1ZSmul e P) = f1ZSmul e (ref i j P))
    (B : ι → ι → ℂ → F1ZSym) (Φ Ψ : ι → ι → ℂ → F1PhasePt → F1PhasePt)
    (i j : ι) (s e : ℂ) (m : ℤ) (P : F1ZSym) :
    f4OrientedOverlapMap isFwd ref B Φ Ψ i j s m (f1ZSmul e P) =
      f1ZSmul e (f4OrientedOverlapMap isFwd ref B Φ Ψ i j s m P) := by
  simp only [f4OrientedOverlapMap]
  split_ifs <;> simp only [hRef, time_normal_smul]

set_option maxHeartbeats 800000 in
theorem S_f_4_oriented_operator_time_change_v1_v1 : T_f_4_oriented_operator_time_change_v1 := by
  refine ⟨fun e H => by rw [time_skew_smul, time_ofDrop_smul], ?_⟩
  intro ι _ isFwd ref hRef B Φ Ψ e B_e Φ_e Ψ_e φ φ_e G G_e C C_e
  have hMap (i j : ι) (s : ℂ) (m : ℤ) (P : F1ZSym) : φ_e i j s m P = φ i j (s * e) m P := by
    simp only [φ_e, φ, f4OrientedOverlapMap]
    split_ifs
    · rfl
    · exact time_normal (B i j) (Φ i j) (Ψ i j) e m (ref i j P) s
    · apply congrArg (ref i j)
      have hB : (fun u => f1ZSmul (-1) (B_e j i (s - u))) =
          fun u => f1ZSmul e (f1ZSmul (-1) (B j i (s * e - u * e))) := by
        funext u d y p
        simp only [B_e, sub_mul, f1ZSmul]
        ring
      have hΦ : f4RevPhi (Φ_e j i) (Ψ_e j i) s =
          fun u => f4RevPhi (Φ j i) (Ψ j i) (s * e) (u * e) := by
        funext u q
        simp only [f4RevPhi, Φ_e, Ψ_e, sub_mul]
      have hΨ : f4RevPsi (Φ_e j i) (Ψ_e j i) s =
          fun u => f4RevPsi (Φ j i) (Ψ j i) (s * e) (u * e) := by
        funext u q
        simp only [f4RevPsi, Φ_e, Ψ_e, sub_mul]
      rw [hB, hΦ, hΨ]
      exact time_normal (fun u => f1ZSmul (-1) (B j i (s * e - u)))
        (f4RevPhi (Φ j i) (Ψ j i) (s * e)) (f4RevPsi (Φ j i) (Ψ j i) (s * e)) e m P s
  have hLin (i j : ι) (s : ℂ) (m : ℤ) (c : ℂ) (P : F1ZSym) :
      φ i j s m (f1ZSmul c P) = f1ZSmul c (φ i j s m P) :=
    time_oriented_smul isFwd ref hRef B Φ Ψ i j s c m P
  have hG (i j : ι) (s : ℂ) : G_e i j s = f1ZSmul e (G i j (s * e)) := by
    simp only [G_e, G, f4OrientedGen]
    split_ifs
    · funext d y p
      simp [f1ZSmul, f1ZZero]
    · rfl
    · change f4ReverseGen (φ_e i j s 1) (B_e j i s) =
        f1ZSmul e (f4ReverseGen (φ i j (s * e) 1) (B j i (s * e)))
      unfold f4ReverseGen
      rw [hMap]
      change f1ZSmul (-1) (φ i j (s * e) 1 (f1ZSmul e (B j i (s * e)))) = _
      rw [hLin]
      funext d y p
      simp only [f1ZSmul]
      ring
  refine ⟨hMap, hG, fun i j l s => ?_⟩
  dsimp only [C_e, C]
  have hR : (fun u => f4TripleGen (φ_e i j u 1) (φ_e j l u 1) (φ_e l i u 1)
      (G_e i j u) (G_e j l u) (G_e i l u)) =
      fun u => f1ZSmul e (f4TripleGen (φ i j (u * e) 1) (φ j l (u * e) 1) (φ l i (u * e) 1)
        (G i j (u * e)) (G j l (u * e)) (G i l (u * e))) := by
    funext u
    unfold f4TripleGen f4TripleAuto
    simp only [hMap, hG, hLin]
    funext d y p
    simp only [f1ZSmul, f1ZSub, f1ZAdd]
    ring
  rw [hR]
  exact time_negative (fun b => f4TripleGen (φ i j b 1) (φ j l b 1) (φ l i b 1)
    (G i j b) (G j l b) (G i l b)) e s

end ProjectiveTwistorEinsteinGerms.Cards

end
