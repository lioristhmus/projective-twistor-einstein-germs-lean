module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_integer_module_evolution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped BigOperators Matrix

private def sg2DirQ (i : Fin 2) : G1ModPt := (Pi.single i 1, 0)


private def sg2DirD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (f : E → ℂ) : E → ℂ :=
  fun x => fderiv ℂ f x v


private lemma sg2ModDq_eq (i : Fin 2) : g1ModDq i = sg2DirD (sg2DirQ i) := rfl

private lemma sg2HigherDropOp_zero (B : F1ZSym) (Δ : ℕ) (qt : G1ModPt) :
    g2HigherDropOp B Δ (fun _ => 0) qt = 0 := by
  unfold g2HigherDropOp
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun h _ =>
    Finset.sum_eq_zero fun b0 _ => ?_
  have hQ0 : g1ModIterQ ![b0, Δ + 1 - l - h - b0] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
    unfold g1ModIterQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sg2ModDq_eq]
    have hiter0 : ∀ (v : G1ModPt) (k : ℕ), (sg2DirD v)^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
      intro v k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        funext x; simp [sg2DirD]
    rw [hiter0, hiter0]
  have hW0 : ∀ k : ℕ, g1WeylZ^[k] (fun _ : G1ModPt => (0 : ℂ)) = fun _ => 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x; simp [g1WeylZ, g1ModDt]
  have hmul0 : (fun x : G1ModPt => x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) *
      g1ModIterQ ![b0, Δ + 1 - l - h - b0] (fun _ => 0) x) = fun _ => 0 := by
    rw [hQ0]; funext x; simp
  dsimp only; rw [hmul0, hW0 h, mul_zero]


private def zeroPad (s : ℕ) (m : G1ModForm) : G1ModForm :=
  fun k q t => if k < s then 0 else m (k-s) q t

private lemma zeroPad_succ (s : ℕ) (m : G1ModForm) :
    zeroPad (s+1) m = zeroPad 1 (zeroPad s m) := by
  funext k q t
  cases k with
  | zero => simp [zeroPad]
  | succ k =>
    by_cases h : k < s
    · simp [zeroPad, show k + 1 < s + 1 by omega, h]
    · simp [zeroPad, show ¬ k + 1 < s + 1 by omega, h,
        show k + 1 - (s + 1) = k - s by omega]

private lemma interaction_pad_one (hEngine : T_g_2b_inter_engine_v1)
    (B : ℂ → F1ZSym) (χ η : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (m : G1ModForm) (a : ℂ) :
    g2InteractionEvol B χ η lam J (zeroPad 1 m) a =
      zeroPad 1 (g2InteractionEvol B χ η lam J m a) := by
  let V (f : G1ModForm) := g2InteractionPrefix B χ η lam J f
  let T (b : ℂ) (d : ℕ) (g : G1ModPt → ℂ) :=
    g2HalfFormPullInv (η b) (lam b) (J b) (g2HigherDropOp (B b) (d+1)
      (g2HalfFormPull (χ b) (lam b) (J b) g))
  have hT0 (b : ℂ) (d : ℕ) (p : G1ModPt) : T b d (fun _ => 0) p = 0 := by
    have hp : g2HalfFormPull (χ b) (lam b) (J b) (fun _ => 0) = fun _ => 0 := by
      funext q
      simp [g2HalfFormPull]
    simp [T,hp,g2HalfFormPullInv,sg2HigherDropOp_zero]
  have h0 (b : ℂ) : V (zeroPad 1 m) 0 0 b = fun _ => 0 := by
    funext p
    simp [V,g2InteractionPrefix,zeroPad]
  have hRec (f : G1ModForm) (n : ℕ) (b : ℂ) (p : G1ModPt) :
      V f (n+1) (n+1) b p = f (n+1) p.1 p.2 + ∫ u in (0 : ℝ)..1,
        b * ∑ d ∈ Finset.range (n+1), T ((u : ℂ)*b) d (V f (n-d) (n-d) ((u : ℂ)*b)) p :=
    hEngine.1.2.1 B χ η lam J f n b p
  have hRecShift (n : ℕ) :
      ∀ b, V (zeroPad 1 m) (n+1) (n+1) b = V m n n b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b
      funext p
      rw [hRec]
      cases n with
      | zero =>
        simp [h0,hT0,V,g2InteractionPrefix,zeroPad]
      | succ n =>
        have hSum (u : ℝ) :
            (∑ d ∈ Finset.range (n+1+1),
              T ((u : ℂ)*b) d (V (zeroPad 1 m) (n+1-d) (n+1-d) ((u : ℂ)*b)) p) =
            ∑ d ∈ Finset.range (n+1), T ((u : ℂ)*b) d (V m (n-d) (n-d) ((u : ℂ)*b)) p := by
          rw [Finset.sum_range_succ]
          simp only [Nat.sub_self,h0,hT0,add_zero]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdn := Finset.mem_range.mp hd
          have hs : n+1-d = n-d+1 := by omega
          rw [hs,ih (n-d) (by omega)]
        rw [hRec]
        simp only [zeroPad,show ¬ n+1+1 < 1 by omega,ite_false,
          show n+1+1-1 = n+1 by omega]
        congr 1
        exact congrArg (fun f : ℝ → ℂ => ∫ u in (0 : ℝ)..1, f u)
          (funext fun u => congrArg (b * ·) (hSum u))
  funext k q t
  cases k with
  | zero => simp [g2InteractionEvol,zeroPad,show g2InteractionPrefix B χ η lam J
      (zeroPad 1 m) 0 0 a (q,t) = 0 from congrFun (h0 a) (q,t)]
  | succ k => simpa [g2InteractionEvol,zeroPad] using congrFun (hRecShift k a) (q,t)

private lemma evol_pad (hEngine : T_g_2b_inter_engine_v1)
    (B : ℂ → F1ZSym) (χ η : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (a : ℂ) (s : ℕ) (m : G1ModForm) :
    g2TangentEvol B χ η lam J (zeroPad s m) a =
      zeroPad s (g2TangentEvol B χ η lam J m a) := by
  have h (s : ℕ) : g2InteractionEvol B χ η lam J (zeroPad s m) a =
      zeroPad s (g2InteractionEvol B χ η lam J m a) := by
    induction s with
    | zero => simp only [show ∀ f, zeroPad 0 f = f from fun f => by funext; simp [zeroPad]]
    | succ s ih =>
      rw [zeroPad_succ,interaction_pad_one hEngine,ih,← zeroPad_succ]
  funext k q t
  unfold g2TangentEvol
  rw [h s]
  by_cases hk : k < s <;> simp [zeroPad,hk,g2HalfFormPull,g1ModPiece]

private lemma angular_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma model_cone (V : Set G1Q) (p : G1ModPt) :
    ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V ↔ p ∈ g1ConeDom V := by
  simp [h1SymbolCone,g1ConeDom,angular_eta]

private lemma transfer_local (hEngine : T_g_2b_inter_engine_v1)
    {D : Set ℂ} {V₀ V₁ V₂ V_B : Set G1Q}
    {B : ℂ → F1ZSym} {χ η : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ}
    (hFlow : g2IsTangentConeFlow D V₀ V₁ V₂ V_B B χ η lam J)
    {a : ℂ} (ha : a ∈ D) {V : Set G1Q} (hV : IsOpen V) (hV₂ : V ⊆ V₂)
    {m n : G1ModForm} (he : g1ModEqOn (g1ConeDom V) m n) :
    g1ModEqOn (g1ConeDom (V₁ ∩ χ a ⁻¹' V))
      (g2TangentEvol B χ η lam J m a) (g2TangentEvol B χ η lam J n a) := by
  rcases hFlow with ⟨_,_,hStar,_,_,_,hB,_,h12,h2B,hχ,_,hLam,_,
    _,_,hImg,hNonzero,_,_⟩
  have hχC (u : ℂ) (hu : u ∈ D) : ContinuousOn (χ u) V_B :=
    continuousOn_pi.mpr fun i q hq =>
      ((hχ i (u,q) ⟨hu,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hLamC (u : ℂ) (hu : u ∈ D) : ContinuousOn (lam u) V_B := fun q hq =>
    ((hLam (u,q) ⟨hu,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hLoc := hEngine.2.1 D V V_B B χ η lam J m n hV hB hStar hχC
    (fun u hu q hq => (hImg u hu q (hV₂ hq)).2.1)
    (fun u hu q hq => (hImg u hu q (hV₂ hq)).2.2.2)
    hLamC (fun u hu q hq => (hNonzero u hu q hq).1) he
  intro k p hp
  have hLa := (hNonzero a ha p.1 (h2B (h12 hp.1.1))).1
  have h := hLoc k a ha (χ a p.1,lam a p.1 * p.2) ⟨hp.1.2,mul_ne_zero hLa hp.2⟩
  exact congrArg (J a p.1 * ·) h

private lemma form_pad (s : ℕ) (d : ℤ) (V : Set G1Q) (v : OpModSec)
    (hv : opModInFiltration d (h1SymbolCone V) v) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form (d+(s : ℤ)) v)
      (zeroPad s (opModToH3Form d v)) := by
  intro k p hp
  change v (d+(s : ℤ)-(k : ℤ)) (p.1 0,p.1 1) p.2 = zeroPad s (opModToH3Form d v) k p.1 p.2
  by_cases hk : k < s
  · rw [zeroPad,ite_eq_left hk]
    exact hv _ (by omega) _ ((model_cone V p).2 hp)
  · rw [zeroPad,ite_eq_right hk,opModToH3Form]
    congr 1
    omega

private lemma from_form_pad (s : ℕ) (d : ℤ) (m : G1ModForm) :
    opModOfH3Form (d+(s : ℤ)) (zeroPad s m) = opModOfH3Form d m := by
  funext k q t
  by_cases h₁ : k ≤ d+(s : ℤ)
  · by_cases h₂ : k ≤ d
    · simp [opModOfH3Form,h₁,h₂,zeroPad,show ¬ (d+(s : ℤ)-k).toNat < s by omega,
        show (d+(s : ℤ)-k).toNat-s = (d-k).toNat by omega]
    · simp [opModOfH3Form,h₁,h₂,zeroPad,show (d+(s : ℤ)-k).toNat < s by omega]
  · simp [opModOfH3Form,h₁,show ¬ k ≤ d by omega]

private lemma from_form_eq {d : ℤ} {V : Set G1Q} {m n : G1ModForm}
    (h : g1ModEqOn (g1ConeDom V) m n) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d m) (opModOfH3Form d n) := by
  intro k p hp
  by_cases hk : k ≤ d
  · simp only [opModOfH3Form,ite_eq_left hk]
    exact h (d-k).toNat (![p.1.1,p.1.2],p.2) ⟨hp.1,hp.2⟩
  · simp [opModOfH3Form,hk]

private lemma form_eq {d : ℤ} {V : Set G1Q} {v w : OpModSec}
    (h : opModEqOn (h1SymbolCone V) v w) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d v) (opModToH3Form d w) :=
  fun _ p hp => h _ _ ((model_cone V p).2 hp)

private lemma from_form_roundtrip {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (hv : opModInFiltration d (h1SymbolCone V) v) :
    opModEqOn (h1SymbolCone V) (opModOfH3Form d (opModToH3Form d v)) v := by
  intro k p hp
  by_cases hk : k ≤ d
  · simp only [opModOfH3Form,opModToH3Form,ite_eq_left hk]
    rw [show d - ((d-k).toNat : ℤ) = k by omega]
    rfl
  · rw [opModOfH3Form,ite_eq_right hk]
    exact (hv k (by omega) p hp).symm

theorem S_g_2_integer_module_evolution_v1_v1
    (hEngine : T_g_2b_inter_engine_v1) : T_g_2_integer_module_evolution_v1 := by
  classical
  intro B χ η lam J S SInv Z
  refine ⟨fun a s m => ⟨evol_pad hEngine B χ η lam J a s m,
    evol_pad hEngine (g2RevOp B a) (g2RevChi χ η a) (g2RevChiInv χ η a)
      (g2RevLam χ η lam a) (g2RevJ χ η J a) a s m⟩,?_⟩
  intro D V₀ V₁ V₂ V_B hFlow V hV hV₂ Eval
  let E (a : ℂ) (v : OpModSec) :=
    if hd : ∃ d, opModIsAnalytic d (h1SymbolCone V) v then
      opModOfH3Form hd.choose (S a (opModToH3Form hd.choose v))
    else fun _ _ _ => 0
  have hLocal (a : ℂ) (ha : a ∈ D) {m n : G1ModForm}
      (he : g1ModEqOn (g1ConeDom V) m n) :
      g1ModEqOn (g1ConeDom (Eval a)) (S a m) (S a n) :=
    transfer_local hEngine hFlow ha hV hV₂ he
  have hPad (a : ℂ) (ha : a ∈ D) (v : OpModSec) (d : ℤ) (s : ℕ)
      (hv : opModInFiltration d (h1SymbolCone V) v) :
      opModEqOn (h1SymbolCone (Eval a))
        (opModOfH3Form (d+(s : ℤ)) (S a (opModToH3Form (d+(s : ℤ)) v)))
        (opModOfH3Form d (S a (opModToH3Form d v))) := by
    have h := from_form_eq (d := d+(s : ℤ)) (hLocal a ha (form_pad s d V v hv))
    rw [show S a (zeroPad s (opModToH3Form d v)) = zeroPad s (S a (opModToH3Form d v)) from
      evol_pad hEngine B χ η lam J a s _,from_form_pad] at h
    exact h
  have hCompare (a : ℂ) (ha : a ∈ D) (v : OpModSec) (d e : ℤ)
      (hd : opModInFiltration d (h1SymbolCone V) v)
      (he : opModInFiltration e (h1SymbolCone V) v) :
      opModEqOn (h1SymbolCone (Eval a))
        (opModOfH3Form e (S a (opModToH3Form e v)))
        (opModOfH3Form d (S a (opModToH3Form d v))) := by
    by_cases h : d ≤ e
    · have hh := hPad a ha v d (e-d).toNat hd
      rwa [show d+((e-d).toNat : ℤ) = e by omega] at hh
    · have hh := hPad a ha v e (d-e).toNat he
      rw [show e+((d-e).toNat : ℤ) = d by omega] at hh
      exact fun k p hp => (hh k p hp).symm
  have hEval (a : ℂ) (ha : a ∈ D) (d : ℤ) (v : OpModSec)
      (hv : opModIsAnalytic d (h1SymbolCone V) v) :
      opModEqOn (h1SymbolCone (Eval a)) (E a v) (opModOfH3Form d (S a (opModToH3Form d v))) := by
    unfold E
    split_ifs with hd
    · exact hCompare a ha v d hd.choose hv.1 hd.choose_spec.1
    · exact (hd ⟨d,hv⟩).elim
  have h0 : (0 : ℂ) ∈ D := hFlow.2.1
  have hInit : ∀ q ∈ V_B, χ 0 q = q ∧ lam 0 q = 1 ∧ J 0 q = 1 := by
    rcases hFlow with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hInit,_⟩
    exact hInit
  have h12 : V₁ ⊆ V₂ := hFlow.2.2.2.2.2.2.2.2.1
  have h1B : V₁ ⊆ V_B := h12.trans hFlow.2.2.2.2.2.2.2.2.2.1
  refine ⟨E,hEval,?_,?_,?_⟩
  · intro a ha L hLo hLs d v w hv hw he k p hp
    have hp₁ : p ∈ h1SymbolCone (Eval a) := ⟨⟨hp.1.1,hLs hp.1.2⟩,hp.2⟩
    have h := from_form_eq (d := d)
      (transfer_local hEngine hFlow ha hLo (hLs.trans hV₂) (form_eq (d := d) he))
    exact (hEval a ha d v hv k p hp₁).trans ((h k p hp).trans (hEval a ha d w hw k p hp₁).symm)
  · intro d v hv k p hp
    have hF : g1ModEqOn (g1ConeDom (Eval 0)) (S 0 (opModToH3Form d v)) (opModToH3Form d v) := by
      intro n q hq
      have h := hInit q.1 (h1B hq.1.1)
      change J 0 q.1 * g2InteractionPrefix B χ η lam J (opModToH3Form d v) n n 0
        (χ 0 q.1,lam 0 q.1 * q.2) = _
      rw [h.1,h.2.1,h.2.2,one_mul,one_mul,hEngine.1.2.2]
    have hv₁ : opModInFiltration d (h1SymbolCone (Eval 0)) v := by
      intro l hl w hw
      have hi := (hInit _ (h1B hw.1.1)).1
      apply hv.1 l hl w
      refine ⟨?_,hw.2⟩
      have he : χ 0 ![w.1.1,w.1.2] ∈ V := hw.1.2
      rwa [hi] at he
    exact (hEval 0 h0 d v hv k p hp).trans
      ((from_form_eq hF k p hp).trans (from_form_roundtrip hv₁ k p hp))
  · intro a ha d v hv p hp
    rw [hEval a ha d v hv d _ ((model_cone (Eval a) p).2 hp)]
    change opModOfH3Form d (g2TangentEvol B χ η lam J (opModToH3Form d v) a) d
      (p.1 0,p.1 1) p.2 = _
    simp [opModOfH3Form,angular_eta,g2TangentEvol,g2HalfFormPull,g1ModPiece,
      g2InteractionEvol,g2InteractionPrefix,opModToH3Form]

end ProjectiveTwistorEinsteinGerms.Cards
