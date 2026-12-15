module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_shared_normalized_three_edges_v2_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_three_evolved_calibrated_edges_v2_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_normalized_fixed_volterra_on_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_volterra_and_g1_buffers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_three_edge_leading_and_parent_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2c_evol_properties_v1

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology

private lemma angle_eta (q : G1Q) : (![q 0, q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma cone_eq (V : Set G1Q) : opModToH3Set (h1SymbolCone V) = g1ConeDom V := by
  ext ⟨q, t⟩
  simp [opModToH3Set, h1SymbolCone, g1ConeDom, angle_eta]

private lemma present_read (d : ℤ) (f : G1ModForm) :
    opModToH3Form d (opModOfH3Form d f) = f := by
  funext n q t
  simp [opModToH3Form, opModOfH3Form, show d - (n : ℤ) ≤ d by omega, angle_eta]

private lemma presented_g1_analytic {V : Set G1Q} {d : ℤ} {f : G1ModForm}
    (h : g1ModIsAnalytic d (g1ConeDom V) f) :
    opModIsAnalytic d (h1SymbolCone V) (opModOfH3Form d f) := by
  refine ⟨fun k hk p hp => by simp [opModOfH3Form, show ¬ k ≤ d by omega], ?_⟩
  rw [cone_eq, present_read]
  exact h

private lemma read_presented_g1_section {V : Set G1Q} {d : ℤ} {v : OpModSec} {f : G1ModForm}
    (h : opModEqOn (h1SymbolCone V) v (opModOfH3Form d f)) :
    g1ModEqOn (g1ConeDom V) (opModToH3Form d v) f := by
  have h1 : g1ModEqOn (g1ConeDom V) (opModToH3Form d v) (opModToH3Form d (opModOfH3Form d f)) := by
    intro n p hp
    apply h (d - n) ((p.1 0, p.1 1), p.2)
    change (![p.1 0, p.1 1] : G1Q) ∈ V ∧ p.2 ≠ 0
    rw [angle_eta]
    exact hp
  simpa only [present_read] using h1

private lemma angle_of_axis_in_tube {V : Set G1Q} {r s : ℝ} {q : G1Q}
    (h : h4ReferenceSkyPhaseV1 q 1 ∈ g1Tube V r s) : q ∈ V := by
  have hp : h4ReferenceSkyPhaseV1 q 1 = (![0, q 0, q 1], ![1, 0, 0]) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [h4ReferenceSkyPhaseV1, f1ContactToPhase, h2ToP9Pt]
  rw [hp] at h
  have hq : (![q 0, q 1] : G1Q) ∈ V := h.2.1
  rwa [angle_eta] at hq

private lemma analytic_section_mono {d : ℤ} {V' V : Set G1Q} {f : G1ModForm}
    (hV' : IsOpen V') (hV : V' ⊆ V) (h : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModIsAnalytic d (g1ConeDom V') f := by
  have hSub : g1ConeDom V' ⊆ g1ConeDom V := fun _ p => ⟨hV p.1, p.2⟩
  exact ⟨hV'.prod isOpen_ne, fun _ hp _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(h.2.2.2.1 r).1.mono hSub, fun p hp => (h.2.2.2.1 r).2 p (hSub hp)⟩,
    fun K hK hKV => h.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma fderiv_const_mul_uncond (c : ℂ) (f : G1ModPt → ℂ) (x : G1ModPt) :
    fderiv ℂ (fun y => c * f y) x = c • fderiv ℂ f x := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun y : G1ModPt => (0 : ℂ) * f y) = fun _ => (0 : ℂ) := by
      funext y; exact zero_mul _
    rw [h0, (hasFDerivAt_const (0 : ℂ) x).fderiv]
    apply ContinuousLinearMap.ext; intro v; exact (zero_mul _).symm
  · by_cases hf : DifferentiableAt ℂ f x
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℂ (fun y => c * f y) x := by
        intro h
        apply hf
        have h' : (fun y : G1ModPt => c⁻¹ * (c * f y)) = f := by
          funext y; exact inv_mul_cancel_left₀ hc (f y)
        rw [← h']
        exact h.const_mul c⁻¹
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf]
      apply ContinuousLinearMap.ext; intro v; exact (mul_zero _).symm

private lemma g1ModDq_smul (i : Fin 2) (c : ℂ) (f : G1ModPt → ℂ) :
    g1ModDq i (fun qt => c * f qt) = fun qt => c * g1ModDq i f qt := by
  funext qt
  unfold g1ModDq
  rw [fderiv_const_mul_uncond]
  rfl

private lemma g1ModDt_smul (c : ℂ) (f : G1ModPt → ℂ) :
    g1ModDt (fun qt => c * f qt) = fun qt => c * g1ModDt f qt := by
  funext qt
  unfold g1ModDt
  rw [fderiv_const_mul_uncond]
  rfl

private lemma g1ModDq_iter_smul (i : Fin 2) (k : ℕ) (c : ℂ) (f : G1ModPt → ℂ) :
    (g1ModDq i)^[k] (fun qt => c * f qt) = fun qt => c * (g1ModDq i)^[k] f qt := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, g1ModDq_smul]

private lemma g1ModIterQ_smul (β : Fin 2 → ℕ) (c : ℂ) (f : G1ModPt → ℂ) :
    g1ModIterQ β (fun qt => c * f qt) = fun qt => c * g1ModIterQ β f qt := by
  unfold g1ModIterQ
  rw [g1ModDq_iter_smul, g1ModDq_iter_smul]

private lemma g1WeylZ_smul (c : ℂ) (f : G1ModPt → ℂ) :
    g1WeylZ (fun qt => c * f qt) = fun qt => c * g1WeylZ f qt := by
  funext qt
  unfold g1WeylZ
  rw [g1ModDt_smul]
  ring

private lemma g1WeylZ_iter_smul (h : ℕ) (c : ℂ) (f : G1ModPt → ℂ) :
    g1WeylZ^[h] (fun qt => c * f qt) = fun qt => c * g1WeylZ^[h] f qt := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, g1WeylZ_smul]

private lemma g1Act_smul (m : ℤ) (P : F1ZSym) (c : ℂ) (f : G1ModForm) :
    g1Act m P (g1ModSmul c f) = g1ModSmul c (g1Act m P f) := by
  funext r q t
  unfold g1Act g1ModSmul
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  have hPiece : g1ModPiece (fun r' q' t' => c * f r' q' t') r0 =
      fun qt => c * g1ModPiece f r0 qt := rfl
  rw [hPiece, g1ModIterQ_smul]
  have hMul : (fun qt : G1ModPt =>
      qt.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
        (c * g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) qt)) =
      fun qt : G1ModPt =>
        c * (qt.2 ^ (m - (l : ℤ) - ((b0 + (r - r0 - l - h - b0) : ℕ) : ℤ)) *
          g1ModIterQ ![b0, r - r0 - l - h - b0] (g1ModPiece f r0) qt) := by
    funext qt; ring
  rw [hMul, g1WeylZ_iter_smul]
  ring

private lemma g2HigherDropOp_smul (B : F1ZSym) (Δ : ℕ) (c : ℂ) (f : G1ModPt → ℂ) :
    g2HigherDropOp B Δ (fun qt => c * f qt) = fun qt => c * g2HigherDropOp B Δ f qt := by
  funext qt
  unfold g2HigherDropOp
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun h _ =>
    Finset.sum_congr rfl fun b0 _ => ?_
  rw [g1ModIterQ_smul]
  have hMul : (fun x : G1ModPt =>
      x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) *
        (c * g1ModIterQ ![b0, Δ + 1 - l - h - b0] f x)) =
      fun x : G1ModPt =>
        c * (x.2 ^ (1 - (l : ℤ) - ((b0 + (Δ + 1 - l - h - b0) : ℕ) : ℤ)) *
          g1ModIterQ ![b0, Δ + 1 - l - h - b0] f x) := by
    funext x; ring
  rw [hMul, g1WeylZ_iter_smul]
  ring

private lemma g2InteractionPrefix_smul
    (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (c : ℂ) (m : G1ModForm) (r : ℕ) :
    ∀ k a qt, g2InteractionPrefix B χ χInv lam J (g1ModSmul c m) r k a qt =
      c * g2InteractionPrefix B χ χInv lam J m r k a qt := by
  induction r with
  | zero =>
    intro k a qt
    unfold g2InteractionPrefix g1ModSmul
    split_ifs <;> ring
  | succ r ih =>
    intro k a qt
    simp only [g2InteractionPrefix]
    split_ifs
    · exact ih k a qt
    · have hHead : g1ModSmul c m (r + 1) qt.1 qt.2 = c * m (r + 1) qt.1 qt.2 := rfl
      rw [hHead, mul_add, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hSum : ∀ d : ℕ,
          g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
            (g2HigherDropOp (B ((s : ℂ) * a)) (d + 1)
              (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                (g2InteractionPrefix B χ χInv lam J (g1ModSmul c m) r (r - d) ((s : ℂ) * a)))) qt =
          c * g2HalfFormPullInv (χInv ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
            (g2HigherDropOp (B ((s : ℂ) * a)) (d + 1)
              (g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
                (g2InteractionPrefix B χ χInv lam J m r (r - d) ((s : ℂ) * a)))) qt := by
        intro d
        have hPrev : g2InteractionPrefix B χ χInv lam J (g1ModSmul c m) r (r - d) ((s : ℂ) * a) =
            fun x => c * g2InteractionPrefix B χ χInv lam J m r (r - d) ((s : ℂ) * a) x := by
          funext x; exact ih (r - d) ((s : ℂ) * a) x
        have hPull : g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
            (fun x => c * g2InteractionPrefix B χ χInv lam J m r (r - d) ((s : ℂ) * a) x) =
            fun x => c * g2HalfFormPull (χ ((s : ℂ) * a)) (lam ((s : ℂ) * a)) (J ((s : ℂ) * a))
              (g2InteractionPrefix B χ χInv lam J m r (r - d) ((s : ℂ) * a)) x := by
          funext x; unfold g2HalfFormPull; ring
        rw [hPrev, hPull, g2HigherDropOp_smul]
        unfold g2HalfFormPullInv; ring
      simp_rw [hSum, ← Finset.mul_sum]
      ring
    · ring

private lemma g2TangentEvol_smul
    (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (c : ℂ) (m : G1ModForm) (a : ℂ) :
    g2TangentEvol B χ χInv lam J (g1ModSmul c m) a =
      g1ModSmul c (g2TangentEvol B χ χInv lam J m a) := by
  funext r q t
  change J a q * g2InteractionPrefix B χ χInv lam J (g1ModSmul c m) r r a (χ a q, lam a q * t) =
    c * (J a q * g2InteractionPrefix B χ χInv lam J m r r a (χ a q, lam a q * t))
  rw [g2InteractionPrefix_smul]
  ring

private lemma g2TangentEvolInv_smul
    (B : ℂ → F1ZSym) (χ χInv : ℂ → G1Q → G1Q) (lam J : ℂ → G1Q → ℂ)
    (a0 : ℂ) (c : ℂ) (m : G1ModForm) :
    g2TangentEvolInv B χ χInv lam J a0 (g1ModSmul c m) =
      g1ModSmul c (g2TangentEvolInv B χ χInv lam J a0 m) :=
  g2TangentEvol_smul _ _ _ _ _ c m a0

private lemma analytic_smul {d : ℤ} {W : Set G1ModPt} {f : G1ModForm} (c : ℂ)
    (h : g1ModIsAnalytic d W f) : g1ModIsAnalytic d W (g1ModSmul c f) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun r => ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    exact analyticAt_const.mul ((h.2.2.2.1 r).1 p hp)
  · intro qt hqt k hk
    have hHom : f r qt.1 (k * qt.2) = k ^ (d - r) * f r qt.1 qt.2 := (h.2.2.2.1 r).2 qt hqt k hk
    change c * f r qt.1 (k * qt.2) = k ^ (d - r) * (c * f r qt.1 qt.2)
    rw [hHom]
    ring
  · intro K hK hKW
    obtain ⟨M, A, hM, hA, hG⟩ := h.2.2.2.2 K hK hKW
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
    change ‖c * f r qt.1 qt.2‖ ≤ (‖c‖ * M) * A ^ r * (r.factorial : ℝ)
    rw [norm_mul, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hG r qt hqt) (norm_nonneg c)

private lemma guard_smul {U : Set F1PhasePt} {Ws Wt : Set G1ModPt}
    {ψ : F1ZSym → F1ZSym} {raw : ℤ → G1ModForm → G1ModForm} (c : ℂ)
    (h : H3BufGuard U Ws Wt ψ raw) :
    H3BufGuard U Ws Wt ψ (fun d f => g1ModSmul c (raw d f)) := by
  refine ⟨?_, fun d f hf => analytic_smul c (h.2.1 d f hf), ?_, ?_, ?_⟩
  · intro d f g hf hg he r qt hqt
    exact congrArg (c * ·) (h.1 d f g hf hg he r qt hqt)
  · intro d f g hf hg r qt hqt
    change c * raw d (g1ModAdd f g) r qt.1 qt.2 =
      c * raw d f r qt.1 qt.2 + c * raw d g r qt.1 qt.2
    rw [h.2.2.1 d f g hf hg r qt hqt]
    exact mul_add c _ _
  · intro d k f hf r qt hqt
    change c * raw d (g1ModSmul k f) r qt.1 qt.2 = k * (c * raw d f r qt.1 qt.2)
    rw [h.2.2.2.1 d k f hf r qt hqt]
    change c * (k * raw d f r qt.1 qt.2) = k * (c * raw d f r qt.1 qt.2)
    ring
  · intro m d P f hP hf r qt hqt
    change c * raw (m + d) (g1Act m P f) r qt.1 qt.2 =
      g1Act m (ψ P) (g1ModSmul c (raw d f)) r qt.1 qt.2
    rw [g1Act_smul, h.2.2.2.2 m d P f hP hf r qt hqt]
    rfl

private lemma jac_congr_open {V : Set G1Q} {f g : G1Q → G1Q} {q : G1Q}
    (hV : IsOpen V) (hq : q ∈ V) (hfg : EqOn f g V) : g2JacQ f q = g2JacQ g q := by
  ext i j
  have he : (fun x => f x i) =ᶠ[𝓝 q] (fun x => g x i) :=
    Filter.eventuallyEq_of_mem (hV.mem_nhds hq) fun x hx => congrFun (hfg hx) i
  change fderiv ℂ (fun x => f x i) q (Pi.single j 1) =
    fderiv ℂ (fun x => g x i) q (Pi.single j 1)
  rw [he.fderiv_eq]

private lemma mf_smul {N : Set F1PhasePt} {V : Set G1Q} {φ : F1ZSym → F1ZSym}
    {M : OpModSec → OpModSec}
    (hSemi : h4IsOpModSemiOn N (h1SymbolCone V) (h1SymbolCone V) h4GermStdModAct h4GermStdModAct φ M)
    {d : ℤ} {c : ℂ} {f : G1ModForm} (hf : g1ModIsAnalytic d (g1ConeDom V) f) :
    g1ModEqOn (g1ConeDom V)
      (opModToH3Form d (M (opModOfH3Form d (g1ModSmul c f))))
      (g1ModSmul c (opModToH3Form d (M (opModOfH3Form d f)))) := by
  have hOf : opModOfH3Form d (g1ModSmul c f) = opModSmul c (opModOfH3Form d f) := by
    funext k q t
    by_cases hk : k ≤ d <;> simp [opModOfH3Form, opModSmul, g1ModSmul, hk]
  have hEq := hSemi.2.2.1 d c (opModOfH3Form d f) (presented_g1_analytic hf)
  intro r qt hqt
  rw [hOf]
  have hpt : ((qt.1 0, qt.1 1), qt.2) ∈ h1SymbolCone V := by
    change (![qt.1 0, qt.1 1] : G1Q) ∈ V ∧ qt.2 ≠ 0
    rw [angle_eta]
    exact hqt
  exact hEq (d - r) ((qt.1 0, qt.1 1), qt.2) hpt

private lemma symbol_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hO : IsOpen V) (hC : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd p hp => hP.1 d hd p (hVU hp), hO, hC,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun p hp => (hP.2.2.2.1 r).2 p (hVU hp)⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private lemma guard_window_mono
    {U U' : Set F1PhasePt} {Vs Vs' Vt Vt' : Set G1Q}
    {φ : F1ZSym → F1ZSym} {τ : ℤ → G1ModForm → G1ModForm}
    (hU : IsOpen U) (hUc : f1IsConic U) (hUU' : U ⊆ U') (hVs : IsOpen Vs) (hVs' : Vs ⊆ Vs')
    (hVt' : IsOpen Vt') (hVt : Vt' ⊆ Vt)
    (hτ : H3BufGuard U (g1ConeDom Vs) (g1ConeDom Vt) φ τ) :
    H3BufGuard U' (g1ConeDom Vs') (g1ConeDom Vt') φ τ := by
  have hIn : g1ConeDom Vs ⊆ g1ConeDom Vs' := fun _ p => ⟨hVs' p.1, p.2⟩
  have hOut : g1ConeDom Vt' ⊆ g1ConeDom Vt := fun _ p => ⟨hVt p.1, p.2⟩
  have hf (d : ℤ) (f : G1ModForm) (h : g1ModIsAnalytic d (g1ConeDom Vs') f) :=
    analytic_section_mono hVs hVs' h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d f g hf' hg' he r p hp
    exact hτ.1 d f g (hf d f hf') (hf d g hg') (fun n q hq => he n q (hIn hq)) r p (hOut hp)
  · intro d f hf'
    exact analytic_section_mono hVt' hVt (hτ.2.1 d f (hf d f hf'))
  · intro d f g hf' hg' r p hp
    exact hτ.2.2.1 d f g (hf d f hf') (hf d g hg') r p (hOut hp)
  · intro d c f hf' r p hp
    exact hτ.2.2.2.1 d c f (hf d f hf') r p (hOut hp)
  · intro m d P f hP hf' r p hp
    exact hτ.2.2.2.2 m d P f (symbol_mono hU hUc hUU' hP) (hf d f hf') r p (hOut hp)

private theorem phase_tube_inside {W : Set F1PhasePt} (hW : IsOpen W) (hWc : f1IsConic W)
    (hp : h4ReferenceSkyPhaseV1 0 1 ∈ W) :
    ∃ r > 0, ∀ s, 0 < s → s ≤ r → g1Tube (ball (0 : G1Q) s) s s ⊆ W := by
  let lift := fun z : H2ContactPt => (![z.1, z.2.1 0, z.2.1 1], ![1, z.2.2 0, z.2.2 1])
  have hLift : Continuous lift := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_fst
      · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
      · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)
    · apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_const
      · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
      · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  have hZero : lift 0 = h4ReferenceSkyPhaseV1 0 1 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> rfl
    · fin_cases i
      · rfl
      · change (0 : ℂ) = 1 * 0; simp
      · change (0 : ℂ) = 1 * 0; simp
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.mp ((hW.preimage hLift).mem_nhds
    (show (0 : H2ContactPt) ∈ lift ⁻¹' W from by rw [mem_preimage, hZero]; exact hp))
  refine ⟨r, hr, fun s hs hsr p hp' => ?_⟩
  obtain ⟨hne, hq, hz, hθ₁, hθ₂⟩ := hp'
  let z : H2ContactPt := (p.1 0, g1BaseQ p, g1Theta p)
  have hz' : z ∈ ball (0 : H2ContactPt) s := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def]
    refine max_lt hz (max_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hq) ?_)
    rw [pi_norm_lt_iff hs]
    intro i
    fin_cases i <;> assumption
  have hw := hrSub (ball_subset_ball hsr hz')
  have hm := hWc (lift z) hw (p.2 0) hne
  have he : ((lift z).1, p.2 0 • (lift z).2) = p := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> rfl
    · fin_cases i
      · change p.2 0 * 1 = p.2 0; exact mul_one _
      · change p.2 0 * (p.2 1 / p.2 0) = p.2 1; field_simp
      · change p.2 0 * (p.2 2 / p.2 0) = p.2 2; field_simp
  rwa [he] at hm

private lemma isOpen_tube {V : Set G1Q} {rZ rTh : ℝ} (hOV : IsOpen V) :
    IsOpen (g1Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} :=
    hOV.preimage (continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
      · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply (0 : Fin 3)).comp continuous_fst).norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    refine isOpen_iff_mem_nhds.mpr fun pt hpt => ?_
    have hc1 : ContinuousAt (fun w : F1PhasePt => ‖w.2 1 / w.2 0‖) pt :=
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    have hc2 : ContinuousAt (fun w : F1PhasePt => ‖w.2 2 / w.2 0‖) pt :=
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    filter_upwards [h1.mem_nhds hpt.1, hc1.preimage_mem_nhds (Iio_mem_nhds hpt.2.1),
      hc2.preimage_mem_nhds (Iio_mem_nhds hpt.2.2)] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have heq : g1Tube V rZ rTh = {pt | g1BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ} ∩
      {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    ext pt; simp [g1Tube]; tauto
  rw [heq]; exact (h2.inter h3).inter h4

private lemma isConic_tube (V : Set G1Q) (rZ rTh : ℝ) :
    f1IsConic (g1Tube V rZ rTh) := fun pt hpt c hc =>
  ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.2⟩

private lemma local_map_output_mono {U V V' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (h : f1IsLocalOpMap U V φ E) (hO : IsOpen V') (hC : f1IsConic V') (hVU : V' ⊆ V) :
    f1IsLocalOpMap U V' φ E :=
  ⟨fun P Q hPQ n p hp => h.1 P Q hPQ n p (hVU hp),
    fun n p hp => h.2.1 n p (hVU hp),
    fun P Q n p hp => h.2.2.1 P Q n p (hVU hp),
    fun c P n p hp => h.2.2.2.1 c P n p (hVU hp),
    fun m P hP => ⟨symbol_mono hO hC hVU (h.2.2.2.2.1 m P hP).1,
      fun p hp => (h.2.2.2.2.1 m P hP).2 p (hVU hp)⟩,
    fun m n P Q hP hQ d p hp => h.2.2.2.2.2.1 m n P Q hP hQ d p (hVU hp),
    fun m P hP n p hp => h.2.2.2.2.2.2 m P hP n p (hVU hp)⟩

private lemma cone_tube_angle {V V' : Set G1Q} {a b c d : ℝ}
    (hab : V ⊆ V') (hac : a ≤ c) (hbd : b ≤ d) :
    g1Tube V a b ⊆ g1Tube V' c d :=
  fun _ h => ⟨h.1, hab h.2.1, h.2.2.1.trans_le hac, h.2.2.2.1.trans_le hbd, h.2.2.2.2.trans_le hbd⟩

private lemma physical_axis_linear (q : G1Q) (t : ℂ) :
    h4ReferenceSkyPhaseV1 q t = (![0, q 0, q 1], ![t, 0, 0]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> simp [h4ReferenceSkyPhaseV1, f1ContactToPhase, h2ToP9Pt]

private lemma tube_contains_axes {V : Set G1Q} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∀ q ∈ V, h4ReferenceSkyPhaseV1 q 1 ∈ g1Tube V r s := by
  intro q hq
  rw [physical_axis_linear]
  change (1 : ℂ) ≠ 0 ∧ ![q 0, q 1] ∈ V ∧ ‖(0 : ℂ)‖ < r ∧
    ‖(0 : ℂ) / 1‖ < s ∧ ‖(0 : ℂ) / 1‖ < s
  simpa [angle_eta, hr, hs] using hq

private lemma axis_mem_tube {V : Set G1Q} {r s : ℝ} (hV : (0 : G1Q) ∈ V)
    (hr : 0 < r) (hs : 0 < s) : h4ReferenceSkyPhaseV1 0 1 ∈ g1Tube V r s :=
  tube_contains_axes hr hs 0 hV

private lemma sheaf_phase_congr {S T : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {P Q : F1PhasePt → F1PhasePt} (hφ : f1IsSheafLocalOpMap S T φ P) (hPQ : EqOn P Q T) :
    f1IsSheafLocalOpMap S T φ Q := by
  intro V W hVo hVc hVS hWo hWc hWT hQ
  have hP : MapsTo P W V := fun p hp => (hPQ (hWT hp)).symm ▸ hQ hp
  obtain ⟨hA, hB, hC, hD, hRead, hE, hF⟩ := hφ V W hVo hVc hVS hWo hWc hWT hP
  exact ⟨hA, hB, hC, hD, fun m X hX =>
    ⟨(hRead m X hX).1, fun p hp => by
      change f1Principal m (φ X) p = f1Principal m X (Q p)
      rw [← hPQ (hWT hp)]
      exact (hRead m X hX).2 p hp⟩, hE, hF⟩

private lemma swap_time_and_parameter {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : (ℂ × MPt) × Z → ℂ} {A D : Set ℂ} {Ω Ω' : Set MPt} {W W' : Set Z}
    (hF : AnalyticOnNhd ℂ F ((A ×ˢ Ω) ×ˢ W)) (hDA : D ⊆ A) (hΩ' : Ω' ⊆ Ω) (hWW : W' ⊆ W) :
    AnalyticOnNhd ℂ (fun x : (MPt × ℂ) × Z => F ((x.1.2, x.1.1), x.2)) ((Ω' ×ˢ D) ×ˢ W') := by
  intro x hx
  let swap := fun y : (MPt × ℂ) × Z => ((y.1.2, y.1.1), y.2)
  have hSwap : AnalyticAt ℂ swap x :=
    ((analyticAt_snd.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_snd
  exact AnalyticAt.comp (f := swap) (g := F) (hF _ ⟨⟨hDA hx.1.2, hΩ' hx.1.1⟩, hWW hx.2⟩) hSwap

private lemma eval_symbol_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

private lemma contraction_phase_zero (f : ℂ × MPt × H3ModQ → ℂ) (s : ℂ) (μ : MPt)
    (p : F1PhasePt) : h4ContractionPhaseV1 f s 0 μ p = p := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [h4ContractionPhaseV1, h4ContractionDisplacementV1]
  · fin_cases i <;> simp [h4ContractionPhaseV1]

private lemma chosen_axis_eq_reference (q : G1Q) (t : ℂ) :
    h1ChosenStraighteningAxisV1 q t = h4ReferenceSkyPhaseV1 q t :=
  (physical_axis_linear q t).symm

private lemma restrict_flow_time {V₀ V₁ V₂ V_B : Set G1Q} {B : ℂ → F1ZSym}
    {χ η : ℂ → G1Q → G1Q} {lam J : ℂ → G1Q → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (h : g2IsTangentConeFlow (ball 0 R) V₀ V₁ V₂ V_B B χ η lam J) :
    g2IsTangentConeFlow (ball 0 r) V₀ V₁ V₂ V_B B χ η lam J := by
  obtain ⟨_, _, _, hV₀, hV₁, hV₂, hV_B, h₀₁, h₁₂, h₂B, hχ, hη, hLam, hJ,
    hMap01, hMap12, hMap2B, hNonzero, hInit, hDer⟩ := h
  have hD : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball hrR
  refine ⟨isOpen_ball, mem_ball_self hr, ?_, hV₀, hV₁, hV₂, hV_B, h₀₁, h₁₂, h₂B,
    fun i => (hχ i).mono (prod_mono hD Subset.rfl),
    fun i => (hη i).mono (prod_mono hD Subset.rfl),
    hLam.mono (prod_mono hD Subset.rfl), hJ.mono (prod_mono hD Subset.rfl),
    fun a ha => hMap01 a (hD ha), fun a ha => hMap12 a (hD ha),
    fun a ha => hMap2B a (hD ha), fun a ha => hNonzero a (hD ha), hInit, fun a ha => hDer a (hD ha)⟩
  intro a ha s hs
  have ha' : ‖a‖ < r := by simpa only [mem_ball, dist_zero_right] using ha
  rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg a) hs.2).trans_lt ha'

private theorem central_lead_from_unit_axis
    (hCL : H3CentralFormLeadingV1)
    {S T N : Set F1PhasePt} {V : Set G1Q}
    {P P' Ψ : F1PhasePt → F1PhasePt} {φ φInv : F1ZSym → F1ZSym} {M I : OpModSec → OpModSec}
    (hSo : IsOpen S) (hSc : f1IsConic S) (hSS : S ⊆ f1ConicSector)
    (hTo : IsOpen T) (hTc : f1IsConic T)
    (hNo : IsOpen N) (hNc : f1IsConic N) (hNS : N ⊆ f1ConicSector)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hV0 : (0 : G1Q) ∈ V)
    (hTp : h4ReferenceSkyPhaseV1 0 1 ∈ T)
    (hEq : EqOn P' P T) (hP : MapsTo P T S) (hL : LeftInvOn Ψ P T)
    (hPA : AnalyticOnNhd ℂ P' T) (hQA : AnalyticOnNhd ℂ Ψ S)
    (hPScale : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → P (p.1, c • p.2) = ((P p).1, c • (P p).2))
    (hQScale : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → Ψ (p.1, c • p.2) = ((Ψ p).1, c • (Ψ p).2))
    (hLio : h1ChosenStraighteningLiouvilleV1 P' T)
    (hAxis : ∀ q ∈ V, h1ChosenStraighteningAxisV1 q 1 ∈ T ∧
      ∃ k ≠ 0, P' (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 q k)
    (hφ : f1IsSheafLocalOpMap S T φ P) (hφI : f1IsSheafLocalOpMap T S φInv Ψ)
    (hLop : ∀ U, IsOpen U → f1IsConic U → U ⊆ S → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φInv (φ P)) P)
    (hRop : ∀ U, IsOpen U → f1IsConic U → U ⊆ T → ∀ m P, f1ZIsAnalytic m U P →
      f1ZEqOn U (φ (φInv P)) P)
    (hForward : ∀ U W, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ T → MapsTo P' W U →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D U P → h2FamilyIsAnalytic m D W (fun a => φ (P a)))
    (hBackward : ∀ U W, IsOpen U → f1IsConic U → U ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ T → MapsTo Ψ U W →
      ∀ D : Set ℂ, ∀ m P, h2FamilyIsAnalytic m D W P → h2FamilyIsAnalytic m D U (fun a => φInv (P a)))
    (hCert : ∀ A, IsOpen A → A ⊆ V →
      let W := h1SymbolCone A
      h4IsOpModSemiOn N W W h4GermStdModAct h4GermStdModAct φ M ∧
      (∀ d v, opModIsAnalytic d W v →
        opModIsAnalytic d W (M v) ∧ opModIsAnalytic d W (I v) ∧
        opModEqOn W (I (M v)) v ∧ opModEqOn W (M (I v)) v) ∧
      (∀ d v w, opModIsAnalytic d W v → opModIsAnalytic d W w → opModEqOn W v w →
        opModEqOn W (M v) (M w) ∧ opModEqOn W (I v) (I w))) :
    let c := M opModGen0 0 (0, 0) 1
    let MF := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    c ≠ 0 ∧ ∀ q ∈ V, MF 0 g1ModGen 0 q 1 = c := by
  have hTp' : h1ChosenStraighteningAxisV1 0 1 ∈ T := (chosen_axis_eq_reference 0 1).symm ▸ hTp
  have hP' : MapsTo P' T S := fun p hp => (hEq hp).symm ▸ hP hp
  have hL' : LeftInvOn Ψ P' T := fun p hp => by rw [hEq hp]; exact hL hp
  have hPScale' : ∀ p ∈ T, ∀ c : ℂ, c ≠ 0 → P' (p.1, c • p.2) = ((P' p).1, c • (P' p).2) := by
    intro p hp c hc
    rw [hEq (hTc p hp c hc), hEq hp]
    exact hPScale p hp c hc
  exact hCL S T N V P' Ψ φ φInv M I
    hSo hSc hSS hTo hTc hNo hNc hNS hVo hVc hV0 hTp' hP' hL' hPA hQA hPScale' hQScale hLio hAxis
    (sheaf_phase_congr hφ (fun p hp => (hEq hp).symm)) hφI hLop hRop hForward hBackward (hCert V hVo Subset.rfl).1
    (fun A hAo hAV => ⟨fun d v hv => ⟨((hCert A hAo hAV).2.1 d v hv).1, ((hCert A hAo hAV).2.1 d v hv).2.2.1⟩,
      fun d v w hv hw he => ((hCert A hAo hAV).2.2 d v w hv hw he).2⟩)

private theorem lead_from_actual_integer_read
    (hG1 : T_g_1_local_model_v1) (hFlowLead : H3FlowLeadingAndRescaleV1)
    {V_s V_t : Set G1Q} {c : ℂ}
    {χ : G1Q → G1Q} {lam J : G1Q → ℂ} {M T : OpModSec → OpModSec} {S : G1ModForm → G1ModForm}
    (hV_s : IsOpen V_s) (hχ : MapsTo χ V_t V_s) (hLam : ∀ q ∈ V_t, lam q ≠ 0) :
    let v := opModOfH3Form 0 g1ModGen
    let Mf := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    g1ModIsAnalytic 0 (g1ConeDom V_s) (Mf 0 g1ModGen) →
    (∀ q ∈ V_s, Mf 0 g1ModGen 0 q 1 = c) →
    (opModIsAnalytic 0 (h1SymbolCone V_s) v →
      opModEqOn (h1SymbolCone V_t) (T v) (opModOfH3Form 0 (S (Mf 0 g1ModGen)))) →
    (opModIsAnalytic 0 (h1SymbolCone V_s) v →
      ∀ qt ∈ g1ConeDom V_t, T v 0 (qt.1 0, qt.1 1) qt.2 =
        J qt.1 * (M v) 0 (χ qt.1 0, χ qt.1 1) (lam qt.1 * qt.2)) →
    ∀ qt ∈ g1ConeDom V_t, g3LeadingCoeff (fun f => S (Mf 0 f)) qt = J qt.1 * c := by
  intro v Mf hM hLead hRead hRaw
  have hv : opModIsAnalytic 0 (h1SymbolCone V_s) v :=
    presented_g1_analytic (hG1.1.2.1 V_s hV_s).1
  have hT := read_presented_g1_section (hRead hv)
  refine hFlowLead.1 hM hLead hχ hLam ?_
  intro qt hqt
  have hEq := hT 0 qt hqt
  change T v 0 (qt.1 0, qt.1 1) qt.2 = S (Mf 0 g1ModGen) 0 qt.1 qt.2 at hEq
  exact hEq.symm.trans (hRaw hv qt hqt)

private theorem edge_norm_at_param
    (hG1 : T_g_1_local_model_v1)
    (hHelp : T_h_3_fixed_three_edge_leading_and_parent_helpers_v1)
    {rE r₀ r₁ r₂ rB s₀ s₁ s₂ vOut : ℝ}
    {Ω' : Set MPt} {t : ℂ} {μ : MPt}
    {Δ : ℂ → MPt → F1ZSym} {χ η : ℂ → MPt → G1Q → G1Q} {lam J : ℂ → MPt → G1Q → ℂ}
    {M : OpModSec → OpModSec} {MI : OpModSec → OpModSec}
    {E : MPt → ℂ → OpModSec → OpModSec}
    {N : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {A₀ : Set G1Q}
    {mark : G1Q} {root : G1Q → ℂ} {geoMap : G1Q → G1Q}
    (hs₁₂ : s₁ < s₂) (hs₂₀ : s₂ < r₀)
    (hr₀₁ : r₀ < r₁) (hr₁₂ : r₁ < r₂) (hr₂B : r₂ < rB)
    (hVBA : ball (0 : G1Q) rB ⊆ A₀)
    (ht : t ∈ ball (0 : ℂ) rE) (hμ : μ ∈ Ω')
    (hvSub : ball (0 : G1Q) vOut ⊆ ball (0 : G1Q) s₁)
    (hmark : mark ∈ ball (0 : G1Q) vOut)
    (hJ : AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => J x.1.1 x.1.2 x.2)
      ((ball (0 : ℂ) rE ×ˢ Ω') ×ˢ ball (0 : G1Q) rB))
    (hWide : g2IsTangentConeFlow (ball (0 : ℂ) rE) (ball 0 r₀) (ball 0 r₁) (ball 0 r₂)
      (ball 0 rB) (fun a => Δ a μ) (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ))
    (hNarrow : g2IsTangentConeFlow (ball (0 : ℂ) rE) (ball 0 s₀) (ball 0 s₁) (ball 0 s₂)
      (ball 0 rB) (fun a => Δ a μ) (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ))
    (hMcert : ∀ A', IsOpen A' → A' ⊆ A₀ →
      let Z := h1SymbolCone A'
      h4IsOpModSemiOn N Z Z h4GermStdModAct h4GermStdModAct φ M ∧
      (∀ d v, opModIsAnalytic d Z v →
        opModIsAnalytic d Z (M v) ∧ opModIsAnalytic d Z (MI v) ∧
        opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) ∧
      (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
        opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MI v) (MI w)))
    (hCen : M opModGen0 0 (0, 0) 1 ≠ 0 ∧
      ∀ q ∈ ball (0 : G1Q) s₂, opModToH3Form 0 (M (opModOfH3Form 0 g1ModGen)) 0 q 1 = M opModGen0 0 (0, 0) 1)
    (hRep : ∀ d v, opModIsAnalytic d (h1SymbolCone (ball 0 s₂)) v →
      opModEqOn (h1SymbolCone (ball 0 s₁)) (E μ t (M v))
        (opModOfH3Form d (g2TangentEvol (fun y => Δ y μ) (fun y => χ y μ) (fun y => η y μ)
          (fun y => lam y μ) (fun y => J y μ) (opModToH3Form d (M v)) t)))
    (hLead : ∀ d v, opModIsAnalytic d (h1SymbolCone (ball 0 s₂)) v →
      ∀ qt ∈ g1ConeDom (ball 0 s₁), (E μ t (M v)) d (qt.1 0, qt.1 1) qt.2 =
        J t μ qt.1 * (M v) d (χ t μ qt.1 0, χ t μ qt.1 1) (lam t μ qt.1 * qt.2))
    (hPhysEq : ∀ q ∈ ball (0 : G1Q) rB, χ t μ q = geoMap q)
    (hView : AnalyticOnNhd ℂ root (ball (0 : G1Q) vOut))
    (hRootDet : ∀ q ∈ ball (0 : G1Q) vOut, (root q) ^ 2 = (g2JacQ geoMap q).det) :
    let Raw := fun d f => g2TangentEvol (fun s => Δ s μ) (fun s => χ s μ)
      (fun s => η s μ) (fun s => lam s μ) (fun s => J s μ)
      (opModToH3Form d (M (opModOfH3Form d f))) t
    let e := g3LeadingCoeff (Raw 0) (mark, 1)
    let s := root mark
    e ≠ 0 ∧ s ≠ 0 ∧ ∀ q ∈ ball (0 : G1Q) vOut,
      g3LeadingCoeff (g3NormalizeIntertwiner s e (Raw 0)) (q, 1) = root q := by
  have hLbase : ball (0 : G1Q) s₂ ⊆ ball (0 : G1Q) rB :=
    ball_subset_ball (hs₂₀.trans (hr₀₁.trans (hr₁₂.trans hr₂B))).le
  have hWq : ball (0 : G1Q) s₁ ⊆ ball (0 : G1Q) rB := (ball_subset_ball hs₁₂.le).trans hLbase
  have hTarget : ball (0 : G1Q) vOut ⊆ ball (0 : G1Q) rB := hvSub.trans hWq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMaps, _, hNZ, _, _⟩ := hNarrow
  have hBody : ∀ pt ∈ g1ConeDom (ball (0 : G1Q) s₁),
      g3LeadingCoeff (fun f => g2TangentEvol (fun s => Δ s μ) (fun s => χ s μ)
        (fun s => η s μ) (fun s => lam s μ) (fun s => J s μ)
        (opModToH3Form 0 (M (opModOfH3Form 0 f))) t) pt = J t μ pt.1 * M opModGen0 0 (0, 0) 1 := by
    apply lead_from_actual_integer_read hG1 hHelp.2.2.2.2
      (V_s := ball (0 : G1Q) s₂) (V_t := ball (0 : G1Q) s₁)
      (χ := χ t μ) (lam := lam t μ) (J := J t μ) (M := M) (T := E μ t ∘ M)
      (S := fun f => g2TangentEvol (fun y => Δ y μ) (fun y => χ y μ)
        (fun y => η y μ) (fun y => lam y μ) (fun y => J y μ) f t) (c := M opModGen0 0 (0, 0) 1)
      isOpen_ball (fun _ h => (hMaps t ht _ h).1) (fun q hq => (hNZ t ht q (hWq hq)).1)
    · exact (hHelp.2.2.2.1
        (hMcert (ball 0 s₂) isOpen_ball (hLbase.trans hVBA)).2.1
        (hMcert (ball 0 s₂) isOpen_ball (hLbase.trans hVBA)).2.2).1 0 _ (hG1.1.2.1 _ isOpen_ball).1 |>.1
    · exact hCen.2
    · exact hRep 0 _
    · exact hLead 0 _
  refine hHelp.2.2.2.2.2.1 (J := J t μ)
    (fun d f => g2TangentEvol (fun s => Δ s μ) (fun s => χ s μ)
      (fun s => η s μ) (fun s => lam s μ) (fun s => J s μ)
      (opModToH3Form d (M (opModOfH3Form d f))) t)
    (convex_ball (0 : G1Q) vOut).isPreconnected hmark ?_ hView hCen.1 ?_ ?_
  · intro q hq
    exact AnalyticAt.comp (f := fun y : G1Q => ((t, μ), y))
      (g := fun p : (ℂ × MPt) × G1Q => J p.1.1 p.1.2 p.2)
      (hJ ((t, μ), q) ⟨⟨ht, hμ⟩, hTarget hq⟩)
      (analyticAt_const.prod analyticAt_id)
  · intro q hq
    exact hHelp.2.2.2.2.2.2 hWide ht (hTarget hq) (fun w hw => hPhysEq w hw) (hRootDet q hq)
  · intro q hq
    exact hBody (q, 1) ⟨hvSub hq, one_ne_zero⟩

set_option maxHeartbeats 800000 in
private theorem build_mid_volterra
    (hBuf : T_h_3_fixed_volterra_and_g1_buffers_v1)
    (hHelp : T_h_3_fixed_three_edge_leading_and_parent_helpers_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ}
    {I : Fin 3 → ι} (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
    {R r02 rd r₀02 r₁02 r₂02 rB02 va v₀' v₂' vm vs vb v₀ : ℝ}
    {Ω02 Ω'02 Ω02mid : Set MPt} {W02 W02mid N₀ : Set F1PhasePt} {A02mid : Set G1Q}
    {φ02 : F1ZSym → F1ZSym} {ψ02 : ℂ → MPt → F1ZSym → F1ZSym}
    {Δ02 : ℂ → MPt → F1ZSym} {χ02 η02 : ℂ → MPt → G1Q → G1Q} {lam02 J02 : ℂ → MPt → G1Q → ℂ}
    {M02 MI02 : OpModSec → OpModSec}
    (hΩ'02 : IsOpen Ω'02) (hΩ'020 : (0 : MPt) ∈ Ω'02) (hΩ'02Ω : Ω'02 ⊆ Ω02)
    (hΩ02mid : IsOpen Ω02mid) (hΩ02mid0 : (0 : MPt) ∈ Ω02mid)
    (hrd : 1 < rd) (hrd02 : rd < r02) (hrdR : rd < R)
    (hva : 0 < va) (ham : va < v₀') (h0s : v₀' < v₂') (hsm : v₂' < vm) (hms : vm < vs) (hsvb : vs < vb)
    (hr₂B02 : r₂02 < rB02)
    (hvb0 : vb ≤ v₀) (hvsr₀ : vs ≤ r₀02) (hvbr₂ : vb < r₂02)
    (hUModB : g1Tube (ball (0 : G1Q) rB02) vs vs ⊆ W02)
    (hUₛMid : g1Tube (ball (0 : G1Q) vs) vs vs ⊆ W02mid)
    (hUₛN₀ : g1Tube (ball (0 : G1Q) vs) vs vs ⊆ N₀)
    (hVₛA : ball (0 : G1Q) vs ⊆ A02mid)
    (hΔ02 : f4FamilyIsAnalytic 1 (ball (0 : ℂ) R ×ˢ Ω02) W02 (fun z : ℂ × MPt => Δ02 z.1 z.2))
    (hOp02 : ∀ a ∈ ball (0 : ℂ) R, ∀ μ ∈ Ω02, h3IsTangentSkewOp W02 (Δ02 a μ))
    (hAng02 : ∀ i : Fin 2,
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => χ02 x.1.1 x.1.2 x.2 i)
        ((ball (0 : ℂ) r02 ×ˢ Ω'02) ×ˢ ball (0 : G1Q) rB02) ∧
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => η02 x.1.1 x.1.2 x.2 i)
        ((ball (0 : ℂ) r02 ×ˢ Ω'02) ×ˢ ball (0 : G1Q) rB02))
    (hLam02 : AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => lam02 x.1.1 x.1.2 x.2)
      ((ball (0 : ℂ) r02 ×ˢ Ω'02) ×ˢ ball (0 : G1Q) rB02))
    (hJ02 : AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => J02 x.1.1 x.1.2 x.2)
      ((ball (0 : ℂ) r02 ×ˢ Ω'02) ×ˢ ball (0 : G1Q) rB02))
    (hWide02 : ∀ μ ∈ Ω'02, g2IsTangentConeFlow (ball (0 : ℂ) r02)
      (ball 0 r₀02) (ball 0 r₁02) (ball 0 r₂02) (ball 0 rB02)
      (fun a => Δ02 a μ) (fun a => χ02 a μ) (fun a => η02 a μ) (fun a => lam02 a μ) (fun a => J02 a μ))
    (hPhys02 : ∀ a ∈ ball (0 : ℂ) r02, ∀ μ ∈ Ω'02, ∀ q ∈ ball (0 : G1Q) rB02,
      χ02 a μ q = ((G 2).point (x + a • μ) ((G 0).U (x + a • μ, q))).2.1)
    (hM02mid : ∀ A', IsOpen A' → A' ⊆ A02mid →
      let Z := h1SymbolCone A'
      h4IsOpModSemiOn N₀ Z Z h4GermStdModAct h4GermStdModAct φ02 M02 ∧
      (∀ d v, opModIsAnalytic d Z v →
        opModIsAnalytic d Z (M02 v) ∧ opModIsAnalytic d Z (MI02 v) ∧
        opModEqOn Z (MI02 (M02 v)) v ∧ opModEqOn Z (M02 (MI02 v)) v) ∧
      (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
        opModEqOn Z (M02 v) (M02 w) ∧ opModEqOn Z (MI02 v) (MI02 w)))
    (hφ02mid : ∀ m P, f1ZIsAnalytic m N₀ P → f1ZIsAnalytic m W02mid (φ02 P))
    (hDer02mid : ∀ μ ∈ Ω02mid, ∀ m Q, f1ZIsAnalytic m N₀ Q →
      f4FamilyIsAnalytic m (ball (0 : ℂ) R) W02mid (fun a => ψ02 a μ Q) ∧
      ∀ a ∈ ball (0 : ℂ) R, ∀ p ∈ W02mid, ∀ d : ℤ,
        HasDerivAt (fun s => ψ02 s μ Q d p.1 p.2)
          (f1ZComm 1 m (Δ02 a μ) (ψ02 a μ Q) d p.1 p.2) a)
    (hInit02mid : ∀ μ ∈ Ω02mid, ∀ m Q, f1ZIsAnalytic m N₀ Q → f1ZEqOn W02mid (ψ02 0 μ Q) (φ02 Q)) :
    let Dc := ball (0 : ℂ) rd
    let V₀' := ball (0 : G1Q) v₀'
    let V₂' := ball (0 : G1Q) v₂'
    let Vₘ := ball (0 : G1Q) vm
    let Vₛ := ball (0 : G1Q) vs
    let V₀ := ball (0 : G1Q) v₀
    let MForm := fun d f => opModToH3Form d (M02 (opModOfH3Form d f))
    let MIForm := fun d f => opModToH3Form d (MI02 (opModOfH3Form d f))
    ∃ Ωflow : Set MPt, IsOpen Ωflow ∧ (0 : MPt) ∈ Ωflow ∧
      H3BufGuard N₀ (g1ConeDom V₂') (g1ConeDom V₂') φ02 MForm ∧
      ((∀ d f, g1ModIsAnalytic d (g1ConeDom Vₛ) f → g1ModIsAnalytic d (g1ConeDom Vₛ) (MForm d f) ∧
        g1ModIsAnalytic d (g1ConeDom Vₛ) (MIForm d f) ∧
        g1ModEqOn (g1ConeDom Vₛ) (MIForm d (MForm d f)) f ∧
        g1ModEqOn (g1ConeDom Vₛ) (MForm d (MIForm d f)) f) ∧
       (∀ d f g, g1ModIsAnalytic d (g1ConeDom V₂') f → g1ModIsAnalytic d (g1ConeDom V₂') g →
        g1ModEqOn (g1ConeDom V₂') f g → g1ModEqOn (g1ConeDom V₂') (MIForm d f) (MIForm d g))) ∧
      (∀ μ ∈ Ωflow, ∀ t ∈ Dc,
        let S := fun f => g2TangentEvol (fun s => Δ02 s μ) (fun s => χ02 s μ)
          (fun s => η02 s μ) (fun s => lam02 s μ) (fun s => J02 s μ) f t
        let SI := g2TangentEvolInv (fun s => Δ02 s μ) (fun s => χ02 s μ)
          (fun s => η02 s μ) (fun s => lam02 s μ) (fun s => J02 s μ) t
        H3BufGuard N₀ (g1ConeDom Vₛ) (g1ConeDom Vₘ) (ψ02 t μ) (fun d f => S (MForm d f)) ∧
        (∀ f g, g1ModEqOn (g1ConeDom V₂') f g → g1ModEqOn (g1ConeDom V₀') (S f) (S g)) ∧
        (∀ d c f, g1ModIsAnalytic d (g1ConeDom V₂') f →
          g1ModEqOn (g1ConeDom V₀') (S (g1ModSmul c f)) (g1ModSmul c (S f))) ∧
        (∀ f g, g1ModEqOn (g1ConeDom Vₛ) f g → g1ModEqOn (g1ConeDom Vₘ) (S f) (S g)) ∧
        (∀ d f, g1ModIsAnalytic d (g1ConeDom V₀) f → g1ModIsAnalytic d (g1ConeDom Vₛ) (SI f)) ∧
        (∀ d f, g1ModIsAnalytic d (g1ConeDom Vₛ) f →
          g1ModIsAnalytic d (g1ConeDom V₂') (SI (S f)) ∧ g1ModEqOn (g1ConeDom V₂') (SI (S f)) f) ∧
        (∀ d f, g1ModIsAnalytic d (g1ConeDom V₀) f → g1ModEqOn (g1ConeDom Vₘ) (S (SI f)) f) ∧
        (∀ d f g, g1ModIsAnalytic d (g1ConeDom Vₘ) f → g1ModIsAnalytic d (g1ConeDom Vₘ) g →
          g1ModEqOn (g1ConeDom Vₘ) f g → g1ModEqOn (g1ConeDom V₂') (MIForm d (SI f)) (MIForm d (SI g)))) := by
  have hv₀' : 0 < v₀' := hva.trans ham
  have hv₂' : 0 < v₂' := hv₀'.trans h0s
  have hvm : 0 < vm := hv₂'.trans hsm
  have hvs : 0 < vs := hvm.trans hms
  let Dc := ball (0 : ℂ) rd
  have hDc : Dc ⊆ ball (0 : ℂ) R := ball_subset_ball hrdR.le
  have hDc02 : Dc ⊆ ball (0 : ℂ) r02 := ball_subset_ball hrd02.le
  let b02 := ball (0 : G1Q) rB02
  let B02 := fun μ t => Δ02 t μ
  let χ02' := fun μ t => χ02 t μ
  let η02' := fun μ t => η02 t μ
  let lam02' := fun μ t => lam02 t μ
  let J02' := fun μ t => J02 t μ
  let Wg₀ := ball (0 : G1Q) r₀02
  let Wg₁ := ball (0 : G1Q) r₁02
  let Wg₂ := ball (0 : G1Q) r₂02
  let V₀' := ball (0 : G1Q) v₀'
  let V₂' := ball (0 : G1Q) v₂'
  let Vₘ := ball (0 : G1Q) vm
  let Vₛ := ball (0 : G1Q) vs
  let Vᵦ := ball (0 : G1Q) vb
  let Vₐ := ball (0 : G1Q) va
  let V₀ := ball (0 : G1Q) v₀
  let U₂' := g1Tube V₂' v₂' v₂'
  let Uₛ := g1Tube Vₛ vs vs
  let Uₘ := g1Tube Vₘ vs vs
  have hUₘUₛ : Uₘ ⊆ Uₛ := cone_tube_angle (ball_subset_ball hms.le) le_rfl le_rfl
  have hU₂'Uₛ : U₂' ⊆ Uₛ := cone_tube_angle (ball_subset_ball (hsm.trans hms).le)
    (hsm.trans hms).le (hsm.trans hms).le
  have hV₂'A : V₂' ⊆ A02mid := (ball_subset_ball (hsm.trans hms).le).trans hVₛA
  have hVᵦ₀ : Vᵦ ⊆ V₀ := ball_subset_ball hvb0
  have hVₛW₀ : Vₛ ⊆ Wg₀ := ball_subset_ball hvsr₀
  have hχCont : ContinuousOn (fun p : MPt × ℂ × G1Q => χ02' p.1 p.2.1 p.2.2)
      (Ω'02 ×ˢ ball (0 : ℂ) r02 ×ˢ b02) := by
    apply continuousOn_pi.mpr
    intro i
    have hs : Continuous (fun p : MPt × ℂ × G1Q => ((p.2.1, p.1), p.2.2)) :=
      (continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd
    exact ((hAng02 i).1.continuousOn.comp
      (f := fun p : MPt × ℂ × G1Q => ((p.2.1, p.1), p.2.2)) hs.continuousOn
      (fun _ h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩))
  have hηCont : ContinuousOn (fun p : MPt × ℂ × G1Q => η02' p.1 p.2.1 p.2.2)
      (Ω'02 ×ˢ ball (0 : ℂ) r02 ×ˢ b02) := by
    apply continuousOn_pi.mpr
    intro i
    have hs : Continuous (fun p : MPt × ℂ × G1Q => ((p.2.1, p.1), p.2.2)) :=
      (continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd
    exact ((hAng02 i).2.continuousOn.comp
      (f := fun p : MPt × ℂ × G1Q => ((p.2.1, p.1), p.2.2)) hs.continuousOn
      (fun _ h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩))
  have hFix02 (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) rd) (q : G1Q) (hq : q ∈ Wg₂) :
      χ02' 0 t q = χ02' 0 0 q := by
    have hqB := ball_subset_ball hr₂B02.le hq
    have ht02 := closedBall_subset_ball hrd02 ht
    have h1 := hPhys02 t ht02 0 hΩ'020 q hqB
    have h0 := hPhys02 0 (mem_ball_self ((zero_lt_one.trans hrd).trans hrd02)) 0 hΩ'020 q hqB
    have h1' : χ02' 0 t q = ((G 2).point x ((G 0).U (x, q))).2.1 := by
      simpa only [χ02', smul_zero, add_zero] using h1
    have h0' : χ02' 0 0 q = ((G 2).point x ((G 0).U (x, q))).2.1 := by
      simpa only [χ02', smul_zero, add_zero] using h0
    exact h1'.trans h0'.symm
  have hBigSmall : closedBall (0 : G1Q) vb ⊆ Wg₂ := closedBall_subset_ball hvbr₂
  obtain ⟨Ωb, hΩb, hΩb0, hΩb02, hFlowb⟩ := hBuf.2.2.2
    (B := B02) (χ := χ02') (η := η02') (lam := lam02') (J := J02')
    hΩ'02 hΩ'020 (zero_lt_one.trans hrd) hrd02 hms hsvb hBigSmall hWide02 hχCont hηCont hFix02
  obtain ⟨Ωm, hΩm, hΩm0, _hΩm02, hFlowm⟩ := hBuf.2.2.2
    (B := B02) (χ := χ02') (η := η02') (lam := lam02') (J := J02')
    hΩ'02 hΩ'020 (zero_lt_one.trans hrd) hrd02 hsm hms
    ((closedBall_subset_closedBall hsvb.le).trans hBigSmall) hWide02 hχCont hηCont hFix02
  obtain ⟨Ωs, hΩs, hΩs0, _hΩs02, hFlows⟩ := hBuf.2.2.2
    (B := B02) (χ := χ02') (η := η02') (lam := lam02') (J := J02')
    hΩ'02 hΩ'020 (zero_lt_one.trans hrd) hrd02 ham h0s
    ((closedBall_subset_closedBall ((hsm.trans (hms.trans hsvb)).le)).trans hBigSmall)
    hWide02 hχCont hηCont hFix02
  let Ωflow := Ωb ∩ Ωm ∩ Ωs ∩ Ω02mid
  have hΩflow : IsOpen Ωflow := ((hΩb.inter hΩm).inter hΩs).inter hΩ02mid
  have hΩflow0 : (0 : MPt) ∈ Ωflow := ⟨⟨⟨hΩb0, hΩm0⟩, hΩs0⟩, hΩ02mid0⟩
  have hΩflow02 : Ωflow ⊆ Ω'02 := fun _ h => hΩb02 h.1.1.1
  have hΩflowWide : Ωflow ⊆ Ω02 := hΩflow02.trans hΩ'02Ω
  let BTube := g1Tube b02 vs vs
  have hBskew (μ : MPt) (hμ : μ ∈ Ωflow) (t : ℂ) (ht : t ∈ Dc) :
      g2IsTangentSkewOp BTube (B02 μ t) := by
    have h := hOp02 t (hDc ht) μ (hΩflowWide hμ)
    exact ⟨symbol_mono (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hUModB h.1,
      fun d q hq => h.2.1 d q (hUModB hq), fun q hq => h.2.2 q ⟨hUModB hq.1, hq.2⟩⟩
  have hBhol (l : ℕ) : AnalyticOnNhd ℂ
      (fun p : (MPt × ℂ) × F1PhasePt => B02 p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ωflow ×ˢ Dc) ×ˢ BTube) :=
    swap_time_and_parameter ((hΔ02.1.2.2.2.2 l).1) hDc hΩflowWide hUModB
  have hBgev (Kμ : Set MPt) (Kt : Set ℂ) (KU : Set F1PhasePt)
      (hKμ : IsCompact Kμ) (hKμ' : Kμ ⊆ Ωflow) (hKt : IsCompact Kt) (hKt' : Kt ⊆ Dc)
      (hKU : IsCompact KU) (hKU' : KU ⊆ BTube) :
      ∃ C A : ℝ, f1DropHasUniformGevrey (Kμ ×ˢ Kt) KU (fun p => f1ToDrop 1 (B02 p.1 p.2)) C A := by
    let swap := fun p : MPt × ℂ => (p.2, p.1)
    have hKswap : IsCompact (swap '' (Kμ ×ˢ Kt)) :=
      (hKμ.prod hKt).image (continuous_snd.prodMk continuous_fst)
    have hKswap' : swap '' (Kμ ×ˢ Kt) ⊆ ball (0 : ℂ) R ×ˢ Ω02 := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hDc (hKt' hp.2), hΩflowWide (hKμ' hp.1)⟩
    obtain ⟨C, A, hM', hA', hG⟩ := hΔ02.2 _ KU hKswap hKswap' hKU (hKU'.trans hUModB)
    exact ⟨C, A, hM', hA', fun p hp => hG (swap p) (mem_image_of_mem swap hp)⟩
  have hMₛ := hM02mid Vₛ isOpen_ball hVₛA
  have hM₂' := hM02mid V₂' isOpen_ball hV₂'A
  have hFormRoundₛ := hHelp.2.2.2.1 (V := Vₛ) hMₛ.2.1 hMₛ.2.2
  have hFormRound₂' := hHelp.2.2.2.1 (V := V₂') hM₂'.2.1 hM₂'.2.2
  have hΦmidₛ : ∀ m P, f1ZIsAnalytic m N₀ P → f1ZIsAnalytic m Uₛ (φ02 P) := fun m P hP =>
    symbol_mono (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hUₛMid (hφ02mid m P hP)
  have hΦmid₂' : ∀ m P, f1ZIsAnalytic m N₀ P → f1ZIsAnalytic m U₂' (φ02 P) := fun m P hP =>
    symbol_mono (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hU₂'Uₛ (hΦmidₛ m P hP)
  have hMFormₛ := hBuf.2.2.1 isOpen_ball isOpen_ball hvs hvs hvs hvs
    ⟨isOpen_tube isOpen_ball, isConic_tube _ _ _⟩ hUₛN₀ hΦmidₛ hMₛ.1
  have hMForm₂' := hBuf.2.2.1 isOpen_ball isOpen_ball hv₂' hv₂' hv₂' hv₂'
    ⟨isOpen_tube isOpen_ball, isConic_tube _ _ _⟩ (hU₂'Uₛ.trans hUₛN₀) hΦmid₂' hM₂'.1
  have hRunMid (μ : MPt) (hμ : μ ∈ Ωflow) (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m N₀ P) :
      f1ZIsAnalytic m Uₛ (φ02 P) ∧
      (∀ t ∈ Dc, f1ZIsAnalytic m Uₘ (ψ02 t μ P)) ∧
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => ψ02 p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (Dc ×ˢ Uₘ)) ∧
      f1ZEqOn Uₘ (ψ02 0 μ P) (φ02 P) ∧
      (∀ t ∈ Dc, ∀ l : ℕ, ∀ pt ∈ Uₘ,
        deriv (fun u => ψ02 u μ P (m - (l : ℤ)) pt.1 pt.2) t =
          f1ZComm 1 m (B02 μ t) (ψ02 t μ P) (m - (l : ℤ)) pt.1 pt.2) := by
    obtain ⟨hFam, hDiff⟩ := hDer02mid μ hμ.2 m P hP
    have hSmall := hUₘUₛ.trans hUₛMid
    exact ⟨hΦmidₛ m P hP, fun t ht => symbol_mono (isOpen_tube isOpen_ball)
      (isConic_tube _ _ _) hSmall (eval_symbol_family hFam (hDc ht)),
      fun l => ((hFam.1.2.2.2.2 l).1).mono (prod_mono hDc hSmall),
      fun k pt hpt => hInit02mid μ hμ.2 m P hP k pt (hSmall hpt),
      fun t ht l pt hpt => (hDiff t (hDc ht) pt (hSmall hpt) (m - (l : ℤ))).deriv⟩
  have hχFlow (i : Fin 2) := swap_time_and_parameter (hAng02 i).1 hDc02 hΩflow02 Subset.rfl
  have hηFlow (i : Fin 2) := swap_time_and_parameter (hAng02 i).2 hDc02 hΩflow02 Subset.rfl
  have hLamFlow := swap_time_and_parameter hLam02 hDc02 hΩflow02 Subset.rfl
  have hJFlow := swap_time_and_parameter hJ02 hDc02 hΩflow02 Subset.rfl
  have hFlowBig (μ : MPt) (hμ : μ ∈ Ωflow) := hFlowb μ hμ.1.1.1
  have hFlowMid (μ : MPt) (hμ : μ ∈ Ωflow) := hFlowm μ hμ.1.1.2
  have hFlowSmall (μ : MPt) (hμ : μ ∈ Ωflow) := hFlows μ hμ.1.2
  have hFlowW (μ : MPt) (hμ : μ ∈ Ωflow) :=
    restrict_flow_time (zero_lt_one.trans hrd) hrd02.le (hWide02 μ (hΩflow02 hμ))
  have hRawMid := hBuf.2.1
    (B := B02) (χ := χ02') (η := η02') (lam := lam02') (J := J02')
    (V₀ := V₂') (V₁ := Vₘ) (V₂ := Vₛ) (V_B := b02)
    hΩflow (convex_ball (0 : ℂ) rd) hvs hvs hBskew hBhol hBgev hFlowMid
    hχFlow hηFlow hLamFlow hJFlow hMFormₛ hRunMid
  have hVolterra := hBuf.1
    (B := B02) (χ := χ02') (η := η02') (lam := lam02') (J := J02')
    (V₀' := V₀') (Vₘ := Vₘ) (V₀ := V₀) (Vₛ := Vₛ) (V₂' := V₂') (Vₐ := Vₐ) (Vᵦ := Vᵦ)
    (W₀ := Wg₀) (W₁ := Wg₁) (W₂ := Wg₂) (V_B := b02)
    (fun d f => opModToH3Form d (MI02 (opModOfH3Form d f)))
    hΩflow (convex_ball (0 : ℂ) rd) hvs hvs hVᵦ₀ hVₛW₀
    hBskew hBhol hBgev hχFlow hηFlow hLamFlow hJFlow hFlowBig hFlowMid hFlowSmall hFlowW
    (fun d f g hf hg he => (hFormRound₂'.2 d f g hf hg he).2)
  refine ⟨Ωflow, hΩflow, hΩflow0, hMForm₂',
    ⟨hFormRoundₛ.1, fun d f g hf hg he => (hFormRound₂'.2 d f g hf hg he).2⟩, ?_⟩
  intro μ hμ t ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hVolterra μ hμ t ht
  exact ⟨hRawMid μ hμ t ht, h1, h2, h3, h4, h5, h6, h7⟩

private def h3JointV4 (Ω : Set MPt) (D : Set ℂ) (L : Set G1Q)
    (m : MPt × ℂ → G1ModForm) : Prop :=
  (∀ n, AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1ModPt => m p.1 n p.2.1 p.2.2)
    ((Ω ×ˢ D) ×ˢ g1ConeDom L)) ∧
  (∀ (K : Set MPt) (A : Set ℂ) (B : Set G1ModPt), IsCompact K → K ⊆ Ω →
    IsCompact A → A ⊆ D → (∀ a ∈ A, ∀ r ∈ Set.Icc (0 : ℝ) 1, (r : ℂ) * a ∈ A) →
    IsCompact B → B ⊆ g1ConeDom L →
    ∃ M R, g1ModHasUniformGevrey (K ×ˢ A) B m M R)

private theorem h3NormalizeJointV4
    {Ω' Ω : Set MPt} {D' D : Set ℂ} {L : Set G1Q}
    (hs : Ω ⊆ Ω') (hd : D ⊆ D')
    (m n : MPt × ℂ → G1ModForm) (p : MPt × ℂ → G1Q) (s : MPt × ℂ → ℂ)
    (hm : h3JointV4 Ω' D' L m) (hn : h3JointV4 Ω' D' L n)
    (hp : AnalyticOnNhd ℂ p (Ω ×ˢ D)) (hP : MapsTo p (Ω ×ˢ D) L)
    (hS : AnalyticOnNhd ℂ s (Ω ×ˢ D))
    (he : ∀ x ∈ Ω ×ˢ D, n x 0 (p x) 1 ≠ 0) :
    h3JointV4 Ω D L (fun x => g1ModSmul (s x / n x 0 (p x) 1) (m x)) := by
  let c := fun x => s x / n x 0 (p x) 1
  have hc : AnalyticOnNhd ℂ c (Ω ×ˢ D) := by
    intro x hx
    apply (hS x hx).div _ (he x hx)
    exact AnalyticAt.comp (f := fun z => (z,p z,(1 : ℂ)))
      (g := fun y : (MPt × ℂ) × G1ModPt => n y.1 0 y.2.1 y.2.2)
      (hn.1 0 _ ⟨⟨hs hx.1,hd hx.2⟩,hP hx,one_ne_zero⟩)
      (analyticAt_id.prod ((hp x hx).prod analyticAt_const))
  constructor
  · intro j y hy
    exact (AnalyticAt.comp (f := Prod.fst) (g := c) (hc y.1 hy.1) analyticAt_fst).mul
      (hm.1 j y ⟨⟨hs hy.1.1,hd hy.1.2⟩,hy.2⟩)
  intro K A B hK hK' hA hA' hstar hB hB'
  obtain ⟨M,R,hM,hR,H⟩ := hm.2 K A B hK (hK'.trans hs) hA (hA'.trans hd) hstar hB hB'
  obtain ⟨N,hN⟩ := (hK.prod hA).exists_bound_of_continuousOn (hc.continuousOn.mono (prod_mono hK' hA'))
  have hn0 := mul_nonneg (le_max_left (0 : ℝ) N) hM
  refine ⟨max 0 N * M,R,hn0,hR,?_⟩
  intro x hx
  refine ⟨hn0,hR,?_⟩
  intro j y hy
  change ‖c x * m x j y.1 y.2‖ ≤ _
  rw [norm_mul]
  have h := (H x hx).2.2 j y hy
  calc
    _ ≤ max 0 N * (M * R ^ j * (j.factorial : ℝ)) :=
      mul_le_mul ((hN x hx).trans (le_max_right _ _)) h (norm_nonneg _) (le_max_left _ _)
    _ = _ := by simp only [mul_assoc]

private theorem keepBothV4 {P Q : Prop} (f : P → Q) (h : P) : Q ∧ P := ⟨f h,h⟩

set_option maxHeartbeats 800000 in
private theorem edge_g2c_inverse_and_init
    (hG2c : T_g_2c_evol_properties_v1)
    (hHelp : T_h_3_fixed_three_edge_leading_and_parent_helpers_v1)
    {R r s₀ s₁ s₂ rB : ℝ} {Ω Ω' : Set MPt} {W N : Set F1PhasePt} {A₀ : Set G1Q}
    {φ : F1ZSym → F1ZSym} {M MI : OpModSec → OpModSec}
    {Δ : ℂ → MPt → F1ZSym} {χ η : ℂ → MPt → G1Q → G1Q} {lam J : ℂ → MPt → G1Q → ℂ}
    (hΩ' : IsOpen Ω') (hΩ'Ω : Ω' ⊆ Ω)
    (hrR : r < R)
    (hs₀ : 0 < s₀) (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂) (hs₂B : s₂ < rB)
    (hTube : g1Tube (ball (0 : G1Q) rB) rB rB ⊆ W) (hVBA : ball (0 : G1Q) rB ⊆ A₀)
    (hΔ : f4FamilyIsAnalytic 1 (ball (0 : ℂ) R ×ˢ Ω) W (fun z : ℂ × MPt => Δ z.1 z.2))
    (hOp : ∀ a ∈ ball (0 : ℂ) R, ∀ μ ∈ Ω, h3IsTangentSkewOp W (Δ a μ))
    (hAng : ∀ i : Fin 2,
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => χ x.1.1 x.1.2 x.2 i)
        ((ball (0 : ℂ) r ×ˢ Ω') ×ˢ ball (0 : G1Q) rB) ∧
      AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => η x.1.1 x.1.2 x.2 i)
        ((ball (0 : ℂ) r ×ˢ Ω') ×ˢ ball (0 : G1Q) rB))
    (hLam : AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => lam x.1.1 x.1.2 x.2)
      ((ball (0 : ℂ) r ×ˢ Ω') ×ˢ ball (0 : G1Q) rB))
    (hJ : AnalyticOnNhd ℂ (fun x : (ℂ × MPt) × G1Q => J x.1.1 x.1.2 x.2)
      ((ball (0 : ℂ) r ×ˢ Ω') ×ˢ ball (0 : G1Q) rB))
    (hNarrow : ∀ μ ∈ Ω', g2IsTangentConeFlow (ball (0 : ℂ) r)
      (ball 0 s₀) (ball 0 s₁) (ball 0 s₂) (ball 0 rB)
      (fun a => Δ a μ) (fun a => χ a μ) (fun a => η a μ) (fun a => lam a μ) (fun a => J a μ))
    (hM : ∀ A', IsOpen A' → A' ⊆ A₀ →
      let Z := h1SymbolCone A'
      h4IsOpModSemiOn N Z Z h4GermStdModAct h4GermStdModAct φ M ∧
      (∀ d v, opModIsAnalytic d Z v →
        opModIsAnalytic d Z (M v) ∧ opModIsAnalytic d Z (MI v) ∧
        opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) ∧
      (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
        opModEqOn Z (M v) (M w) ∧ opModEqOn Z (MI v) (MI w))) :
    let L₀ := ball (0 : G1Q) s₀
    let L₁ := ball (0 : G1Q) s₁
    let L₂ := ball (0 : G1Q) s₂
    let MF := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    let MIF := fun d f => opModToH3Form d (MI (opModOfH3Form d f))
    let S := fun μ t f => g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
      (fun v => lam v μ) (fun v => J v μ) f t
    let SI := fun μ t f => g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
      (fun v => lam v μ) (fun v => J v μ) t f
    (∀ d f, g1ModIsAnalytic d (g1ConeDom L₂) f →
      h3JointV4 Ω' (ball (0 : ℂ) r) L₁ (fun p => S p.1 p.2 (MF d f))) ∧
    (∀ μ ∈ Ω', ∀ d f, g1ModIsAnalytic d (g1ConeDom L₂) f →
      g1ModEqOn (g1ConeDom L₁) (S μ 0 (MF d f)) (MF d f)) ∧
    (∀ μ ∈ Ω', ∀ t ∈ ball (0 : ℂ) r, ∀ e s : ℂ, e ≠ 0 → s ≠ 0 →
      ∀ d f, g1ModIsAnalytic d (g1ConeDom L₂) f →
        g1ModIsAnalytic d (g1ConeDom L₁) (g1ModSmul (e / s) (MIF d (SI μ t f))) ∧
        g1ModEqOn (g1ConeDom L₀)
          (g1ModSmul (e / s) (MIF d (SI μ t (g1ModSmul (s / e) (S μ t (MF d f)))))) f ∧
        g1ModEqOn (g1ConeDom L₀)
          (g1ModSmul (s / e) (S μ t (MF d (g1ModSmul (e / s) (MIF d (SI μ t f)))))) f) := by
  have hrB : 0 < rB := hs₀.trans (hs₀₁.trans (hs₁₂.trans hs₂B))
  have hD : ball (0 : ℂ) r ⊆ ball (0 : ℂ) R := ball_subset_ball hrR.le
  let L₀ := ball (0 : G1Q) s₀
  let L₁ := ball (0 : G1Q) s₁
  let L₂ := ball (0 : G1Q) s₂
  let VB := ball (0 : G1Q) rB
  let U_B := g1Tube VB rB rB
  have hL2B : L₂ ⊆ VB := ball_subset_ball hs₂B.le
  have hL12 : L₁ ⊆ L₂ := ball_subset_ball hs₁₂.le
  have hL01 : L₀ ⊆ L₁ := ball_subset_ball hs₀₁.le
  have hBskew (μ : MPt) (hμ : μ ∈ Ω') (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
      g2IsTangentSkewOp U_B (Δ t μ) := by
    have h := hOp t (hD ht) μ (hΩ'Ω hμ)
    exact ⟨symbol_mono (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hTube h.1,
      fun d q hq => h.2.1 d q (hTube hq), fun q hq => h.2.2 q ⟨hTube hq.1, hq.2⟩⟩
  have hBhol (l : ℕ) : AnalyticOnNhd ℂ
      (fun p : (MPt × ℂ) × F1PhasePt => Δ p.1.2 p.1.1 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ω' ×ˢ ball (0 : ℂ) r) ×ˢ U_B) :=
    swap_time_and_parameter ((hΔ.1.2.2.2.2 l).1) hD hΩ'Ω hTube
  have hBgev (Kμ : Set MPt) (Kt : Set ℂ) (KU : Set F1PhasePt)
      (hKμ : IsCompact Kμ) (hKμ' : Kμ ⊆ Ω') (hKt : IsCompact Kt) (hKt' : Kt ⊆ ball (0 : ℂ) r)
      (hKU : IsCompact KU) (hKU' : KU ⊆ U_B) :
      ∃ C A : ℝ, f1DropHasUniformGevrey (Kμ ×ˢ Kt) KU (fun p => f1ToDrop 1 (Δ p.2 p.1)) C A := by
    let swap := fun p : MPt × ℂ => (p.2, p.1)
    have hKswap : IsCompact (swap '' (Kμ ×ˢ Kt)) :=
      (hKμ.prod hKt).image (continuous_snd.prodMk continuous_fst)
    have hKswap' : swap '' (Kμ ×ˢ Kt) ⊆ ball (0 : ℂ) R ×ˢ Ω := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hD (hKt' hp.2), hΩ'Ω (hKμ' hp.1)⟩
    obtain ⟨C, A, hM', hA', hG⟩ := hΔ.2 _ KU hKswap hKswap' hKU (hKU'.trans hTube)
    exact ⟨C, A, hM', hA', fun p hp => hG (swap p) (mem_image_of_mem swap hp)⟩
  have hχF (i : Fin 2) := swap_time_and_parameter (hAng i).1 Subset.rfl Subset.rfl Subset.rfl
  have hηF (i : Fin 2) := swap_time_and_parameter (hAng i).2 Subset.rfl Subset.rfl Subset.rfl
  have hLamF := swap_time_and_parameter hLam Subset.rfl Subset.rfl Subset.rfl
  have hJF := swap_time_and_parameter hJ Subset.rfl Subset.rfl Subset.rfl
  obtain ⟨hAn, _, hJoint, hInv1, hInv2, _, hLoc⟩ := hG2c MPt Ω' (ball (0 : ℂ) r) L₀ L₁ L₂ VB rB rB
    (fun μ t => Δ t μ) (fun μ t => χ t μ) (fun μ t => η t μ) (fun μ t => lam t μ) (fun μ t => J t μ)
    hΩ' (convex_ball (0 : ℂ) r) hrB hrB hBskew hBhol hBgev hNarrow hχF hηF hLamF hJF
  have hM0 := hM L₀ isOpen_ball ((hL01.trans hL12).trans (hL2B.trans hVBA))
  have hM1 := hM L₁ isOpen_ball (hL12.trans (hL2B.trans hVBA))
  have hM2 := hM L₂ isOpen_ball (hL2B.trans hVBA)
  have hR0 := hHelp.2.2.2.1 hM0.2.1 hM0.2.2
  have hR1 := hHelp.2.2.2.1 hM1.2.1 hM1.2.2
  have hR2 := hHelp.2.2.2.1 hM2.2.1 hM2.2.2
  refine ⟨?_,fun μ hμ d f hf => (hAn μ hμ d _ (hR2.1 d f hf).1).1, ?_⟩
  · intro d f hf
    have hc := (hR2.1 d f hf).1
    let MF := fun d f => opModToH3Form d (M (opModOfH3Form d f))
    refine hJoint d (fun _ => MF d f) (fun _ _ => hc) ?_ ?_
    · intro j y hy
      exact AnalyticAt.comp (f := Prod.snd) (g := g1ModPiece (MF d f) j)
        ((hc.2.2.2.1 j).1 y.2 hy.2) analyticAt_snd
    · intro K B _ _ hB hB'
      obtain ⟨N,A,h⟩ := hc.2.2.2.2 B hB hB'
      exact ⟨N,A,h.1,h.2.1,fun _ _ => h⟩
  intro μ hμ t ht e s he hs d f hf
  have hMF2 := (hR2.1 d f hf).1
  have hSIf1 := (hInv2 μ hμ t ht d f hf).1
  have hMIFSIf1 := hR1.1 d _ hSIf1
  refine ⟨analytic_smul (e / s) hMIFSIf1.2.1, ?_, ?_⟩
  · have hSMF1 := ((hAn μ hμ d _ hMF2).2.1 t ht).1
    have hSISM0 := (hInv2 μ hμ t ht d _ hMF2).2.1
    have hSIτAn := hInv1 μ hμ t ht d _ (analytic_smul (s / e) hSMF1)
    have hf0 := analytic_section_mono isOpen_ball (hL01.trans hL12) hf
    have hcf0 := analytic_smul (s / e) hf0
    have hSIeq : g1ModEqOn (g1ConeDom L₀)
        (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t
          (g1ModSmul (s / e) (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) (opModToH3Form d (M (opModOfH3Form d f))) t)))
        (opModToH3Form d (M (opModOfH3Form d (g1ModSmul (s / e) f)))) := by
      intro k qt hqt
      have h1 : g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t
          (g1ModSmul (s / e) (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) (opModToH3Form d (M (opModOfH3Form d f))) t))
          k qt.1 qt.2 =
          (s / e) * g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) t
            (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
              (fun v => lam v μ) (fun v => J v μ) (opModToH3Form d (M (opModOfH3Form d f))) t)
            k qt.1 qt.2 := by
        rw [g2TangentEvolInv_smul]; rfl
      have hSISM0' : g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t
          (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) (opModToH3Form d (M (opModOfH3Form d f))) t)
          k qt.1 qt.2 = opModToH3Form d (M (opModOfH3Form d f)) k qt.1 qt.2 :=
        hSISM0 k qt hqt
      rw [h1, hSISM0', mf_smul hM0.1 hf0 k qt hqt]
      rfl
    have hMIFeq := (hR0.2 d _ _ hSIτAn (hR0.1 d _ hcf0).1 hSIeq).2
    intro k qt hqt
    have hMIFeq' : opModToH3Form d (MI (opModOfH3Form d
        (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t
          (g1ModSmul (s / e) (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) (opModToH3Form d (M (opModOfH3Form d f))) t)))))
        k qt.1 qt.2 =
        opModToH3Form d (MI (opModOfH3Form d
          (opModToH3Form d (M (opModOfH3Form d (g1ModSmul (s / e) f)))))) k qt.1 qt.2 :=
      hMIFeq k qt hqt
    have hRound' : opModToH3Form d (MI (opModOfH3Form d
        (opModToH3Form d (M (opModOfH3Form d (g1ModSmul (s / e) f)))))) k qt.1 qt.2 =
        (s / e) * f k qt.1 qt.2 :=
      (hR0.1 d _ hcf0).2.2.1 k qt hqt
    change (e / s) * opModToH3Form d (MI (opModOfH3Form d
        (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t
          (g1ModSmul (s / e) (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) (opModToH3Form d (M (opModOfH3Form d f))) t)))))
        k qt.1 qt.2 = f k qt.1 qt.2
    rw [hMIFeq', hRound']
    field_simp [he, hs]
  · have hMFeq1 : g1ModEqOn (g1ConeDom L₁)
        (opModToH3Form d (M (opModOfH3Form d (g1ModSmul (e / s)
          (opModToH3Form d (MI (opModOfH3Form d
            (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
              (fun v => lam v μ) (fun v => J v μ) t f))))))))
        (g1ModSmul (e / s) (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t f)) := by
      intro k qt hqt
      rw [mf_smul hM1.1 hMIFSIf1.2.1 k qt hqt]
      exact congrArg ((e / s) * ·) (hMIFSIf1.2.2.2 k qt hqt)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hMap01, _, _, _, _, _⟩ := hNarrow μ hμ
    have hSeq0 : g1ModEqOn (g1ConeDom L₀)
        (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ)
          (opModToH3Form d (M (opModOfH3Form d (g1ModSmul (e / s)
            (opModToH3Form d (MI (opModOfH3Form d
              (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
                (fun v => lam v μ) (fun v => J v μ) t f)))))))) t)
        (g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ)
          (g1ModSmul (e / s) (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) t f)) t) := by
      intro k qt hqt
      exact hLoc μ hμ t ht L₁ _ _ isOpen_ball hL12 hMFeq1 qt ⟨hL01 hqt.1, hqt.2⟩
        (hMap01 t ht qt.1 hqt.1).1 k
    intro k qt hqt
    change (s / e) * g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
        (fun v => lam v μ) (fun v => J v μ) _ t k qt.1 qt.2 = f k qt.1 qt.2
    rw [hSeq0 k qt hqt]
    have h1 : g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
        (fun v => lam v μ) (fun v => J v μ)
        (g1ModSmul (e / s) (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t f)) t k qt.1 qt.2 =
        (e / s) * g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ)
          (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
            (fun v => lam v μ) (fun v => J v μ) t f) t k qt.1 qt.2 := by
      rw [g2TangentEvol_smul]; rfl
    have hRight : g2TangentEvol (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
        (fun v => lam v μ) (fun v => J v μ)
        (g2TangentEvolInv (fun v => Δ v μ) (fun v => χ v μ) (fun v => η v μ)
          (fun v => lam v μ) (fun v => J v μ) t f) t k qt.1 qt.2 = f k qt.1 qt.2 :=
      (hInv2 μ hμ t ht d f hf).2.2 k qt hqt
    rw [h1, hRight]
    field_simp [he, hs]

private theorem pack_edge_at_param
    {Va Vb V Vflow0 Vflow1 Vflow2 VflowB : Set G1Q} {Nb : Set F1PhasePt}
    {χ η geo geoInv : G1Q → G1Q} {root : G1Q → ℂ} {e s : ℂ}
    {ψ : F1ZSym → F1ZSym} {raw τInv : ℤ → G1ModForm → G1ModForm}
    (hV : IsOpen V)
    (hMaps : MapsTo χ V Vb)
    (hχEq : ∀ q ∈ V, χ q = geo q)
    (hηEq : ∀ q ∈ VflowB, η q = geoInv q)
    (hN : e ≠ 0 ∧ s ≠ 0 ∧ ∀ q ∈ V,
      g3LeadingCoeff (g3NormalizeIntertwiner s e (raw 0)) (q, 1) = root q)
    (hView : AnalyticOnNhd ℂ root V)
    (hRootSq : ∀ q ∈ V, root q ≠ 0 ∧ (root q) ^ 2 = (g2JacQ geo q).det)
    (hGuard : H3BufGuard Nb (g1ConeDom Vb) (g1ConeDom Va) ψ raw)
    (hInv : ∀ d f, g1ModIsAnalytic d (g1ConeDom Vflow2) f →
      g1ModIsAnalytic d (g1ConeDom Vflow1) (τInv d f) ∧
      g1ModEqOn (g1ConeDom Vflow0) (τInv d (g1ModSmul (s / e) (raw d f))) f ∧
      g1ModEqOn (g1ConeDom Vflow0) (g1ModSmul (s / e) (raw d (τInv d f))) f) :
    let Wsrc := g1ConeDom Vb
    let Wtgt := g1ConeDom Va
    let τ := fun d f => g1ModSmul (s / e) (raw d f)
    MapsTo χ V Vb ∧
    (∀ q ∈ V, χ q = geo q) ∧
    (∀ q ∈ VflowB, η q = geoInv q) ∧
    e ≠ 0 ∧ s ≠ 0 ∧
    AnalyticOnNhd ℂ root V ∧
    (∀ q ∈ V, root q ≠ 0 ∧ (root q) ^ 2 = (g2JacQ χ q).det ∧
      g3LeadingCoeff (τ 0) (q, 1) = root q) ∧
    (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
      g1ModEqOn Wsrc f g → g1ModEqOn Wtgt (τ d f) (τ d g)) ∧
    (∀ d f, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wtgt (τ d f)) ∧
    (∀ d f g, g1ModIsAnalytic d Wsrc f → g1ModIsAnalytic d Wsrc g →
      g1ModEqOn Wtgt (τ d (g1ModAdd f g)) (g1ModAdd (τ d f) (τ d g))) ∧
    (∀ d c f, g1ModIsAnalytic d Wsrc f →
      g1ModEqOn Wtgt (τ d (g1ModSmul c f)) (g1ModSmul c (τ d f))) ∧
    (∀ m d P f, f1ZIsAnalytic m Nb P → g1ModIsAnalytic d Wsrc f →
      g1ModEqOn Wtgt (τ (m + d) (g1Act m P f)) (g1Act m (ψ P) (τ d f))) ∧
    (∀ d f, g1ModIsAnalytic d (g1ConeDom Vflow2) f →
      g1ModIsAnalytic d (g1ConeDom Vflow1) (τInv d f) ∧
      g1ModEqOn (g1ConeDom Vflow0) (τInv d (τ d f)) f ∧
      g1ModEqOn (g1ConeDom Vflow0) (τ d (τInv d f)) f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := guard_smul (s / e) hGuard
  refine ⟨hMaps, hχEq, hηEq, hN.1, hN.2.1, hView, fun q hq => ?_, h1, h2, h3, h4, h5, hInv⟩
  exact ⟨(hRootSq q hq).1,
    (hRootSq q hq).2.trans (congrArg Matrix.det (jac_congr_open hV hq fun w hw => (hχEq w hw).symm)),
    hN.2.2 q hq⟩

set_option maxHeartbeats 1200000 in
theorem S_h_3_fixed_shared_normalized_three_edges_v2_point_v4_v1
    (hThree : T_h_3_three_evolved_calibrated_edges_v2_point_v4)
    (hVolterraParent : T_h_3_normalized_fixed_volterra_on_parents_v1)
    (hBuf : T_h_3_fixed_volterra_and_g1_buffers_v1)
    (hHelp : T_h_3_fixed_three_edge_leading_and_parent_helpers_v1)
    (hG1 : T_g_1_local_model_v1)
    (hG2c : T_g_2c_evol_properties_v1) :
    T_h_3_fixed_shared_normalized_three_edges_v2_point_v4 := by
  intro ι Lam O hO
  obtain ⟨Wmain, hWmain, hWmainOpen, hMain⟩ := hThree O hO
  refine ⟨Wmain, hWmain, hWmainOpen, ?_⟩
  intro x hx hInit Rcal β u I hBase hVis hGuard hDom R hR
  obtain ⟨G, U, X, U', X', Parent, Q, Q', F, FInv, Clock, Ω, Z, Vroot, Vnew, frame,
    Astd, Cstd, Dstd, _hLocal, _hΩ, _hΩ0, hZ, hxZ, hZR, hVroot, huVroot, _hVnewo, _hVnew0,
    hFrameCal, hRCoc, hRAn, hRSq, hRMark, hRWindow, hQKeep, hAstdO, hAstd0, hStdF,
    hC, hAssoc, hInv, hE⟩ := hMain x hx hInit Rcal β u I hBase hDom hVis hGuard R hR
  let p₀ := h4ReferenceSkyPhaseV1 0 1
  let A := ball (0 : ℂ) R
  let φ := fun a b => (Q' a).k ∘ O.phiOp (I a) (I b) ∘ (Q' b).kInv
  let ψ := fun a b t μ => (Clock a).L t μ ∘ φ a b ∘ (Clock b).K t μ
  let C := fun t μ => (Clock 0).L t μ ((Q' 0).k (O.COp (I 0) (I 1) (I 2)))
  let M := fun a b => F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
  have hClockInv (i : Fin 3) : IsOpen (Clock i).Inv ∧ f1IsConic (Clock i).Inv ∧ p₀ ∈ (Clock i).Inv :=
    (Clock i).cert.2.2.2.1 _ (by simp)
  obtain ⟨S01, T01, φI01, hS01o, hS01c, hS01p, hS01U, hT01o, hT01c, hT01p, _hT01U,
    _hCP01, _hCQ01, hScaleP01, hScaleQ01, _hRayP01, _hRayQ01, hRL01, _hLR01, hφ01c, hφI01c,
    hFL01, hRF01, hEqP01, hPS01, _hQT01, hPA01, hQA01, hLio01, hFamF01, hFamI01, _hInv01⟩ :=
    hInv 0 1 (by decide)
  obtain ⟨S12, T12, φI12, hS12o, hS12c, hS12p, hS12U, hT12o, hT12c, hT12p, _hT12U,
    _hCP12, _hCQ12, hScaleP12, hScaleQ12, _hRayP12, _hRayQ12, hRL12, _hLR12, hφ12c, hφI12c,
    hFL12, hRF12, hEqP12, hPS12, _hQT12, hPA12, hQA12, hLio12, hFamF12, hFamI12, _hInv12⟩ :=
    hInv 1 2 (by decide)
  obtain ⟨S02, T02, φI02, hS02o, hS02c, hS02p, hS02U, hT02o, hT02c, hT02p, _hT02U,
    _hCP02, _hCQ02, hScaleP02, hScaleQ02, _hRayP02, _hRayQ02, hRL02, _hLR02, hφ02c, hφI02c,
    hFL02, hRF02, hEqP02, hPS02, _hQT02, hPA02, hQA02, hLio02, hFamF02, hFamI02, hInv02⟩ :=
    hInv 0 2 (by decide)
  obtain ⟨v₂, hv₂, hN₂⟩ := phase_tube_inside
    ((hS02o.inter hS12o).inter (hClockInv 2).1)
    (fun p hp c hc => ⟨⟨hS02c p hp.1.1 c hc, hS12c p hp.1.2 c hc⟩, (hClockInv 2).2.1 p hp.2 c hc⟩)
    ⟨⟨hS02p, hS12p⟩, (hClockInv 2).2.2⟩
  let V₂ := ball (0 : G1Q) v₂
  let N₂ := g1Tube V₂ v₂ v₂
  have hN₂sub : N₂ ⊆ (S02 ∩ S12) ∩ (Clock 2).Inv := hN₂ v₂ hv₂ le_rfl
  have hN₂o : IsOpen N₂ := isOpen_tube isOpen_ball
  have hN₂c : f1IsConic N₂ := isConic_tube _ _ _
  have hpN₂ : p₀ ∈ N₂ := axis_mem_tube (mem_ball_self hv₂) hv₂ hv₂
  obtain ⟨εroot, δroot, hεroot, hδroot, hRootDomain⟩ :=
    hHelp.2.1 G hZ hxZ hVroot huVroot (zero_lt_one.trans hR)
  obtain ⟨MI12, hE12⟩ := hE 1 2 (by decide)
  obtain ⟨Ev12, A12, hEv12, _hA12Open, _hA120, hActual12⟩ :=
    hE12 (N₂ ∩ T12) N₂ (hN₂o.inter hT12o)
      (fun p hp c hc => ⟨hN₂c p hp.1 c hc, hT12c p hp.2 c hc⟩) ⟨hpN₂, hT12p⟩
      hN₂o hN₂c hpN₂ (hN₂sub.trans inter_subset_right)
  obtain ⟨Ω12, W12, _hΩ12, _hΩ120, _hΩ12Ω, hW12o, hW12c, hW12p, hW12Ev, _hW12Clock, _hW12sector,
    hM12, hΔ12, _hDer12, _hφ12, _hInit12, hOp12,
    r12, Ω'12, r₀12, r₁12, r₂12, rB12, s₀12, s₁12, s₂12, χ12, η12, lam12, J12,
    hr12, hr12R, hΩ'12, hΩ'120, hΩ'12Ω, hr₀12, hr₀₁12, hr₁₂12, hr₂B12,
    hs₀12, hs₀₁12, hs₁₂12, hs₂₀12, hTube12, hVBA12, hAng12, hLam12, hJ12,
    hWide12, hNarrow12, _hCollar12, hPhys12, E12, _EI12, hRep12, _hInitial12, hLead12, _hGuard12, hG1Guard12, _hLaw12⟩ :=
    hActual12
  obtain ⟨w₁, hw₁, hW₁⟩ := phase_tube_inside
    ((hW12o.inter hS01o).inter (hClockInv 1).1)
    (fun p hp c hc => ⟨⟨hW12c p hp.1.1 c hc, hS01c p hp.1.2 c hc⟩, (hClockInv 1).2.1 p hp.2 c hc⟩)
    ⟨⟨hW12p, hS01p⟩, (hClockInv 1).2.2⟩
  let v₁ := min w₁ (min s₁12 εroot)
  have hv₁ : 0 < v₁ := lt_min hw₁ (lt_min (hs₀12.trans hs₀₁12) hεroot)
  let V₁ := ball (0 : G1Q) v₁
  let N₁ := g1Tube V₁ v₁ v₁
  have hV₁12 : V₁ ⊆ ball (0 : G1Q) s₁12 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hN₁sub : N₁ ⊆ (W12 ∩ S01) ∩ (Clock 1).Inv := hW₁ _ hv₁ (min_le_left _ _)
  have hN₁o : IsOpen N₁ := isOpen_tube isOpen_ball
  have hN₁c : f1IsConic N₁ := isConic_tube _ _ _
  have hpN₁ : p₀ ∈ N₁ := axis_mem_tube (mem_ball_self hv₁) hv₁ hv₁
  obtain ⟨MI01, hE01⟩ := hE 0 1 (by decide)
  obtain ⟨Ev01, A01, hEv01, _hA01Open, _hA010, hActual01⟩ :=
    hE01 (N₁ ∩ T01) N₁ (hN₁o.inter hT01o)
      (fun p hp c hc => ⟨hN₁c p hp.1 c hc, hT01c p hp.2 c hc⟩) ⟨hpN₁, hT01p⟩
      hN₁o hN₁c hpN₁ (hN₁sub.trans inter_subset_right)
  obtain ⟨MI02, hE02⟩ := hE 0 2 (by decide)
  obtain ⟨Ev02, A02, hEv02, _hA02Open, _hA020, hActual02⟩ :=
    hE02 (N₂ ∩ T02) N₂ (hN₂o.inter hT02o)
      (fun p hp c hc => ⟨hN₂c p hp.1 c hc, hT02c p hp.2 c hc⟩) ⟨hpN₂, hT02p⟩
      hN₂o hN₂c hpN₂ (hN₂sub.trans inter_subset_right)
  obtain ⟨Ω01, W01, _hΩ01, _hΩ010, hΩ01Ω, hW01o, hW01c, hW01p, hW01Ev, hW01Clock, _hW01sector,
    hM01, hΔ01, _hDer01, _hφ01, _hInit01, hOp01,
    r01, Ω'01, r₀01, r₁01, r₂01, rB01, s₀01, s₁01, s₂01, χ01, η01, lam01, J01,
    hr01, hr01R, hΩ'01, hΩ'010, hΩ'01Ω, hr₀01, hr₀₁01, hr₁₂01, hr₂B01,
    hs₀01, hs₀₁01, hs₁₂01, hs₂₀01, hTube01, hVBA01, hAng01, hLam01, hJ01,
    hWide01, hNarrow01, _hCollar01, hPhys01, E01, _EI01, hRep01, _hInitial01, hLead01, _hGuard01, hG1Guard01, _hLaw01⟩ :=
    hActual01
  obtain ⟨Ω02, W02, _hΩ02, _hΩ020, _hΩ02Ω, hW02o, hW02c, hW02p, hW02Ev, _hW02Clock, _hW02sector,
    hM02, hΔ02, _hDer02, _hφ02, _hInit02, hOp02,
    r02, Ω'02, r₀02, r₁02, r₂02, rB02, s₀02, s₁02, s₂02, χ02, η02, lam02, J02,
    hr02, hr02R, hΩ'02, hΩ'020, hΩ'02Ω, hr₀02, hr₀₁02, hr₁₂02, hr₂B02,
    hs₀02, hs₀₁02, hs₁₂02, hs₂₀02, hTube02, hVBA02, hAng02, hLam02, hJ02,
    hWide02, hNarrow02, _hCollar02, hPhys02, E02, _EI02, hRep02, _hInitial02, hLead02, _hGuard02, hG1Guard02, _hLaw02⟩ :=
    hActual02
  let r₀ := min r01 (min r12 r02)
  let rd := (1 + r₀) / 2
  have hr₀ : 1 < r₀ := lt_min hr01 (lt_min hr12 hr02)
  have hrd : 1 < rd := by dsimp [rd]; linarith only [hr₀]
  have hrd₀ : rd < r₀ := by dsimp [rd]; linarith only [hr₀]
  have hrdR : rd < R := hrd₀.trans ((min_le_left _ _).trans_lt hr01R)
  have hrd02 : rd < r02 := hrd₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let Dc := ball (0 : ℂ) rd
  have hDc : Dc ⊆ A := ball_subset_ball hrdR.le
  have hDc01 : Dc ⊆ ball (0 : ℂ) r01 := ball_subset_ball (hrd₀.le.trans (min_le_left _ _))
  have hDc12 : Dc ⊆ ball (0 : ℂ) r12 :=
    ball_subset_ball (hrd₀.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hDc02 : Dc ⊆ ball (0 : ℂ) r02 := ball_subset_ball hrd02.le
  let Ωc := Ω'01 ∩ Ω'12 ∩ Ω'02
  have hΩc : IsOpen Ωc := (hΩ'01.inter hΩ'12).inter hΩ'02
  have hΩc0 : (0 : MPt) ∈ Ωc := ⟨⟨hΩ'010, hΩ'120⟩, hΩ'020⟩
  let Pcap := W01 ∩ W02
  have hPcapO : IsOpen Pcap := hW01o.inter hW02o
  have hPcapC : f1IsConic Pcap := fun p hp c hc => ⟨hW01c p hp.1 c hc, hW02c p hp.2 c hc⟩
  have hpCap : p₀ ∈ Pcap := ⟨hW01p, hW02p⟩
  let central := fun a b => (h4CentralContactLiftV1 (G b).JInv (fun y => ((G b).d ((G b).JInv y))⁻¹)) ∘
    f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b)) ∘ h4CentralContactLiftV1 (G a).J (G a).d
  let Γ := fun a b t μ p => h4ContractionPhaseV1 (G b).contracted (-1) t μ
    (central a b (h4ContractionPhaseV1 (G a).contracted 1 t μ p))
  let g02 := (G 2).JInv ∘ (fun y => p9ToH2Pt (O.phiY (I 0) (I 2) (h2ToP9Pt y))) ∘ (G 0).J
  let gI02 := (G 0).JInv ∘ (fun y => p9ToH2Pt (O.phiY (I 2) (I 0) (h2ToP9Pt y))) ∘ (G 2).J
  let c02 := fun y => O.cY (I 0) (I 2) (h2ToP9Pt ((G 0).J y)) * (G 0).d y / (G 2).d (g02 y)
  let PInv02 := h4CentralContactLiftV1 gI02 (fun y => (c02 (gI02 y))⁻¹)
  let ΓInv02 := fun t μ p => h4ContractionPhaseV1 (G 0).contracted (-1) t μ
    (PInv02 (h4ContractionPhaseV1 (G 2).contracted 1 t μ p))
  let ΨI02 := fun t μ => (Clock 2).L t μ ∘ φI02 ∘ (Clock 0).K t μ
  have hOp01Cap (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωc) :
      f1IsLocalOpMap N₁ Pcap (ψ 0 1 t μ) (fun f p => f (Γ 0 1 t μ p)) :=
    local_map_output_mono (hOp01 t (hDc ht) μ (hΩ'01Ω hμ.1.1)).1 hPcapO hPcapC inter_subset_left
  have hOp12Cap (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωc) :
      f1IsLocalOpMap N₂ N₁ (ψ 1 2 t μ) (fun f p => f (Γ 1 2 t μ p)) :=
    local_map_output_mono (hOp12 t (hDc ht) μ (hΩ'12Ω hμ.1.2)).1 hN₁o hN₁c
      (hN₁sub.trans (inter_subset_left.trans inter_subset_left))
  have hCapTgt : Pcap ⊆ (Clock 0).Tgt := inter_subset_left.trans hW01Clock
  have hCCap (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωc) :
      f1ZIsAnalytic 0 Pcap (C t μ) ∧ f1FirstUnitClass Pcap (C t μ) ∧
      f1ZEqOn Pcap (f1ZProd 0 0 (f1ZAdjoint 0 (C t μ)) (C t μ)) f1ZOne ∧
      f1ZEqOn Pcap (f1ZProd 0 0 (C t μ) (f1ZAdjoint 0 (C t μ))) f1ZOne := by
    obtain ⟨han, hUnit, hL, hR⟩ := hC t (hDc ht) μ (hΩ01Ω (hΩ'01Ω hμ.1.1))
    have hCeq : C t μ = (Clock 0).L t μ ((Q 0).k (O.COp (I 0) (I 1) (I 2))) := by
      simp only [C, (hQKeep 0).1]
    rw [hCeq]
    exact ⟨symbol_mono hPcapO hPcapC hCapTgt han,
      ⟨fun k hk p hp => hUnit.1 k hk p (hCapTgt hp), fun p hp => hUnit.2 p (hCapTgt hp)⟩,
      fun k p hp => hL k p (hCapTgt hp), fun k p hp => hR k p (hCapTgt hp)⟩
  have hAssocCap (E : Set F1PhasePt) (hEo : IsOpen E) (hEc : f1IsConic E) (hEp : p₀ ∈ E) :
      ∃ (Θ : Set MPt) (W : Set F1PhasePt),
        IsOpen Θ ∧ (0 : MPt) ∈ Θ ∧ IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E ∧
        ∀ t ∈ Dc, ∀ μ ∈ Θ, ∀ m P, f1ZIsAnalytic m N₂ P →
          f1ZEqOn W (ψ 0 1 t μ (ψ 1 2 t μ P))
            (f1ZProd m 0 (f1ZProd 0 m (C t μ) (ψ 0 2 t μ P)) (f1ZAdjoint 0 (C t μ))) := by
    obtain ⟨Θ, W, hΘ, hΘ0, _, hWo, hWc, hWp, hWE, _, hW⟩ := hAssoc N₂ E hN₂o hN₂c hpN₂
      (hN₂sub.trans inter_subset_right) hEo hEc hEp rd hrd hrdR
    refine ⟨Θ, W, hΘ, hΘ0, hWo, hWc, hWp, hWE, ?_⟩
    intro t ht μ hμ m P hP
    simpa only [ψ, φ, C, (hQKeep 0).1, (hQKeep 1).1, (hQKeep 1).2.1, (hQKeep 2).2.1]
      using hW t ht μ hμ m P hP
  have hInvCap (E : Set F1PhasePt) (hEo : IsOpen E) (hEc : f1IsConic E) (hEp : p₀ ∈ E) :
      ∃ (Θ : Set MPt) (W N₀ W₀ : Set F1PhasePt),
        IsOpen Θ ∧ (0 : MPt) ∈ Θ ∧
        IsOpen W ∧ f1IsConic W ∧ p₀ ∈ W ∧ W ⊆ E ∧
        IsOpen N₀ ∧ f1IsConic N₀ ∧ p₀ ∈ N₀ ∧ N₀ ⊆ N₂ ∧
        IsOpen W₀ ∧ f1IsConic W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ W ∧
        ∀ t ∈ Dc, ∀ μ ∈ Θ,
          f1IsLocalOpMap N₂ W (ψ 0 2 t μ) (fun f p => f (Γ 0 2 t μ p)) ∧
          f1IsLocalOpMap W N₀ (ΨI02 t μ) (fun f p => f (ΓInv02 t μ p)) ∧
          f1IsLocalOpMap N₀ W₀ (ψ 0 2 t μ) (fun f p => f (Γ 0 2 t μ p)) ∧
          (∀ m P, f1ZIsAnalytic m N₂ P → f1ZEqOn N₀ (ΨI02 t μ (ψ 0 2 t μ P)) P) ∧
          ∀ m Q, f1ZIsAnalytic m W Q → f1ZEqOn W₀ (ψ 0 2 t μ (ΨI02 t μ Q)) Q := by
    obtain ⟨Θ, W, N₀, W₀, hΘ, hΘ0, hWo, hWc, hWp, hWE, _, hN₀o, hN₀c, hN₀p, hN₀₂,
      hW₀o, hW₀c, hW₀p, hW₀W, hW⟩ := hInv02 N₂ E hN₂o hN₂c hpN₂ (hN₂sub.trans inter_subset_right)
        (hN₂sub.trans (inter_subset_left.trans inter_subset_left)) hEo hEc hEp rd (zero_lt_one.trans hrd) hrdR
    exact ⟨Θ, W, N₀, W₀, hΘ, hΘ0, hWo, hWc, hWp, hWE, hN₀o, hN₀c, hN₀p, hN₀₂,
      hW₀o, hW₀c, hW₀p, hW₀W, hW⟩
  obtain ⟨Ωop, W, N₀, W₀, hΩop, hΩop0, hΩopC, hWo, hWc, hWp, hWCap,
    hN₀o, hN₀c, hN₀p, hN₀₂, hW₀o, hW₀c, hW₀p, _hW₀W, hOpAll⟩ :=
    hHelp.1 (ψ 0 1) (ψ 1 2) (ψ 0 2) ΨI02 (Γ 0 1) (Γ 1 2) (Γ 0 2) ΓInv02 C
      hΩc hΩc0 ⟨hPcapO, hPcapC, hpCap⟩ hOp01Cap hOp12Cap hCCap hAssocCap hInvCap
  obtain ⟨Ev02mid, A02mid, hEv02mid, hA02midOpen, hA02mid0, hActual02mid⟩ :=
    hE02 (W₀ ∩ N₀) N₀ (hW₀o.inter hN₀o)
      (fun p hp c hc => ⟨hW₀c p hp.1 c hc, hN₀c p hp.2 c hc⟩) ⟨hW₀p, hN₀p⟩
      hN₀o hN₀c hN₀p (hN₀₂.trans (hN₂sub.trans inter_subset_right))
  obtain ⟨Ω02mid, W02mid, hΩ02mid, hΩ02mid0, _hΩ02midΩ, hW02mido, hW02midc, hW02midp, hW02midEv,
    _hW02midClock, _hW02midsector, hM02mid, _hΔ02mid, hDer02mid, hφ02mid, hInit02mid, _hOp02mid, _⟩ :=
    hActual02mid
  let b12 := ball (0 : G1Q) rB12
  let b01 := ball (0 : G1Q) rB01
  let b02 := ball (0 : G1Q) rB02
  let l₁12 := ball (0 : G1Q) s₁12
  let l₂12 := ball (0 : G1Q) s₂12
  let l₁01 := ball (0 : G1Q) s₁01
  let l₂01 := ball (0 : G1Q) s₂01
  let l₁02 := ball (0 : G1Q) s₁02
  let l₂02 := ball (0 : G1Q) s₂02
  have hBpos12 : 0 < rB12 := hr₀12.trans (hr₀₁12.trans (hr₁₂12.trans hr₂B12))
  have hBpos01 : 0 < rB01 := hr₀01.trans (hr₀₁01.trans (hr₁₂01.trans hr₂B01))
  have hBpos02 : 0 < rB02 := hr₀02.trans (hr₀₁02.trans (hr₁₂02.trans hr₂B02))
  have hLbase12 : l₂12 ⊆ b12 := ball_subset_ball (hs₂₀12.trans (hr₀₁12.trans (hr₁₂12.trans hr₂B12))).le
  have hLbase01 : l₂01 ⊆ b01 := ball_subset_ball (hs₂₀01.trans (hr₀₁01.trans (hr₁₂01.trans hr₂B01))).le
  have hLbase02 : l₂02 ⊆ b02 := ball_subset_ball (hs₂₀02.trans (hr₀₁02.trans (hr₁₂02.trans hr₂B02))).le
  have hAxes12 (q : G1Q) (hq : q ∈ b12) : h4ReferenceSkyPhaseV1 q 1 ∈ W12 :=
    hTube12 (tube_contains_axes hBpos12 hBpos12 q hq)
  have hAxes01 (q : G1Q) (hq : q ∈ b01) : h4ReferenceSkyPhaseV1 q 1 ∈ W01 :=
    hTube01 (tube_contains_axes hBpos01 hBpos01 q hq)
  have hAxes02 (q : G1Q) (hq : q ∈ b02) : h4ReferenceSkyPhaseV1 q 1 ∈ W02 :=
    hTube02 (tube_contains_axes hBpos02 hBpos02 q hq)
  have hTaxis12 (q : G1Q) (hq : q ∈ b12) : h4ReferenceSkyPhaseV1 q 1 ∈ T12 :=
    (hEv12 (hW12Ev (hAxes12 q hq))).2
  have hTaxis01 (q : G1Q) (hq : q ∈ b01) : h4ReferenceSkyPhaseV1 q 1 ∈ T01 :=
    (hEv01 (hW01Ev (hAxes01 q hq))).2
  have hTaxis02 (q : G1Q) (hq : q ∈ b02) : h4ReferenceSkyPhaseV1 q 1 ∈ T02 :=
    (hEv02 (hW02Ev (hAxes02 q hq))).2
  obtain ⟨w₀, hw₀, hW⟩ := phase_tube_inside hWo hWc hWp
  let v₀ := min w₀ (min s₁01 (min s₁02 εroot))
  have hv₀ : 0 < v₀ := lt_min hw₀
    (lt_min (hs₀01.trans hs₀₁01) (lt_min (hs₀02.trans hs₀₁02) hεroot))
  let V₀ := ball (0 : G1Q) v₀
  let U₀ := g1Tube V₀ v₀ v₀
  have hU₀W : U₀ ⊆ W := hW _ hv₀ (min_le_left _ _)
  have hV₀01 : V₀ ⊆ l₁01 := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hV₀02 : V₀ ⊆ l₁02 := ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨ws, hws, hWmid⟩ := phase_tube_inside hW02mido hW02midc hW02midp
  obtain ⟨wA, hwA, hwAS⟩ := Metric.isOpen_iff.mp hA02midOpen 0 hA02mid0
  let vlimit := min v₀ (min r₀02 v₂)
  let vs := (min (min ws wA) vlimit) / 2
  have hlimit : 0 < vlimit := lt_min hv₀ (lt_min hr₀02 hv₂)
  have hvs : 0 < vs := half_pos (lt_min (lt_min hws hwA) hlimit)
  have hvs2 : vs < min (min ws wA) vlimit := half_lt_self (lt_min (lt_min hws hwA) hlimit)
  have hvsWS : vs ≤ ws := (hvs2.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hvsAS : vs ≤ wA := (hvs2.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hvsL : vs < vlimit := hvs2.trans_le (min_le_right _ _)
  let vb := (vs + vlimit) / 2
  have hsvb : vs < vb := by dsimp [vb]; linarith only [hvsL]
  have hvbL : vb < vlimit := by dsimp [vb]; linarith only [hvsL]
  let vm := vs / 2
  let v₂' := vm / 2
  let v₀' := v₂' / 2
  let va := v₀' / 2
  have hvm : 0 < vm := half_pos hvs
  have hv₂' : 0 < v₂' := half_pos hvm
  have hv₀' : 0 < v₀' := half_pos hv₂'
  have hva : 0 < va := half_pos hv₀'
  have ham : va < v₀' := half_lt_self hv₀'
  have h0s : v₀' < v₂' := half_lt_self hv₂'
  have hsm : v₂' < vm := half_lt_self hvm
  have hms : vm < vs := half_lt_self hvs
  let V₀' := ball (0 : G1Q) v₀'
  let V₂' := ball (0 : G1Q) v₂'
  let Vₘ := ball (0 : G1Q) vm
  let Vₛ := ball (0 : G1Q) vs
  let U₂' := g1Tube V₂' v₂' v₂'
  let Uₛ := g1Tube Vₛ vs vs
  let Uₘ := g1Tube Vₘ vs vs
  have hUₛMid : Uₛ ⊆ W02mid := hWmid _ hvs hvsWS
  have hUₘUₛ : Uₘ ⊆ Uₛ := cone_tube_angle (ball_subset_ball hms.le) le_rfl le_rfl
  have hU₂'Uₛ : U₂' ⊆ Uₛ := cone_tube_angle (ball_subset_ball (hsm.trans hms).le)
    (hsm.trans hms).le (hsm.trans hms).le
  have hUₛN₀ : Uₛ ⊆ N₀ := hUₛMid.trans (hW02midEv.trans (hEv02mid.trans inter_subset_right))
  have hUₘW₀ : Uₘ ⊆ W₀ := hUₘUₛ.trans (hUₛMid.trans (hW02midEv.trans (hEv02mid.trans inter_subset_left)))
  have hVₛA : Vₛ ⊆ A02mid := (ball_subset_ball hvsAS).trans hwAS
  have hVsB : vs ≤ rB02 := ((hvsL.le.trans ((min_le_right _ _).trans (min_le_left _ _))).trans hr₀₁02.le).trans (hr₁₂02.le.trans hr₂B02.le)
  have hUModB : g1Tube b02 vs vs ⊆ W02 := (cone_tube_angle Subset.rfl hVsB hVsB).trans hTube02
  have hSrc12 : l₂12 ⊆ V₂ := fun q hq => angle_of_axis_in_tube ((hEv12 (hW12Ev (hAxes12 q (hLbase12 hq)))).1)
  have hSrc01 : l₂01 ⊆ V₁ := fun q hq => angle_of_axis_in_tube ((hEv01 (hW01Ev (hAxes01 q (hLbase01 hq)))).1)
  have hSrc02 : l₂02 ⊆ V₂ := fun q hq => angle_of_axis_in_tube ((hEv02 (hW02Ev (hAxes02 q (hLbase02 hq)))).1)
  let Δ := fun a b t μ => f1ZSub
    (h3FlattenGen (fun q => -h4ContractionSpeedV1 (G a).contracted (t, μ, q)))
    (ψ a b t μ (h3FlattenGen (fun q => -h4ContractionSpeedV1 (G b).contracted (t, μ, q))))
  let MForm := fun a b d f => opModToH3Form d (M a b (opModOfH3Form d f))
  let Raw01 := fun t μ d f => g2TangentEvol (fun s => Δ 0 1 s μ) (fun s => χ01 s μ)
    (fun s => η01 s μ) (fun s => lam01 s μ) (fun s => J01 s μ) (MForm 0 1 d f) t
  let Raw12 := fun t μ d f => g2TangentEvol (fun s => Δ 1 2 s μ) (fun s => χ12 s μ)
    (fun s => η12 s μ) (fun s => lam12 s μ) (fun s => J12 s μ) (MForm 1 2 d f) t
  let Raw02 := fun t μ d f => g2TangentEvol (fun s => Δ 0 2 s μ) (fun s => χ02 s μ)
    (fun s => η02 s μ) (fun s => lam02 s μ) (fun s => J02 s μ) (MForm 0 2 d f) t
  have hRaw01 (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωc) :
      H3BufGuard N₁ (g1ConeDom V₁) (g1ConeDom V₀) (ψ 0 1 t μ) (Raw01 t μ) :=
    guard_window_mono hN₁o hN₁c Subset.rfl isOpen_ball hSrc01
      isOpen_ball hV₀01 (hG1Guard01 μ hμ.1.1 t (hDc01 ht))
  have hRaw12 (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωc) :
      H3BufGuard N₂ (g1ConeDom V₂) (g1ConeDom V₁) (ψ 1 2 t μ) (Raw12 t μ) :=
    guard_window_mono hN₂o hN₂c Subset.rfl isOpen_ball hSrc12
      isOpen_ball hV₁12 (hG1Guard12 μ hμ.1.2 t (hDc12 ht))
  have hRaw02 (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωc) :
      H3BufGuard N₂ (g1ConeDom V₂) (g1ConeDom V₀) (ψ 0 2 t μ) (Raw02 t μ) :=
    guard_window_mono hN₂o hN₂c Subset.rfl isOpen_ball hSrc02
      isOpen_ball hV₀02 (hG1Guard02 μ hμ.2 t (hDc02 ht))
  let gCentral := fun a b => (G b).JInv ∘ (fun y => p9ToH2Pt (O.phiY (I a) (I b) (h2ToP9Pt y))) ∘ (G a).J
  let cCentral := fun a b y =>
    O.cY (I a) (I b) (h2ToP9Pt ((G a).J y)) * (G a).d y / (G b).d (gCentral a b y)
  let Pcentral := fun a b => h4CentralContactLiftV1 (gCentral a b) (cCentral a b)
  have hΓ0 (a b : Fin 3) : Γ a b 0 0 = central a b := by
    funext p
    change h4ContractionPhaseV1 (G b).contracted (-1) 0 0
      (central a b (h4ContractionPhaseV1 (G a).contracted 1 0 0 p)) = central a b p
    rw [contraction_phase_zero, contraction_phase_zero]
  have hAxis01 (q : G1Q) (hq : q ∈ l₂01) : h1ChosenStraighteningAxisV1 q 1 ∈ T01 ∧
      ∃ k ≠ 0, Pcentral 0 1 (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 q k := by
    have hp := hTaxis01 q (hLbase01 hq)
    obtain ⟨hχ, hχ0, _, _, _, _, _, hk, _, _, hΓ⟩ :=
      hPhys01 0 (mem_ball_self (zero_lt_one.trans hr01)) 0 hΩ'010 q (hLbase01 hq)
    refine ⟨(chosen_axis_eq_reference q 1).symm ▸ hp, _, hk, ?_⟩
    rw [chosen_axis_eq_reference, chosen_axis_eq_reference]
    calc Pcentral 0 1 (h4ReferenceSkyPhaseV1 q 1) = central 0 1 (h4ReferenceSkyPhaseV1 q 1) := hEqP01 hp
      _ = Γ 0 1 0 0 (h4ReferenceSkyPhaseV1 q 1) := congrFun (hΓ0 0 1).symm _
      _ = _ := by simpa only [hχ, hχ0, mul_one] using hΓ 1 one_ne_zero
  have hAxis12 (q : G1Q) (hq : q ∈ l₂12) : h1ChosenStraighteningAxisV1 q 1 ∈ T12 ∧
      ∃ k ≠ 0, Pcentral 1 2 (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 q k := by
    have hp := hTaxis12 q (hLbase12 hq)
    obtain ⟨hχ, hχ0, _, _, _, _, _, hk, _, _, hΓ⟩ :=
      hPhys12 0 (mem_ball_self (zero_lt_one.trans hr12)) 0 hΩ'120 q (hLbase12 hq)
    refine ⟨(chosen_axis_eq_reference q 1).symm ▸ hp, _, hk, ?_⟩
    rw [chosen_axis_eq_reference, chosen_axis_eq_reference]
    calc Pcentral 1 2 (h4ReferenceSkyPhaseV1 q 1) = central 1 2 (h4ReferenceSkyPhaseV1 q 1) := hEqP12 hp
      _ = Γ 1 2 0 0 (h4ReferenceSkyPhaseV1 q 1) := congrFun (hΓ0 1 2).symm _
      _ = _ := by simpa only [hχ, hχ0, mul_one] using hΓ 1 one_ne_zero
  have hAxis02 (q : G1Q) (hq : q ∈ l₂02) : h1ChosenStraighteningAxisV1 q 1 ∈ T02 ∧
      ∃ k ≠ 0, Pcentral 0 2 (h1ChosenStraighteningAxisV1 q 1) = h1ChosenStraighteningAxisV1 q k := by
    have hp := hTaxis02 q (hLbase02 hq)
    obtain ⟨hχ, hχ0, _, _, _, _, _, hk, _, _, hΓ⟩ :=
      hPhys02 0 (mem_ball_self (zero_lt_one.trans hr02)) 0 hΩ'020 q (hLbase02 hq)
    refine ⟨(chosen_axis_eq_reference q 1).symm ▸ hp, _, hk, ?_⟩
    rw [chosen_axis_eq_reference, chosen_axis_eq_reference]
    calc Pcentral 0 2 (h4ReferenceSkyPhaseV1 q 1) = central 0 2 (h4ReferenceSkyPhaseV1 q 1) := hEqP02 hp
      _ = Γ 0 2 0 0 (h4ReferenceSkyPhaseV1 q 1) := congrFun (hΓ0 0 2).symm _
      _ = _ := by simpa only [hχ, hχ0, mul_one] using hΓ 1 one_ne_zero
  have hM12c := central_lead_from_unit_axis hHelp.2.2.1 hS12o hS12c
    (hS12U.trans (hQKeep 2).2.2.2.2.1) hT12o hT12c hN₂o hN₂c (fun _ h => h.1)
    (V := l₂12) isOpen_ball (convex_ball (0 : G1Q) s₂12).isPreconnected
    (mem_ball_self (hs₀12.trans (hs₀₁12.trans hs₁₂12))) hT12p
    hEqP12 hPS12 hRL12 hPA12 hQA12 hScaleP12 hScaleQ12 hLio12 hAxis12
    hφ12c hφI12c hFL12 hRF12 hFamF12 hFamI12
    (fun V hVo hV => hM12 V hVo (hV.trans (hLbase12.trans hVBA12)))
  have hM01c := central_lead_from_unit_axis hHelp.2.2.1 hS01o hS01c
    (hS01U.trans (hQKeep 1).2.2.2.2.1) hT01o hT01c hN₁o hN₁c (fun _ h => h.1)
    (V := l₂01) isOpen_ball (convex_ball (0 : G1Q) s₂01).isPreconnected
    (mem_ball_self (hs₀01.trans (hs₀₁01.trans hs₁₂01))) hT01p
    hEqP01 hPS01 hRL01 hPA01 hQA01 hScaleP01 hScaleQ01 hLio01 hAxis01
    hφ01c hφI01c hFL01 hRF01 hFamF01 hFamI01
    (fun V hVo hV => hM01 V hVo (hV.trans (hLbase01.trans hVBA01)))
  have hM02c := central_lead_from_unit_axis hHelp.2.2.1 hS02o hS02c
    (hS02U.trans (hQKeep 2).2.2.2.2.1) hT02o hT02c hN₂o hN₂c (fun _ h => h.1)
    (V := l₂02) isOpen_ball (convex_ball (0 : G1Q) s₂02).isPreconnected
    (mem_ball_self (hs₀02.trans (hs₀₁02.trans hs₁₂02))) hT02p
    hEqP02 hPS02 hRL02 hPA02 hQA02 hScaleP02 hScaleQ02 hLio02 hAxis02
    hφ02c hφI02c hFL02 hRF02 hFamF02 hFamI02
    (fun V hVo hV => hM02 V hVo (hV.trans (hLbase02.trans hVBA02)))
  obtain ⟨hJoint01, hInit01, hInvEdge01⟩ := edge_g2c_inverse_and_init hG2c hHelp
    (Δ := Δ 0 1) (χ := χ01) (η := η01) (lam := lam01) (J := J01) (M := M 0 1) (MI := MI01)
    hΩ'01 hΩ'01Ω hr01R hs₀01 hs₀₁01 hs₁₂01
    (hs₂₀01.trans (hr₀₁01.trans (hr₁₂01.trans hr₂B01))) hTube01 hVBA01
    hΔ01 (fun a ha μ hμ => (hOp01 a ha μ hμ).2) hAng01 hLam01 hJ01 hNarrow01 hM01
  obtain ⟨hJoint12, hInit12, hInvEdge12⟩ := edge_g2c_inverse_and_init hG2c hHelp
    (Δ := Δ 1 2) (χ := χ12) (η := η12) (lam := lam12) (J := J12) (M := M 1 2) (MI := MI12)
    hΩ'12 hΩ'12Ω hr12R hs₀12 hs₀₁12 hs₁₂12
    (hs₂₀12.trans (hr₀₁12.trans (hr₁₂12.trans hr₂B12))) hTube12 hVBA12
    hΔ12 (fun a ha μ hμ => (hOp12 a ha μ hμ).2) hAng12 hLam12 hJ12 hNarrow12 hM12
  obtain ⟨hJoint02, hInit02, hInvEdge02⟩ := edge_g2c_inverse_and_init hG2c hHelp
    (Δ := Δ 0 2) (χ := χ02) (η := η02) (lam := lam02) (J := J02) (M := M 0 2) (MI := MI02)
    hΩ'02 hΩ'02Ω hr02R hs₀02 hs₀₁02 hs₁₂02
    (hs₂₀02.trans (hr₀₁02.trans (hr₁₂02.trans hr₂B02))) hTube02 hVBA02
    hΔ02 (fun a ha μ hμ => (hOp02 a ha μ hμ).2) hAng02 hLam02 hJ02 hNarrow02 hM02
  have hFlow01Dc (μ : MPt) (hμ : μ ∈ Ω'01) :=
    restrict_flow_time (zero_lt_one.trans hrd) (hrd₀.le.trans (min_le_left _ _)) (hNarrow01 μ hμ)
  have hFlow12Dc (μ : MPt) (hμ : μ ∈ Ω'12) :=
    restrict_flow_time (zero_lt_one.trans hrd)
      (hrd₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))) (hNarrow12 μ hμ)
  have hFlow02Dc (μ : MPt) (hμ : μ ∈ Ω'02) :=
    restrict_flow_time (zero_lt_one.trans hrd) hrd02.le (hNarrow02 μ hμ)
  have hAnFlow01 : (∀ i : Fin 2,
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ01 p.1.2 p.1.1 p.2 i) ((Ωc ×ˢ Dc) ×ˢ b01) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η01 p.1.2 p.1.1 p.2 i) ((Ωc ×ˢ Dc) ×ˢ b01)) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam01 p.1.2 p.1.1 p.2) ((Ωc ×ˢ Dc) ×ˢ b01) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J01 p.1.2 p.1.1 p.2) ((Ωc ×ˢ Dc) ×ˢ b01) :=
    ⟨fun i => ⟨swap_time_and_parameter (hAng01 i).1 hDc01 (fun _ h => h.1.1) Subset.rfl,
      swap_time_and_parameter (hAng01 i).2 hDc01 (fun _ h => h.1.1) Subset.rfl⟩,
      swap_time_and_parameter hLam01 hDc01 (fun _ h => h.1.1) Subset.rfl,
      swap_time_and_parameter hJ01 hDc01 (fun _ h => h.1.1) Subset.rfl⟩
  have hAnFlow12 : (∀ i : Fin 2,
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ12 p.1.2 p.1.1 p.2 i) ((Ωc ×ˢ Dc) ×ˢ b12) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η12 p.1.2 p.1.1 p.2 i) ((Ωc ×ˢ Dc) ×ˢ b12)) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam12 p.1.2 p.1.1 p.2) ((Ωc ×ˢ Dc) ×ˢ b12) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J12 p.1.2 p.1.1 p.2) ((Ωc ×ˢ Dc) ×ˢ b12) :=
    ⟨fun i => ⟨swap_time_and_parameter (hAng12 i).1 hDc12 (fun _ h => h.1.2) Subset.rfl,
      swap_time_and_parameter (hAng12 i).2 hDc12 (fun _ h => h.1.2) Subset.rfl⟩,
      swap_time_and_parameter hLam12 hDc12 (fun _ h => h.1.2) Subset.rfl,
      swap_time_and_parameter hJ12 hDc12 (fun _ h => h.1.2) Subset.rfl⟩
  have hAnFlow02 : (∀ i : Fin 2,
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => χ02 p.1.2 p.1.1 p.2 i) ((Ωc ×ˢ Dc) ×ˢ b02) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => η02 p.1.2 p.1.1 p.2 i) ((Ωc ×ˢ Dc) ×ˢ b02)) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => lam02 p.1.2 p.1.1 p.2) ((Ωc ×ˢ Dc) ×ˢ b02) ∧
      AnalyticOnNhd ℂ (fun p : (MPt × ℂ) × G1Q => J02 p.1.2 p.1.1 p.2) ((Ωc ×ˢ Dc) ×ˢ b02) :=
    ⟨fun i => ⟨swap_time_and_parameter (hAng02 i).1 hDc02 (fun _ h => h.2) Subset.rfl,
      swap_time_and_parameter (hAng02 i).2 hDc02 (fun _ h => h.2) Subset.rfl⟩,
      swap_time_and_parameter hLam02 hDc02 (fun _ h => h.2) Subset.rfl,
      swap_time_and_parameter hJ02 hDc02 (fun _ h => h.2) Subset.rfl⟩
  obtain ⟨Ωflow, hΩflow, hΩflow0, hMForm₂', ⟨hFormRoundₛ1, hFormRound₂'2⟩, hMidAll⟩ :=
    build_mid_volterra hBuf hHelp G (φ02 := φ 0 2) (ψ02 := ψ 0 2)
      (Δ02 := Δ 0 2) (χ02 := χ02) (η02 := η02) (lam02 := lam02) (J02 := J02)
      (M02 := M 0 2) (MI02 := MI02)
      hΩ'02 hΩ'020 hΩ'02Ω hΩ02mid hΩ02mid0 hrd hrd02 hrdR hva ham h0s hsm hms hsvb
      hr₂B02
      (hvbL.le.trans (min_le_left _ _))
      (hvsL.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hvbL.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (hr₀₁02.le.trans hr₁₂02.le))))
      hUModB hUₛMid hUₛN₀ hVₛA hΔ02 (fun a ha μ hμ => (hOp02 a ha μ hμ).2)
      hAng02 hLam02 hJ02 hWide02 (fun a ha μ hμ q hq => (hPhys02 a ha μ hμ q hq).2.2.1)
      hM02mid (fun m P hP => (hφ02mid.2.2.2.2.1 m P hP).1) hDer02mid hInit02mid
  clear hS01o hS01c hS01p hS01U hT01o hT01c hT01p hScaleP01 hScaleQ01 hRL01 hφ01c hφI01c hFL01 hRF01 hEqP01 hPS01 hPA01 hQA01 hLio01 hFamF01 hFamI01 hS12o hS12c hS12p hS12U hT12o hT12c hT12p hScaleP12 hScaleQ12 hRL12 hφ12c hφI12c hFL12 hRF12 hEqP12 hPS12 hPA12 hQA12 hLio12 hFamF12 hFamI12 hS02o hS02c hS02p hS02U hT02o hT02c hT02p hScaleP02 hScaleQ02 hRL02 hφ02c hφI02c hFL02 hRF02 hEqP02 hPS02 hPA02 hQA02 hLio02 hFamF02 hFamI02 hInv02 hC hAssoc hInv hClockInv hOp01Cap hOp12Cap hCCap hAssocCap hInvCap hEv01 hEv12 hEv02 hEv02mid hA02midOpen hA02mid0 hΩ02mid hΩ02mid0 hW02mido hW02midc hW02midp hW02midEv hM02mid hDer02mid hφ02mid hInit02mid hΔ01 hΔ12 hΔ02 hAng01 hAng12 hAng02 hLam01 hLam12 hLam02 hOp01 hOp12 hOp02 hAxes12 hAxes01 hAxes02 hTaxis12 hTaxis01 hTaxis02 hAxis01 hAxis12 hAxis02 hΓ0 hBpos12 hBpos01 hBpos02 hTube12 hTube01 hTube02 hW12o hW12c hW12p hW12Ev hW01o hW01c hW01p hW01Ev hW01Clock hW02o hW02c hW02p hW02Ev hPcapO hPcapC hpCap hW₁ hW hWmid hwAS hUₛMid hUₘUₛ hVₛA hVsB hUModB hG1Guard01 hG1Guard12 hG1Guard02 hΩ01Ω hΩ'01 hΩ'010 hΩ'01Ω hΩ'12 hΩ'120 hΩ'12Ω hΩ'02 hΩ'020 hΩ'02Ω hΩc hΩc0 hDc hr₀ hrd₀ hrd02 hN₀o hN₀c hN₀p hW₀o hW₀c hW₀p hr01R hr12R hr02R
  let V := fun a : Fin 3 => if a = 0 then V₀' else if a = 1 then V₁ else V₂'
  let Vouter := fun a : Fin 3 => if a = 0 then V₀ else if a = 1 then V₁ else V₂
  have hVrootOpen (a : Fin 3) : IsOpen (V a) ∧ (0 : G1Q) ∈ V a := by
    fin_cases a
    · exact ⟨isOpen_ball, mem_ball_self hv₀'⟩
    · exact ⟨isOpen_ball, mem_ball_self hv₁⟩
    · exact ⟨isOpen_ball, mem_ball_self hv₂'⟩
  obtain ⟨Ωmark, hΩmark, hΩmark0, hMark⟩ := hRWindow V hVrootOpen rd (zero_lt_one.trans hrd)
  let Ωfinal := Ωop ∩ Ωflow ∩ Ωmark ∩ ball (0 : MPt) δroot
  have hΩfinal : IsOpen Ωfinal := ((hΩop.inter hΩflow).inter hΩmark).inter isOpen_ball
  have hΩfinal0 : (0 : MPt) ∈ Ωfinal := ⟨⟨⟨hΩop0, hΩflow0⟩, hΩmark0⟩, mem_ball_self hδroot⟩
  let mark := fun a (t : ℂ) (μ : MPt) => ((G a).point (x + t • μ) u).2.1
  let geo := fun (a b : Fin 3) (t : ℂ) (μ : MPt) (q : G1Q) => ((G b).point (x + t • μ) ((G a).U (x + t • μ, q))).2.1
  let rRootRaw := fun a b (p : MPt × H3ModQ) =>
    let w := (G a).U p
    O.rootTrans (I a) (I b) p.1 β.1 β.2 (w 0, w 1) *
      frame b (p.1, ((G b).point p.1 w).2.1) /
      frame a (p.1, ((G a).point p.1 w).2.1)
  let rRoot := fun a b z q =>
    let w := (G a).U (z, q)
    let q' := ((G b).point z w).2.1
    O.rootTrans (I a) (I b) z β.1 β.2 (w 0, w 1) * frame b (z, q') / frame a (z, q)
  have hRootRadius (a : Fin 3) : V a ⊆ ball (0 : G1Q) εroot := by
    fin_cases a
    · exact ball_subset_ball ((h0s.trans (hsm.trans (hms.trans hvsL))).le.trans
        ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    · exact ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
    · exact ball_subset_ball ((hsm.trans (hms.trans hvsL)).le.trans
        ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hV0'01 : V₀' ⊆ l₁01 :=
    (ball_subset_ball ((h0s.trans (hsm.trans (hms.trans hvsL))).le.trans (min_le_left _ _))).trans hV₀01
  have hV0'02 : V₀' ⊆ l₁02 :=
    (ball_subset_ball ((h0s.trans (hsm.trans (hms.trans hvsL))).le.trans (min_le_left _ _))).trans hV₀02
  have hBaseRoot (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωfinal) (a b : Fin 3)
      (q : G1Q) (hq : q ∈ V a) :
      let z := x + t • μ
      z ∈ Z ∧ z ∈ (G a).W ∧ z ∈ (G b).W ∧ q ∈ (G a).VNew ∧
        (G a).U (z, q) ∈ Vroot ∧ (G a).U (z, q) ∈ (G b).VOld ∧ geo a b t μ q ∈ (G b).VNew :=
    hRootDomain t (closedBall_subset_closedBall hrdR.le (ball_subset_closedBall ht)) μ hμ.2 q (hRootRadius a hq) a b
  have hPointU (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωfinal) (a b : Fin 3)
      (q : G1Q) (hq : q ∈ V a) :
      ((G a).point (x + t • μ) ((G a).U (x + t • μ, q))).2.1 = q := by
    obtain ⟨_, hA, _, hQ, _, _, _⟩ := hBaseRoot t ht μ hμ a b q hq
    exact ((G a).graph (x + t • μ) hA q hQ).2.1
  have hRootEq (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωfinal) (a b : Fin 3)
      (q : G1Q) (hq : q ∈ V a) :
      rRootRaw a b (x + t • μ, q) = rRoot a b (x + t • μ) q := by
    change O.rootTrans (I a) (I b) (x + t • μ) β.1 β.2
        (((G a).U (x + t • μ, q)) 0, ((G a).U (x + t • μ, q)) 1) *
        frame b (x + t • μ, ((G b).point (x + t • μ) ((G a).U (x + t • μ, q))).2.1) /
        frame a (x + t • μ, ((G a).point (x + t • μ) ((G a).U (x + t • μ, q))).2.1) =
      O.rootTrans (I a) (I b) (x + t • μ) β.1 β.2
        (((G a).U (x + t • μ, q)) 0, ((G a).U (x + t • μ, q)) 1) *
        frame b (x + t • μ, ((G b).point (x + t • μ) ((G a).U (x + t • μ, q))).2.1) /
        frame a (x + t • μ, q)
    rw [hPointU t ht μ hμ a b q hq]
  have hView (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωfinal) (a b : Fin 3) :
      AnalyticOnNhd ℂ (rRoot a b (x + t • μ)) (V a) := by
    let z := x + t • μ
    let P := ({z} : Set MPt) ×ˢ V a
    have hPS : P ⊆ (G a).W ×ˢ (G a).VNew := by
      rintro ⟨w, q⟩ ⟨hw, hq⟩
      have hw' : w = z := mem_singleton_iff.mp hw
      subst w
      obtain ⟨_, hA, _, hQ, _, _, _⟩ := hBaseRoot t ht μ hμ a b q hq
      exact ⟨hA, hQ⟩
    have hPV : MapsTo (fun p : MPt × G1Q => (p.1, (G a).U p)) P (Z ×ˢ Vroot) := by
      rintro ⟨w, q⟩ ⟨hw, hq⟩
      have hw' : w = z := mem_singleton_iff.mp hw
      subst w
      obtain ⟨hZ, _, _, _, hV, _, _⟩ := hBaseRoot t ht μ hμ a b q hq
      exact ⟨hZ, hV⟩
    intro q hq
    have hRawAt : AnalyticAt ℂ (fun w : G1Q => rRootRaw a b (z, w)) q :=
      AnalyticAt.comp (f := fun w : G1Q => (z, w)) (g := rRootRaw a b)
        (hRAn a b P hPS hPV (z, q) ⟨rfl, hq⟩) (analyticAt_const.prod analyticAt_id)
    exact hRawAt.congr (Filter.eventuallyEq_of_mem ((hVrootOpen a).1.mem_nhds hq)
      (fun w hw => hRootEq t ht μ hμ a b w hw))
  have hRootSq (t : ℂ) (ht : t ∈ Dc) (μ : MPt) (hμ : μ ∈ Ωfinal) (a b : Fin 3)
      (q : G1Q) (hq : q ∈ V a) :
      rRoot a b (x + t • μ) q ≠ 0 ∧ (rRoot a b (x + t • μ) q) ^ 2 = (g2JacQ (geo a b t μ) q).det := by
    obtain ⟨hZ, hA, hB, hQ, hV, hL, hGeo⟩ := hBaseRoot t ht μ hμ a b q hq
    rw [← hRootEq t ht μ hμ a b q hq]
    exact hRSq a b (x + t • μ) q ⟨hZ, hV⟩ hA hB hQ hL hGeo
  let allχ := fun (a b : Fin 3) (μ : MPt) (t : ℂ) => if a = 0 then
    (if b = 1 then χ01 t μ else χ02 t μ) else χ12 t μ
  let allη := fun (a b : Fin 3) (μ : MPt) (t : ℂ) => if a = 0 then
    (if b = 1 then η01 t μ else η02 t μ) else η12 t μ
  let allLam := fun (a b : Fin 3) (μ : MPt) (t : ℂ) => if a = 0 then
    (if b = 1 then lam01 t μ else lam02 t μ) else lam12 t μ
  let allJ := fun (a b : Fin 3) (μ : MPt) (t : ℂ) => if a = 0 then
    (if b = 1 then J01 t μ else J02 t μ) else J12 t μ
  let allNphase := fun a : Fin 3 => if a = 0 then W else if a = 1 then N₁ else N₂
  let allrPhase := fun a : Fin 3 => if a = 0 then v₀ else if a = 1 then v₁ else v₂
  let allMI := fun (a b : Fin 3) => if a = 0 then (if b = 1 then MI01 else MI02) else MI12
  let allVflow0 := fun (a b : Fin 3) => if a = 0 then
    (if b = 1 then ball (0 : G1Q) s₀01 else ball (0 : G1Q) s₀02) else ball (0 : G1Q) s₀12
  let allVflow1 := fun (a b : Fin 3) => if a = 0 then (if b = 1 then l₁01 else l₁02) else l₁12
  let allVflow2 := fun (a b : Fin 3) => if a = 0 then (if b = 1 then l₂01 else l₂02) else l₂12
  let allVflowB := fun (a b : Fin 3) => if a = 0 then (if b = 1 then b01 else b02) else b12
  have hΩfinalC : Ωfinal ⊆ Ωc := fun _ h => hΩopC h.1.1.1
  have hV₀'ₘ : V₀' ⊆ Vₘ := ball_subset_ball (h0s.trans hsm).le
  have hVₘ₀ : Vₘ ⊆ V₀ := ball_subset_ball ((hms.trans hvsL).le.trans (min_le_left _ _))
  have hV₂'ₛ : V₂' ⊆ Vₛ := ball_subset_ball (hsm.trans hms).le
  have hVₛ₂ : Vₛ ⊆ V₂ := fun q hq => angle_of_axis_in_tube (hN₀₂ (hUₛN₀ (tube_contains_axes hvs hvs q hq)))
  have hrV0' : v₀' ≤ v₀ := ((h0s.trans hsm).trans (hms.trans hvsL)).le.trans (min_le_left _ _)
  have hrV₂' : v₂' ≤ v₂ := (hsm.trans (hms.trans hvsL)).le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨G, U', X', Parent, Q', F, FInv, Clock, frame, Ωfinal, rd, V, Vouter,
    allχ, allη, allLam, allJ, allNphase, allrPhase, allMI,
    allVflow0, allVflow1, allVflow2, allVflowB, Astd, Cstd, Dstd,
    hΩfinal, hΩfinal0, hrd, hrdR, ?_, ?_,
    hWCap.trans hCapTgt, hN₁sub.trans inter_subset_right, hN₂sub.trans inter_subset_right,
    hAstdO, hAstd0, hStdF, ?_, keepBothV4 ?_ ?_⟩
  · intro a
    fin_cases a
    · exact ⟨isOpen_ball, mem_ball_self hv₀', hV₀'ₘ.trans hVₘ₀, isOpen_ball⟩
    · exact ⟨isOpen_ball, mem_ball_self hv₁, Subset.rfl, isOpen_ball⟩
    · exact ⟨isOpen_ball, mem_ball_self hv₂', hV₂'ₛ.trans hVₛ₂, isOpen_ball⟩
  · intro a
    obtain ⟨_, _, hUo, hUc, hUsec, hpU, hXo, hXc, hXop, hPar⟩ := hQKeep a
    fin_cases a
    · exact ⟨hUo, hUc, hUsec, hpU, hXo, hXc, hXop, hPar, hv₀, hWo, hWc, hWp, hU₀W⟩
    · exact ⟨hUo, hUc, hUsec, hpU, hXo, hXc, hXop, hPar, hv₁, hN₁o, hN₁c, hpN₁, Subset.rfl⟩
    · exact ⟨hUo, hUc, hUsec, hpU, hXo, hXc, hXop, hPar, hv₂, hN₂o, hN₂c, hpN₂, Subset.rfl⟩
  · intro a b hab
    have hSubDom {S : Set G1Q} : (Ωfinal ×ˢ Dc) ×ˢ S ⊆ (Ωc ×ˢ Dc) ×ˢ S :=
      prod_mono (prod_mono hΩfinalC Subset.rfl) Subset.rfl
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · refine ⟨isOpen_ball, mem_ball_self hs₀01, hV0'01, hSrc01,
        fun A' hA'o hA'b => ⟨(hM01 A' hA'o (hA'b.trans hVBA01)).1, (hM01 A' hA'o (hA'b.trans hVBA01)).2.1⟩,
        hM01c.1,
        fun i => ⟨(hAnFlow01.1 i).1.mono hSubDom, (hAnFlow01.1 i).2.mono hSubDom⟩,
        hAnFlow01.2.1.mono hSubDom, hAnFlow01.2.2.mono hSubDom,
        fun μ hμ => ⟨hFlow01Dc μ (hΩfinalC hμ).1.1, hInit01 μ (hΩfinalC hμ).1.1⟩⟩
    · refine ⟨isOpen_ball, mem_ball_self hs₀02, hV0'02, hSrc02,
        fun A' hA'o hA'b => ⟨(hM02 A' hA'o (hA'b.trans hVBA02)).1, (hM02 A' hA'o (hA'b.trans hVBA02)).2.1⟩,
        hM02c.1,
        fun i => ⟨(hAnFlow02.1 i).1.mono hSubDom, (hAnFlow02.1 i).2.mono hSubDom⟩,
        hAnFlow02.2.1.mono hSubDom, hAnFlow02.2.2.mono hSubDom,
        fun μ hμ => ⟨hFlow02Dc μ (hΩfinalC hμ).2, hInit02 μ (hΩfinalC hμ).2⟩⟩
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · refine ⟨isOpen_ball, mem_ball_self hs₀12, hV₁12, hSrc12,
        fun A' hA'o hA'b => ⟨(hM12 A' hA'o (hA'b.trans hVBA12)).1, (hM12 A' hA'o (hA'b.trans hVBA12)).2.1⟩,
        hM12c.1,
        fun i => ⟨(hAnFlow12.1 i).1.mono hSubDom, (hAnFlow12.1 i).2.mono hSubDom⟩,
        hAnFlow12.2.1.mono hSubDom, hAnFlow12.2.2.mono hSubDom,
        fun μ hμ => ⟨hFlow12Dc μ (hΩfinalC hμ).1.2, hInit12 μ (hΩfinalC hμ).1.2⟩⟩
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  · intro hFiber a b hab d f hf
    let m := fun p : MPt × ℂ => mark a p.2 p.1
    let sc := fun p : MPt × ℂ => rRoot a b (x + p.2 • p.1) (m p)
    have hz : AnalyticOnNhd ℂ (fun p : MPt × ℂ => x + p.2 • p.1) (Ωfinal ×ˢ Dc) :=
      fun _ _ => analyticAt_const.add (analyticAt_snd.smul analyticAt_fst)
    have hm : AnalyticOnNhd ℂ m (Ωfinal ×ˢ Dc) := by
      intro p hp
      have ha := hMark p.2 (ball_subset_closedBall hp.2) p.1 hp.1.1.2
      have hw := (hBaseRoot p.2 hp.2 p.1 hp.1 a a (m p) (ha.2 a)).2.1
      exact AnalyticAt.comp (f := fun v : MPt × ℂ => (x + v.2 • v.1,u))
        (g := fun y => ((G a).point y.1 y.2).2.1)
        ((G a).angle_analytic _ ⟨hw,(G a).center_old⟩) ((hz p hp).prod analyticAt_const)
    have hmV : MapsTo m (Ωfinal ×ˢ Dc) (V a) := by
      intro p hp
      exact (hMark p.2 (ball_subset_closedBall hp.2) p.1 hp.1.1.2).2 a
    have hs : AnalyticOnNhd ℂ sc (Ωfinal ×ˢ Dc) := by
      intro p hp
      let z := x + p.2 • p.1
      let P : Set (MPt × G1Q) := {(z,m p)}
      obtain ⟨hZz,hA,_,hQ,hV,_,_⟩ := hBaseRoot p.2 hp.2 p.1 hp.1 a b (m p) (hmV hp)
      have hPS : P ⊆ (G a).W ×ˢ (G a).VNew := singleton_subset_iff.mpr ⟨hA,hQ⟩
      have hPV : MapsTo (fun w : MPt × G1Q => (w.1,(G a).U w)) P (Z ×ˢ Vroot) := by
        rintro y (rfl : y = (z,m p))
        exact ⟨hZz,hV⟩
      have hAn : AnalyticAt ℂ (fun v : MPt × ℂ => rRootRaw a b (x + v.2 • v.1, m v)) p :=
        AnalyticAt.comp (f := fun v : MPt × ℂ => (x + v.2 • v.1, m v)) (g := rRootRaw a b)
          (hRAn a b P hPS hPV (z,m p) rfl) ((hz p hp).prod (hm p hp))
      have hopen : IsOpen Dc := isOpen_ball
      exact hAn.congr (Filter.eventuallyEq_of_mem ((hΩfinal.prod hopen).mem_nhds hp)
        (fun v hv => hRootEq v.2 hv.2 v.1 hv.1 a b (m v) (hmV hv)))
    have hn := fun (p : MPt × ℂ) (hp : p ∈ Ωfinal ×ˢ Dc) =>
      ( (hFiber p.2 hp.2 p.1 hp.1).2.2.2.2.2.2.2.2.2.2.2.2.1 a b hab).2.2.2.1
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · exact h3NormalizeJointV4 (fun _ hv => (hΩfinalC hv).1.1) hDc01
        _ _ m sc (hJoint01 d f hf) (hJoint01 0 _ (hG1.1.2.1 _ isOpen_ball).1)
        hm (fun _ hu => hV0'01 (hmV hu)) hs hn
    · exact h3NormalizeJointV4 (fun _ hv => (hΩfinalC hv).2) hDc02
        _ _ m sc (hJoint02 d f hf) (hJoint02 0 _ (hG1.1.2.1 _ isOpen_ball).1)
        hm (fun _ hu => hV0'02 (hmV hu)) hs hn
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact h3NormalizeJointV4 (fun _ hv => (hΩfinalC hv).1.2) hDc12
        _ _ m sc (hJoint12 d f hf) (hJoint12 0 _ (hG1.1.2.1 _ isOpen_ball).1)
        hm (fun _ hu => hV₁12 (hmV hu)) hs hn
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  · intro t ht μ hμ
    let z := x + t • μ
    have hMarks := hMark t (ball_subset_closedBall ht) μ hμ.1.2
    have h0 := hMarks.2 0
    have h1 := hMarks.2 1
    have hμOp := hμ.1.1.1
    have hμG2 := hμ.1.1.2
    have hμc := hΩopC hμOp
    have hμ01 := hμc.1.1
    have hμ12 := hμc.1.2
    have hμ02 := hμc.2
    have ht01 := hDc01 ht
    have ht12 := hDc12 ht
    have ht02 := hDc02 ht
    have hN01 := edge_norm_at_param hG1 hHelp
      (Δ := Δ 0 1) (χ := χ01) (η := η01) (lam := lam01) (J := J01)
      (hs₁₂ := hs₁₂01) (hs₂₀ := hs₂₀01)
      (hr₀₁ := hr₀₁01) (hr₁₂ := hr₁₂01) (hr₂B := hr₂B01) (hVBA := hVBA01)
      ht01 hμ01 hV0'01 h0 hJ01 (hWide01 μ hμ01) (hNarrow01 μ hμ01) hM01 hM01c
      (fun d v hv => (hRep01 μ hμ01 t ht01 d v hv).2.2.1) (hLead01 μ hμ01 t ht01)
      (fun w hw => (hPhys01 t ht01 μ hμ01 w hw).2.2.1) (hView t ht μ hμ 0 1)
      (fun q hq => (hRootSq t ht μ hμ 0 1 q hq).2)
    have hN12 := edge_norm_at_param hG1 hHelp
      (Δ := Δ 1 2) (χ := χ12) (η := η12) (lam := lam12) (J := J12)
      (hs₁₂ := hs₁₂12) (hs₂₀ := hs₂₀12)
      (hr₀₁ := hr₀₁12) (hr₁₂ := hr₁₂12) (hr₂B := hr₂B12) (hVBA := hVBA12)
      ht12 hμ12 hV₁12 h1 hJ12 (hWide12 μ hμ12) (hNarrow12 μ hμ12) hM12 hM12c
      (fun d v hv => (hRep12 μ hμ12 t ht12 d v hv).2.2.1) (hLead12 μ hμ12 t ht12)
      (fun w hw => (hPhys12 t ht12 μ hμ12 w hw).2.2.1) (hView t ht μ hμ 1 2)
      (fun q hq => (hRootSq t ht μ hμ 1 2 q hq).2)
    have hN02 := edge_norm_at_param hG1 hHelp
      (Δ := Δ 0 2) (χ := χ02) (η := η02) (lam := lam02) (J := J02)
      (hs₁₂ := hs₁₂02) (hs₂₀ := hs₂₀02)
      (hr₀₁ := hr₀₁02) (hr₁₂ := hr₁₂02) (hr₂B := hr₂B02) (hVBA := hVBA02)
      ht02 hμ02 hV0'02 h0 hJ02 (hWide02 μ hμ02) (hNarrow02 μ hμ02) hM02 hM02c
      (fun d v hv => (hRep02 μ hμ02 t ht02 d v hv).2.2.1) (hLead02 μ hμ02 t ht02)
      (fun w hw => (hPhys02 t ht02 μ hμ02 w hw).2.2.1) (hView t ht μ hμ 0 2)
      (fun q hq => (hRootSq t ht μ hμ 0 2 q hq).2)
    have hBnd := hRMark z ⟨hMarks.1, huVroot⟩
    obtain ⟨hφ01W, hφ12N₁, hφ02W, hφI02N₀, _, hLeftOp, hRightOp, hCA, hCUnit, hCStarC, hCCStar, hOpTriple⟩ :=
      hOpAll t ht μ hμOp
    have hMarkCocycle : rRoot 0 1 z (mark 0 t μ) * rRoot 1 2 z (mark 1 t μ) =
        rRoot 0 2 z (mark 0 t μ) := by
      change rRoot 0 1 (x + t • μ) (mark 0 t μ) * rRoot 1 2 (x + t • μ) (mark 1 t μ) =
        rRoot 0 2 (x + t • μ) (mark 0 t μ)
      rw [← hRootEq t ht μ hμ 0 1 (mark 0 t μ) h0,
          ← hRootEq t ht μ hμ 1 2 (mark 1 t μ) h1,
          ← hRootEq t ht μ hμ 0 2 (mark 0 t μ) h0]
      exact hBnd.2.2
    refine ⟨hZR hMarks.1, ?_,
      hφ01W, hφ12N₁, hφ02W, hCA, hCUnit, hCStarC, hCCStar, hOpTriple,
      hMarkCocycle, ?_, ?_, ?_⟩
    · intro a
      refine ⟨hMarks.2 a, ?_, ?_⟩
      · intro q hq
        obtain ⟨hZz, _, _, _, hV, _, _⟩ := hBaseRoot t ht μ hμ a a q hq
        have hAngleQ : ((G a).point z ((G a).U (z, q))).2.1 = q := hPointU t ht μ hμ a a q hq
        have hqVnew : q ∈ Vnew := hAngleQ ▸ (hFrameCal a).2.1 (z, (G a).U (z, q)) ⟨hZz, hV⟩
        exact ((hFrameCal a).1 (z, q) ⟨hZz, hqVnew⟩).comp
          (f := fun v : H3ModQ => (z, v)) (analyticAt_const.prod analyticAt_id)
      · intro q hq
        obtain ⟨hZz, _, _, _, hV, _, _⟩ := hBaseRoot t ht μ hμ a a q hq
        have hAngleQ : ((G a).point z ((G a).U (z, q))).2.1 = q := hPointU t ht μ hμ a a q hq
        have hqVnew : q ∈ Vnew := hAngleQ ▸ (hFrameCal a).2.1 (z, (G a).U (z, q)) ⟨hZz, hV⟩
        exact (hFrameCal a).2.2 (z, q) ⟨hZz, hqVnew⟩
    · intro q hq _
      obtain ⟨hZz, _, h1W, _, hV, h1Old, h1New⟩ := hBaseRoot t ht μ hμ 0 1 q hq
      have hχq : χ01 t μ q = ((G 1).point z ((G 0).U (z, q))).2.1 :=
        (hPhys01 t ht01 μ hμ01 q (hLbase01 (ball_subset_ball hs₁₂01.le (hV0'01 hq)))).2.2.1
      have hU1 : (G 1).U (z, χ01 t μ q) = (G 0).U (z, q) := by
        rw [hχq]
        exact ((G 1).graph_inv z h1W ((G 0).U (z, q)) h1Old h1New).1
      have h0q : ((G 0).point z ((G 0).U (z, q))).2.1 = q := hPointU t ht μ hμ 0 1 q hq
      have hCoc :
          (O.rootTrans (I 0) (I 1) z β.1 β.2 (((G 0).U (z, q)) 0, ((G 0).U (z, q)) 1) *
              frame 1 (z, ((G 1).point z ((G 0).U (z, q))).2.1) /
              frame 0 (z, ((G 0).point z ((G 0).U (z, q))).2.1)) *
            (O.rootTrans (I 1) (I 2) z β.1 β.2 (((G 0).U (z, q)) 0, ((G 0).U (z, q)) 1) *
              frame 2 (z, ((G 2).point z ((G 0).U (z, q))).2.1) /
              frame 1 (z, ((G 1).point z ((G 0).U (z, q))).2.1)) =
            O.rootTrans (I 0) (I 2) z β.1 β.2 (((G 0).U (z, q)) 0, ((G 0).U (z, q)) 1) *
              frame 2 (z, ((G 2).point z ((G 0).U (z, q))).2.1) /
              frame 0 (z, ((G 0).point z ((G 0).U (z, q))).2.1) :=
        hRCoc (z, (G 0).U (z, q)) ⟨hZz, hV⟩
      rw [h0q] at hCoc
      change (O.rootTrans (I 0) (I 1) z β.1 β.2 (((G 0).U (z, q)) 0, ((G 0).U (z, q)) 1) *
          frame 1 (z, ((G 1).point z ((G 0).U (z, q))).2.1) / frame 0 (z, q)) *
        (O.rootTrans (I 1) (I 2) z β.1 β.2 (((G 1).U (z, χ01 t μ q)) 0, ((G 1).U (z, χ01 t μ q)) 1) *
          frame 2 (z, ((G 2).point z ((G 1).U (z, χ01 t μ q))).2.1) / frame 1 (z, χ01 t μ q)) =
        O.rootTrans (I 0) (I 2) z β.1 β.2 (((G 0).U (z, q)) 0, ((G 0).U (z, q)) 1) *
          frame 2 (z, ((G 2).point z ((G 0).U (z, q))).2.1) / frame 0 (z, q)
      rw [hU1, hχq]
      exact hCoc
    · intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmap, _, _, _, _⟩ := hNarrow01 μ hμ01
        exact pack_edge_at_param isOpen_ball
          (fun q hq => hSrc01 ((hmap t ht01 q (hV0'01 hq)).1))
          (fun q hq => (hPhys01 t ht01 μ hμ01 q (hLbase01 (ball_subset_ball hs₁₂01.le (hV0'01 hq)))).2.2.1)
          (fun q hq => by obtain ⟨_, _, _, _, _, _, _, _, hη, _, _⟩ := hPhys01 t ht01 μ hμ01 q hq; exact hη)
          hN01 (hView t ht μ hμ 0 1) (hRootSq t ht μ hμ 0 1)
          (hRaw01 t ht μ hμc) (hInvEdge01 μ hμ01 t ht01 _ _ hN01.1 hN01.2.1)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmap, _, _, _, _⟩ := hNarrow02 μ hμ02
        exact pack_edge_at_param isOpen_ball
          (fun q hq => hSrc02 ((hmap t ht02 q (hV0'02 hq)).1))
          (fun q hq => (hPhys02 t ht02 μ hμ02 q (hLbase02 (ball_subset_ball hs₁₂02.le (hV0'02 hq)))).2.2.1)
          (fun q hq => by obtain ⟨_, _, _, _, _, _, _, _, hη, _, _⟩ := hPhys02 t ht02 μ hμ02 q hq; exact hη)
          hN02 (hView t ht μ hμ 0 2) (hRootSq t ht μ hμ 0 2)
          (hRaw02 t ht μ hμc) (hInvEdge02 μ hμ02 t ht02 _ _ hN02.1 hN02.2.1)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmap, _, _, _, _⟩ := hNarrow12 μ hμ12
        exact pack_edge_at_param isOpen_ball
          (fun q hq => hSrc12 ((hmap t ht12 q (hV₁12 hq)).1))
          (fun q hq => (hPhys12 t ht12 μ hμ12 q (hLbase12 (ball_subset_ball hs₁₂12.le (hV₁12 hq)))).2.2.1)
          (fun q hq => by obtain ⟨_, _, _, _, _, _, _, _, hη, _, _⟩ := hPhys12 t ht12 μ hμ12 q hq; exact hη)
          hN12 (hView t ht μ hμ 1 2) (hRootSq t ht μ hμ 1 2)
          (hRaw12 t ht μ hμc) (hInvEdge12 μ hμ12 t ht12 _ _ hN12.1 hN12.2.1)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    · obtain ⟨hRawMid, hSLocSmall, hSLinSmall, hSLoc, hSI, hSLeft, hSRight, hRLoc⟩ := hMidAll μ hμG2 t ht
      obtain ⟨_, _, hχp, _, _, _, _, hk, _, _, hΓp⟩ :=
        hPhys01 t ht01 μ hμ01 (mark 0 t μ) (hLbase01 (ball_subset_ball hs₁₂01.le (hV0'01 h0)))
      have hχmark : χ01 t μ (mark 0 t μ) = mark 1 t μ := by
        rw [hχp]
        change ((G 1).point z ((G 0).U (z, mark 0 t μ))).2.1 = ((G 1).point z u).2.1
        rw [hBnd.1 0]
      let k := (Γ 0 1 t μ (h4ReferenceSkyPhaseV1 (mark 0 t μ) 1)).2 0
      have hMark01 : Γ 0 1 t μ (![0, (mark 0 t μ) 0, (mark 0 t μ) 1], ![1, 0, 0]) =
          (![0, (mark 1 t μ) 0, (mark 1 t μ) 1], ![k, 0, 0]) := by
        have hEq : Γ 0 1 t μ (h4ReferenceSkyPhaseV1 (mark 0 t μ) 1) =
            h4ReferenceSkyPhaseV1 (χ01 t μ (mark 0 t μ)) (k * 1) := hΓp 1 one_ne_zero
        rw [← physical_axis_linear (mark 0 t μ) 1, hEq, hχmark, mul_one, physical_axis_linear]
      exact hVolterraParent
        V₀' Vₘ V₀ V₁ V₂' Vₛ V₂
        v₀' v₀' vs vs v₀ v₀ v₁ v₁ v₂' v₂' vs vs v₂ v₂ W N₀
        (ψ 0 1 t μ) (ψ 1 2 t μ) (ψ 0 2 t μ) (ΨI02 t μ)
        (Γ 0 1 t μ) (Γ 1 2 t μ) (Γ 0 2 t μ) (ΓInv02 t μ) (C t μ)
        (Raw01 t μ) (Raw12 t μ) (MForm 0 2) (fun d f => opModToH3Form d (MI02 (opModOfH3Form d f)))
        (fun f => g2TangentEvol (fun s => Δ 0 2 s μ) (fun s => χ02 s μ)
          (fun s => η02 s μ) (fun s => lam02 s μ) (fun s => J02 s μ) f t)
        (g2TangentEvolInv (fun s => Δ 0 2 s μ) (fun s => χ02 s μ)
          (fun s => η02 s μ) (fun s => lam02 s μ) (fun s => J02 s μ) t)
        (mark 0 t μ, 1) (mark 1 t μ) k
        (rRoot 0 1 z (mark 0 t μ)) (rRoot 1 2 z (mark 1 t μ)) (rRoot 0 2 z (mark 0 t μ))
        isOpen_ball isOpen_ball isOpen_ball hV₀'ₘ hVₘ₀ isOpen_ball isOpen_ball
        (convex_ball (0 : G1Q) v₂').isPreconnected ⟨0, mem_ball_self hv₂'⟩ isOpen_ball hV₂'ₛ hVₛ₂
        isOpen_ball hv₀' hv₀' hrV0' hrV0' hvs hvs hv₁ hv₁ hv₂' hv₂' hrV₂' hrV₂' hvs hvs
        ⟨h0, one_ne_zero⟩ h1 hk hMark01 hN01.2.1 hN12.2.1 hMarkCocycle
        ⟨isOpen_tube isOpen_ball, isConic_tube _ _ _, hU₀W⟩
        ⟨isOpen_tube isOpen_ball, isConic_tube _ _ _, hUₛN₀⟩
        hφ01W hφ12N₁ hφ02W (local_map_output_mono hφI02N₀
          (isOpen_tube isOpen_ball) (isConic_tube _ _ _) (hU₂'Uₛ.trans hUₛN₀))
        (fun m P hP k' p hp => hLeftOp m P hP k' p (hUₛN₀ (hU₂'Uₛ hp)))
        (fun m P hP => ⟨(hφI02N₀.2.2.2.2.1 m P hP).1,
          fun k' p hp => hRightOp m P hP k' p (hUₘW₀ hp)⟩)
        hCA hCUnit hCStarC hCCStar hOpTriple
        (hRaw01 t ht μ hμc) (hRaw12 t ht μ hμc) (hRaw02 t ht μ hμc)
        hMForm₂'.2.1 hMForm₂'.1 hMForm₂'.2.2.2.1 hSLocSmall hSLinSmall
        hRawMid hFormRoundₛ1 hFormRound₂'2
        (fun _ f g _ _ he => hSLoc f g he) hSI hSLeft hSRight hRLoc
        hN01.1 hN12.1 hN02.1

end ProjectiveTwistorEinsteinGerms.Cards
