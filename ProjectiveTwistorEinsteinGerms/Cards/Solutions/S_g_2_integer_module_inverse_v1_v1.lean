module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_integer_module_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_integer_module_evolution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2b_inter_engine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2c_evol_properties_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Matrix

private def zeroPad (s : ℕ) (m : G1ModForm) : G1ModForm :=
  fun k q t => if k < s then 0 else m (k-s) q t

private lemma angular_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma model_cone (V : Set G1Q) (p : G1ModPt) :
    ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V ↔ p ∈ g1ConeDom V := by
  simp [h1SymbolCone,g1ConeDom,angular_eta]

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

private lemma h4b2b_opModToH3Set_eq (V : Set H3ModQ) :
    opModToH3Set {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} = h3ConeDom V := by
  ext ⟨q, t⟩
  simp [opModToH3Set, h3ConeDom,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModToH3Form_ofH3Form (d : ℤ) (f : H3ModForm) :
    opModToH3Form d (opModOfH3Form d f) = f := by
  funext r q t
  simp [opModToH3Form, opModOfH3Form, show d - (r : ℤ) ≤ d by omega,
    show (![q 0, q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl]

private lemma h4b2b_opModOfH3Form_analytic (d : ℤ) (V : Set H3ModQ) (f : H3ModForm)
    (hf : h3ModIsAnalytic d (h3ConeDom V) f) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0}
      (opModOfH3Form d f) := by
  refine ⟨fun k hk _ _ => by simp [opModOfH3Form, show ¬ k ≤ d by omega], ?_⟩
  rw [h4b2b_opModToH3Set_eq, h4b2b_opModToH3Form_ofH3Form]; exact hf

private lemma h4b2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec}
    (hv : opModIsAnalytic d W v) (hEq : opModEqOn W v w) :
    opModIsAnalytic d W w := by
  have hEqH : ∀ r, Set.EqOn (h3ModPiece (opModToH3Form d v) r) (h3ModPiece (opModToH3Form d w) r)
      (opModToH3Set W) := fun r qt hqt => hEq (d - r) _ hqt
  refine ⟨fun k hk pt hpt => by rw [← hEq k pt hpt]; exact hv.1 k hk pt hpt,
    hv.2.1, hv.2.2.1, hv.2.2.2.1, fun r => ⟨(hv.2.2.2.2.1 r).1.congr hv.2.1 (fun qt hqt => hEqH r hqt),
      fun qt hqt c hc => by
        rw [← hEqH r (hv.2.2.1 qt hqt c hc), ← hEqH r hqt]
        exact (hv.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hK hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hK hKW
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      change ‖h3ModPiece (opModToH3Form d w) r qt‖ ≤ _
      rw [← hEqH r (hKW hqt)]
      exact hbd r qt hqt⟩


private theorem form_monotone {d : ℤ} {V L : Set G1Q} {m : G1ModForm}
    (hm : g1ModIsAnalytic d (g1ConeDom V) m) (hL : IsOpen L) (hLV : L ⊆ V) :
    g1ModIsAnalytic d (g1ConeDom L) m := by
  have hsub : g1ConeDom L ⊆ g1ConeDom V := fun _ hp => ⟨hLV hp.1,hp.2⟩
  exact ⟨hL.prod isOpen_ne,fun _ hp c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩,fun _ hp => hp.2,
    fun r => ⟨(hm.2.2.2.1 r).1.mono hsub,fun _ hp c hc => (hm.2.2.2.1 r).2 _ (hsub hp) c hc⟩,
    fun C hC hCL => hm.2.2.2.2 C hC (hCL.trans hsub)⟩

private theorem module_monotone {d : ℤ} {V L : Set G1Q} {m : OpModSec}
    (hm : opModIsAnalytic d (h1SymbolCone V) m) (hL : IsOpen L) (hLV : L ⊆ V) :
    opModIsAnalytic d (h1SymbolCone L) m := by
  refine ⟨fun k hk pt hpt => hm.1 k hk pt ⟨hLV hpt.1,hpt.2⟩,?_⟩
  have h := hm.2
  change h3ModIsAnalytic d (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}) _ at h
  change h3ModIsAnalytic d (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ L ∧ pt.2 ≠ 0}) _
  rw [h4b2b_opModToH3Set_eq] at h ⊢
  exact form_monotone h hL hLV


private lemma to_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
  have h' := h.2
  change h3ModIsAnalytic d
    (opModToH3Set {pt | (![pt.1.1,pt.1.2] : G1Q) ∈ V ∧ pt.2 ≠ 0}) _ at h'
  rw [h4b2b_opModToH3Set_eq] at h'
  exact h'

private lemma on_angle_subset {V W : Set G1Q} {v w : OpModSec} (h : V ⊆ W)
    (he : opModEqOn (h1SymbolCone W) v w) :
    opModEqOn (h1SymbolCone V) v w :=
  fun k p hp => he k p ⟨h hp.1,hp.2⟩

/-- Pull back along the actual reverse clock. The middle collar ensures
continuity, inverse identities, and nonvanishing for the raw Volterra recurrence. -/
private theorem reverse_local (hEngine : T_g_2b_inter_engine_v1)
    {D : Set ℂ} {W₀ W₁ W₂ V_B : Set G1Q} {B : ℂ → F1ZSym} {χ η : ℂ → G1Q → G1Q}
    {lam J : ℂ → G1Q → ℂ}
    (hConv : Convex ℝ D) (hFlow : g2IsTangentConeFlow D W₀ W₁ W₂ V_B B χ η lam J)
    {a : ℂ} (ha : a ∈ D) {L T : Set G1Q} (hL : IsOpen L) (hL₂ : L ⊆ W₂)
    (hχL : MapsTo (χ a) L W₀) (hT : T ⊆ W₂) (hηT : MapsTo (η a) T L)
    {m n : G1ModForm} (h : g1ModEqOn (g1ConeDom L) m n) :
    g1ModEqOn (g1ConeDom T) (g2TangentEvolInv B χ η lam J a m)
      (g2TangentEvolInv B χ η lam J a n) := by
  rcases hFlow with ⟨_,hD0,_,_,hW₁,_,_,h01,h12,h2B,hχ,hη,hLam,_,h01map,h12map,h2map,hNZ,hInit,_⟩
  let D' := {u : ℂ | a-u ∈ D}
  let cr := g2RevChi χ η a
  let ir := g2RevChiInv χ η a
  let lr := g2RevLam χ η lam a
  let jr := g2RevJ χ η J a
  have hStar : ∀ u ∈ D', ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ)*u ∈ D' := by
    intro u hu s hs
    change a - (s : ℂ)*u ∈ D
    have hcomb : a - (s : ℂ)*u = (1-s) • a + s • (a-u) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [hcomb]
    exact hConv ha hu (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hχc (u : ℂ) (hu : u ∈ D) : ContinuousOn (χ u) V_B :=
    continuousOn_pi.mpr fun i q hq =>
      ((hχ i (u,q) ⟨hu,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hηc : ContinuousOn (η a) V_B :=
    continuousOn_pi.mpr fun i q hq =>
      ((hη i (a,q) ⟨ha,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hLc (u : ℂ) (hu : u ∈ D) : ContinuousOn (lam u) V_B := fun q hq =>
    ((hLam (u,q) ⟨hu,hq⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
  have hcrV (u : ℂ) (hu : u ∈ D') : MapsTo (cr u) W₁ V_B := by
    intro q hq
    exact (h2map a ha _ (h12map (a-u) hu q hq).1).2.1
  have hcrc (u : ℂ) (hu : u ∈ D') : ContinuousOn (cr u) W₁ :=
    hηc.comp ((hχc (a-u) hu).mono (h12.trans h2B))
      (fun q hq => h2B (h12map (a-u) hu q hq).1)
  have hirc (u : ℂ) (hu : u ∈ D') : MapsTo (ir u) L W₁ := fun q hq =>
    (h01map (a-u) hu _ (hχL hq)).2
  have hLeft (u : ℂ) (hu : u ∈ D') (q : G1Q) (hq : q ∈ L) :
      cr u (ir u q) = q := by
    change η a (χ (a-u) (η (a-u) (χ a q))) = q
    rw [(h2map (a-u) hu _ (h12 (h01 (hχL hq)))).2.2.2,
      (h2map a ha _ (hL₂ hq)).2.2.1]
  have hlrc (u : ℂ) (hu : u ∈ D') : ContinuousOn (lr u) W₁ :=
    (((hLc a ha).comp (hcrc u hu) (hcrV u hu)).inv₀
      (fun q hq => (hNZ a ha _ (hcrV u hu hq)).1)).mul
      ((hLc (a-u) hu).mono (h12.trans h2B))
  have hlrn (u : ℂ) (hu : u ∈ D') (q : G1Q) (hq : q ∈ W₁) : lr u q ≠ 0 :=
    mul_ne_zero (inv_ne_zero (hNZ a ha _ (hcrV u hu hq)).1)
      (hNZ (a-u) hu _ (h2B (h12 hq))).1
  have ha' : a ∈ D' := by change a-a ∈ D; simpa using hD0
  have hLoc := hEngine.2.1 D' L W₁ (g2RevOp B a) cr ir lr jr m n hL hW₁ hStar
    hcrc (fun u hu q hq => hirc u hu hq) hLeft hlrc hlrn h
  intro k p hp
  obtain ⟨hχ0,hl0,_⟩ := hInit p.1 (h2B (hT hp.1))
  have hcr0 : cr a p.1 = η a p.1 := by
    change η a (χ (a-a) p.1) = _
    rw [sub_self,hχ0]
  have hlr0 : lr a p.1 = (lam a (η a p.1))⁻¹ := by
    change (lam a (η a (χ (a-a) p.1)))⁻¹ * lam (a-a) p.1 = _
    rw [sub_self,hχ0,hl0,mul_one]
  have hnz : lr a p.1 ≠ 0 := by
    rw [hlr0]
    exact inv_ne_zero (hNZ a ha _ (h2B (hL₂ (hηT hp.1)))).1
  have hp' : (cr a p.1,lr a p.1*p.2) ∈ g1ConeDom L := by
    rw [hcr0]
    exact ⟨hηT hp.1,mul_ne_zero hnz hp.2⟩
  exact congrArg (jr a p.1 * ·) (hLoc k a ha' _ hp')

private lemma integer_eval {U V : Set G1Q} (K : G1ModForm → G1ModForm)
    (hPad : ∀ s f, K (zeroPad s f) = zeroPad s (K f))
    (hLocal : ∀ f g, g1ModEqOn (g1ConeDom U) f g → g1ModEqOn (g1ConeDom V) (K f) (K g)) :
    ∃ E : OpModSec → OpModSec, ∀ d v, opModIsAnalytic d (h1SymbolCone U) v →
      opModEqOn (h1SymbolCone V) (E v) (opModOfH3Form d (K (opModToH3Form d v))) := by
  classical
  let E (v : OpModSec) :=
    if hd : ∃ d, opModIsAnalytic d (h1SymbolCone U) v then
      opModOfH3Form hd.choose (K (opModToH3Form hd.choose v))
    else fun _ _ _ => 0
  have hp (v : OpModSec) (d : ℤ) (s : ℕ) (hv : opModInFiltration d (h1SymbolCone U) v) :
      opModEqOn (h1SymbolCone V)
        (opModOfH3Form (d+(s : ℤ)) (K (opModToH3Form (d+(s : ℤ)) v)))
        (opModOfH3Form d (K (opModToH3Form d v))) := by
    have h := from_form_eq (d := d+(s : ℤ)) (hLocal _ _ (form_pad s d U v hv))
    rw [hPad,from_form_pad] at h
    exact h
  refine ⟨E,?_⟩
  intro d v hv
  unfold E
  split_ifs with hd
  · let e := hd.choose
    change opModEqOn (h1SymbolCone V)
      (opModOfH3Form e (K (opModToH3Form e v))) (opModOfH3Form d (K (opModToH3Form d v)))
    by_cases h : d ≤ e
    · have hh := hp v d (e-d).toNat hv.1
      rwa [show d+((e-d).toNat : ℤ) = e by omega] at hh
    · have hh := hp v e (d-e).toNat hd.choose_spec.1
      rw [show e+((d-e).toNat : ℤ) = d by omega] at hh
      exact fun k p hp => (hh k p hp).symm
  · exact (hd ⟨d,hv⟩).elim

private lemma choose_two_levels {V₀ V₁ V₂ : Set G1Q} (K : G1ModForm → G1ModForm)
    (h01 : V₀ ⊆ V₁) (hV₁ : IsOpen V₁) (h12 : V₁ ⊆ V₂)
    (hPad : ∀ s f, K (zeroPad s f) = zeroPad s (K f))
    (hL₁ : ∀ f g, g1ModEqOn (g1ConeDom V₂) f g → g1ModEqOn (g1ConeDom V₁) (K f) (K g))
    (hL₀ : ∀ f g, g1ModEqOn (g1ConeDom V₁) f g → g1ModEqOn (g1ConeDom V₀) (K f) (K g)) :
    ∃ E : OpModSec → OpModSec,
      (∀ d v, opModIsAnalytic d (h1SymbolCone V₂) v →
        opModEqOn (h1SymbolCone V₁) (E v) (opModOfH3Form d (K (opModToH3Form d v)))) ∧
      ∀ d v, opModIsAnalytic d (h1SymbolCone V₁) v →
        opModEqOn (h1SymbolCone V₀) (E v) (opModOfH3Form d (K (opModToH3Form d v))) := by
  classical
  obtain ⟨E₁,hE₁⟩ := integer_eval K hPad hL₁
  obtain ⟨E₀,hE₀⟩ := integer_eval K hPad hL₀
  let E (v : OpModSec) := if ∃ d, opModIsAnalytic d (h1SymbolCone V₂) v then E₁ v else E₀ v
  refine ⟨E,?_,?_⟩
  · intro d v hv
    rw [show E v = E₁ v from ite_eq_left ⟨d,hv⟩]
    exact hE₁ d v hv
  · intro d v hv
    unfold E
    split_ifs with ha
    · obtain ⟨e,he⟩ := ha
      have h := module_monotone he hV₁ h12
      intro k p hp
      exact (on_angle_subset h01 (hE₁ e v he) k p hp).trans
        ((hE₀ e v h k p hp).symm.trans (hE₀ d v hv k p hp))
    · exact hE₀ d v hv

theorem S_g_2_integer_module_inverse_v1_v1
    (hG2c : T_g_2c_evol_properties_v1)
    (hEngine : T_g_2b_inter_engine_v1)
    (hInt : T_g_2_integer_module_evolution_v1) :
    T_g_2_integer_module_inverse_v1 := by
  classical
  intro E_μ _ _ _ Ω D V₀ V₁ V₂ W₀ W₁ W₂ V_B rZ rTh B χ η lam J
    hΩ hConv hrZ hrTh U_B hSkew hBH hBG hFlow hχ hη hLam hJ hOld h2old hCollar S SInv C₀ C₁ C₂
  obtain ⟨hEvol,_,_,hInv₀,hInv,_,hLoc⟩ :=
    hG2c E_μ Ω D V₀ V₁ V₂ V_B rZ rTh B χ η lam J
      hΩ hConv hrZ hrTh hSkew hBH hBG hFlow hχ hη hLam hJ
  have hPair (μ : E_μ) (hμ : μ ∈ Ω) (a : ℂ) (ha : a ∈ D) :
      ∃ F H : OpModSec → OpModSec,
        (∀ d v, opModIsAnalytic d C₂ v →
          opModEqOn C₁ (F v) (opModOfH3Form d (S μ a (opModToH3Form d v))) ∧
          opModEqOn C₁ (H v) (opModOfH3Form d (SInv μ a (opModToH3Form d v)))) ∧
        ∀ d v, opModIsAnalytic d C₁ v →
          opModEqOn C₀ (F v) (opModOfH3Form d (S μ a (opModToH3Form d v))) ∧
          opModEqOn C₀ (H v) (opModOfH3Form d (SInv μ a (opModToH3Form d v))) := by
    obtain ⟨_,_,_,hV0,hV1,hV2,_,h01,h12,_,_,_,_,_,hM01,hM12,_,_,_,_⟩ := hFlow μ hμ
    have hPad := (hInt (B μ) (χ μ) (η μ) (lam μ) (J μ)).1 a
    have hF₁ (f g : G1ModForm) (he : g1ModEqOn (g1ConeDom V₂) f g) :
        g1ModEqOn (g1ConeDom V₁) (S μ a f) (S μ a g) :=
      fun k p hp => hLoc μ hμ a ha V₂ f g hV2 Subset.rfl he p hp (hM12 a ha _ hp.1).1 k
    have hF₀ (f g : G1ModForm) (he : g1ModEqOn (g1ConeDom V₁) f g) :
        g1ModEqOn (g1ConeDom V₀) (S μ a f) (S μ a g) :=
      fun k p hp => hLoc μ hμ a ha V₁ f g hV1 h12 he p ⟨h01 hp.1,hp.2⟩ (hM01 a ha _ hp.1).1 k
    have hH₁ (f g : G1ModForm) (he : g1ModEqOn (g1ConeDom V₂) f g) :
        g1ModEqOn (g1ConeDom V₁) (SInv μ a f) (SInv μ a g) :=
      reverse_local hEngine hConv (hOld μ hμ) ha hV2 h2old (hCollar μ hμ a ha)
        (h12.trans h2old) (fun q hq => (hM12 a ha q hq).2) he
    have hH₀ (f g : G1ModForm) (he : g1ModEqOn (g1ConeDom V₁) f g) :
        g1ModEqOn (g1ConeDom V₀) (SInv μ a f) (SInv μ a g) :=
      reverse_local hEngine hConv (hOld μ hμ) ha hV1 (h12.trans h2old)
        (fun _ hq => hCollar μ hμ a ha (h12 hq))
        (h01.trans (h12.trans h2old)) (fun q hq => (hM01 a ha q hq).2) he
    obtain ⟨F,hF₂,hF₁⟩ := choose_two_levels (S μ a) h01 hV1 h12
      (fun s f => (hPad s f).1) hF₁ hF₀
    obtain ⟨H,hH₂,hH₁⟩ := choose_two_levels (SInv μ a) h01 hV1 h12
      (fun s f => (hPad s f).2) hH₁ hH₀
    exact ⟨F,H,fun d v hv => ⟨hF₂ d v hv,hH₂ d v hv⟩,fun d v hv => ⟨hF₁ d v hv,hH₁ d v hv⟩⟩
  let Pick (μ : E_μ) (a : ℂ) := if h : μ ∈ Ω ∧ a ∈ D then
    ((hPair μ h.1 a h.2).choose,(hPair μ h.1 a h.2).choose_spec.choose)
    else (id,id)
  let F := fun μ a => (Pick μ a).1
  let H := fun μ a => (Pick μ a).2
  have hReads (μ : E_μ) (hμ : μ ∈ Ω) (a : ℂ) (ha : a ∈ D) :
      (∀ d v, opModIsAnalytic d C₂ v →
        opModEqOn C₁ (F μ a v) (opModOfH3Form d (S μ a (opModToH3Form d v))) ∧
        opModEqOn C₁ (H μ a v) (opModOfH3Form d (SInv μ a (opModToH3Form d v)))) ∧
      ∀ d v, opModIsAnalytic d C₁ v →
        opModEqOn C₀ (F μ a v) (opModOfH3Form d (S μ a (opModToH3Form d v))) ∧
        opModEqOn C₀ (H μ a v) (opModOfH3Form d (SInv μ a (opModToH3Form d v))) := by
    simpa only [F,H,Pick,dite_eq_left (And.intro hμ ha)] using (hPair μ hμ a ha).choose_spec.choose_spec
  have hAn₂ (μ : E_μ) (hμ : μ ∈ Ω) (a : ℂ) (ha : a ∈ D) (d : ℤ) (v : OpModSec)
      (hv : opModIsAnalytic d C₂ v) :
      opModIsAnalytic d C₁ (F μ a v) ∧ opModIsAnalytic d C₁ (H μ a v) := by
    have h := (hReads μ hμ a ha).1 d v hv
    have hf := ((hEvol μ hμ d _ (to_analytic hv)).2.1 a ha).1
    have hh := (hInv μ hμ a ha d _ (to_analytic hv)).1
    exact ⟨h4b2_opModIsAnalytic_congr (h4b2b_opModOfH3Form_analytic d V₁ _ hf)
      (fun k p hp => (h.1 k p hp).symm),
      h4b2_opModIsAnalytic_congr (h4b2b_opModOfH3Form_analytic d V₁ _ hh)
        (fun k p hp => (h.2 k p hp).symm)⟩
  have hAn₁ (μ : E_μ) (hμ : μ ∈ Ω) (a : ℂ) (ha : a ∈ D) (d : ℤ) (v : OpModSec)
      (hv : opModIsAnalytic d C₁ v) : opModIsAnalytic d C₀ (H μ a v) := by
    have h := (hReads μ hμ a ha).2 d v hv
    exact h4b2_opModIsAnalytic_congr (h4b2b_opModOfH3Form_analytic d V₀ _
      (hInv₀ μ hμ a ha d _ (to_analytic hv))) (fun k p hp => (h.2 k p hp).symm)
  have hCong (μ : E_μ) (hμ : μ ∈ Ω) (a : ℂ) (ha : a ∈ D) {f g : G1ModForm}
      (he : g1ModEqOn (g1ConeDom V₁) f g) :
      g1ModEqOn (g1ConeDom V₀) (S μ a f) (S μ a g) ∧
        g1ModEqOn (g1ConeDom V₀) (SInv μ a f) (SInv μ a g) := by
    obtain ⟨_,_,_,_,hV1,_,_,h01,h12,_,_,_,_,_,hM01,_,_,_,_,_⟩ := hFlow μ hμ
    refine ⟨fun k p hp => hLoc μ hμ a ha V₁ f g hV1 h12 he p ⟨h01 hp.1,hp.2⟩
      (hM01 a ha _ hp.1).1 k,?_⟩
    exact reverse_local hEngine hConv (hOld μ hμ) ha hV1 (h12.trans h2old)
      (fun _ hq => hCollar μ hμ a ha (h12 hq))
      (h01.trans (h12.trans h2old)) (fun q hq => (hM01 a ha q hq).2) he
  refine ⟨F,H,?_,?_,?_,?_⟩
  · intro μ hμ a ha d v hv
    exact ⟨(hAn₂ μ hμ a ha d v hv).1,(hAn₂ μ hμ a ha d v hv).2,(hReads μ hμ a ha).1 d v hv⟩
  · intro μ hμ a ha d v hv
    exact ⟨hAn₁ μ hμ a ha d v hv,(hReads μ hμ a ha).2 d v hv⟩
  · intro μ hμ a ha d v w hv hw he
    have h := hCong μ hμ a ha (form_eq (d := d) he)
    obtain ⟨hFv,hHv⟩ := (hReads μ hμ a ha).2 d v hv
    obtain ⟨hFw,hHw⟩ := (hReads μ hμ a ha).2 d w hw
    exact ⟨fun k p hp => (hFv k p hp).trans ((from_form_eq h.1 k p hp).trans (hFw k p hp).symm),
      fun k p hp => (hHv k p hp).trans ((from_form_eq h.2 k p hp).trans (hHw k p hp).symm)⟩
  · intro μ hμ a ha d v hv
    let m := opModToH3Form d v
    obtain ⟨hFa,hHa⟩ := hAn₂ μ hμ a ha d v hv
    obtain ⟨hFe,hHe⟩ := (hReads μ hμ a ha).1 d v hv
    have hFform := form_eq (d := d) hFe
    have hHform := form_eq (d := d) hHe
    rw [h4b2b_opModToH3Form_ofH3Form] at hFform hHform
    have hFH := (hCong μ hμ a ha hFform).2
    have hHF := (hCong μ hμ a ha hHform).1
    obtain ⟨_,hL,hR⟩ := hInv μ hμ a ha d m (to_analytic hv)
    have h00 : V₀ ⊆ V₂ := ((hFlow μ hμ).2.2.2.2.2.2.2.1).trans
      (hFlow μ hμ).2.2.2.2.2.2.2.2.1
    have hRound := from_form_roundtrip (V := V₀) (d := d)
      (fun k hk p hp => hv.1 k hk p ⟨h00 hp.1,hp.2⟩)
    refine ⟨fun k p hp => ?_,fun k p hp => ?_⟩
    · exact (((hReads μ hμ a ha).2 d _ hFa).2 k p hp).trans
        ((from_form_eq hFH k p hp).trans ((from_form_eq hL k p hp).trans (hRound k p hp)))
    · exact (((hReads μ hμ a ha).2 d _ hHa).1 k p hp).trans
        ((from_form_eq hHF k p hp).trans ((from_form_eq hR k p hp).trans (hRound k p hp)))

end ProjectiveTwistorEinsteinGerms.Cards
