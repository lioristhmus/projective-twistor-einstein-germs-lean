module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_physical_symbol_ratio_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma moduleGen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (coneOpen hV) (coneStable V)

private lemma vecEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl

private lemma coneCoord {q : H3ModQ} {A : Set H3ModQ} {u : ℂ} (hq : q ∈ A) (hu : u ≠ 0) :
    ((q 0,q 1),u) ∈ h1SymbolCone A :=
  ⟨show (![q 0,q 1] : H3ModQ) ∈ A from (vecEta q).symm ▸ hq,hu⟩


private lemma exactCone {κ : Type} {W : IndependentOperatorTuple κ} {x : MPt}
    (std : OpIsLocallyStandardModuleAtV2 W x) (i : κ) {X : Set H3ModQ}
    (dom : ∀ q : H3ModQ, q ∈ X → ∀ t : ℂ, t ≠ 0 → ((q 0,q 1),t) ∈ W.modDom x i) :
    {pt ∈ W.modDom x i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ X} = h1SymbolCone X := by
  ext pt
  exact ⟨fun h => ⟨h.2,((std.1 i).2 _ h.1).1⟩,
    fun h => ⟨dom _ h.1 _ h.2,h.1⟩⟩

theorem S_h_4_physical_symbol_ratio_v6_v1
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4_physical_symbol_ratio_v6 := by
  intro D κ _ _ Y μ i j a b A B d e q Q J W w c R reads std fitA fitB di dj qa wb gr pr
  have cst : R / J q = c * e / d := by
    have sa := fitA.2.2.2.2.2
    have sb := fitB.2.2.2.2.2
    obtain ⟨X,V,ox,qx,sx,ov,wv,sv,hij,_,_,eq,_⟩ := gr.2.2.2.2 _ _ sa.1 qa sb.1 wb
    have hx := sx.trans inter_subset_right
    have hv := sv.trans inter_subset_right
    have g := moduleGen base ov
    have acts := sb.2.2.2.2.2.2.2.2.2.2.2.2 V ov hv
    have actx := sa.2.2.2.2.2.2.2.2.2.2.2.2 X ox hx
    have d₁ := exactCone std j (X := V) (fun z hz => sb.2.2.2.2.2.1 z (hv hz))
    have d₂ := exactCone std i (X := X) (fun z hz => sa.2.2.2.2.2.1 z (hx hz))
    dsimp only at acts actx
    rw [d₁] at acts
    rw [d₂] at actx
    have src := (acts.2.2.2.1 0 _ g).1
    have back := (acts.2.2.2.1 0 _ src).2
    have idg := (acts.2.2.2.2.1 0 _ g).1
    have tau := std.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j _ _ hij
    have re := tau.1 0 _ _ back g idg
    have read := actx.1 0 _ _ (tau.2.2.2 0 _ back) (tau.2.2.2 0 _ g) re
    have cq := coneCoord qx one_ne_zero
    have cw := coneCoord wv one_ne_zero
    have rt : opModPrincipal 0 (W.tauMod μ.2 i j opModGen0) (q 0,q 1) 1 = R :=
      std.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (hij.2.2.2.2.2.1 cq)
    have principal : d * R = c * (e * J q) := by
      rw [← rt, ← show opModPrincipal 0 (A.read (W.tauMod μ.2 i j opModGen0)) (q 0,q 1) 1 = _
        from di.2 X ox hx _ (tau.2.2.2 0 _ g) _ cq]
      unfold opModPrincipal
      rw [← read.1 0 ((q 0,q 1),1) cq,eq 0 _ src 0 ((q 0,q 1),1) cq]
      change c * opModPrincipal 0 (Q (B.read opModGen0)) (q 0,q 1) 1 = _
      rw [pr V ov wv _ src,show opModPrincipal 0 (B.read opModGen0) (w 0,w 1) 1 = _ from
        dj.2 V ov hv _ g _ cw]
      change c * (e * 1 * J q) = c * (e * J q)
      rw [mul_one]
    apply (div_eq_div_iff gr.2.2.2.1 di.1).mpr
    rw [mul_comm R,principal,mul_assoc]
  have rd : R ≠ 0 := by
    intro z
    rw [z,zero_div] at cst
    exact div_ne_zero (mul_ne_zero gr.1 dj.1) di.1 cst.symm
  refine ⟨rd,cst,?_⟩
  intro m n hm T S ot qt os ws
  have sc : m / d * c = n / e := by
    rw [← hm,cst,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = m * (c * d⁻¹) := by ring
      _ = m * (c * e * d⁻¹) * e⁻¹ := by
        calc
          _ = m * (c * d⁻¹) * 1 := (mul_one _).symm
          _ = m * (c * d⁻¹) * (e * e⁻¹) := by rw [mul_inv_cancel₀ dj.1]
          _ = _ := by ring
  obtain ⟨X,V,ox,qx,sx,ov,wv,sv,hij,hji,qa',cmp,lin⟩ := gr.2.2.2.2 _ _ ot qt os ws
  refine ⟨X,V,ox,qx,sx,ov,wv,sv,hij,hji,qa',?_⟩
  intro k v hv l p hp
  rw [lin k (n/e) v hv l p hp]
  change m / d * A.read (W.tauMod μ.2 i j (B.back v)) l p.1 p.2 = n / e * Q v l p.1 p.2
  rw [cmp k v hv l p hp]
  change m / d * (c * Q v l p.1 p.2) = n / e * Q v l p.1 p.2
  rw [← mul_assoc,sc]

end ProjectiveTwistorEinsteinGerms.Cards
end
