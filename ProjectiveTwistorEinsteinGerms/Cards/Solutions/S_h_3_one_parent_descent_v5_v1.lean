module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_one_parent_descent_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_family_edge_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_local_family_triple_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Matrix

private lemma openTube {V : Set H3ModQ} (hOV : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hc0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply 0).comp continuous_snd
  have hcQ : Continuous (fun pt : F1PhasePt => h3BaseQ pt) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
  have hcZ : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) := ((continuous_apply 0).comp continuous_fst).norm
  have hS1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hc0
  have hS2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hOV.preimage hcQ
  have hS3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_lt hcZ continuous_const
  have hBase : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) :=
    (hS1.inter hS2).inter hS3
  have hDiv : ∀ k : Fin 3, ContinuousOn (fun pt : F1PhasePt => ‖pt.2 k / pt.2 0‖) {pt | pt.2 0 ≠ 0} := fun k =>
    (((continuous_apply k).comp continuous_snd).continuousOn.div hc0.continuousOn fun _ h => h).norm
  have h4 := (hDiv 1).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have h5 := (hDiv 2).isOpen_inter_preimage hS1 (isOpen_Iio (a := rTh))
  have heq : h3Tube V rZ rTh =
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ}) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Set.Iio rTh) ∩
      ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Set.Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [heq]; exact (hBase.inter h4).inter h5

private lemma isConicTube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2


private lemma subSym {m : ℤ} {P : F1ZSym} {U V : Set F1PhasePt}
    (ho : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U)
    (h : f1ZIsAnalytic m U P) : f1ZIsAnalytic m V P :=
  ⟨fun d hd p hp => h.1 d hd p (hs hp), ho, hc,
    fun r => ⟨(h.2.2.2.1 r).1.mono hs, fun p hp => (h.2.2.2.1 r).2 p (hs hp)⟩,
    fun F hF hFV => h.2.2.2.2 F hF (hFV.trans hs)⟩

private lemma windowMono {V W : Set H3ModQ} {z θ Z Θ : ℝ}
    (hV : V ⊆ W) (hz : z ≤ Z) (hθ : θ ≤ Θ) : h3Tube V z θ ⊆ h3Tube W Z Θ :=
  fun _ hp => ⟨hp.1, hV hp.2.1, hp.2.2.1.trans_le hz, hp.2.2.2.1.trans_le hθ,
    hp.2.2.2.2.trans_le hθ⟩

private lemma localOpRestrict {D E U V : Set F1PhasePt} {Φ : F1PhasePt → F1PhasePt}
    {ψ : F1ZSym → F1ZSym} (h : f1IsSheafLocalOpMap D E ψ Φ) (hU : U ⊆ D)
    (hV : V ⊆ E) : f1IsSheafLocalOpMap U V ψ Φ :=
  fun A B ha ca sa hb cb sb => h A B ha ca (sa.trans hU) hb cb (sb.trans hV)

theorem S_h_3_one_parent_descent_v5_v1
    (edge : T_h_3_local_family_edge_v5)
    (compare : T_h_3_local_family_triple_v5) :
    T_h_3_one_parent_descent_v5 := by
  intro E _ _ _ Ω μ0 Vs Vt q0 z θ Z Θ Φ ΦInv χ χInv lam J ψ ψInv
    hΩ hμ0 hVs hCs hVt hCt hq0 hz hθ hZ hΘ
    hΦ hΦInv hχ hχInv hlam hJ hBase hPhase hψ hψInv hψi hf hr
  obtain ⟨A,T,S,R,Z',Θ',sz,st,ρ,τ,σ,
    a1,a2,sub,a3,a4,a5,hT,a6,a7,a8,hS,a9,hZ',a10,hΘ',a11,a12,a13,a14,
    a15,a16,a17,a18,a19,a20,a21,hw,hm,hfwd,hrev⟩ :=
    edge E Ω μ0 Vs Vt q0 z θ Z Θ Φ ΦInv χ χInv lam J ψ ψInv
      hΩ hμ0 hVs hCs hVt hCt hq0 hz hθ hZ hΘ
      hΦ hΦInv hχ hχInv hlam hJ hBase hPhase hψ hψInv hψi hf hr
  refine ⟨A,T,S,R,Z',Θ',sz,st,ρ,τ,σ,
    a1,a2,sub,a3,a4,a5,hT,a6,a7,a8,hS,a9,hZ',a10,hΘ',a11,a12,a13,a14,
    a15,a16,a17,a18,a19,a20,a21,hw,hm,hfwd,hrev,?_⟩
  intro μ hμ I₀ I K₀ K zi₀ ti₀ zi ti zk₀ tk₀ zk tk q
  dsimp only
  intro sI sK₀ sK hq zI tI zK₀ tK₀ zK tK hχik hχki hχ₀ hΦ₀
    pzi₀ pti₀ zI₀ tI₀ oI₀ sI₀ oI oK₀ cK₀ nK₀ ssK oK pzi pti pzk₀ ptk₀ lz lt
    hΦik hΦki
  obtain ⟨_,_,_,hri,_,_,symbol,_,_,forward,reverse,_,right⟩ := hw μ hμ
  have ik := forward K I zk tk zi ti oK sK oI sI (pzk₀.trans_le lz)
    zK (ptk₀.trans_le lt) tK pzi zI pti tI hχik hΦik
  have ki := reverse K₀ I zk₀ tk₀ zi ti oK₀ sK₀ oI sI pzk₀ (zK₀.trans a12) ptk₀ (tK₀.trans a14)
    pzi zI pti tI hχki hΦki
  have inner := forward K₀ I₀ zk₀ tk₀ zi₀ ti₀ oK₀ (sK₀.trans hS)
    oI₀ (sI₀.trans sI) pzk₀ (zK₀.trans a12) ptk₀ (tK₀.trans a14) pzi₀ zI₀ pti₀ tI₀ hχ₀ hΦ₀
  have hI := windowMono (sI.trans hT) (zI.trans hZ') (tI.trans hΘ')
  -- Use the actual paired restrictions, cutting the target by the inverse
  -- return window. No composition hypothesis on unequal tubes is needed.
  let U := h3Tube I zi ti
  let W := h3Tube K₀ zk₀ tk₀
  let G := U ∩ (Φ μ) ⁻¹' W
  have openW := openTube oK₀ zk₀ tk₀
  have coneW := isConicTube K₀ zk₀ tk₀
  have cont : ContinuousOn (Φ μ) U :=
    hΦ.continuousOn.comp (f := fun p => (μ,p))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hp => ⟨sub hμ,hI hp⟩)
  have hg : IsOpen G := cont.isOpen_inter_preimage (openTube oI zi ti) openW
  have cg : f1IsConic G := by
    intro p hp c hc
    refine ⟨isConicTube I zi ti p hp.1 c hc, ?_⟩
    change Φ μ (p.1, c • p.2) ∈ W
    rw [(hPhase μ (sub hμ)).2.2.1 p (hI hp.1) c hc]
    exact coneW _ hp.2 c hc
  have subK := windowMono (sK₀.trans hS) (zK₀.trans a12) (tK₀.trans a14)
  have inv : ∀ m P, f1ZIsAnalytic m (h3Tube K zk tk) P →
      f1ZEqOn W (ψInv μ (ψ μ P)) P := by
    intro m P hp
    have eq := hψi μ (sub hμ) W G openW coneW subK hg cg
      (Set.inter_subset_left.trans hI) (fun _ hx => hx.2)
      (fun x hx => ⟨hΦki hx, show Φ μ (ΦInv μ x) ∈ W by
        rw [hri x (windowMono sK₀ zK₀ tK₀ hx)]
        exact hx⟩)
    exact eq.1 m P (subSym openW coneW (windowMono ssK lz lt) hp)
  have norm : opModPrincipal 0 (τ μ opModGen0) (q 0,q 1) 1 = J μ q := by
    have hvec : (![q 0,q 1] : H3ModQ) = q := by funext k; fin_cases k <;> rfl
    have hx : ((q 0, q 1),1) ∈ h1SymbolCone T := ⟨hvec.symm ▸ sI (sI₀ hq),one_ne_zero⟩
    simpa only [hvec] using symbol _ hx
  exact compare I₀ I K₀ K zi ti zk₀ tk₀ zk tk (Φ μ) (ΦInv μ) (ψ μ)
    (ψInv μ) (τ μ) (σ μ) q (J μ) oI₀ sI₀ oI oK₀ cK₀ nK₀ ssK oK pzi pti
    pzk₀ ptk₀ lz lt hΦik hΦki
    (localOpRestrict (hψ μ (sub hμ)) (windowMono sK zK tK) hI)
    (localOpRestrict (hψInv μ (sub hμ)) hI subK)
    inv ik ki inner.1 (right K₀ I I₀ oK₀ sK₀ oI sI (sI₀.trans sI) hχki hχ₀)
    hq (hBase μ (sub hμ) q (hT (sI (sI₀ hq)))).2.2.2.1 norm

end ProjectiveTwistorEinsteinGerms.Cards
end
