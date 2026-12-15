module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_sheaf_triples_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_sheaf_comparison_by_parent_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped Topology

private lemma h4s_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q :=
  ⟨fun d hd q hq => (hEq d q hq).symm.trans (hP.1 d hd q hq), hP.2.1, hP.2.2.1,
   fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
       (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hP.2.1.mem_nhds hq, fun w hw => hEq (m - r) w hw⟩),
     fun q hq c hc => by
       have h1 := (hP.2.2.2.1 r).2 q hq c hc
       simp only [f1Piece, f1ToDrop] at h1 ⊢
       rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]; exact h1⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
     exact ⟨M, A, hM, hA, fun r q hq => by
       simpa only [f1ToDrop, ← hEq (m - r) q (hKU hq)] using hG r q hq⟩⟩

private lemma h4s_f1ZProd_congr {m n : ℤ} {U : Set F1PhasePt} {P1 P2 Q1 Q2 : F1ZSym}
    (hOU : IsOpen U) (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DY i)^[k] f =ᶠ[𝓝 q] (f1DY i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ),
      (∀ w ∈ U, f w = g w) → ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
    have hstep : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ),
        (∀ w ∈ U, f w = g w) → ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q := fun i k => by
      induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih =>
        intro f g hfg q hq
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hev : (f1DP i)^[k] f =ᶠ[𝓝 q] (f1DP i)^[k] g :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, fun w hw => ih f g hfg w hw⟩
        exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1)) (hev.fderiv_eq (𝕜 := ℂ))
    intro α f g hfg q hq
    exact hstep 2 (α 2) _ _ (fun w hw => hstep 1 (α 1) _ _ (fun z hz => hstep 0 (α 0) f g hfg z hz) w hw) q hq
  intro d q hq
  simp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    congr 1; congr 1
    · exact hIterP _ _ _ (fun w hw => hP (m - k1) w hw) q hq
    · exact hIterY _ _ _ (fun w hw => hQ (n - k2) w hw) q hq
  · rfl

private lemma h4s_sheaf_comp {U1 U2 U3 : Set F1PhasePt}
    {Φ1 Φ2 Φ3 : F1PhasePt → F1PhasePt} {g1 g2 : F1ZSym → F1ZSym}
    (hO2 : IsOpen U2) (hC2 : f1IsConic U2)
    (hMaps2 : Set.MapsTo Φ2 U3 U2)
    (hΦ1_cont : ContinuousOn Φ1 U2)
    (hΦ1_scale : ∀ q ∈ U2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hEqΦ : ∀ q ∈ U3, Φ1 (Φ2 q) = Φ3 q)
    (hg1 : f1IsSheafLocalOpMap U1 U2 g1 Φ1)
    (hg2 : f1IsSheafLocalOpMap U2 U3 g2 Φ2) :
    f1IsSheafLocalOpMap U1 U3 (fun P => g2 (g1 P)) Φ3 := by
  intro V1 V3 hO1 hC1 hS1 hO3 hC3 hS3 hMaps13
  let V2 : Set F1PhasePt := U2 ∩ Φ1 ⁻¹' V1
  have hO2' : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hO2 hO1
  have hC2' : f1IsConic V2 := fun q hq c hc =>
    ⟨hC2 q hq.1 c hc, by show Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_scale q hq.1 c hc]; exact hC1 (Φ1 q) hq.2 c hc⟩
  have hMaps23 : Set.MapsTo Φ2 V3 V2 := fun q hq =>
    ⟨hMaps2 (hS3 hq), by show Φ1 (Φ2 q) ∈ V1; rw [hEqΦ q (hS3 hq)]; exact hMaps13 hq⟩
  have h1 := hg1 V1 V2 hO1 hC1 hS1 hO2' hC2' Set.inter_subset_left (fun _ h => h.2)
  have h2 := hg2 V2 V3 hO2' hC2' Set.inter_subset_left hO3 hC3 hS3 hMaps23
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Φ2 q) (hMaps23 hq)).trans (by dsimp only; rw [hEqΦ q (hS3 hq)]))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

/-- Helper: pointwise `f1ZIsAnalytic` from `f4FamilyIsAnalytic`. -/
private theorem s6Family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

theorem S_9_7_stored_sheaf_triples_v1_v1
    (hAd : T_h_4a_closed_star_and_contracts_v1)
    (hCompare : T_9_7_sheaf_comparison_by_parent_v1) :
    T_9_7_stored_sheaf_triples_v1 := by
  intro ι E _ _ R Ω U O_par O O3_par O3 O4 phi0 E0 phi B C Ecl A op
    hDec hAtlas hSec hPar hPair hTriple hQuad hOp hEq μ hμ
  obtain ⟨hR, _, _, _, _, _, _, _, _, hC, hTripleRaw, _, hQuadRaw⟩ := hDec
  have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hR
  have hU := hAtlas.1
  have hO := hAtlas.2.1
  have hO3 := hAtlas.2.2.1
  have hO4 := hAtlas.2.2.2.1
  have hO3sub (i j k : ι) : O3 i j k ⊆ O_par i j := (hO3 i j k).2.2.1.trans (hPar i j)
  have hO3sub' (i j k : ι) : O3 i j k ⊆ O_par i k := (hO3 i j k).2.2.2.trans (hPar i k)
  have hO4sub (i j k l : ι) : O4 i j k l ⊆ O_par i j := (hO4 i j k l).2.2.1.trans (hO3sub i j k)
  have hO3sec (i j k : ι) : O3 i j k ⊆ f1ConicSector :=
    (hO3 i j k).2.2.1.trans ((hO i j).2.2.trans (hSec i))
  have hUnit : ∀ i j k,
      f1ZIsAnalytic 0 (O3 i j k) (C i j k 1 μ) ∧
      f1FirstUnitClass (O3 i j k) (C i j k 1 μ) ∧
      f1ZEqOn (O3 i j k) (f1ZProd 0 0 (f1ZAdjoint 0 (C i j k 1 μ)) (C i j k 1 μ)) f1ZOne ∧
      f1ZEqOn (O3 i j k) (f1ZProd 0 0 (C i j k 1 μ) (f1ZAdjoint 0 (C i j k 1 μ))) f1ZOne :=
    fun i j k => ⟨s6Family_eval (hC i j k).1 (x := (1, μ)) ⟨h1, hμ⟩, (hC i j k).2.1 1 h1 μ hμ⟩
  have hPairLoc (i j : ι) := hOp i j μ hμ (U j) (O i j) (hU j).1 (hU j).2 Subset.rfl
    (hO i j).1 (hO i j).2.1 (hPar i j) (hPair i j μ hμ).1
  have hTripleLoc (i j k : ι) := hOp i j μ hμ (O j k) (O3 i j k) (hO j k).1 (hO j k).2.1 (hO j k).2.2
    (hO3 i j k).1 (hO3 i j k).2.1 (hO3sub i j k) (hTriple i j k μ hμ).1
  have hQuadLoc (i j k l : ι) := hOp i j μ hμ (O3 j k l) (O4 i j k l) (hO3 j k l).1 (hO3 j k l).2.1
    ((hO3 j k l).2.2.1.trans (hO j k).2.2) (hO4 i j k l).1 (hO4 i j k l).2.1
    (hO4sub i j k l) (hQuad i j k l μ hμ)
  have hMainTriple : ∀ i j k m P, f1ZIsAnalytic m (U k) P →
      f1ZEqOn (O3 i j k) (op i j μ (op j k μ P))
        (f1ZProd m 0 (f1ZProd 0 m (C i j k 1 μ) (op i k μ P)) (f1ZAdjoint 0 (C i j k 1 μ))) := by
    intro i j k m P hP
    have h_jk := hEq j k μ hμ (U k) (O j k) (hU k).1 (hU k).2 Subset.rfl
      (hO j k).1 (hO j k).2.1 (hPar j k) (hPair j k μ hμ).1 m P hP
    have h_jk_a := h4s_f1ZIsAnalytic_congr ((hPairLoc j k).2.2.2.2.1 m P hP).1 h_jk
    have h_ij := hEq i j μ hμ (O j k) (O3 i j k) (hO j k).1 (hO j k).2.1 (hO j k).2.2
      (hO3 i j k).1 (hO3 i j k).2.1 (hO3sub i j k) (hTriple i j k μ hμ).1 m (phi j k 1 μ m P) h_jk_a
    have h_ik := hEq i k μ hμ (U k) (O3 i j k) (hU k).1 (hU k).2 Subset.rfl
      (hO3 i j k).1 (hO3 i j k).2.1 (hO3sub' i j k)
      (fun q hq => (hPair i k μ hμ).1 ((hO3 i j k).2.2.2 hq)) m P hP
    intro d q hq
    exact ((hTripleLoc i j k).1 _ _ h_jk d q hq).trans ((h_ij d q hq).trans
      ((hTripleRaw i j k m 1 μ P h1 hμ hP d q hq).trans
        (h4s_f1ZProd_congr (hO3 i j k).1
          (h4s_f1ZProd_congr (hO3 i j k).1 (fun _ _ _ => rfl) (fun e w hw => (h_ik e w hw).symm))
          (fun _ _ _ => rfl) d q hq)))
  have hMainQuad : ∀ i j k l,
      f1ZEqOn (O4 i j k l) (f1ZProd 0 0 (C i j k 1 μ) (C i k l 1 μ))
        (f1ZProd 0 0 (op i j μ (C j k l 1 μ)) (C i j l 1 μ)) := by
    intro i j k l
    have h_ij := hEq i j μ hμ (O3 j k l) (O4 i j k l) (hO3 j k l).1 (hO3 j k l).2.1
      ((hO3 j k l).2.2.1.trans (hO j k).2.2) (hO4 i j k l).1 (hO4 i j k l).2.1
      (hO4sub i j k l) (hQuad i j k l μ hμ) 0 (C j k l 1 μ) (hUnit j k l).1
    intro d q hq
    exact (hQuadRaw i j k l 1 μ h1 hμ d q hq).trans
      (h4s_f1ZProd_congr (hO4 i j k l).1 (fun e w hw => (h_ij e w hw).symm) (fun _ _ _ => rfl) d q hq)
  refine ⟨⟨hU, hO, hO3, hO4, hPairLoc, hTripleLoc, hQuadLoc, hUnit, hMainTriple, hMainQuad⟩, ?_⟩
  intro i j k Vs Vt hVsO hVsC hVs hVtO hVtC hVt hMaps m P hP
  let D := O3 i j k
  let C0 := C i j k 1 μ
  have hD := hO3 i j k
  obtain ⟨hCana, hCunit, hCleft, hCright⟩ := hUnit i j k
  obtain ⟨hAdL, hAdEq⟩ := hAd.2.2.1 D C0 hD.1 hD.2.1 (hO3sec i j k) hCana hCunit hCleft hCright
  have hLeft1 : f1IsSheafLocalOpMap (U k) (O j k) (op j k μ) (A j k μ) :=
    fun X Y hXo hXc hX hYo hYc hY hmap => hOp j k μ hμ X Y hXo hXc hX hYo hYc (hY.trans (hPar j k)) hmap
  have hLeft2 : f1IsSheafLocalOpMap (O j k) D (op i j μ) (A i j μ) :=
    fun X Y hXo hXc hX hYo hYc hY hmap =>
      hOp i j μ hμ X Y hXo hXc (hX.trans (hO j k).2.2) hYo hYc (hY.trans (hO3sub i j k)) hmap
  have hRight1 : f1IsSheafLocalOpMap (U k) D (op i k μ) (A i k μ) :=
    fun X Y hXo hXc hX hYo hYc hY hmap => hOp i k μ hμ X Y hXo hXc hX hYo hYc (hY.trans (hO3sub' i j k)) hmap
  have hLeft := h4s_sheaf_comp (hO j k).1 (hO j k).2.1 (hTriple i j k μ hμ).1
    (hPair j k μ hμ).2.1 (hPair j k μ hμ).2.2 (hTriple i j k μ hμ).2 hLeft1 hLeft2
  have hCont : ContinuousOn (A i k μ) D := (hPair i k μ hμ).2.1.mono hD.2.2.2
  have hScale : ∀ q ∈ D, ∀ c : ℂ, c ≠ 0 →
      A i k μ (q.1, c • q.2) = ((A i k μ q).1, c • (A i k μ q).2) :=
    fun q hq => (hPair i k μ hμ).2.2 q (hD.2.2.2 hq)
  have hRight := h4s_sheaf_comp hD.1 hD.2.1 (mapsTo_id D) hCont hScale (fun _ _ => rfl) hRight1 hAdL
  have hGlob : ∀ n Q, f1ZIsAnalytic n (U k) Q →
      f1ZEqOn D (op i j μ (op j k μ Q)) (h4AdUnit D C0 (op i k μ Q)) := by
    intro n Q hQ
    have hOut := hRight1 (U k) D (hU k).1 (hU k).2 Subset.rfl hD.1 hD.2.1 Subset.rfl
      (fun q hq => (hPair i k μ hμ).1 (hD.2.2.2 hq))
    have hOutA := (hOut.2.2.2.2.1 n Q hQ).1
    intro d q hq
    exact (hMainTriple i j k n Q hQ d q hq).trans
      ((hAdEq D n (op i k μ Q) hD.1 hD.2.1 Subset.rfl hOutA).1 d q hq).symm
  have hResult := hCompare (U k) D (A i k μ) _ _ (hU k).1 (hU k).2 (hSec k)
    hCont hScale hLeft hRight hGlob Vs Vt hVsO hVsC hVs hVtO hVtC hVt hMaps m P hP
  have hOut := hRight1 Vs Vt hVsO hVsC hVs hVtO hVtC hVt hMaps
  have hRead := (hAdEq Vt m (op i k μ P) hVtO hVtC hVt (hOut.2.2.2.2.1 m P hP).1).1
  intro d q hq
  exact (hResult d q hq).trans (hRead d q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end
