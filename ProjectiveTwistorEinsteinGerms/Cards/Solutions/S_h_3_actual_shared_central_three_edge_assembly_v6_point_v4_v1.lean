module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_shared_central_three_edge_assembly_v6_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_marked_germ_triple_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_independent_sky_central_graph_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section CentralModuleEdge
open Set Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology
private def T_h_3_central_module_edge_from_shared_comparisons_v1 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (β : P1P1Chart) (u : H3ModQ) (i j : ι)
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (Ui Uj Xi Xj : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d Ui Xi)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d Uj Xj)
    (Ci Cj Di Dj : Set F1PhasePt) (A : Set H3ModQ)
    (Fi FiInv Fj FjInv : OpModSec → OpModSec),
    let old := fun a (q : H3ModQ) =>
      let w := p1p1Coord β (O.modPatch a) ((q+u) 0,(q+u) 1)
      (![w.1,w.2] : H3ModQ)
    let guard := fun a (q : H3ModQ) => (β.1 ≠ (O.modPatch a).1 → (q+u) 0 ≠ 0) ∧
      (β.2 ≠ (O.modPatch a).2 → (q+u) 1 ≠ 0)
    let Chart := fun a (C D : Set F1PhasePt) (k kInv : F1ZSym → F1ZSym) (F FInv : OpModSec → OpModSec)
        (A' : Set H3ModQ) =>
      let W := h1SymbolCone (old a '' A')
      let Z := h1SymbolCone A'
      OpModDomLiftsInto O x a D W ∧
      h4IsOpModSemiOn D W Z (O.modAct x a) h4GermStdModAct k F ∧
      h4IsOpModSemiOn C Z W h4GermStdModAct (O.modAct x a) kInv FInv ∧
      (∀ d v, opModIsAnalytic d W v → opModEqOn W (FInv (F v)) v) ∧
      (∀ d v, opModIsAnalytic d Z v → opModEqOn Z (F (FInv v)) v)
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    let M := Fi ∘ O.tauMod x i j ∘ FjInv
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    (∀ q ∈ A, guard i q ∧ guard j q) →
    IsOpen Ci → f1IsConic Ci → Ci ⊆ Ui → IsOpen Cj → f1IsConic Cj → Cj ⊆ Uj →
    Di ⊆ Xi → Dj ⊆ Xj → Di ⊆ O.OOp i j → Dj ⊆ O.OOp j i →
    MapsTo (h4CentralContactLiftV1 G.J G.d) Ci Di →
    MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) Di Dj →
    MapsTo (h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)) Dj Cj →
    (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ Ci ∩ Cj) →
    (∀ A', IsOpen A' → A' ⊆ A → Chart i Ci Di Qi.k Qi.kInv Fi FiInv A') →
    (∀ A', IsOpen A' → A' ⊆ A → Chart j Cj Dj Qj.k Qj.kInv Fj FjInv A') →
    ∃ MI : OpModSec → OpModSec,
      ∀ A', IsOpen A' → A' ⊆ A →
        let Z := h1SymbolCone A'
        h4IsOpModSemiOn Cj Z Z h4GermStdModAct h4GermStdModAct φ M ∧
        (∀ d v, opModIsAnalytic d Z v →
          opModIsAnalytic d Z (MI v) ∧ opModEqOn Z (MI (M v)) v ∧ opModEqOn Z (M (MI v)) v) ∧
        (∀ d v w, opModIsAnalytic d Z v → opModIsAnalytic d Z w → opModEqOn Z v w →
          opModEqOn Z (MI v) (MI w)) ∧
        ∀ d (c : ℂ) v, opModIsAnalytic d Z v →
          opModEqOn Z (MI (opModSmul c v)) (opModSmul c (MI v))
open Set Filter FixedTangent PlaneWaves CoordinateFields
open scoped Topology

private def cme_goodAngle (β σ : P1P1Chart) (u : H3ModQ) : Set H3ModQ :=
  {q | (β.1 ≠ σ.1 → (q+u) 0 ≠ 0) ∧ (β.2 ≠ σ.2 → (q+u) 1 ≠ 0)}

private def cme_changedAngle (β σ : P1P1Chart) (u q : H3ModQ) : H3ModQ :=
  let w := p1p1Coord β σ ((q+u) 0,(q+u) 1)
  ![w.1,w.2]

private theorem cme_same_chart_parameters (β σ : P1P1Chart) (z : ℂ × ℂ)
    (h₁ : β.1 ≠ σ.1 → z.1 ≠ 0) (h₂ : β.2 ≠ σ.2 → z.2 ≠ 0) :
    P1P1Same β.1 β.2 z σ.1 σ.2 (p1p1Coord β σ z) := by
  refine ⟨?_,?_⟩
  · by_cases h : β.1 = σ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₁ h,by simp [p1p1Coord,p1FactorCoord,h]⟩
  · by_cases h : β.2 = σ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₂ h,by simp [p1p1Coord,p1FactorCoord,h]⟩

private theorem cme_angle_coherent (β σ τ : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord σ τ (p1p1Coord β σ z) = p1p1Coord β τ z := by
  have h (b s t : Bool) (c : ℂ) : p1FactorCoord s t (p1FactorCoord b s c) = p1FactorCoord b t c := by
    cases b <;> cases s <;> cases t <;> simp [p1FactorCoord]
  exact Prod.ext (h β.1 σ.1 τ.1 z.1) (h β.2 σ.2 τ.2 z.2)

private theorem cme_overlap_angle_nonzero (β σ τ : P1P1Chart) (u q : H3ModQ)
    (hi : q ∈ cme_goodAngle β σ u) (hj : q ∈ cme_goodAngle β τ u) :
    (σ.1 ≠ τ.1 → cme_changedAngle β σ u q 0 ≠ 0) ∧
    (σ.2 ≠ τ.2 → cme_changedAngle β σ u q 1 ≠ 0) := by
  constructor
  · intro h
    change p1FactorCoord β.1 σ.1 ((q+u) 0) ≠ 0
    by_cases he : β.1 = σ.1
    · have hn : β.1 ≠ τ.1 := he.symm ▸ h
      simpa only [p1FactorCoord,he,↓reduceIte] using hj.1 hn
    · simpa only [p1FactorCoord,he,↓reduceIte] using inv_ne_zero (hi.1 he)
  · intro h
    change p1FactorCoord β.2 σ.2 ((q+u) 1) ≠ 0
    by_cases he : β.2 = σ.2
    · have hn : β.2 ≠ τ.2 := he.symm ▸ h
      simpa only [p1FactorCoord,he,↓reduceIte] using hj.2 hn
    · simpa only [p1FactorCoord,he,↓reduceIte] using inv_ne_zero (hi.2 he)

private theorem cme_old_angular_pair {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    {x : MPt} (hO : IsH3PointAlgebroidV4 Lam O) (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (i j : ι) (β : P1P1Chart) (u : H3ModQ) {A : Set H3ModQ} {Di Dj : Set F1PhasePt}
    (hAi : A ⊆ cme_goodAngle β (O.modPatch i) u) (hAj : A ⊆ cme_goodAngle β (O.modPatch j) u)
    (hDi : Di ⊆ O.OOp i j) (hDj : Dj ⊆ O.OOp j i)
    (hLi : OpModDomLiftsInto O x i Di (h1SymbolCone (cme_changedAngle β (O.modPatch i) u '' A)))
    (hLj : OpModDomLiftsInto O x j Dj (h1SymbolCone (cme_changedAngle β (O.modPatch j) u '' A))) :
    OpModOvPair O x i j (h1SymbolCone (cme_changedAngle β (O.modPatch j) u '' A))
      (h1SymbolCone (cme_changedAngle β (O.modPatch i) u '' A)) := by
  let σ := O.modPatch i
  let τ := O.modPatch j
  let χi := cme_changedAngle β σ u
  let χj := cme_changedAngle β τ u
  let Wi := h1SymbolCone (χi '' A)
  let Wj := h1SymbolCone (χj '' A)
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := (hO.2.2.2.2.2.2.2.2.2.2.2.2).1.1
  have oneSide (i j : ι) (Di Dj : Set F1PhasePt)
      (hAi : A ⊆ cme_goodAngle β (O.modPatch i) u) (hAj : A ⊆ cme_goodAngle β (O.modPatch j) u)
      (hDi : Di ⊆ O.OOp i j)
      (hLi : OpModDomLiftsInto O x i Di (h1SymbolCone (cme_changedAngle β (O.modPatch i) u '' A)))
      (hLj : OpModDomLiftsInto O x j Dj (h1SymbolCone (cme_changedAngle β (O.modPatch j) u '' A))) :
      ∀ p ∈ h1SymbolCone (cme_changedAngle β (O.modPatch i) u '' A),
        p ∈ opModDomOv O x i j ∧ (p1p1Coord (O.modPatch i) (O.modPatch j) p.1,p.2) ∈
          h1SymbolCone (cme_changedAngle β (O.modPatch j) u '' A) := by
    intro p hp
    obtain ⟨q,hqa,hqp⟩ := hp.1
    let σ := O.modPatch i
    let τ := O.modPatch j
    let z := ((q+u) 0,(q+u) 1)
    have hw : p1p1Coord β σ z = p.1 := by
      exact Prod.ext (congrFun hqp 0) (congrFun hqp 1)
    have he : p1p1Coord σ τ p.1 = p1p1Coord β τ z := by
      rw [← hw,cme_angle_coherent]
    have hNext : (p1p1Coord σ τ p.1,p.2) ∈ h1SymbolCone (cme_changedAngle β τ u '' A) := by
      refine ⟨⟨q,hqa,?_⟩,hp.2⟩
      change (![ (p1p1Coord β τ z).1,(p1p1Coord β τ z).2] : H3ModQ) =
        ![(p1p1Coord σ τ p.1).1,(p1p1Coord σ τ p.1).2]
      rw [he]
    obtain ⟨hc1,hc2⟩ := cme_overlap_angle_nonzero β σ τ u q (hAi hqa) (hAj hqa)
    have hp1 : σ.1 ≠ τ.1 → p.1.1 ≠ 0 := by
      intro hh
      have h : cme_changedAngle β σ u q 0 = p.1.1 := congrFun hqp 0
      rw [← h]
      exact hc1 hh
    have hp2 : σ.2 ≠ τ.2 → p.1.2 ≠ 0 := by
      intro hh
      have h : cme_changedAngle β σ u q 1 = p.1.2 := congrFun hqp 1
      rw [← h]
      exact hc2 hh
    have hpSame := hSky.1 σ.1 σ.2 p.1 τ.1 τ.2 _ (cme_same_chart_parameters σ τ p.1 hp1 hp2)
    have hHere := hLi.2.2.2.2.2.2 p hp
    have hThere := (hLj.2.2.2.2.2.2 _ hNext).1
    let a := O.Q x σ.1 σ.2 p.1
    let b := O.Q x τ.1 τ.2 (p1p1Coord σ τ p.1)
    have hSame : AtlasSame O.OY O.phiY a b := hpSame
    have hb : b.2 ∈ O.OY b.1 j := hThere
    have htr := hAt.2.2.2.2.2.2.1 a.1 b.1 j a.2 hSame.1 (by rw [hSame.2]; exact hb)
    exact ⟨⟨hLi.2.2.2.2.2.1 hp,hp1,hp2,hHere.1,htr.1,hDi hHere.2,hLj.2.2.2.2.2.1 hNext⟩,hNext⟩
  have hwi := oneSide i j Di Dj hAi hAj hDi hLi hLj
  have hwj := oneSide j i Dj Di hAj hAi hDj hLj hLi
  exact ⟨hLj.2.2.2.1, hLj.2.2.2.2.1, fun p hp => (hwj p hp).1,
    hLi.2.2.2.1,hLi.2.2.2.2.1, fun p hp => (hwi p hp).1,fun p hp => (hwi p hp).2⟩

private theorem eqMod_trans {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (h : opModEqOn W a b) (h' : opModEqOn W b c) : opModEqOn W a c :=
  fun n p hp => (h n p hp).trans (h' n p hp)

private theorem congr_triple_inverse
    {A B C D : Set ((ℂ × ℂ) × ℂ)}
    {F FInv G GInv H HInv : OpModSec → OpModSec}
    (hF : ∀ d u, opModIsAnalytic d A u → opModIsAnalytic d B (F u))
    (hG : ∀ d u, opModIsAnalytic d B u → opModIsAnalytic d C (G u))
    (hH : ∀ d u, opModIsAnalytic d C u → opModIsAnalytic d D (H u))
    (hHi : ∀ d u, opModIsAnalytic d D u → opModIsAnalytic d C (HInv u))
    (hGi : ∀ d u, opModIsAnalytic d C u → opModIsAnalytic d B (GInv u))
    (hGcon : ∀ d u v, opModIsAnalytic d C u → opModIsAnalytic d C v →
      opModEqOn C u v → opModEqOn B (GInv u) (GInv v))
    (hFcon : ∀ d u v, opModIsAnalytic d B u → opModIsAnalytic d B v →
      opModEqOn B u v → opModEqOn A (FInv u) (FInv v))
    (hFL : ∀ d u, opModIsAnalytic d A u → opModEqOn A (FInv (F u)) u)
    (hGL : ∀ d u, opModIsAnalytic d B u → opModEqOn B (GInv (G u)) u)
    (hHL : ∀ d u, opModIsAnalytic d C u → opModEqOn C (HInv (H u)) u) :
    ∀ d u, opModIsAnalytic d A u → opModEqOn A (FInv (GInv (HInv (H (G (F u)))))) u := by
  intro d u hu
  have hfu := hF d u hu
  have hgfu := hG d (F u) hfu
  have hhgfu := hH d (G (F u)) hgfu
  have hret := hGcon d _ _ (hHi d _ hhgfu) hgfu (hHL d _ hgfu)
  have hlast := hFcon d _ _ (hGi d _ (hHi d _ hhgfu)) hfu (eqMod_trans hret (hGL d _ hfu))
  exact eqMod_trans hlast (hFL d _ hu)


private theorem central_smul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul,hv.1 k hk pt hpt],hv.2.1,hv.2.2.1,hv.2.2.2.1,?_,?_⟩
  · intro r
    refine ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),?_⟩
    intro qt hqt a ha
    change c * h3ModPiece (opModToH3Form d v) r (qt.1,a * qt.2) =
      a ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
    rw [(hv.2.2.2.2.1 r).2 qt hqt a ha]
    ring
  · intro K hKc hKW
    obtain ⟨M,A,hM,hA,hbd⟩ := hv.2.2.2.2.2 K hKc hKW
    refine ⟨‖c‖ * M,A,mul_nonneg (norm_nonneg c) hM,hA,fun r qt hqt => ?_⟩
    change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
    rw [norm_mul]
    calc
      ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
      _ = _ := by ring

private theorem central_module_edge_from_shared_comparisons_v1
    (hDescent : T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4) :
    T_h_3_central_module_edge_from_shared_comparisons_v1 := by
  intro ι Lam O x β u i j G K Ui Uj Xi Xj Qi Qj Ci Cj Di Dj A Fi FiInv Fj FjInv
    old guard Chart φ M hO hLocal hGuard hCi hCic hCiU hCj hCjc hCjU hDiX hDjX
    hDiOv hDjOv hAi hEdge hAjInv hAxis hCiData hCjData
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  obtain ⟨hSky,_,hStd,_⟩ := hAt x (mem_of_mem_nhds hW)
  have hStd' := hStd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hTau,hTauInv,_,_⟩ := hStd'
  obtain ⟨inv,hInv⟩ := hTauInv i j
  let MI := Fj ∘ inv ∘ FiInv
  refine ⟨MI,?_⟩
  intro A' hA'o hA'A Z
  let Si := old i '' A'
  let Sj := old j '' A'
  obtain ⟨hLi,hFi,hFiInv,hFiL,hFiR⟩ := hCiData A' hA'o hA'A
  obtain ⟨hLj,hFj,hFjInv,hFjL,hFjR⟩ := hCjData A' hA'o hA'A
  have hOvI := cme_old_angular_pair hO hSky i j β u (fun q hq => (hGuard q (hA'A hq)).1)
    (fun q hq => (hGuard q (hA'A hq)).2) hDiOv hDjOv hLi hLj
  have hOvJ := cme_old_angular_pair hO hSky j i β u (fun q hq => (hGuard q (hA'A hq)).2)
    (fun q hq => (hGuard q (hA'A hq)).1) hDjOv hDiOv hLj hLi
  have hM := (hDescent hO hStd i j G.J K.J G.JInv K.JInv G.d K.d Ui Uj Xi Xj
    Qi Qj Ci Cj Di Dj A' A' Si Sj Fi FiInv Fj FjInv
    hCi hCic hCiU hCj hCjc hCjU hDiX hDjX hDiOv hAi hEdge hAjInv hA'o hA'o
    (fun p hp => (hAxis _ (hA'A hp.1) p.2 hp.2).1)
    (fun p hp => (hAxis _ (hA'A hp.1) p.2 hp.2).2)
    hOvI hOvJ hLi hLj hFi hFiInv hFj hFjInv hFiL hFiR hFjL hFjR).1
  obtain ⟨hOldCong,_,_,hOldAn⟩ := hTau i j _ _ hOvI
  obtain ⟨hInvCong,_,hInvScale,hInvAn,hInvL,hInvR⟩ := hInv _ _ hOvI hOvJ
  have hMIAn d v hv := hFj.2.2.2.1 d _ (hInvAn d _ (hFiInv.2.2.2.1 d v hv))
  have hML := congr_triple_inverse (F := FjInv) (FInv := Fj) (G := O.tauMod x i j)
    (GInv := inv) (H := Fi) (HInv := FiInv) hFjInv.2.2.2.1 hOldAn hFi.2.2.2.1
    hFiInv.2.2.2.1 hInvAn hInvCong hFj.1 hFjR hInvL hFiL
  have hMR := congr_triple_inverse (F := FiInv) (FInv := Fi) (G := inv)
    (GInv := O.tauMod x i j) (H := Fj) (HInv := FjInv) hFiInv.2.2.2.1 hInvAn hFj.2.2.2.1
    hFjInv.2.2.2.1 hOldAn hOldCong hFi.1 hFiR hInvR hFjL
  refine ⟨hM,fun d v hv => ⟨hMIAn d v hv,hML d v hv,hMR d v hv⟩,?_,?_⟩
  · intro d v w hv hw he
    have hv' := hFiInv.2.2.2.1 d v hv
    have hw' := hFiInv.2.2.2.1 d w hw
    exact hFj.1 d _ _ (hInvAn d _ hv') (hInvAn d _ hw')
      (hInvCong d _ _ hv' hw' (hFiInv.1 d _ _ hv hw he))
  · intro d c v hv
    have hv' := hFiInv.2.2.2.1 d v hv
    have hc := hInvCong d _ _ (hFiInv.2.2.2.1 d _ (central_smul_analytic c hv))
      (central_smul_analytic c hv') (hFiInv.2.2.1 d c v hv)
    have ha := hInvScale d c _ hv'
    have hInvAn' := hInvAn d _ hv'
    have he := hFj.1 d _ _ (hInvAn d _ (hFiInv.2.2.2.1 d _ (central_smul_analytic c hv)))
      (central_smul_analytic c hInvAn') (eqMod_trans hc ha)
    exact eqMod_trans he (hFj.2.2.1 d c _ hInvAn')
end CentralModuleEdge

section CentralAssembly
open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology BigOperators Matrix

private def CentralAssociator : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt},
    IsH3PointAlgebroidV4 Lam O → OpIsLocallyStandardModuleAtV2 O x →
    ∀ (b₁ b₂ : Bool) (u₀ : H3ModQ) (I : Fin 3 → ι)
      (G : ∀ a, H4CentralLabelledSkyGraphV1 O x b₁ b₂ u₀ (I a))
      (U X : Fin 3 → Set F1PhasePt)
      (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a))
      (W Z : Fin 3 → Set ((ℂ × ℂ) × ℂ))
      (F FInv : Fin 3 → OpModSec → OpModSec),
      (∀ a, IsOpen (U a) ∧ f1IsConic (U a)) →
      (∀ a, OpModDomLiftsInto O x (I a) (X a) (W a)) →
      X 0 ⊆ O.O3Op (I 0) (I 1) (I 2) →
      (∀ a b, a < b → OpModOvPair O x (I a) (I b) (W b) (W a)) →
      W 0 ⊆ opModDom3 O x (I 0) (I 1) (I 2) →
      (∀ a, h4IsOpModSemiOn (X a) (W a) (Z a) (O.modAct x (I a)) h4GermStdModAct
        (Q a).k (F a)) →
      (∀ a d v, opModIsAnalytic d (Z a) v → opModIsAnalytic d (W a) (FInv a v)) →
      (∀ d w, opModIsAnalytic d (W 1) w → opModEqOn (W 1) (FInv 1 (F 1 w)) w) →
      let C := (Q 0).k (O.COp (I 0) (I 1) (I 2))
      let M := fun (a b : Fin 3) => F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
      f1ZIsAnalytic 0 (U 0) C ∧ f1FirstUnitClass (U 0) C ∧
      ∀ d v, opModIsAnalytic d (Z 2) v →
        opModIsAnalytic d (Z 1) (M 1 2 v) ∧
        opModIsAnalytic d (Z 0) (M 0 2 v) ∧
        opModEqOn (Z 0) (M 0 1 (M 1 2 v)) (h4GermStdModAct C (M 0 2 v))

private lemma analytic_restrict {V U : Set F1PhasePt} {C : F1ZSym} {m : ℤ}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hC : f1ZIsAnalytic m U C) : f1ZIsAnalytic m V C := by
  refine ⟨fun d hd q hq => hC.1 d hd q (hVU hq),hVo,hVc,?_,?_⟩
  · intro r
    exact ⟨(hC.2.2.2.1 r).1.mono hVU,fun q hq c hc => (hC.2.2.2.1 r).2 q (hVU hq) c hc⟩
  · exact fun K hK hKV => hC.2.2.2.2 K hK (hKV.trans hVU)

private lemma triple_eq_trans {W : Set ((ℂ × ℂ) × ℂ)} {v w z : OpModSec}
    (hvw : opModEqOn W v w) (hwz : opModEqOn W w z) : opModEqOn W v z :=
  fun d p hp => (hvw d p hp).trans (hwz d p hp)

private theorem central_associator :
    CentralAssociator := by
  intro ι Lam O x hO hStd b₁ b₂ u₀ I G U X Q W Z F FInv hU hL hX hOv hW hF hFinv hInv
  rcases hStd with ⟨_, _, _, _, _, hActAna, _, _, _, _, _, _, _, _,
    hTauBasic, _, _, _, hTauTriple, _, _, _⟩
  let Cold := O.COp (I 0) (I 1) (I 2)
  have hC0 := hO.1.2.2.2.2.2.2.2.1 (I 0) (I 1) (I 2)
  have hCold : f1ZIsAnalytic 0 (X 0) Cold := analytic_restrict (hL 0).1 (hL 0).2.1 hX hC0.1
  have hQ := (Q 0).forward (X 0) (U 0) (hL 0).1 (hL 0).2.1 Subset.rfl (hU 0).1 (hU 0).2
    Subset.rfl (Q 0).forward_maps
  have hC := hQ.2.2.2.2.1 0 Cold hCold
  refine ⟨hC.1,⟨hC.1.1,?_⟩,?_⟩
  · intro p hp
    exact (hC.2 p hp).trans (hC0.2.1.2 _ (hX ((Q 0).forward_maps hp)))
  · intro d v hv
    have h01 := hTauBasic (I 0) (I 1) (W 1) (W 0) (hOv 0 1 (by decide))
    have h12 := hTauBasic (I 1) (I 2) (W 2) (W 1) (hOv 1 2 (by decide))
    have h02 := hTauBasic (I 0) (I 2) (W 2) (W 0) (hOv 0 2 (by decide))
    let v₂ := FInv 2 v
    let w₁ := O.tauMod x (I 1) (I 2) v₂
    let w₀ := O.tauMod x (I 0) (I 2) v₂
    have hv₂ : opModIsAnalytic d (W 2) v₂ := hFinv 2 d v hv
    have hw₁ : opModIsAnalytic d (W 1) w₁ := h12.2.2.2 d v₂ hv₂
    have hw₀ : opModIsAnalytic d (W 0) w₀ := h02.2.2.2 d v₂ hv₂
    have hFw₁ := (hF 1).2.2.2.1 d w₁ hw₁
    have hFw₀ := (hF 0).2.2.2.1 d w₀ hw₀
    refine ⟨hFw₁,hFw₀,?_⟩
    have hMid := h01.1 d (FInv 1 (F 1 w₁)) w₁ (hFinv 1 d _ hFw₁) hw₁
      (hInv d _ hw₁)
    have hOld := hTauTriple (I 0) (I 1) (I 2) (W 2) (W 0)
      ⟨(hL 2).2.2.2.1,(hL 2).2.2.2.2.1⟩
      (fun _ hp => ⟨(hOv 1 2 (by decide)).2.2.1 hp,(hOv 0 2 (by decide)).2.2.1 hp⟩)
      ⟨(hL 0).2.2.2.1,(hL 0).2.2.2.2.1⟩ hW
      (hOv 0 2 (by decide)).2.2.2.2.2.2 d v₂ hv₂
    have hAct : opModIsAnalytic d (W 0) (O.modAct x (I 0) Cold w₀) := by
      simpa only [zero_add] using hActAna (I 0) (X 0) (W 0) 0 d Cold w₀ (hL 0) hCold hw₀
    have hLHS : opModIsAnalytic d (W 0) (O.tauMod x (I 0) (I 1) (FInv 1 (F 1 w₁))) :=
      h01.2.2.2 d _ (hFinv 1 d _ hFw₁)
    exact triple_eq_trans ((hF 0).1 d _ _ hLHS hAct (triple_eq_trans hMid hOld))
      ((hF 0).2.2.2.2 0 d Cold w₀ hCold hw₀)

private def CentralWitness : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt},
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    ∀ (β : P1P1Chart) (u₀ : H3ModQ) (I : Fin 3 → ι)
      (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u₀ (I a))
      (U X : Fin 3 → Set F1PhasePt)
      (Q : ∀ a, H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d (U a) (X a)),
      (∀ a, IsOpen (U a) ∧ f1IsConic (U a) ∧ IsOpen (X a) ∧ f1IsConic (X a) ∧
        h1ChosenStraighteningAxisV1 0 1 ∈ U a) →
      (∀ a, (β.1 ≠ (O.modPatch (I a)).1 → u₀ 0 ≠ 0) ∧
        (β.2 ≠ (O.modPatch (I a)).2 → u₀ 1 ≠ 0)) →
      ∀ (V : Fin 3 → Set H3ModQ) (rZ rΘ : Fin 3 → ℝ)
        (s : Fin 3 → F1PhasePt → F1PhasePt) (st : Fin 3 → F1ZSym → F1ZSym)
        (iso isoInv : Fin 3 → OpModSec → OpModSec),
        (∀ a, H1ChosenStraighteningV1 O x (I a) (p1p1Coord β (O.modPatch (I a)) (u₀ 0,u₀ 1))
          (V a) (rZ a) (rΘ a) (s a) (st a) (iso a) (isoInv a)) →
      ∃ (A : Set H3ModQ) (B D C : Fin 3 → Set F1PhasePt)
        (F FInv : Fin 3 → OpModSec → OpModSec),
        let χ := fun (a : Fin 3) (q : H3ModQ) =>
          let w := p1p1Coord β (O.modPatch (I a)) ((q+u₀) 0,(q+u₀) 1)
          (![w.1,w.2] : H3ModQ)
        let W := fun a => h1SymbolCone (χ a '' A)
        let Z := h1SymbolCone A
        let C₀ := (Q 0).k (O.COp (I 0) (I 1) (I 2))
        let M := fun a b => F a ∘ O.tauMod x (I a) (I b) ∘ FInv b
        IsOpen A ∧ (0 : H3ModQ) ∈ A ∧
        (∀ a, IsOpen (C a) ∧ f1IsConic (C a) ∧ C a ⊆ U a ∧ D a ⊆ X a ∧
          (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ C a) ∧
          OpModDomLiftsInto O x (I a) (D a) (W a) ∧
          h4IsOpModSemiOn (D a) (W a) Z (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
          h4IsOpModSemiOn (C a) Z (W a) h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
          (∀ d v, opModIsAnalytic d (W a) v → opModEqOn (W a) (FInv a (F a v)) v) ∧
          (∀ d v, opModIsAnalytic d Z v → opModEqOn Z (F a (FInv a v)) v)) ∧
        (∀ a b, a ≠ b → OpModOvPair O x (I a) (I b) (W b) (W a)) ∧
        D 0 ⊆ O.O3Op (I 0) (I 1) (I 2) ∧
        W 0 ⊆ opModDom3 O x (I 0) (I 1) (I 2) ∧
        (∀ a b, a < b →
          MapsTo (f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))) (D a) (D b)) ∧
        (∀ a b, D a ⊆ O.OOp (I a) (I b)) ∧
        f1ZIsAnalytic 0 (C 0) C₀ ∧ f1FirstUnitClass (C 0) C₀ ∧
        (∀ d v, opModIsAnalytic d Z v →
          opModEqOn Z (M 0 1 (M 1 2 v)) (h4GermStdModAct C₀ (M 0 2 v))) ∧
        (∀ a, IsOpen (B a) ∧ f1IsConic (B a) ∧ B a ⊆ X a ∧
          h4CentralContactLiftV1 (G a).J (G a).d (h1ChosenStraighteningAxisV1 0 1) ∈ B a) ∧
        (∀ a D', IsOpen D' → f1IsConic D' → D' ⊆ B a →
          ∃ C', IsOpen C' ∧ f1IsConic C' ∧ C' ⊆ U a ∧
            MapsTo (h4CentralContactLiftV1 (G a).J (G a).d) C' D' ∧
            MapsTo (h4CentralContactLiftV1 (G a).JInv (fun y => ((G a).d ((G a).JInv y))⁻¹)) D' C' ∧
            (h4CentralContactLiftV1 (G a).J (G a).d (h1ChosenStraighteningAxisV1 0 1) ∈ D' →
              h1ChosenStraighteningAxisV1 0 1 ∈ C') ∧
            ∀ A', IsOpen A' → A' ⊆ A →
              (∀ q ∈ A', ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ C') →
              let W' := h1SymbolCone (χ a '' A')
              let Z' := h1SymbolCone A'
              OpModDomLiftsInto O x (I a) D' W' ∧
              h4IsOpModSemiOn D' W' Z' (O.modAct x (I a)) h4GermStdModAct (Q a).k (F a) ∧
              h4IsOpModSemiOn C' Z' W' h4GermStdModAct (O.modAct x (I a)) (Q a).kInv (FInv a) ∧
              (∀ d v, opModIsAnalytic d W' v → opModEqOn W' (FInv a (F a v)) v) ∧
              ∀ d v, opModIsAnalytic d Z' v → opModEqOn Z' (F a (FInv a v)) v) ∧
        (∀ a, IsOpen (D a) ∧ f1IsConic (D a) ∧ D a ⊆ B a ∧
          MapsTo (h4CentralContactLiftV1 (G a).J (G a).d) (C a) (D a) ∧
          MapsTo (h4CentralContactLiftV1 (G a).JInv
            (fun y => ((G a).d ((G a).JInv y))⁻¹)) (D a) (C a)) ∧
        (∀ a b : Fin 3, a < b →
          ∃ MI : OpModSec → OpModSec,
            ∀ A', IsOpen A' → A' ⊆ A →
              let Z' := h1SymbolCone A'
              let φ := (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
              h4IsOpModSemiOn (C b) Z' Z' h4GermStdModAct h4GermStdModAct φ (M a b) ∧
              (∀ d v, opModIsAnalytic d Z' v →
                opModIsAnalytic d Z' (MI v) ∧
                  opModEqOn Z' (MI (M a b v)) v ∧ opModEqOn Z' (M a b (MI v)) v) ∧
              (∀ d v w, opModIsAnalytic d Z' v → opModIsAnalytic d Z' w → opModEqOn Z' v w →
                opModEqOn Z' (M a b v) (M a b w) ∧ opModEqOn Z' (MI v) (MI w)) ∧
              ∀ d (c : ℂ) v, opModIsAnalytic d Z' v →
                opModEqOn Z' (MI (opModSmul c v)) (opModSmul c (MI v))) ∧
        (∀ a b : Fin 3, a < b → ∀ N : Set F1PhasePt, IsOpen N → f1IsConic N →
          h1ChosenStraighteningAxisV1 0 1 ∈ N →
          ∃ (A_N : Set H3ModQ), IsOpen A_N ∧ (0 : H3ModQ) ∈ A_N ∧ A_N ⊆ A ∧
            ∃ MI : OpModSec → OpModSec,
              ∀ A', IsOpen A' → A' ⊆ A_N →
                let Z' := h1SymbolCone A'
                let φ := (Q a).k ∘ O.phiOp (I a) (I b) ∘ (Q b).kInv
                h4IsOpModSemiOn N Z' Z' h4GermStdModAct h4GermStdModAct φ (M a b) ∧
                (∀ d v, opModIsAnalytic d Z' v →
                  opModIsAnalytic d Z' (MI v) ∧
                    opModEqOn Z' (MI (M a b v)) v ∧ opModEqOn Z' (M a b (MI v)) v) ∧
                (∀ d v w, opModIsAnalytic d Z' v → opModIsAnalytic d Z' w → opModEqOn Z' v w →
                  opModEqOn Z' (M a b v) (M a b w) ∧ opModEqOn Z' (MI v) (MI w)) ∧
                ∀ d (c : ℂ) v, opModIsAnalytic d Z' v →
                  opModEqOn Z' (MI (opModSmul c v)) (opModSmul c (MI v))) ∧
        let p := fun a => (p1p1Coord β (O.modPatch (I a)) (u₀ 0,u₀ 1),(1 : ℂ))
        ∃ (Ug : Fin 3 → Set F1PhasePt) (Wg : Fin 3 → Set ((ℂ × ℂ) × ℂ)),
          (∀ a, Ug a ⊆ D a ∧ Wg a ⊆ W a ∧ OpModDomLiftsInto O x (I a) (Ug a) (Wg a) ∧ p a ∈ Wg a) ∧
          ∃ E : ∀ a b : Fin 3, a < b → H1RootGermV1 O x (I b) (p b) → H1RootGermV1 O x (I a) (p a),
            (∀ a b (hab : a < b),
              ∀ (hLb : OpModDomLiftsInto O x (I b) (Ug b) (Wg b)) (hp_b : p b ∈ Wg b)
                (hLa : OpModDomLiftsInto O x (I a) (Ug a) (Wg a)) (hp_a : p a ∈ Wg a)
                (v : H1SymbolSection (Wg b)) (h : opModIsAnalytic 0 (Wg a) (O.tauMod x (I a) (I b) v.val)),
              E a b hab (Quot.mk _ ⟨Ug b,Wg b,hLb,hp_b,v⟩) =
                Quot.mk _ ⟨Ug a,Wg a,hLa,hp_a,⟨O.tauMod x (I a) (I b) v.val,h⟩⟩) ∧
            ∀ v, E 0 1 (by decide) (E 1 2 (by decide) v) = E 0 2 (by decide) v

/-- Local phase and angle restrictions used by the single-edge initial module proof. -/
private abbrev contactProjection (q : F1PhasePt) : H2ContactPt :=
  p9ToH2Pt (f1PhaseToContact q)

private abbrev contactScale (y : H2ContactPt) (t : ℂ) : F1PhasePt :=
  f1ContactToPhase (h2ToP9Pt y) t

private def phaseWindow (D : Set H2ContactPt) : Set F1PhasePt :=
  f1ConicSector ∩ contactProjection ⁻¹' D

private def contactFoot (U : Set F1PhasePt) : Set H2ContactPt :=
  (fun y => contactScale y 1) ⁻¹' U

private theorem contact_contact_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext k; fin_cases k <;> rfl)

private theorem p9_contact_inverse (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem contact_phase_inverse (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem phase_reconstruct (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    contactScale (contactProjection q) (q.2 0) = q := by
  simp only [contactScale, contactProjection, p9_contact_inverse]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> rfl
  · have ht : q.2 0 ≠ 0 := hq
    fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ ht]

private theorem phase_project (y : H2ContactPt) {t : ℂ} (ht : t ≠ 0) :
    contactProjection (contactScale y t) = y := by
  change p9ToH2Pt (f1PhaseToContact (contactScale y t)) = y
  rw [show f1PhaseToContact (contactScale y t) = h2ToP9Pt y from contact_phase_inverse _ ht,
    contact_contact_inverse]

private theorem continuous_h2_p9 : Continuous h2ToP9Pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)

private theorem continuous_p9_h2 : Continuous p9ToH2Pt :=
  (continuous_apply 0).prodMk
    ((continuous_pi fun k => by fin_cases k <;> exact continuous_apply _).prodMk
      (continuous_pi fun k => by fin_cases k <;> exact continuous_apply _))

private theorem continuous_contact_scale (t : ℂ) : Continuous (fun y => contactScale y t) := by
  have h (k : Fin 5) : Continuous (fun y => h2ToP9Pt y k) :=
    (continuous_apply k).comp continuous_h2_p9
  apply Continuous.prodMk
  · apply continuous_pi
    intro k
    fin_cases k
    · exact h 0
    · exact h 1
    · exact h 4
  · exact continuous_pi fun k => by
      fin_cases k
      · exact continuous_const
      · exact continuous_const.mul (h 2)
      · exact continuous_const.mul (h 3)

private theorem projection_continuous {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ContinuousAt contactProjection q := by
  have hy (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.1 k) q :=
    ((continuous_apply k).comp continuous_fst).continuousAt
  have hp (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.2 k) q :=
    ((continuous_apply k).comp continuous_snd).continuousAt
  have h : ContinuousAt f1PhaseToContact q := by
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact hy 0
    · exact hy 1
    · exact (hp 1).div (hp 0) hq
    · exact (hp 2).div (hp 0) hq
    · exact hy 2
  exact continuous_p9_h2.continuousAt.comp h

private theorem phase_window_spec {D : Set H2ContactPt} (hD : IsOpen D) :
    IsOpen (phaseWindow D) ∧ f1IsConic (phaseWindow D) ∧ phaseWindow D ⊆ f1ConicSector := by
  have hs : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hπ : ContinuousOn contactProjection f1ConicSector := fun _ hq =>
    (projection_continuous hq).continuousWithinAt
  exact ⟨hπ.isOpen_inter_preimage hs hD, by
      intro q hq c hc
      refine ⟨mul_ne_zero hc hq.1,?_⟩
      have he : f1PhaseToContact (q.1,c • q.2) = f1PhaseToContact q := by
        funext k
        fin_cases k <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
      change p9ToH2Pt (f1PhaseToContact (q.1,c • q.2)) ∈ D
      rw [he]
      exact hq.2, fun _ hq => hq.1⟩

private theorem phase_window_center {D : Set H2ContactPt} {y : H2ContactPt}
    (hy : y ∈ D) {t : ℂ} (ht : t ≠ 0) : contactScale y t ∈ phaseWindow D :=
  ⟨ht,by change contactProjection (contactScale y t) ∈ D; rw [phase_project y ht]; exact hy⟩

private theorem footprint_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (contactFoot U) :=
  hU.preimage (continuous_contact_scale 1)

private theorem lift_eval (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (y : H2ContactPt) {t : ℂ} (ht : t ≠ 0) :
    h4CentralContactLiftV1 J d (contactScale y t) = contactScale (J y) ((d y)⁻¹*t) := by
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,
    contact_phase_inverse _ ht,contact_contact_inverse]
  rfl

private theorem lift_maps {A B : Set H2ContactPt} {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (h : MapsTo J A B) (hd : ∀ y ∈ A, d y ≠ 0) :
    MapsTo (h4CentralContactLiftV1 J d) (phaseWindow A) (phaseWindow B) := by
  intro p hp
  have hp' := phase_reconstruct p hp.1
  rw [← hp',lift_eval J d _ hp.1]
  exact phase_window_center (h hp.2) (mul_ne_zero (inv_ne_zero (hd _ hp.2)) hp.1)

private theorem lift_left {A : Set H2ContactPt} {J Inv : H2ContactPt → H2ContactPt}
    {d e : H2ContactPt → ℂ} (hI : LeftInvOn Inv J A) (hd : ∀ y ∈ A, d y ≠ 0)
    (hm : ∀ y ∈ A, e (J y) * d y = 1) :
    LeftInvOn (h4CentralContactLiftV1 Inv e) (h4CentralContactLiftV1 J d) (phaseWindow A) := by
  intro p hp
  have hp' := phase_reconstruct p hp.1
  have hdn := hd _ hp.2
  have hs := mul_ne_zero (inv_ne_zero hdn) (show p.2 0 ≠ 0 from hp.1)
  have he : e (J (contactProjection p)) ≠ 0 := by
    intro hzero
    have h := hm (contactProjection p) hp.2
    rw [hzero,zero_mul] at h
    exact zero_ne_one h
  have h := hm (contactProjection p) hp.2
  have hmul : (e (J (contactProjection p)))⁻¹ * ((d (contactProjection p))⁻¹*p.2 0) = p.2 0 := by
    field_simp [he,hdn]
    rw [h,one_mul]
  calc
    _ = h4CentralContactLiftV1 Inv e (h4CentralContactLiftV1 J d (contactScale (contactProjection p) (p.2 0))) :=
      congrArg (fun z => h4CentralContactLiftV1 Inv e (h4CentralContactLiftV1 J d z)) hp'.symm
    _ = _ := by rw [lift_eval J d _ hp.1,lift_eval Inv e _ hs,hI hp.2,hmul,hp']

private theorem lift_preimage {A : Set H2ContactPt} {B : Set F1PhasePt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hA : IsOpen A) (hB : IsOpen B) (hcB : f1IsConic B)
    (hJ : ContinuousOn J A) (hd : ContinuousOn d A) (hn : ∀ y ∈ A, d y ≠ 0) :
    IsOpen (phaseWindow A ∩ h4CentralContactLiftV1 J d ⁻¹' B) ∧
      f1IsConic (phaseWindow A ∩ h4CentralContactLiftV1 J d ⁻¹' B) := by
  have hWindow := phase_window_spec hA
  have hCont : ContinuousOn (h4CentralContactLiftV1 J d) (phaseWindow A) := by
    intro p hp
    have hJn : ContinuousAt J (contactProjection p) :=
      (hJ _ hp.2).continuousAt (hA.mem_nhds hp.2)
    have hdn : ContinuousAt d (contactProjection p) :=
      (hd _ hp.2).continuousAt (hA.mem_nhds hp.2)
    have h := (continuous_h2_p9.continuousAt.comp (hJn.comp (projection_continuous hp.1)))
    have ht : ContinuousAt (fun w : F1PhasePt => ((d (contactProjection w))⁻¹ * w.2 0)) p :=
      ((hdn.comp (projection_continuous hp.1)).inv₀ (hn _ hp.2)).mul
        (((continuous_apply 0).comp continuous_snd).continuousAt)
    have hy (k : Fin 5) : ContinuousAt (fun w : F1PhasePt => h2ToP9Pt (J (contactProjection w)) k) p :=
      ((continuous_apply k).continuousAt.comp h)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro k
      fin_cases k
      · exact hy 0
      · exact hy 1
      · exact hy 4
    · exact continuousAt_pi.mpr fun k => by
        fin_cases k
        · exact ht
        · exact ht.mul (hy 2)
        · exact ht.mul (hy 3)
  refine ⟨hCont.isOpen_inter_preimage hWindow.1 hB,?_⟩
  intro p hp c hc
  have hs : f1PhaseToContact (p.1,c • p.2) = f1PhaseToContact p := by
    funext k
    fin_cases k <;> simp [f1PhaseToContact,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]
  have he : h4CentralContactLiftV1 J d (p.1,c • p.2) =
      ((h4CentralContactLiftV1 J d p).1,c • (h4CentralContactLiftV1 J d p).2) := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [h4CentralContactLiftV1,f1ContactSymplect,hs]
      rfl
    · fin_cases k <;>
        simp [h4CentralContactLiftV1,f1ContactSymplect,hs,f1ContactToPhase,Pi.smul_apply,smul_eq_mul] <;> ring
  refine ⟨hWindow.2.1 _ hp.1 c hc,?_⟩
  change h4CentralContactLiftV1 J d (p.1,c • p.2) ∈ B
  rw [he]
  exact hcB _ hp.2 c hc

private theorem overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem actual_edge_properties {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsH3PointAlgebroidV4 Lam O) (i j : ι) :
    let w := contactFoot (O.OOp i j)
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let b := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
    let c := O.cY i j ∘ h2ToP9Pt
    let e := O.cY j i ∘ h2ToP9Pt
    IsOpen w ∧ ContinuousOn g w ∧ ContinuousOn c w ∧ LeftInvOn b g w ∧
      ∀ y ∈ w, c y ≠ 0 ∧ e (g y) * c y = 1 := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  let w := contactFoot (O.OOp i j)
  have hW : IsOpen w := footprint_open (hO.1.2.1 i j).1
  have hMap : MapsTo h2ToP9Pt w (O.OY i j) := by
    intro y hy
    have hm := (hO.2.2.2.2.2.1 i j).1 hy
    rwa [contact_phase_inverse _ one_ne_zero] at hm
  have hC1 : ContinuousOn (O.phiY i j) (O.OY i j) := (hAt.2.2.2.1 i j).continuousOn
  have hC2 : ContinuousOn (O.cY i j) (O.OY i j) := (hC.1.1 i j).continuousOn
  refine ⟨hW,continuous_p9_h2.continuousOn.comp (hC1.comp continuous_h2_p9.continuousOn hMap)
    (mapsTo_univ _ _),hC2.comp continuous_h2_p9.continuousOn hMap,?_,?_⟩
  · intro y hy
    have h := hAt.2.2.2.2.2.1 i j _ (hMap hy)
    simp only [p9_contact_inverse,h,contact_contact_inverse]
  · intro y hy
    have h := hC.1.2.2 i j i _ (hMap hy) (hAt.2.2.2.2.1 i j (hMap hy))
    rw [hC.1.2.1 i _ ((hAt.2.1 i j).2 (hMap hy))] at h
    refine ⟨?_,by simpa only [Function.comp_apply,p9_contact_inverse] using h⟩
    intro hn
    change O.cY i j (h2ToP9Pt y) = 0 at hn
    rw [hn,mul_zero] at h
    exact zero_ne_one h

private theorem actual_edge_lift {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι) :
    h4CentralContactLiftV1 (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) (O.cY i j ∘ h2ToP9Pt) =
      f1ContactSymplect (O.phiY i j) (O.cY i j) := by
  funext p
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,p9_contact_inverse]

private theorem chart_inverse_preimages {ι : Type} {O : IndependentOperatorTuple ι}
    {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i) {X : Set H2ContactPt}
    (hX : IsOpen X) (hXC : X ⊆ G.COld) :
    ∀ (D : Set F1PhasePt), IsOpen D → f1IsConic D →
      let H := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
      IsOpen (phaseWindow X ∩ H ⁻¹' D) ∧ f1IsConic (phaseWindow X ∩ H ⁻¹' D) := by
  intro D hD hDc
  have hcn (y : H2ContactPt) (hy : y ∈ X) : G.d (G.JInv y) ≠ 0 :=
    (G.contact _ (G.JInv_maps (hXC hy))).1
  have hI := G.JInv_analytic.continuousOn.mono hXC
  exact lift_preimage hX hD hDc hI
    (((G.d_analytic.continuousOn.comp hI) (fun _ hy => G.JInv_maps (hXC hy))).inv₀ hcn)
    (fun _ hy => inv_ne_zero (hcn _ hy))

private theorem angular_analytic (β σ : P1P1Chart) (q : H3ModQ)
    (h₁ : β.1 ≠ σ.1 → q 0 ≠ 0) (h₂ : β.2 ≠ σ.2 → q 1 ≠ 0) :
    AnalyticAt ℂ (fun z : H3ModQ => let w := p1p1Coord β σ (z 0,z 1); (![w.1,w.2] : H3ModQ)) q := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · have H : AnalyticAt ℂ (fun z : H3ModQ => z 0) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt q
    change AnalyticAt ℂ (fun z : H3ModQ => if β.1 = σ.1 then z 0 else (z 0)⁻¹) q
    by_cases h : β.1 = σ.1
    · simpa only [h,↓reduceIte] using H
    · have Hi : AnalyticAt ℂ (fun z : H3ModQ => (z 0)⁻¹) q := H.inv (h₁ h)
      simpa only [h,↓reduceIte] using Hi
  · have H : AnalyticAt ℂ (fun z : H3ModQ => z 1) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt q
    change AnalyticAt ℂ (fun z : H3ModQ => if β.2 = σ.2 then z 1 else (z 1)⁻¹) q
    by_cases h : β.2 = σ.2
    · simpa only [h,↓reduceIte] using H
    · have Hi : AnalyticAt ℂ (fun z : H3ModQ => (z 1)⁻¹) q := H.inv (h₂ h)
      simpa only [h,↓reduceIte] using Hi

private theorem angular_other_nonzero (β σ : P1P1Chart) (z : ℂ × ℂ)
    (h₁ : β.1 ≠ σ.1 → z.1 ≠ 0) (h₂ : β.2 ≠ σ.2 → z.2 ≠ 0) :
    (σ.1 ≠ β.1 → (p1p1Coord β σ z).1 ≠ 0) ∧
    (σ.2 ≠ β.2 → (p1p1Coord β σ z).2 ≠ 0) :=
  ⟨fun h => by simpa only [p1p1Coord,p1FactorCoord,Ne.symm h,↓reduceIte] using inv_ne_zero (h₁ h.symm),
   fun h => by simpa only [p1p1Coord,p1FactorCoord,Ne.symm h,↓reduceIte] using inv_ne_zero (h₂ h.symm)⟩

private theorem angular_inv (β σ : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord σ β (p1p1Coord β σ z) = z := by
  refine Prod.ext ?_ ?_
  · by_cases h : β.1 = σ.1 <;> simp [p1p1Coord,p1FactorCoord,h,eq_comm]
  · by_cases h : β.2 = σ.2 <;> simp [p1p1Coord,p1FactorCoord,h,eq_comm]

private theorem same_chart_parameters (β σ : P1P1Chart) (z : ℂ × ℂ)
    (h₁ : β.1 ≠ σ.1 → z.1 ≠ 0) (h₂ : β.2 ≠ σ.2 → z.2 ≠ 0) :
    P1P1Same β.1 β.2 z σ.1 σ.2 (p1p1Coord β σ z) := by
  refine ⟨?_,?_⟩
  · by_cases h : β.1 = σ.1
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₁ h,by simp [p1p1Coord,p1FactorCoord,h]⟩
  · by_cases h : β.2 = σ.2
    · exact Or.inl ⟨h, by simp [p1p1Coord,p1FactorCoord,h]⟩
    · exact Or.inr ⟨h,h₂ h,by simp [p1p1Coord,p1FactorCoord,h]⟩

private theorem central_lift_axis (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (q : H3ModQ) (t : ℂ) (_ht : t ≠ 0) :
    h4CentralContactLiftV1 J d (h1ChosenStraighteningAxisV1 q t) =
      f1ContactToPhase (h2ToP9Pt (J (0,q,0))) ((d (0,q,0))⁻¹*t) := by
  have hContact :
      p9ToH2Pt (f1PhaseToContact (h1ChosenStraighteningAxisV1 q t)) = (0,q,0) := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [h1ChosenStraighteningAxisV1,p9ToH2Pt,f1PhaseToContact]
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,hContact]
  rfl

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem chosen_axis_scale (q : H3ModQ) (t : ℂ) :
    ((h1ChosenStraighteningAxisV1 q 1).1, t • (h1ChosenStraighteningAxisV1 q 1).2) =
      h1ChosenStraighteningAxisV1 q t := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [h1ChosenStraighteningAxisV1]

private lemma chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem initial_cone_hom (V : Set H3ModQ) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ h1SymbolCone V :=
  ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩

private theorem vector_eta (z : H3ModQ) : (![z 0,z 1] : H3ModQ) = z :=
  funext fun k => by fin_cases k <;> rfl

private theorem conic_inter {A B : Set F1PhasePt} (ha : f1IsConic A) (hb : f1IsConic B) :
    f1IsConic (A ∩ B) := fun p hp c hc => ⟨ha p hp.1 c hc,hb p hp.2 c hc⟩

private theorem restrict_pair_shape {A E B : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (hE : E ⊆ A) (ho : IsOpen E) (hc : f1IsConic E)
    (h : IsOpen (A ∩ f ⁻¹' B) ∧ f1IsConic (A ∩ f ⁻¹' B)) :
    IsOpen (E ∩ f ⁻¹' B) ∧ f1IsConic (E ∩ f ⁻¹' B) := by
  have he : E ∩ f ⁻¹' B = E ∩ (A ∩ f ⁻¹' B) := by
    ext p
    exact ⟨fun hp => ⟨hp.1,hE hp.1,hp.2⟩,fun hp => ⟨hp.1,hp.2.2⟩⟩
  rw [he]
  exact ⟨ho.inter h.1,conic_inter hc h.2⟩

private theorem footprint_contains {E : Set F1PhasePt}
    (hE : f1IsConic E) (hS : E ⊆ f1ConicSector) : E ⊆ phaseWindow (contactFoot E) := by
  intro p hp
  have hn := hS hp
  have hr := phase_reconstruct p hn
  have h := hE p hp (p.2 0)⁻¹ (inv_ne_zero hn)
  have he (y : H2ContactPt) (t c : ℂ) :
      ((contactScale y t).1, c • (contactScale y t).2) = contactScale y (c*t) := by
    refine Prod.ext rfl (funext ?_)
    intro k
    fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hscale : (p.1,(p.2 0)⁻¹ • p.2) = contactScale (contactProjection p) 1 := by
    calc
      _ = ((contactScale (contactProjection p) (p.2 0)).1,
          (p.2 0)⁻¹ • (contactScale (contactProjection p) (p.2 0)).2) :=
        congrArg (fun q : F1PhasePt => (q.1,(p.2 0)⁻¹ • q.2)) hr.symm
      _ = contactScale (contactProjection p) ((p.2 0)⁻¹ * p.2 0) := he _ _ _
      _ = _ := congrArg (contactScale (contactProjection p)) (inv_mul_cancel₀ hn)
  rw [hscale] at h
  exact ⟨hn,h⟩

private theorem actual_edge_window {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    (hO : IsH3PointAlgebroidV4 Lam O) (i j : ι) :
    let g := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let e := f1ContactSymplect (O.phiY j i) (O.cY j i)
    LeftInvOn e g (O.OOp i j) ∧
    ∀ (D B : Set F1PhasePt), D ⊆ O.OOp i j → IsOpen D → f1IsConic D →
      IsOpen B → f1IsConic B → IsOpen (D ∩ g ⁻¹' B) ∧ f1IsConic (D ∩ g ⁻¹' B) := by
  have hSect : O.OOp i j ⊆ f1ConicSector := (hO.1.2.1 i j).2.2.trans (hO.2.2.2.2.1 i).1
  have hFoot := footprint_contains (hO.1.2.1 i j).2.1 hSect
  obtain ⟨ho,hg,hc,hinv,hm⟩ := actual_edge_properties hO i j
  have hl := lift_left hinv (fun y hy => (hm y hy).1) (fun y hy => (hm y hy).2)
  rw [actual_edge_lift O i j,actual_edge_lift O j i] at hl
  refine ⟨fun p hp => hl (hFoot hp),?_⟩
  intro D B hD hoD hcD hoB hcB
  have h := lift_preimage ho hoB hcB hg hc (fun y hy => (hm y hy).1)
  rw [actual_edge_lift O i j] at h
  exact restrict_pair_shape (hD.trans hFoot) hoD hcD h

private theorem centered_lift_pair {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {b₁ b₂ : Bool} {u : H3ModQ} {i : ι} (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    {U X P T : Set F1PhasePt} (Q : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (hX : IsOpen X) (hXc : f1IsConic X) (hP : IsOpen P) (hPc : f1IsConic P)
    (hT : IsOpen T) (hTc : f1IsConic T) (hTU : T ⊆ U)
    (h0 : h1ChosenStraighteningAxisV1 0 1 ∈ T)
    (hJT : MapsTo (h4CentralContactLiftV1 G.J G.d) T (X ∩ P)) :
    let j := h4CentralContactLiftV1 G.J G.d
    let jInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    ∃ D₀ : Set F1PhasePt, IsOpen D₀ ∧ f1IsConic D₀ ∧ D₀ ⊆ P ∩ X ∧
      j (h1ChosenStraighteningAxisV1 0 1) ∈ D₀ ∧
      ∀ D ⊆ D₀, IsOpen D → f1IsConic D →
        ∃ C : Set F1PhasePt, IsOpen C ∧ f1IsConic C ∧ C ⊆ T ∧
          MapsTo j C D ∧ MapsTo jInv D C ∧
          (j (h1ChosenStraighteningAxisV1 0 1) ∈ D → h1ChosenStraighteningAxisV1 0 1 ∈ C) := by
  intro j jInv
  let T' := T ∩ phaseWindow G.CNew
  have hWinT := phase_window_spec G.contact_open_new
  have hTo : IsOpen T' := hT.inter hWinT.1
  have hT'c : f1IsConic T' := conic_inter hTc hWinT.2.1
  have hStart : h1ChosenStraighteningAxisV1 0 1 ∈ phaseWindow G.CNew := by
    have he : h1ChosenStraighteningAxisV1 0 1 = contactScale 0 1 := by
      refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
      · fin_cases k <;> rfl
      · fin_cases k <;> simp [h1ChosenStraighteningAxisV1,f1ContactToPhase,h2ToP9Pt]
    rw [he]
    exact phase_window_center G.contact_center_new one_ne_zero
  let Dpart := phaseWindow G.COld ∩ jInv ⁻¹' T'
  have hPart : IsOpen Dpart ∧ f1IsConic Dpart :=
    chart_inverse_preimages G G.contact_open_old Subset.rfl T' hTo hT'c
  let D₀ := (P ∩ X) ∩ Dpart
  have hCent : j (h1ChosenStraighteningAxisV1 0 1) ∈ D₀ := by
    obtain ⟨hx,hp⟩ := hJT h0
    refine ⟨⟨hp,hx⟩,lift_maps G.J_maps (fun y hy => (G.contact y hy).1) hStart,?_⟩
    change jInv (j (h1ChosenStraighteningAxisV1 0 1)) ∈ T'
    have hh : jInv (j (h1ChosenStraighteningAxisV1 0 1)) = h1ChosenStraighteningAxisV1 0 1 :=
      Q.left_phase (hTU h0)
    rw [hh]
    exact ⟨h0,hStart⟩
  refine ⟨D₀,(hP.inter hX).inter hPart.1,conic_inter (conic_inter hPc hXc) hPart.2,
    inter_subset_left,hCent,?_⟩
  intro D hD ho hc
  let C := T' ∩ j ⁻¹' D
  have hc' := lift_preimage G.contact_open_new ho hc G.J_analytic.continuousOn
    G.d_analytic.continuousOn (fun y hy => (G.contact y hy).1)
  have hC : IsOpen C ∧ f1IsConic C :=
    restrict_pair_shape (inter_subset_right : T' ⊆ phaseWindow G.CNew) hTo hT'c hc'
  refine ⟨C,hC.1,hC.2,fun _ hp => hp.1.1,fun _ hp => hp.2,?_,fun h => ⟨⟨h0,hStart⟩,h⟩⟩
  intro p hp
  have hpD := hD hp
  refine ⟨hpD.2.2,?_⟩
  change j (jInv p) ∈ D
  have hh : j (jInv p) = p := Q.right_phase hpD.1.2
  rwa [hh]

private theorem old_center_hits_other_ray {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    {x : MPt} {b₁ b₂ : Bool} {u : H3ModQ} {i j : ι} (hO : IsH3PointAlgebroidV4 Lam O)
    (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    (K : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u j)
    {D : Set F1PhasePt} (hDc : f1IsConic D)
    (hD : h4CentralContactLiftV1 K.J K.d (h1ChosenStraighteningAxisV1 0 1) ∈ D) :
    f1ContactSymplect (O.phiY i j) (O.cY i j)
      (h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1)) ∈ D := by
  let p := O.Q x b₁ b₂ (u 0,u 1)
  let yi := atlasCoord O.phiY p i
  let yj := atlasCoord O.phiY p j
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  obtain ⟨hyi,hyij⟩ := overlap_coords hAt
    (G.visible x G.center_W u G.center_old).1 (K.visible x K.center_W u K.center_old).1
  have hCne : O.cY i j yi ≠ 0 := by
    have hh := hC.1.2.2 i j i yi hyi (hAt.2.2.2.2.1 i j hyi)
    rw [hC.1.2.1 i _ ((hAt.2.1 i j).2 hyi)] at hh
    intro hzero
    rw [hzero,mul_zero] at hh
    exact zero_ne_one hh
  have hGne := (G.contact _ G.contact_center_new).1
  have hKne := (K.contact _ K.contact_center_new).1
  have hGJ : h2ToP9Pt (G.J (0 : H2ContactPt)) = yi := by rw [G.at_center,p9_contact_inverse]
  have hKJ : h2ToP9Pt (K.J (0 : H2ContactPt)) = yj := by rw [K.at_center,p9_contact_inverse]
  have hi : h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1) =
      f1ContactToPhase yi ((G.d 0)⁻¹) := by
    have h := central_lift_axis G.J G.d 0 1 one_ne_zero
    change _ = f1ContactToPhase (h2ToP9Pt (G.J (0 : H2ContactPt))) ((G.d 0)⁻¹ * 1) at h
    simpa only [mul_one,hGJ] using h
  have hj : h4CentralContactLiftV1 K.J K.d (h1ChosenStraighteningAxisV1 0 1) =
      f1ContactToPhase yj ((K.d 0)⁻¹) := by
    have h := central_lift_axis K.J K.d 0 1 one_ne_zero
    change _ = f1ContactToPhase (h2ToP9Pt (K.J (0 : H2ContactPt))) ((K.d 0)⁻¹ * 1) at h
    simpa only [mul_one,hKJ] using h
  let t := (O.cY i j yi)⁻¹ * (G.d 0)⁻¹
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hCne) (inv_ne_zero hGne)
  rw [hi]
  have hE : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase yi ((G.d 0)⁻¹)) =
      f1ContactToPhase yj t := by
    simp only [f1ContactSymplect,contact_phase_inverse _ (inv_ne_zero hGne)]
    change f1ContactToPhase (O.phiY i j yi) ((O.cY i j yi)⁻¹ * (G.d 0)⁻¹) = f1ContactToPhase yj t
    have hh : O.phiY i j yi = yj := hyij
    rw [hh]
  rw [hE]
  have hh := hDc _ hD (t * K.d 0) (mul_ne_zero ht hKne)
  rw [hj] at hh
  have hs : ((f1ContactToPhase yj ((K.d 0)⁻¹)).1,
      (t * K.d 0) • (f1ContactToPhase yj ((K.d 0)⁻¹)).2) =
      f1ContactToPhase yj t := by
    refine Prod.ext rfl (funext ?_)
    intro k
    have hscalar : (t * K.d 0) * (K.d 0)⁻¹ = t := by rw [mul_assoc,mul_inv_cancel₀ hKne,mul_one]
    fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,← mul_assoc,hscalar]
  rwa [hs] at hh

private def goodAngle (β σ : P1P1Chart) (u : H3ModQ) : Set H3ModQ :=
  {q | (β.1 ≠ σ.1 → (q+u) 0 ≠ 0) ∧ (β.2 ≠ σ.2 → (q+u) 1 ≠ 0)}

private def changedAngle (β σ : P1P1Chart) (u q : H3ModQ) : H3ModQ :=
  let w := p1p1Coord β σ ((q+u) 0,(q+u) 1)
  ![w.1,w.2]

private def unchangedAngle (β σ : P1P1Chart) (u w : H3ModQ) : H3ModQ :=
  let q := p1p1Coord σ β (w 0,w 1)
  (![q.1,q.2] : H3ModQ) - u

private theorem good_angle_open (β σ : P1P1Chart) (u : H3ModQ) : IsOpen (goodAngle β σ u) := by
  have H (v w : Bool) (k : Fin 2) : IsOpen {q : H3ModQ | v ≠ w → (q+u) k ≠ 0} := by
    by_cases he : v = w
    · have hh : {q : H3ModQ | v ≠ w → (q+u) k ≠ 0} = univ := by
        ext q
        simp [he]
      rw [hh]; exact isOpen_univ
    · have hh : {q : H3ModQ | v ≠ w → (q+u) k ≠ 0} =
          {q : H3ModQ | (q+u) k ≠ 0} := by
        ext q; exact ⟨fun h => h he,fun h _ => h⟩
      rw [hh]
      exact isOpen_ne.preimage ((continuous_apply k).comp (continuous_id.add continuous_const))
  exact (H β.1 σ.1 0).inter (H β.2 σ.2 1)

private theorem change_inv (β σ : P1P1Chart) (u : H3ModQ) :
    Function.LeftInverse (unchangedAngle β σ u) (changedAngle β σ u) := by
  intro q
  change (![ (p1p1Coord σ β (p1p1Coord β σ ((q+u) 0,(q+u) 1))).1,
    (p1p1Coord σ β (p1p1Coord β σ ((q+u) 0,(q+u) 1))).2] : H3ModQ) - u = q
  rw [angular_inv,vector_eta,add_sub_cancel_right]

private theorem inv_change (β σ : P1P1Chart) (u : H3ModQ) :
    Function.LeftInverse (changedAngle β σ u) (unchangedAngle β σ u) := by
  intro q
  unfold changedAngle unchangedAngle
  simp only [sub_add_cancel]
  change (![ (p1p1Coord β σ (p1p1Coord σ β (q 0,q 1))).1,
    (p1p1Coord β σ (p1p1Coord σ β (q 0,q 1))).2] : H3ModQ) = q
  rw [angular_inv,vector_eta]

private theorem changed_angle_open (β σ : P1P1Chart) (u : H3ModQ) {A : Set H3ModQ}
    (hA : IsOpen A) (hAdm : A ⊆ goodAngle β σ u) :
    IsOpen (changedAngle β σ u '' A) := by
  let Adm := goodAngle σ β (0 : H3ModQ)
  have hAdmOpen : IsOpen Adm := good_angle_open σ β 0
  have hAn : AnalyticOnNhd ℂ (unchangedAngle β σ u) Adm := by
    intro w hw
    have h1 : σ.1 ≠ β.1 → w 0 ≠ 0 := by
      intro h; simpa only [add_zero] using hw.1 h
    have h2 : σ.2 ≠ β.2 → w 1 ≠ 0 := by
      intro h; simpa only [add_zero] using hw.2 h
    exact (angular_analytic σ β w h1 h2).sub analyticAt_const
  have he : changedAngle β σ u '' A = Adm ∩ unchangedAngle β σ u ⁻¹' A := by
    ext w
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hd := angular_other_nonzero β σ ((q+u) 0,(q+u) 1) (hAdm hq).1 (hAdm hq).2
      refine ⟨?_,?_⟩
      · change (σ.1 ≠ β.1 → (changedAngle β σ u q+0) 0 ≠ 0) ∧
          (σ.2 ≠ β.2 → (changedAngle β σ u q+0) 1 ≠ 0)
        rw [add_zero]
        exact hd
      · change unchangedAngle β σ u (changedAngle β σ u q) ∈ A
        rwa [change_inv β σ u q]
    · intro hw
      exact ⟨unchangedAngle β σ u w,hw.2,inv_change β σ u w⟩
  rw [he]
  exact hAn.continuousOn.isOpen_inter_preimage hAdmOpen hA

private theorem axis_one_continuous : Continuous (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) := by
  refine Continuous.prodMk (continuous_pi fun k => ?_) continuous_const
  fin_cases k
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1

private theorem scale_contact (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1,c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c*t) := by
  refine Prod.ext rfl (funext ?_)
  intro k
  fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,mul_assoc]

private theorem lifts_of_axis {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {i : ι} {q₀ : ℂ × ℂ} {V : Set H3ModQ} {z θ : ℝ}
    {s : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {I IInv : OpModSec → OpModSec}
    (hS : H1ChosenStraighteningV1 O x i q₀ V z θ s st I IInv)
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    {B : Set H3ModQ} {D : Set F1PhasePt} (hB : IsOpen B) (hBV : B ⊆ V)
    (hDo : IsOpen D) (hDc : f1IsConic D) (hDU : D ⊆ O.UOp i)
    (hAxis : ∀ q ∈ B, ∃ t : ℂ, t ≠ 0 ∧ s (h1ChosenStraighteningAxisV1 q t) ∈ D) :
    OpModDomLiftsInto O x i D (h1SymbolCone B) := by
  obtain ⟨_,_,_,hz,hθ,hDom,_,_,_,_,hRead,_,_⟩ := hS
  have hd : h1SymbolCone B ⊆ O.modDom x i := by
    rintro ⟨⟨a,b⟩,t⟩ hp
    exact hDom _ (hBV hp.1) _ hp.2
  refine ⟨hDo,hDc,hDU,h4c2_isOpen_opCone hB,initial_cone_hom B,hd,?_⟩
  rintro ⟨⟨a,b⟩,t⟩ hp
  obtain ⟨γ,hγ,hSg⟩ := hAxis ![a,b] hp.1
  obtain ⟨v,hv,he⟩ := hRead _ (chosen_axis_mem (hBV hp.1) hz hθ hγ)
  let y := atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 (a,b)) i
  have he' : s (h1ChosenStraighteningAxisV1 (![a,b] : H3ModQ) γ) = f1ContactToPhase y v := he
  rw [he'] at hSg
  have H := hDc _ hSg (t/v) (div_ne_zero hp.2 hv)
  rw [scale_contact,div_mul_cancel₀ _ hv] at H
  exact ⟨((hStd.2.1 i (a,b) t).mp (hd hp)).2,H⟩

private theorem angle_coherent (β σ τ : P1P1Chart) (z : ℂ × ℂ) :
    p1p1Coord σ τ (p1p1Coord β σ z) = p1p1Coord β τ z := by
  have h (b s t : Bool) (c : ℂ) : p1FactorCoord s t (p1FactorCoord b s c) = p1FactorCoord b t c := by
    cases b <;> cases s <;> cases t <;> simp [p1FactorCoord]
  exact Prod.ext (h β.1 σ.1 τ.1 z.1) (h β.2 σ.2 τ.2 z.2)

private theorem overlap_angle_nonzero (β σ τ : P1P1Chart) (u q : H3ModQ)
    (hi : q ∈ goodAngle β σ u) (hj : q ∈ goodAngle β τ u) :
    (σ.1 ≠ τ.1 → changedAngle β σ u q 0 ≠ 0) ∧
    (σ.2 ≠ τ.2 → changedAngle β σ u q 1 ≠ 0) := by
  constructor
  · intro h
    change p1FactorCoord β.1 σ.1 ((q+u) 0) ≠ 0
    by_cases he : β.1 = σ.1
    · have hn : β.1 ≠ τ.1 := he.symm ▸ h
      simpa only [p1FactorCoord,he,↓reduceIte] using hj.1 hn
    · simpa only [p1FactorCoord,he,↓reduceIte] using inv_ne_zero (hi.1 he)
  · intro h
    change p1FactorCoord β.2 σ.2 ((q+u) 1) ≠ 0
    by_cases he : β.2 = σ.2
    · have hn : β.2 ≠ τ.2 := he.symm ▸ h
      simpa only [p1FactorCoord,he,↓reduceIte] using hj.2 hn
    · simpa only [p1FactorCoord,he,↓reduceIte] using inv_ne_zero (hi.2 he)

private theorem old_angular_pair {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    {x : MPt} (hO : IsH3PointAlgebroidV4 Lam O) (hSky : IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x)
    (i j : ι) (β : P1P1Chart) (u : H3ModQ) {A : Set H3ModQ} {Di Dj : Set F1PhasePt}
    (hAi : A ⊆ goodAngle β (O.modPatch i) u) (hAj : A ⊆ goodAngle β (O.modPatch j) u)
    (hDi : Di ⊆ O.OOp i j) (hDj : Dj ⊆ O.OOp j i)
    (hLi : OpModDomLiftsInto O x i Di (h1SymbolCone (changedAngle β (O.modPatch i) u '' A)))
    (hLj : OpModDomLiftsInto O x j Dj (h1SymbolCone (changedAngle β (O.modPatch j) u '' A))) :
    OpModOvPair O x i j (h1SymbolCone (changedAngle β (O.modPatch j) u '' A))
      (h1SymbolCone (changedAngle β (O.modPatch i) u '' A)) := by
  let σ := O.modPatch i
  let τ := O.modPatch j
  let χi := changedAngle β σ u
  let χj := changedAngle β τ u
  let Wi := h1SymbolCone (χi '' A)
  let Wj := h1SymbolCone (χj '' A)
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := (hO.2.2.2.2.2.2.2.2.2.2.2.2).1.1
  have oneSide (i j : ι) (Di Dj : Set F1PhasePt)
      (hAi : A ⊆ goodAngle β (O.modPatch i) u) (hAj : A ⊆ goodAngle β (O.modPatch j) u)
      (hDi : Di ⊆ O.OOp i j)
      (hLi : OpModDomLiftsInto O x i Di (h1SymbolCone (changedAngle β (O.modPatch i) u '' A)))
      (hLj : OpModDomLiftsInto O x j Dj (h1SymbolCone (changedAngle β (O.modPatch j) u '' A))) :
      ∀ p ∈ h1SymbolCone (changedAngle β (O.modPatch i) u '' A),
        p ∈ opModDomOv O x i j ∧ (p1p1Coord (O.modPatch i) (O.modPatch j) p.1,p.2) ∈
          h1SymbolCone (changedAngle β (O.modPatch j) u '' A) := by
    intro p hp
    obtain ⟨q,hqa,hqp⟩ := hp.1
    let σ := O.modPatch i
    let τ := O.modPatch j
    let z := ((q+u) 0,(q+u) 1)
    have hw : p1p1Coord β σ z = p.1 := by
      exact Prod.ext (congrFun hqp 0) (congrFun hqp 1)
    have he : p1p1Coord σ τ p.1 = p1p1Coord β τ z := by
      rw [← hw,angle_coherent]
    have hNext : (p1p1Coord σ τ p.1,p.2) ∈ h1SymbolCone (changedAngle β τ u '' A) := by
      refine ⟨⟨q,hqa,?_⟩,hp.2⟩
      change (![ (p1p1Coord β τ z).1,(p1p1Coord β τ z).2] : H3ModQ) =
        ![(p1p1Coord σ τ p.1).1,(p1p1Coord σ τ p.1).2]
      rw [he]
    obtain ⟨hc1,hc2⟩ := overlap_angle_nonzero β σ τ u q (hAi hqa) (hAj hqa)
    have hp1 : σ.1 ≠ τ.1 → p.1.1 ≠ 0 := by
      intro hh
      have h : changedAngle β σ u q 0 = p.1.1 := congrFun hqp 0
      rw [← h]
      exact hc1 hh
    have hp2 : σ.2 ≠ τ.2 → p.1.2 ≠ 0 := by
      intro hh
      have h : changedAngle β σ u q 1 = p.1.2 := congrFun hqp 1
      rw [← h]
      exact hc2 hh
    have hpSame := hSky.1 σ.1 σ.2 p.1 τ.1 τ.2 _ (same_chart_parameters σ τ p.1 hp1 hp2)
    have hHere := hLi.2.2.2.2.2.2 p hp
    have hThere := (hLj.2.2.2.2.2.2 _ hNext).1
    let a := O.Q x σ.1 σ.2 p.1
    let b := O.Q x τ.1 τ.2 (p1p1Coord σ τ p.1)
    have hSame : AtlasSame O.OY O.phiY a b := hpSame
    have hb : b.2 ∈ O.OY b.1 j := hThere
    have htr := hAt.2.2.2.2.2.2.1 a.1 b.1 j a.2 hSame.1 (by rw [hSame.2]; exact hb)
    exact ⟨⟨hLi.2.2.2.2.2.1 hp,hp1,hp2,hHere.1,htr.1,hDi hHere.2,hLj.2.2.2.2.2.1 hNext⟩,hNext⟩
  have hwi := oneSide i j Di Dj hAi hAj hDi hLi hLj
  have hwj := oneSide j i Dj Di hAj hAi hDj hLj hLi
  exact ⟨hLj.2.2.2.1, hLj.2.2.2.2.1, fun p hp => (hwj p hp).1,
    hLi.2.2.2.1,hLi.2.2.2.2.1, fun p hp => (hwi p hp).1,fun p hp => (hwi p hp).2⟩

private theorem center_in_original_overlap {ι : Type} {O : IndependentOperatorTuple ι}
    {x : MPt} {b₁ b₂ : Bool} {u : H3ModQ} {i j : ι}
    (hLocal : h3PointSkyDataV4 O x)
    (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    (K : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u j) :
    h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1) ∈ O.OOp i j := by
  obtain ⟨W,hW,_,_,hAt⟩ := hLocal
  have hCover := (hAt x (mem_of_mem_nhds hW)).2.1
  have hd := (G.contact _ G.contact_center_new).1
  have hi := (G.visible x G.center_W u G.center_old).1
  have hj := (K.visible x K.center_W u K.center_old).1
  have h := (hCover b₁ b₂ (u 0,u 1) (G.d 0)⁻¹ (inv_ne_zero hd)).2.1 i j hi hj
  have he : h2ToP9Pt (G.J (0 : H2ContactPt)) =
      atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i := by
    rw [G.at_center,p9_contact_inverse]
  have hAxis := central_lift_axis G.J G.d 0 1 one_ne_zero
  change _ = f1ContactToPhase (h2ToP9Pt (G.J (0 : H2ContactPt))) ((G.d 0)⁻¹ * 1) at hAxis
  rw [hAxis,mul_one,he]
  exact h

set_option maxHeartbeats 1500000 in
private theorem single_chart_local
    (hChart : T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4)
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsH3PointAlgebroidV4 Lam O) (hLocal : h3PointSkyDataV4 O x)
    (β : P1P1Chart) (u : H3ModQ) (i : ι)
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (U X : Set F1PhasePt) (Q : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (hShape : IsOpen U ∧ f1IsConic U ∧ IsOpen X ∧ f1IsConic X ∧ h1ChosenStraighteningAxisV1 0 1 ∈ U)
    (hGuard : (β.1 ≠ (O.modPatch i).1 → u 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch i).2 → u 1 ≠ 0))
    (V : Set H3ModQ) (rZ rΘ : ℝ) (s : F1PhasePt → F1PhasePt) (st : F1ZSym → F1ZSym)
    (iso isoInv : OpModSec → OpModSec)
    (hS : H1ChosenStraighteningV1 O x i (p1p1Coord β (O.modPatch i) (u 0,u 1)) V rZ rΘ s st iso isoInv) :
    let χ := changedAngle β (O.modPatch i) u
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let pt := h1ChosenStraighteningAxisV1 0 1
    ∃ (B : Set F1PhasePt) (Vt : Set H3ModQ) (F FInv : OpModSec → OpModSec),
      IsOpen B ∧ f1IsConic B ∧ B ⊆ X ∧ ai pt ∈ B ∧ IsOpen Vt ∧ 0 ∈ Vt ∧
      ∀ D, IsOpen D → f1IsConic D → D ⊆ B →
        ∃ C, IsOpen C ∧ f1IsConic C ∧ C ⊆ U ∧ MapsTo ai C D ∧ MapsTo aiInv D C ∧
          (ai pt ∈ D → pt ∈ C) ∧
          ∀ A, IsOpen A → A ⊆ Vt → A ⊆ goodAngle β (O.modPatch i) u →
            (∀ q ∈ A, ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ C) →
            let W := h1SymbolCone (χ '' A)
            let Z := h1SymbolCone A
            OpModDomLiftsInto O x i D W ∧
            h4IsOpModSemiOn D W Z (O.modAct x i) h4GermStdModAct Q.k F ∧
            h4IsOpModSemiOn C Z W h4GermStdModAct (O.modAct x i) Q.kInv FInv ∧
            (∀ d v, opModIsAnalytic d W v → opModEqOn W (FInv (F v)) v) ∧
            ∀ d v, opModIsAnalytic d Z v → opModEqOn Z (F (FInv v)) v := by
  intro χ ai aiInv pt
  obtain ⟨Vo,ro,θo,P,K,Vs,Vt,rs,ts,rt,tt,τ,τInv,hVs,hVt,hVsV,_,h0,
    _,_,_,_,hrt,htt,_,hTU,hPU,_,hJMap,hPhi,_,_,_,_,hAxis,_,_,_,_,_,hLaws⟩ :=
    hChart ι Lam O hO x hLocal β u i G U X Q hShape.1 hShape.2.1 hShape.2.2.1
      hShape.2.2.2.1 hShape.2.2.2.2 hGuard.1 hGuard.2 V rZ rΘ s st iso isoInv hS
  obtain ⟨B,hBo,hBc,hBX,hBp,hShrink⟩ :=
    centered_lift_pair G Q hShape.2.2.1 hShape.2.2.2.1 P.open_U P.conic_U
      (chosen_isOpen_h3Tube hVt _ _) (chosen_isConic_h3Tube _ _ _) hTU
      (chosen_axis_mem h0 hrt htt one_ne_zero).1 hJMap
  refine ⟨B,Vt,τ ∘ iso,isoInv ∘ τInv,hBo,hBc,hBX.trans inter_subset_right,hBp,hVt,h0,?_⟩
  intro D hDo hDc hDB
  obtain ⟨C,hCo,hCc,hCT,hCD,hDC,hCp⟩ := hShrink D hDB hDo hDc
  refine ⟨C,hCo,hCc,hCT.trans hTU,hCD,hDC,hCp,?_⟩
  intro A hAo hAV hAG hAC
  let S := χ '' A
  have hSo : IsOpen S := changed_angle_open β (O.modPatch i) u hAo hAG
  have hSV : S ⊆ Vs := by
    rintro _ ⟨q,hq,rfl⟩
    let ω := ((G.d (0,q,0)) * (s (h1ChosenStraighteningAxisV1 (χ q) 1)).2 0)⁻¹
    have h := hPhi (chosen_axis_mem (hAV hq) hrt htt one_ne_zero).1
    change (P.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vs rs ts at h
    have he : (P.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) =
        h1ChosenStraighteningAxisV1 (χ q) (ω * 1) := (hAxis q (hAV hq) 1 one_ne_zero).2.1
    rw [he] at h
    have hh : (![χ q 0,χ q 1] : H3ModQ) ∈ Vs := h.2.1
    rwa [vector_eta] at hh
  obtain ⟨W₀,hW₀,_,_,hAt⟩ := hLocal
  have hStd := (hAt x (mem_of_mem_nhds hW₀)).2.2.1
  have hDPX := hDB.trans hBX
  have hLift : OpModDomLiftsInto O x i D (h1SymbolCone S) := by
    apply lifts_of_axis hS hStd hSo (hSV.trans hVsV) hDo hDc (fun _ hp => hPU (hDPX hp).1)
    rintro _ ⟨q,hq,rfl⟩
    let ω := ((G.d (0,q,0)) * (s (h1ChosenStraighteningAxisV1 (χ q) 1)).2 0)⁻¹
    have he : (P.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) =
        h1ChosenStraighteningAxisV1 (χ q) (ω * 1) := (hAxis q (hAV hq) 1 one_ne_zero).2.1
    have ha := hPhi (chosen_axis_mem (hAV hq) hrt htt one_ne_zero).1
    change (P.inv ∘ ai) (h1ChosenStraighteningAxisV1 q 1) ∈ h3Tube Vs rs ts at ha
    rw [he] at ha
    have hF : s (h1ChosenStraighteningAxisV1 (χ q) (ω * 1)) =
        ai (h1ChosenStraighteningAxisV1 q 1) := (hAxis q (hAV hq) 1 one_ne_zero).1
    exact ⟨ω * 1,ha.1,hF.symm ▸ hCD (hAC q hq 1 one_ne_zero)⟩
  have hχInv : MapsTo (unchangedAngle β (O.modPatch i) u) S A := by
    rintro _ ⟨q,hq,rfl⟩
    change unchangedAngle β (O.modPatch i) u (changedAngle β (O.modPatch i) u q) ∈ A
    rwa [change_inv β (O.modPatch i) u q]
  obtain ⟨hF,hFi,hFL,hFR,_,_⟩ := hLaws S A hSo hSV hAo hAV
    (fun q hq => ⟨q,hq,rfl⟩) hχInv D C hDo hDc hDPX hCo hCc hCT hCD hDC hAC hLift
  exact ⟨hLift,hF,hFi,hFL,hFR⟩

private def restrict_quantization {J JInv : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    {U X C D : Set F1PhasePt} (Q : H4CentralChartQuantizationV1 J JInv d U X)
    (hC : C ⊆ U) (hD : D ⊆ X)
    (hL : MapsTo (h4CentralContactLiftV1 J d) C D)
    (hK : MapsTo (h4CentralContactLiftV1 JInv (fun y => (d (JInv y))⁻¹)) D C) :
    H4CentralChartQuantizationV1 J JInv d C D where
  k := Q.k
  kInv := Q.kInv
  forward_maps := hL
  inverse_maps := hK
  left_phase := fun _ hp => Q.left_phase (hC hp)
  right_phase := fun _ hp => Q.right_phase (hD hp)
  forward := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap =>
    Q.forward Vs Vt hVs hVsc (hs.trans hD) hVt hVtc (ht.trans hC) hMap
  inverse := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap =>
    Q.inverse Vs Vt hVs hVsc (hs.trans hC) hVt hVtc (ht.trans hD) hMap
  left_op := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap hMap' =>
    Q.left_op Vs Vt hVs hVsc (hs.trans hC) hVt hVtc (ht.trans hD) hMap hMap'
  right_op := fun Vs Vt hVs hVsc hs hVt hVtc ht hMap hMap' =>
    Q.right_op Vs Vt hVs hVsc (hs.trans hC) hVt hVtc (ht.trans hD) hMap hMap'

private theorem buffer_old_triple {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsH3PointAlgebroidV4 Lam O) (hLocal : h3PointSkyDataV4 O x)
    (β : P1P1Chart) (u : H3ModQ) (I : Fin 3 → ι)
    (G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a))
    (B : Fin 3 → Set F1PhasePt)
    (hB : ∀ a, IsOpen (B a) ∧ f1IsConic (B a) ∧
      h4CentralContactLiftV1 (G a).J (G a).d (h1ChosenStraighteningAxisV1 0 1) ∈ B a) :
    let p := fun a => h4CentralContactLiftV1 (G a).J (G a).d (h1ChosenStraighteningAxisV1 0 1)
    let g := fun a b => f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
    ∃ D : Fin 3 → Set F1PhasePt,
      (∀ a, IsOpen (D a) ∧ f1IsConic (D a) ∧ D a ⊆ B a ∧ p a ∈ D a ∧
        ∀ b, D a ⊆ O.OOp (I a) (I b)) ∧
      D 0 ⊆ O.O3Op (I 0) (I 1) (I 2) ∧ (∀ a b, a < b → MapsTo (g a b) (D a) (D b)) := by
  intro p g
  have hPab (a b) : p a ∈ O.OOp (I a) (I b) := center_in_original_overlap hLocal (G a) (G b)
  obtain ⟨V,hV,_,_,hVAt⟩ := hLocal
  have hCov := (hVAt x (mem_of_mem_nhds hV)).2.1
  have hP3 : p 0 ∈ O.O3Op (I 0) (I 1) (I 2) := by
    let sky := O.Q x β.1 β.2 (u 0,u 1)
    have hVis (a : Fin 3) : AtlasInChart O.OY sky (I a) :=
      ((G a).visible x (G a).center_W u (G a).center_old).1
    have hJ0 : h2ToP9Pt ((G 0).J 0) = atlasCoord O.phiY sky (I 0) := by
      rw [(G 0).at_center,p9_contact_inverse]
    change h4CentralContactLiftV1 (G 0).J (G 0).d (h1ChosenStraighteningAxisV1 0 1) ∈ _
    rw [central_lift_axis _ _ _ _ one_ne_zero]
    change f1ContactToPhase (h2ToP9Pt ((G 0).J 0)) (((G 0).d 0)⁻¹ * 1) ∈ _
    rw [hJ0,mul_one]
    exact (hCov β.1 β.2 (u 0,u 1) ((G 0).d 0)⁻¹
      (inv_ne_zero ((G 0).contact _ (G 0).contact_center_new).1)).2.2.1 _ _ _ (hVis 0) (hVis 1) (hVis 2)
  let E := fun a => B a ∩ ⋂ b, O.OOp (I a) (I b)
  have hE (a) : IsOpen (E a) ∧ f1IsConic (E a) ∧ E a ⊆ B a ∧ p a ∈ E a ∧
      ∀ b, E a ⊆ O.OOp (I a) (I b) := by
    refine ⟨(hB a).1.inter (isOpen_iInter_of_finite fun b => (hO.1.2.1 (I a) (I b)).1),
      ?_,inter_subset_left,⟨(hB a).2.2,mem_iInter.mpr (hPab a)⟩,?_⟩
    · intro q hq t ht
      refine ⟨(hB a).2.1 q hq.1 t ht,mem_iInter.mpr fun b => ?_⟩
      exact (hO.1.2.1 (I a) (I b)).2.1 q (mem_iInter.mp hq.2 b) t ht
    · intro b q hq
      exact mem_iInter.mp hq.2 b
  let D₂ := E 2
  let D₁ := E 1 ∩ g 1 2 ⁻¹' D₂
  let E₀ := E 0 ∩ O.O3Op (I 0) (I 1) (I 2)
  let A₀ := E₀ ∩ g 0 1 ⁻¹' D₁
  let D₀ := A₀ ∩ g 0 2 ⁻¹' D₂
  have hD₁ := (actual_edge_window hO (I 1) (I 2)).2 (E 1) D₂
    ((hE 1).2.2.2.2 2) (hE 1).1 (hE 1).2.1 (hE 2).1 (hE 2).2.1
  have hD3 := hO.1.2.2.1 (I 0) (I 1) (I 2)
  have hA₀ := (actual_edge_window hO (I 0) (I 1)).2 E₀ D₁
    (inter_subset_left.trans ((hE 0).2.2.2.2 1)) ((hE 0).1.inter hD3.1)
    (conic_inter (hE 0).2.1 hD3.2.1) hD₁.1 hD₁.2
  have hD₀ := (actual_edge_window hO (I 0) (I 2)).2 A₀ D₂
    (inter_subset_left.trans (inter_subset_left.trans ((hE 0).2.2.2.2 2)))
    hA₀.1 hA₀.2 (hE 2).1 (hE 2).2.1
  have hp₁ : p 1 ∈ D₁ := ⟨(hE 1).2.2.2.1,
    old_center_hits_other_ray hO (G 1) (G 2) (hE 2).2.1 (hE 2).2.2.2.1⟩
  have hp₀ : p 0 ∈ D₀ := ⟨⟨⟨(hE 0).2.2.2.1,hP3⟩,
    old_center_hits_other_ray hO (G 0) (G 1) hD₁.2 hp₁⟩,
    old_center_hits_other_ray hO (G 0) (G 2) (hE 2).2.1 (hE 2).2.2.2.1⟩
  let D : Fin 3 → Set F1PhasePt := ![D₀,D₁,D₂]
  refine ⟨D,?_,fun q hq => hq.1.1.2,?_⟩
  · intro a
    fin_cases a
    · exact ⟨hD₀.1,hD₀.2,fun q hq => (hE 0).2.2.1 hq.1.1.1,hp₀,
        fun b q hq => (hE 0).2.2.2.2 b hq.1.1.1⟩
    · exact ⟨hD₁.1,hD₁.2,fun q hq => (hE 1).2.2.1 hq.1,hp₁,
        fun b q hq => (hE 1).2.2.2.2 b hq.1⟩
    · exact hE 2
  · intro a b hab
    have hc : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 := by omega
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun _ hp => hp.1.2
    · exact fun _ hp => hp.2
    · exact fun _ hp => hp.2

private theorem central_witness
    (hChart : T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4)
    (hMarked : T_h_3_actual_marked_germ_triple_v1_point_v4)
    (hMEdge : T_h_3_central_module_edge_from_shared_comparisons_v1) :
    CentralWitness := by
  classical
  intro ι Lam O x hO hLocal β u I G U X Q hShape hGuard V rZ rΘ s st iso isoInv hS
  choose B Vt F FInv hBo hBc hBX hBp hVto hVt0 hBS using fun a =>
    single_chart_local hChart hO hLocal β u (I a) (G a) (U a) (X a) (Q a) (hShape a)
      (hGuard a) (V a) (rZ a) (rΘ a) (s a) (st a) (iso a) (isoInv a) (hS a)
  obtain ⟨D,hD,hD3,hDMaps⟩ := buffer_old_triple hO hLocal β u I G B
    (fun a => ⟨hBo a,hBc a,hBp a⟩)
  choose C hCo hCc hCU hCD hDC hCp hCL using fun a =>
    hBS a (D a) (hD a).1 (hD a).2.1 (hD a).2.2.1
  let A := ⋂ a : Fin 3, ((Vt a ∩ goodAngle β (O.modPatch (I a)) u) ∩
    (fun q => h1ChosenStraighteningAxisV1 q 1) ⁻¹' C a)
  have hAo : IsOpen A := isOpen_iInter_of_finite fun a =>
    ((hVto a).inter (good_angle_open β (O.modPatch (I a)) u)).inter
      ((hCo a).preimage axis_one_continuous)
  have hA0 : (0 : H3ModQ) ∈ A := by
    apply mem_iInter.mpr
    intro a
    have hg : (0 : H3ModQ) ∈ goodAngle β (O.modPatch (I a)) u := by
      simpa only [goodAngle,mem_ofPred_eq,zero_add] using hGuard a
    exact ⟨⟨hVt0 a,hg⟩,hCp a (hD a).2.2.2.1⟩
  have hA (q : H3ModQ) (hq : q ∈ A) (a : Fin 3) :
      q ∈ Vt a ∧ q ∈ goodAngle β (O.modPatch (I a)) u ∧ h1ChosenStraighteningAxisV1 q 1 ∈ C a := by
    have h := mem_iInter.mp hq a
    exact ⟨h.1.1,h.1.2,h.2⟩
  have hAC (a) (q : H3ModQ) (hq : q ∈ A) (t : ℂ) (ht : t ≠ 0) :
      h1ChosenStraighteningAxisV1 q t ∈ C a := by
    rw [← chosen_axis_scale]
    exact hCc a _ (hA q hq a).2.2 t ht
  let W := fun a => h1SymbolCone (changedAngle β (O.modPatch (I a)) u '' A)
  let Z := h1SymbolCone A
  have hW (a) := hCL a A hAo (fun q hq => (hA q hq a).1) (fun q hq => (hA q hq a).2.1) (hAC a)
  have hLocal' := hLocal
  obtain ⟨W₀,hW₀,_,_,hAt⟩ := hLocal'
  obtain ⟨hSky,_,hStd,_⟩ := hAt x (mem_of_mem_nhds hW₀)
  have hPair (a b : Fin 3) : OpModOvPair O x (I a) (I b) (W b) (W a) :=
    old_angular_pair hO hSky (I a) (I b) β u
      (fun q hq => (hA q hq a).2.1) (fun q hq => (hA q hq b).2.1)
      ((hD a).2.2.2.2 b) ((hD b).2.2.2.2 a) (hW a).1 (hW b).1
  have hW3 : W 0 ⊆ opModDom3 O x (I 0) (I 1) (I 2) := by
    intro p hp
    have h01 := hPair 0 1
    have h02 := hPair 0 2
    have h12 := hPair 1 2
    have hp01 := h01.2.2.2.2.2.1 hp
    have hp02 := h02.2.2.2.2.2.1 hp
    have hp12 := h12.2.2.2.2.2.1 (h01.2.2.2.2.2.2 p hp)
    exact ⟨⟨hp01,hp02⟩,hp02.2.1,hp02.2.2.1,hp12.2.1,hp12.2.2.1,hp02.2.2.2.2.1,
      hD3 ((hW 0).1.2.2.2.2.2.2 p hp).2,hp12⟩
  let QR := fun a => restrict_quantization (Q a) (hCU a) (((hD a).2.2.1).trans (hBX a))
    (hCD a) (hDC a)
  obtain ⟨hC,hCunit,hM⟩ := central_associator hO hStd β.1 β.2 u I G C D QR W (fun _ => Z) F FInv
    (fun a => ⟨hCo a,hCc a⟩) (fun a => (hW a).1) hD3 (fun a b _ => hPair a b) hW3
    (fun a => (hW a).2.1) (fun a d v hv => (hW a).2.2.1.2.2.2.1 d v hv) (hW 1).2.2.2.1
  refine ⟨A,B,D,C,F,FInv,hAo,hA0,?_,fun a b _ => hPair a b,hD3,hW3,hDMaps,(fun a b => (hD a).2.2.2.2 b),hC,hCunit,?_,
    fun a => ⟨hBo a,hBc a,hBX a,hBp a⟩,?_,?_,?_,?_,?_⟩
  · exact fun a => ⟨hCo a,hCc a,hCU a,((hD a).2.2.1).trans (hBX a),hAC a,hW a⟩
  · exact fun d v hv => (hM d v hv).2.2
  · intro a D' hDo hDc hDB
    obtain ⟨C',hCo,hCc,hCU,hCD,hDC,hCp,hlaw⟩ := hBS a D' hDo hDc hDB
    refine ⟨C',hCo,hCc,hCU,hCD,hDC,hCp,?_⟩
    intro A' hAo hA'A hCones
    exact hlaw A' hAo (fun q hq => (hA q (hA'A hq) a).1)
      (fun q hq => (hA q (hA'A hq) a).2.1) hCones

  · exact fun a => ⟨(hD a).1,(hD a).2.1,(hD a).2.2.1,hCD a,hDC a⟩
  · intro a b hab
    have chartAt (k : Fin 3) (A' : Set H3ModQ) (hAo' : IsOpen A') (hA'A : A' ⊆ A) :=
      hCL k A' hAo' (fun q hq => (hA q (hA'A hq) k).1)
        (fun q hq => (hA q (hA'A hq) k).2.1) (fun q hq => hAC k q (hA'A hq))
    obtain ⟨MI,hMI⟩ := hMEdge β u (I a) (I b) (G a) (G b) (U a) (U b) (X a) (X b) (Q a) (Q b)
      (C a) (C b) (D a) (D b) A (F a) (FInv a) (F b) (FInv b) hO hLocal
      (fun q hq => ⟨(hA q hq a).2.1,(hA q hq b).2.1⟩)
      (hCo a) (hCc a) (hCU a) (hCo b) (hCc b) (hCU b)
      ((hD a).2.2.1.trans (hBX a)) ((hD b).2.2.1.trans (hBX b))
      ((hD a).2.2.2.2 b) ((hD b).2.2.2.2 a) (hCD a) (hDMaps a b hab) (hDC b)
      (fun q hq t ht => ⟨hAC a q hq t ht,hAC b q hq t ht⟩) (chartAt a) (chartAt b)
    refine ⟨MI,?_⟩
    intro A' hAo' hA'A
    obtain ⟨hSemi,hRound,hLoc,hSmul⟩ := hMI A' hAo' hA'A
    exact ⟨hSemi,hRound,fun d v w hv hw he =>
      ⟨hSemi.1 d v w hv hw he,hLoc d v w hv hw he⟩,hSmul⟩

  · intro a b hab N hNo hNc hpN
    let p₀ := h1ChosenStraighteningAxisV1 0 1
    let ai (k : Fin 3) := h4CentralContactLiftV1 (G k).J (G k).d
    let aInv (k : Fin 3) :=
      h4CentralContactLiftV1 (G k).JInv (fun y => ((G k).d ((G k).JInv y))⁻¹)
    let edge := f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
    let Db := D b ∩ (phaseWindow (G b).COld ∩ aInv b ⁻¹' N)
    let Da := D a ∩ edge ⁻¹' Db
    have hMark (k : Fin 3) : ai k p₀ ∈ D k := hCD k (hAC k 0 hA0 1 one_ne_zero)
    have hCenter : p₀ ∈ phaseWindow (G b).CNew := by
      have he : p₀ = contactScale 0 1 := by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · fin_cases i <;> rfl
        · fin_cases i <;> simp [p₀,h1ChosenStraighteningAxisV1,f1ContactToPhase,h2ToP9Pt]
      rw [he]
      exact phase_window_center (G b).contact_center_new one_ne_zero
    have hbOld : ai b p₀ ∈ phaseWindow (G b).COld :=
      lift_maps (G b).J_maps (fun y hy => ((G b).contact y hy).1) hCenter
    have hCut := chart_inverse_preimages (G b) (G b).contact_open_old Subset.rfl N hNo hNc
    have hDbo : IsOpen Db := (hD b).1.inter hCut.1
    have hDbc : f1IsConic Db := conic_inter (hD b).2.1 hCut.2
    have hDab := (actual_edge_window hO (I a) (I b)).2 (D a) Db
      ((hD a).2.2.2.2 b) (hD a).1 (hD a).2.1 hDbo hDbc
    have hqN : aInv b (ai b p₀) ∈ N := by
      have he : aInv b (ai b p₀) = p₀ := (Q b).left_phase (hCU b (hAC b 0 hA0 1 one_ne_zero))
      exact he.symm ▸ hpN
    have hDbp : ai b p₀ ∈ Db := ⟨hMark b,hbOld,hqN⟩
    have hDap : ai a p₀ ∈ Da := ⟨hMark a,old_center_hits_other_ray hO (G a) (G b) hDbc hDbp⟩
    have hDaD : Da ⊆ D a := inter_subset_left
    have hDbD : Db ⊆ D b := inter_subset_left
    obtain ⟨Ca,hCao,hCac,hCaU,hCaD,hDaC,hCa0,hCLCa⟩ :=
      hBS a Da hDab.1 hDab.2 (hDaD.trans (hD a).2.2.1)
    obtain ⟨Cb,hCbo,hCbc,hCbU,hCbD,hDbC,hCb0,hCLCb⟩ :=
      hBS b Db hDbo hDbc (hDbD.trans (hD b).2.2.1)
    have hCbN : Cb ⊆ N := by
      intro p hp
      have h := (hCbD hp).2.2
      have he : aInv b (ai b p) = p := (Q b).left_phase (hCbU hp)
      exact he ▸ h
    let AN := A ∩ ((fun q => h1ChosenStraighteningAxisV1 q 1) ⁻¹' Ca ∩
       (fun q => h1ChosenStraighteningAxisV1 q 1) ⁻¹' Cb)
    have hANo : IsOpen AN := hAo.inter ((hCao.preimage axis_one_continuous).inter
      (hCbo.preimage axis_one_continuous))
    have hAN0 : (0 : H3ModQ) ∈ AN := ⟨hA0,hCa0 hDap,hCb0 hDbp⟩
    have hCaAxis (q : H3ModQ) (hq : q ∈ AN) (t : ℂ) (ht : t ≠ 0) :
        h1ChosenStraighteningAxisV1 q t ∈ Ca := by
      rw [← chosen_axis_scale]
      exact hCac _ hq.2.1 t ht
    have hCbAxis (q : H3ModQ) (hq : q ∈ AN) (t : ℂ) (ht : t ≠ 0) :
        h1ChosenStraighteningAxisV1 q t ∈ Cb := by
      rw [← chosen_axis_scale]
      exact hCbc _ hq.2.2 t ht
    obtain ⟨MI,hMI⟩ := hMEdge β u (I a) (I b) (G a) (G b) (U a) (U b) (X a) (X b) (Q a) (Q b)
      Ca Cb Da Db AN (F a) (FInv a) (F b) (FInv b) hO hLocal
      (fun q hq => ⟨(hA q hq.1 a).2.1,(hA q hq.1 b).2.1⟩)
      hCao hCac hCaU hCbo hCbc hCbU
      (hDaD.trans ((hD a).2.2.1.trans (hBX a))) (hDbD.trans ((hD b).2.2.1.trans (hBX b)))
      (hDaD.trans ((hD a).2.2.2.2 b)) (hDbD.trans ((hD b).2.2.2.2 a)) hCaD
      (fun _ hp => hp.2) hDbC (fun q hq t ht => ⟨hCaAxis q hq t ht,hCbAxis q hq t ht⟩)
      (fun L hLo hLA => hCLCa L hLo (fun q hq => (hA q (hLA hq).1 a).1)
        (fun q hq => (hA q (hLA hq).1 a).2.1) (fun q hq => hCaAxis q (hLA hq)))
      (fun L hLo hLA => hCLCb L hLo (fun q hq => (hA q (hLA hq).1 b).1)
        (fun q hq => (hA q (hLA hq).1 b).2.1) (fun q hq => hCbAxis q (hLA hq)))
    refine ⟨AN,hANo,hAN0,inter_subset_left,MI,?_⟩
    intro L hLo hLA
    obtain ⟨hSemi,hRound,hLoc,hSmul⟩ := hMI L hLo hLA
    exact ⟨⟨hSemi.1,hSemi.2.1,hSemi.2.2.1,hSemi.2.2.2.1,fun m d P v hP hv =>
      hSemi.2.2.2.2 m d P v (analytic_restrict hCbo hCbc hCbN hP) hv⟩,
      hRound,fun d v w hv hw he => ⟨hSemi.1 d v w hv hw he,hLoc d v w hv hw he⟩,hSmul⟩

  · let p := fun a => (p1p1Coord β (O.modPatch (I a)) (u 0,u 1),(1 : ℂ))
    let sky := O.Q x β.1 β.2 (u 0,u 1)
    have hMark (a : Fin 3) : p a ∈ W a := by
      refine ⟨⟨0,hA0,?_⟩,one_ne_zero⟩
      simp only [changedAngle,p,zero_add]
    have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY :=
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hContact : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY :=
      hO.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
    have hCoord (a : Fin 3) :
        atlasCoord O.phiY (O.Q x (O.modPatch (I a)).1 (O.modPatch (I a)).2 (p a).1) (I a) =
          atlasCoord O.phiY sky (I a) := by
      let σ := O.modPatch (I a)
      let z := O.Q x σ.1 σ.2 (p a).1
      have hEq : AtlasSame O.OY O.phiY sky z :=
        hSky.1 β.1 β.2 (u 0,u 1) σ.1 σ.2 (p a).1
          (same_chart_parameters β σ (u 0,u 1) (hGuard a).1 (hGuard a).2)
      have hVis : AtlasInChart O.OY z (I a) := ((hW a).1.2.2.2.2.2.2 (p a) (hMark a)).1
      have hTr := hAt.2.2.2.2.2.2.1 sky.1 z.1 (I a) sky.2 hEq.1
        (by rw [hEq.2]; exact hVis)
      simpa only [atlasCoord,hEq.2] using hTr.2
    have hEdge (a b : Fin 3) (_hab : a < b) :
        OpModOvPair O x (I a) (I b) (W b) (W a) ∧ D a ⊆ O.OOp (I a) (I b) ∧
        (p1p1Coord (O.modPatch (I a)) (O.modPatch (I b)) (p a).1,(p a).2) = p b ∧
        ∃ c : ℂ, c ≠ 0 ∧
          f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
            (h1SymbolSkyLift O x (I a) (p a)) = h1SymbolSkyLift O x (I b) ((p b).1,c) := by
      refine ⟨hPair a b,(hD a).2.2.2.2 b,Prod.ext (angle_coherent β _ _ (u 0,u 1)) rfl,?_⟩
      let y := atlasCoord O.phiY sky (I a)
      obtain ⟨hy,hy'⟩ := overlap_coords hAt
        ((G a).visible x (G a).center_W u (G a).center_old).1
        ((G b).visible x (G b).center_W u (G b).center_old).1
      have hcm := hContact.1.2.2 (I a) (I b) (I a) y hy (hAt.2.2.2.2.1 _ _ hy)
      rw [hContact.1.2.1 (I a) _ ((hAt.2.1 (I a) (I b)).2 hy)] at hcm
      have hc : O.cY (I a) (I b) y ≠ 0 := by
        intro h0
        rw [h0,mul_zero] at hcm
        exact zero_ne_one hcm
      refine ⟨(O.cY (I a) (I b) y)⁻¹,inv_ne_zero hc,?_⟩
      simp only [h1SymbolSkyLift,hCoord]
      change f1ContactSymplect (O.phiY (I a) (I b)) (O.cY (I a) (I b))
        (f1ContactToPhase y 1) = _
      simp only [f1ContactSymplect,contact_phase_inverse _ one_ne_zero]
      change f1ContactToPhase (O.phiY (I a) (I b) y) ((O.cY (I a) (I b) y)⁻¹ * 1) =
        f1ContactToPhase (atlasCoord O.phiY sky (I b)) ((O.cY (I a) (I b) y)⁻¹)
      have hY : O.phiY (I a) (I b) y = atlasCoord O.phiY sky (I b) := hy'
      rw [mul_one,hY]
    exact hMarked I D W p V rZ rΘ s st iso isoInv hO hStd
      (fun a => ⟨(hW a).1,hMark a,hS a⟩)
      hEdge hD3 hW3 (fun w hw => ⟨(hPair 1 2).2.2.1 hw,(hPair 0 2).2.2.1 hw⟩)


private theorem chart_graph
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hG : T_h_4c2c_actual_independent_sky_central_graph_v1_point_v4)
    (hO : IsH3PointAlgebroidV4 Lam O) :
    ∃ W : Set MPt, W ∈ 𝓝 (0 : MPt) ∧ IsOpen W ∧
      ∀ x ∈ W, ∀ (b₁ b₂ : Bool) (u : H3ModQ) (i : ι),
        AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) i →
        Nonempty (H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i) := by
  obtain ⟨W,hW,hWo,hChart⟩ := hG ι Lam O hO
  refine ⟨W,hW,hWo,?_⟩
  intro x hx b₁ b₂ u i hi
  obtain ⟨X,Vold,Vnew,Cnew,Cold,J,JInv,d,U,f,hX,hxX,_,hVo,hu,hVn,h0,hCn,h0C,hCo,_,hCold,
    hJ0,_,hJa,hIa,hda,hJm,hIm,hL,hR,hC,hCI,hVis,hQa,hUa,hfa,_,hG,hI,hF,_⟩ :=
    hChart x hx b₁ b₂ u i hi
  exact ⟨⟨X,Vold,Vnew,Cnew,Cold,J,JInv,d,U,f,hX,hxX,hVo,hu,hVn,h0,hCn,h0C,hCo,
    hCold,hJ0,hJa,hIa,hda,hJm,hIm,hL,hR,hC,hCI,hVis,hQa,hUa,hfa,hG,hI,hF⟩⟩

private theorem choose_original_straightening
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt}
    (hO : IsH3PointAlgebroidV4 Lam O) (hLocal : h3PointSkyDataV4 O x)
    (β : P1P1Chart) (u : H3ModQ) (i : ι)
    (hi : AtlasInChart O.OY (O.Q x β.1 β.2 (u 0,u 1)) i)
    (hGuard : (β.1 ≠ (O.modPatch i).1 → u 0 ≠ 0) ∧ (β.2 ≠ (O.modPatch i).2 → u 1 ≠ 0)) :
    ∃ (V : Set H3ModQ) (rZ rΘ : ℝ) (s : F1PhasePt → F1PhasePt)
      (st : F1ZSym → F1ZSym) (iso isoInv : OpModSec → OpModSec),
      H1ChosenStraighteningV1 O x i (p1p1Coord β (O.modPatch i) (u 0,u 1))
        V rZ rΘ s st iso isoInv := by
  obtain ⟨W,hW,_,_,hOn⟩ := hLocal
  obtain ⟨hSky,_,hStd,_⟩ := hOn x (mem_of_mem_nhds hW)
  let σ := O.modPatch i
  let z := p1p1Coord β σ (u 0,u 1)
  let a := O.Q x β.1 β.2 (u 0,u 1)
  let b := O.Q x σ.1 σ.2 z
  have hEq : AtlasSame O.OY O.phiY a b :=
    hSky.1 β.1 β.2 (u 0,u 1) σ.1 σ.2 z (same_chart_parameters β σ (u 0,u 1) hGuard.1 hGuard.2)
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hBack : O.phiY b.1 a.1 b.2 = a.2 := by
    rw [← hEq.2]; exact hAt.2.2.2.2.2.1 a.1 b.1 a.2 hEq.1
  have hb : b.2 ∈ O.OY b.1 a.1 := by
    rw [← hEq.2]; exact hAt.2.2.2.2.1 a.1 b.1 hEq.1
  have hBi : AtlasInChart O.OY b i :=
    (hAt.2.2.2.2.2.2.1 b.1 a.1 i b.2 hb (by rw [hBack]; exact hi)).1
  have hp : (z,1) ∈ O.modDom x i := (hStd.2.1 i z 1).mpr ⟨one_ne_zero,hBi⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hS,_⟩ := hStd
  exact hS i (z,1) hp

theorem S_h_3_actual_shared_central_three_edge_assembly_v6_point_v4_v1
    (hGraph : T_h_4c2c_actual_independent_sky_central_graph_v1_point_v4)
    (hQ : T_h_4c2c_actual_sky_fixed_quantized_edge_v1_point_v4)
    (hChart : T_h_4c2c_initial_actual_sky_module_sheaf_v1_point_v4)
    (hMarked : T_h_3_actual_marked_germ_triple_v1_point_v4)
    (hDescent : T_h_4c2c_initial_actual_sky_module_descent_v1_point_v4) :
    T_h_3_actual_shared_central_three_edge_assembly_v6_point_v4 := by
  have hMEdge : T_h_3_central_module_edge_from_shared_comparisons_v1 :=
    central_module_edge_from_shared_comparisons_v1 hDescent
  classical
  intro ι Lam O hO
  obtain ⟨Wg,hWg,hWgo,hGAt⟩ := chart_graph hGraph hO
  obtain ⟨Wq,hWq,hWqo,hQAt⟩ := hQ ι Lam O hO
  have hSky := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W_hol,hW_hol,hHol⟩ := hSky.2.2.1
  have hAtSky := hSky.2.2.2
  obtain ⟨Wcov,hWcov,_,hCov⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨Wmod,hWmod,_,hMod,_⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨N,hN,hNo,hN0⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hW_hol (inter_mem hAtSky (inter_mem hWcov hWmod)))
  have hLocal (x : MPt) (hx : x ∈ N) (hInit : OpIsLocallyStandardModuleAtV2 O x) : h3PointSkyDataV4 O x := by
    refine ⟨N,hNo.mem_nhds hx,hNo,?_,?_⟩
    · intro a b y hy
      exact hHol a b y ⟨(hN hy.1).1,hy.2⟩
    · intro y hy
      have hy' := hN hy
      exact ⟨hy'.2.1,hCov y hy'.2.2.1,hInit,hMod y hy'.2.2.2⟩
  let W₀ := Wg ∩ Wq ∩ N
  refine ⟨W₀,inter_mem (inter_mem hWg hWq) (hNo.mem_nhds hN0),(hWgo.inter hWqo).inter hNo,?_⟩
  intro x hx hInit
  refine ⟨hLocal x hx.2 hInit,?_⟩
  intro β u I hVis hGuard
  let G : ∀ a, H4CentralLabelledSkyGraphV1 O x β.1 β.2 u (I a) := fun a =>
    Classical.choice (hGAt x hx.1.1 β.1 β.2 u (I a) (hVis a))
  have hChooseQ (a : Fin 3) :
      ∃ (U X : Set F1PhasePt)
        (_Q : H4CentralChartQuantizationV1 (G a).J (G a).JInv (G a).d U X),
      IsOpen U ∧ f1IsConic U ∧ U ⊆ f1ConicSector ∧
      IsOpen X ∧ f1IsConic X ∧ X ⊆ O.UOp (I a) ∧ h4ReferenceSkyPhaseV1 0 1 ∈ U := by
    obtain ⟨U,_,X,_,Q,_,hWin,hAxis,hX,_⟩ := hQAt x hx.1.2 β.1 β.2 u (I a) (I a) (G a) (G a)
    exact ⟨U,X,Q,(hWin U (by simp)).1,(hWin U (by simp)).2.1,(hWin U (by simp)).2.2,
      (hWin X (by simp)).1,(hWin X (by simp)).2.1,hX.trans (hO.1.2.1 (I a) (I a)).2.2,(hAxis 1 one_ne_zero).1.1⟩
  choose U X Q hUo hUc hUS hXo hXc hXU hU0 using hChooseQ
  choose V rZ rΘ s st iso isoInv hS using
    (fun a : Fin 3 => choose_original_straightening hO (hLocal x hx.2 hInit) β u (I a) (hVis a) (hGuard a))
  have hEqAxis : h1ChosenStraighteningAxisV1 0 1 = h4ReferenceSkyPhaseV1 0 1 := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · fin_cases a <;> rfl
    · fin_cases a <;> simp [h1ChosenStraighteningAxisV1,h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt]
  obtain ⟨A,B,D,C,F,FInv,hP⟩ := central_witness hChart hMarked hMEdge hO (hLocal x hx.2 hInit) β u I G U X Q
    (fun a => ⟨hUo a,hUc a,hXo a,hXc a,hEqAxis.symm ▸ hU0 a⟩)
    hGuard V rZ rΘ s st iso isoInv hS
  exact ⟨G,U,X,Q,V,rZ,rΘ,s,st,iso,isoInv,A,B,D,C,F,FInv,
    fun a => ⟨hUo a,hUc a,hUS a,hXo a,hXc a,hXU a,hU0 a,hS a⟩,hP⟩
end CentralAssembly

end ProjectiveTwistorEinsteinGerms.Cards
