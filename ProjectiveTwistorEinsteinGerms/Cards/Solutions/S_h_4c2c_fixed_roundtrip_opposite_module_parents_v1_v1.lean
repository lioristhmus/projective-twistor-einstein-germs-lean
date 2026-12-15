module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_opposite_module_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_marked_phase_points_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩

private def pairQ (q : H3ModQ) : ℂ × ℂ := (q 0,q 1)
private def vecQ (q : ℂ × ℂ) : H3ModQ := ![q.1,q.2]

@[simp] private lemma pairQ_vecQ (q : ℂ × ℂ) : pairQ (vecQ q) = q := by
  rcases q with ⟨z,w⟩
  simp [pairQ,vecQ]

@[simp] private lemma vecQ_pairQ (q : H3ModQ) : vecQ (pairQ q) = q := by
  funext j
  fin_cases j <;> rfl

private theorem physical_at
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k) {q : H3ModQ} (hq : q ∈ P.target) :
    P.angle q ∈ P.source ∧ P.angleInv (P.angle q) = q ∧
    (pairQ (P.angle q),(1 : ℂ)) ∈ h4ModSrcAtV1 O1 O2 h 0 P.i P.j ∧
    (pairQ q,(1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 P.i P.j ∧
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch P.i).1 (O1.modPatch P.i).2 (pairQ (P.angle q)))
      (O2.Q (h.base 0) (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ q)) := by
  have ⟨_,_,_,hS,hT,_,_,hχ,_⟩ := P.spec
  obtain ⟨hs,hi,hg⟩ := hχ q hq
  exact ⟨hs,hi,hS ⟨by change vecQ (pairQ (P.angle q)) ∈ P.source; rwa [vecQ_pairQ],one_ne_zero⟩,
    hT ⟨by change vecQ (pairQ q) ∈ P.target; rwa [vecQ_pairQ],one_ne_zero⟩,hg⟩

/-- The real inverse angle maps on the two parent charts allow arbitrary
shrinkings at an actual matched point. -/
private theorem fixed_opposite_angular_windows
    {As At Bs Bt Ns Nt : Set H3ModQ} {u v : H3ModQ}
    {a aInv b bInv : H3ModQ → H3ModQ}
    (hAs : IsOpen As) (hAt : IsOpen At) (hBs : IsOpen Bs) (hBt : IsOpen Bt)
    (hNs : IsOpen Ns) (hNt : IsOpen Nt)
    (hV : v ∈ At ∩ Bs ∩ Nt) (hU : u ∈ As ∩ Bt ∩ Ns)
    (hAU : a v = u)
    (hA : ContinuousOn a At) (hAi : ContinuousOn aInv As)
    (hAB : ∀ y ∈ At, a y ∈ As ∧ aInv (a y) = y)
    (hAiB : ∀ x ∈ As, aInv x ∈ At ∧ a (aInv x) = x)
    (hBiB : ∀ x ∈ Bt, b x ∈ Bs ∧ bInv (b x) = x)
    (hSame : ∀ y ∈ At, a y ∈ Bt → b (a y) = y) :
    ∃ Vs Vt : Set H3ModQ,
      IsOpen Vs ∧ IsOpen Vt ∧ u ∈ Vs ∧ v ∈ Vt ∧
      Vs ⊆ As ∩ Bt ∩ Ns ∧ Vt ⊆ At ∩ Bs ∩ Nt ∧
      Set.MapsTo a Vt Vs ∧ Set.MapsTo aInv Vs Vt ∧
      Set.MapsTo b Vs Vt ∧ Set.MapsTo bInv Vt Vs ∧
      Set.EqOn a bInv Vt ∧ Set.EqOn aInv b Vs := by
  let Vt := (At ∩ Bs ∩ Nt) ∩ a ⁻¹' (Bt ∩ Ns)
  let Vs := (As ∩ Bt ∩ Ns) ∩ aInv ⁻¹' Vt
  have hVto : IsOpen Vt :=
    (hA.mono fun _ hy => hy.1.1).isOpen_inter_preimage ((hAt.inter hBs).inter hNt) (hBt.inter hNs)
  have hVso : IsOpen Vs :=
    (hAi.mono fun _ hx => hx.1.1).isOpen_inter_preimage ((hAs.inter hBt).inter hNs) hVto
  have hv : v ∈ Vt := by
    refine ⟨hV,?_⟩
    change a v ∈ Bt ∩ Ns
    rw [hAU]
    exact ⟨hU.1.2,hU.2⟩
  have hMap : Set.MapsTo a Vt Vs := by
    intro y hy
    have hAA := hAB y hy.1.1.1
    refine ⟨⟨⟨hAA.1,hy.2.1⟩,hy.2.2⟩,?_⟩
    change aInv (a y) ∈ Vt
    rw [hAA.2]
    exact hy
  have hInv : Set.MapsTo aInv Vs Vt := fun _ hx => hx.2
  have htEq : Set.EqOn a bInv Vt := by
    intro y hy
    have he := hSame y hy.1.1.1 hy.2.1
    have hr := (hBiB (a y) hy.2.1).2
    rw [he] at hr
    exact hr.symm
  have hsEq : Set.EqOn aInv b Vs := by
    intro x hx
    have he := (hAiB x hx.1.1.1).2
    have hr := hSame (aInv x) (hInv hx).1.1.1 (he.symm ▸ hx.1.1.2)
    rw [he] at hr
    exact hr.symm
  refine ⟨Vs,Vt,hVso,hVto,hAU ▸ hMap hv,hv,Set.inter_subset_left,Set.inter_subset_left,
    hMap,hInv,?_,?_,htEq,hsEq⟩
  · intro x hx
    rw [← hsEq hx]
    exact hInv hx
  · intro y hy
    rw [← htEq hy]
    exact hMap hy

private theorem same_output_from_atlas_maps {ι κ : Type}
    {U : ι → Set P9Pt} {V : κ → Set P9Pt}
    {O : ι → ι → Set P9Pt} {R : κ → κ → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {ψ : κ → κ → P9Pt → P9Pt}
    {W : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hS : IsHoloAtlas 5 U O φ) (hT : IsHoloAtlas 5 V R ψ)
    (hF : IsAtlasMapOn O φ R ψ W f)
    {p : ι × P9Pt} {q r : κ × P9Pt}
    (hq : AtlasMapsTo O φ R ψ W f p q) (hr : AtlasMapsTo O φ R ψ W f p r) :
    AtlasSame R ψ q r := by
  obtain ⟨a,ha,haV,haF⟩ := hq
  obtain ⟨b,hb,hbV,hbF⟩ := hr
  exact ar_atlasSame_trans hT (ar_atlasSame_symm hT haF)
    (ar_atlasSame_trans hT (hF.1 a b haV hbV (ar_atlasSame_trans hS (ar_atlasSame_symm hS ha) hb)) hbF)

theorem S_h_4c2c_fixed_roundtrip_opposite_module_parents_v1_v1
    (hMarked : T_h_4c2c_fixed_roundtrip_marked_phase_points_v1) :
    T_h_4c2c_fixed_roundtrip_opposite_module_parents_v1 := by
  intro ι κ Lam O1 O2 rho E phi psi h g k l C D hO1 hO2 hQh hQg hh hg hComp h0 g0 hAll W Z hW hZ P v hv
    Ns Nt hNs hNt hNsV hNtV
  have hDC : IsCalibratedAffineObject Lam D := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCC : IsCalibratedAffineObject Lam C := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSky := mem_of_mem_nhds hDC.1.2.2.2
  let X := fun x : H3ModQ => O1.Q 0 (O1.modPatch P.i).1 (O1.modPatch P.i).2 (pairQ x)
  let Y := fun y : H3ModQ => O2.Q 0 (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ y)
  have hAt y (hy : y ∈ P.target) := by
    obtain ⟨_,_,hS,hT,hGraph⟩ := physical_at P hy
    have hT' := hT.1
    rw [h4ModTgtPhaseAtV1,h0] at hT'
    have hGraph' : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (X (P.angle y)) (Y y) := by
      simpa only [X,Y,h0] using hGraph
    exact hMarked O1 O2 h g k l hO1 hO2 hQh hQg hh hg hComp h0 g0 W Z hW hZ
      P.i P.j (pairQ (P.angle y)) (pairQ y) hS.1.1 hT'.1 hS.1.2.1 hT'.2.1 hGraph'
  obtain ⟨Q,hQi,hQj,hQc⟩ := hAll P.j P.i (pairQ (P.angle v)) (hAt v hv).2.2.2.2.1
  have hQT : P.angle v ∈ Q.target := by
    change P.angle v ∈ Metric.ball (vecQ Q.center) Q.radius
    rw [hQc,vecQ_pairQ]
    exact Metric.mem_ball_self Q.spec.1
  have hSame (y : H3ModQ) (hy : y ∈ P.target) (hu : P.angle y ∈ Q.target) :
      Q.angle (P.angle y) = y := by
    have hF := (hAt y hy).1
    have hG0 := (physical_at Q hu).2.2.2.2
    have hG : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY g.Vsrc g.f
        (Y (Q.angle (P.angle y))) (X (P.angle y)) := by
      simpa only [hQi,hQj,g0,X,Y] using hG0
    -- The two candidates in the j-patch map to the same i-sky
    -- point by g. Apply the actual affine inverse to see they agree.
    have hgF := hg.2.2.2.2.2.2.2.1 _ _ hF
    have hgG := hg.2.2.2.2.2.2.2.1 _ _ hG
    have hY := same_output_from_atlas_maps hCC.1.1 hDC.1.1 hg.2.2.2.2.2.2.1 hgG hgF
    have he := hSky.2.1.1 (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ (Q.angle (P.angle y)))
      (O2.modPatch P.j).1 (O2.modPatch P.j).2 (pairQ y) hY
    have heP : pairQ (Q.angle (P.angle y)) = pairQ y := by
      exact Prod.ext (he.1.elim And.right (fun hn => False.elim (hn.1 rfl)))
        (he.2.elim And.right (fun hn => False.elim (hn.1 rfl)))
    exact (vecQ_pairQ _).symm.trans ((congrArg vecQ heP).trans (vecQ_pairQ _))
  obtain ⟨_,hPS,_,_,_,hPA,hPI,hPG,hPIG,_⟩ := P.spec
  obtain ⟨_,hQS,_,_,_,_,_,hQG,_⟩ := Q.spec
  have hvQ : v ∈ Q.source := (hSame v hv hQT) ▸ (hQG _ hQT).1
  obtain ⟨Vs,Vt,hSo,hTo,hUs,hVt,hSs,hTs,ha,hai,hb,hbi,hab,haib⟩ :=
    fixed_opposite_angular_windows hPS Metric.isOpen_ball hQS Metric.isOpen_ball
      hNs hNt ⟨⟨hv,hvQ⟩,hNtV⟩ ⟨⟨(hPG _ hv).1,hQT⟩,hNsV⟩ rfl
      hPA.continuousOn hPI.continuousOn (fun y hy => ⟨(hPG y hy).1,(hPG y hy).2.1⟩)
      hPIG (fun x hx => ⟨(hQG x hx).1,(hQG x hx).2.1⟩) hSame
  refine ⟨Q,hQi,hQj,hQc,Vs,Vt,hSo,hTo,hUs,hVt,hSs,hTs,ha,hai,hb,hbi,hab,haib,?_⟩
  intro y hy
  have hh := hAt y (hTs hy).1.1
  exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
