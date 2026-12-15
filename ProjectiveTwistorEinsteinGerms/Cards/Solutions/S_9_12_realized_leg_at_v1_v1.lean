module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_realized_leg_at_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_leg_transfer_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_return_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

set_option maxHeartbeats 1200000 in
-- Use the actual comparison windows once, before choosing any root
-- label or quantization. Both readings use exactly the resulting units.
private theorem directedLegAt (windows : T_9_12_actual_leg_windows_v1)
    (transfer : T_9_12_actual_leg_transfer_v1)
    (returns : T_9_12_pointed_return_windows_v1)
    {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0}
    (L : J6eFixedMarkLegData Lam O1 O2)
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hL : IsValidJ6eFixedMarkLegData Lam O1 O2 h g oldS oldT L) :
    h912DirectedLegAtV1 Lam O1 O2 h g oldS oldT L := by
  obtain ⟨h0,g0,ancS,ancT,hTo0,hFrom0,hc,hd,markC,markD,
    n,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,refR,refS,hR,hS,hW,hZ,
    units,isoR,isoS,hUR,hUS,ltR,ltS,allSky⟩ := windows L hO1 hO2 hL
  refine ⟨h0,g0,ancS,ancT,hTo0,hFrom0,hc,hd,markC,markD,
    n,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,refR,refS,hR,hS,hW,hZ,
    units,isoR,isoS,hUR,hUS,ltR,ltS,?_⟩
  intro s t z
  obtain ⟨a,b,u,v,hu,labR,labS,phase,fw,bw,diagR,diagS,src,allSrc,tgt,allTgt⟩ :=
    allSky s t z
  refine ⟨a,b,u,v,hu,labR,labS,phase,fw,bw,diagR,diagS,src,?_,tgt,allTgt⟩
  intro c q hc0 hq same i₀ x Y₀ read
  have label := allSrc c q hc0 hq same
  have hOne : f1ContactToPhase (h912LegCoordV1 O1 i₀ x) 1 ∈ Y₀ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,scales⟩ := label
    exact (scales 1 one_ne_zero).2.2.2.2.1
  have atEdge : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {B : Set E} {S₀ U V D : Set F1PhasePt}
      {G H : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym},
      h912InverseEdgeV1 B S₀ U V D G H A k → ∀ μ ∈ B,
      f1ContactToPhase (h912LegCoordV1 O1 i₀ x) 1 ∈ D →
      read V D (G μ) (H μ) (A μ) (k μ) := by
    intro E _ _ B S₀ U V D G H A k edge μ hμ inner
    have localD := hd.2.2.2.2.1 (mid b) (outer a)
    have pq := units (outer a) (mid b)
    exact transfer (O := O1) (J := L.srcObj) (I := L.tgtObj) (r := L.srcRef)
      (c := L.cTo) (d := L.cFrom) (W := W) (Z := Z)
      (i := i₀) (u := x) (v := u) (w := v) (p := μ)
      (R₁ := R) (R₂ := S) (outer := outer) (mid := mid)
      (UR := UR) (US := US) (TR := TR) (TS := TS)
      a b (P (outer a) (mid b)) (Q (outer a) (mid b))
      hO1 hL.1 hL.2.1 hL.2.2.1 hTo0 label phase fw edge hμ inner
      hc localD pq.1 pq.2 hR hS labR labS diagR diagS
  -- The old overlap itself contains the required ray. No additional
  -- quantization is needed for a leg already in its original labels.
  have old := hO1.1.2.1 i₀ (L.srcRef (outer a))
  have idEdge := (returns (E := ℂ)).1 univ Y₀ isOpen_univ old.1 old.2.1
  exact ⟨label,hOne,atEdge idEdge 0 (mem_univ _) hOne,atEdge⟩

/-- Read the fixed leg and its literal reversal with the original
endpoint atlases. The same argument applies to each orientation. -/
theorem S_9_12_realized_leg_at_v1_v1
    (windows : T_9_12_actual_leg_windows_v1)
    (transfer : T_9_12_actual_leg_transfer_v1)
    (returns : T_9_12_pointed_return_windows_v1)
    (legs : T_j_6e_h2a2_fixed_mark_leg_v1) : T_9_12_realized_leg_at_v1 := by
  intro Lam ι κ α₀ β₀ _ _ O1 O2 h g oldS oldT L hO1 hO2 hL
  exact ⟨directedLegAt windows transfer returns L hO1 hO2 hL,
    directedLegAt windows transfer returns L.symm hO2 hO1
      (legs.2 Lam O1 O2 h g oldS oldT L hL)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
