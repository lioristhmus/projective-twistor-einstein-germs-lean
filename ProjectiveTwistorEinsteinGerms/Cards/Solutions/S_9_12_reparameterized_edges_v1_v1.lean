module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reparameterized_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

-- On each requested open B, send the input along the inverse coordinate
-- change, use the given operator on the full image of B, and pull back.
private theorem packForward (pull : T_9_12_coordinate_to_family_transport_v1)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) (Δ : Set E) (Ω : Set F) (S U : Set F1PhasePt)
    (Φ : F → F1PhasePt → F1PhasePt) (A : F → F1ZSym → F1ZSym)
    (ho : IsOpen Δ) (hm : Δ ⊆ e ⁻¹' Ω) (H : h912ForwardEdgeV1 Ω S U Φ A) :
    h912ForwardEdgeV1 Δ S U (fun p => Φ (e p)) (fun p => A (e p)) := by
  refine ⟨ho, H.srcOpen, H.srcConic, H.tgtOpen, H.tgtConic, ?_,
    fun p hp => H.homog (e p) (hm hp), fun p hp => H.maps (e p) (hm hp),
    fun p hp => H.sheaf (e p) (hm hp), ?_⟩
  · exact H.cont.comp (f := fun x : E × F1PhasePt => (e x.1, x.2))
      ((e.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ h => ⟨hm h.1, h.2⟩)
  intro B X Y hB hb hX hc hx hY hd hy hMap m P hP
  have hopen : IsOpen (e '' B) := e.toHomeomorph.isOpenMap B hB
  have hsub : e '' B ⊆ Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact hm (hb hp)
  have hmaps : ∀ q ∈ e '' B, MapsTo (Φ q) Y X := by
    rintro _ ⟨p, hp, rfl⟩
    exact hMap p hp
  have hback : MapsTo e.symm (e '' B) B := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [e.symm_apply_apply]
  have hin := pull.1 e.symm (e '' B) B X m P hopen
    (fun q _ => (e.symm : F →L[ℂ] E).analyticAt q) hback hP
  have hout := H.transport (e '' B) X Y hopen hsub hX hc hx hY hd hy hmaps
    m (fun q => P (e.symm q)) hin
  simpa only [e.symm_apply_apply] using pull.1 e B (e '' B) Y m
    (fun q => A q (P (e.symm q))) hB (fun p _ => (e : E →L[ℂ] F).analyticAt p)
    (fun p hp => ⟨p, hp, rfl⟩) hout

-- Once the two transports are known, no changes of the cancellation
-- domains or choices of a new inverse are needed.
private theorem packInverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (π : E → F) {Δ : Set E} {Ω : Set F} {S U V W : Set F1PhasePt}
    {Φ Ψ : F → F1PhasePt → F1PhasePt} {A R : F → F1ZSym → F1ZSym}
    (hm : Δ ⊆ π ⁻¹' Ω) (H : h912InverseEdgeV1 Ω S U V W Φ Ψ A R)
    (hf : h912ForwardEdgeV1 Δ S U (fun p => Φ (π p)) (fun p => A (π p)))
    (hr : h912ForwardEdgeV1 Δ U V (fun p => Ψ (π p)) (fun p => R (π p))) :
    h912InverseEdgeV1 Δ S U V W (fun p => Φ (π p)) (fun p => Ψ (π p))
      (fun p => A (π p)) (fun p => R (π p)) :=
  ⟨hf, hr, H.revSub, H.innerOpen, H.innerConic, H.innerSub,
    fun p hp => H.innerMaps (π p) (hm hp), fun p hp => H.left (π p) (hm hp),
    fun p hp => H.cancelSrc (π p) (hm hp), fun p hp => H.cancelTgt (π p) (hm hp)⟩

theorem S_9_12_reparameterized_edges_v1_v1 (pull : T_9_12_coordinate_to_family_transport_v1) :
    T_9_12_reparameterized_edges_v1 := by
  refine ⟨@packForward pull, ?_, ?_⟩
  · intro E F _ _ _ _ e Δ Ω S U V W Φ Ψ A R ho hm H
    exact packInverse e hm H (packForward pull e Δ Ω S U Φ A ho hm H.fwd)
      (packForward pull e Δ Ω U V Ψ R ho hm H.rev)
  · intro k ℓ π Δ Ω S U V W Φ Ψ Φ' Ψ' c d A R f g ho hπ hm hS hU hc hd H
    exact packInverse π hm H
      (pull.2.2 Ω S U Φ Φ' c A π Δ hS hU hc H.fwd ho hπ hm)
      (pull.2.2 Ω U V Ψ Ψ' d R π Δ hU (H.revSub.trans hS) hd H.rev ho hπ hm)

end ProjectiveTwistorEinsteinGerms.Cards
end
