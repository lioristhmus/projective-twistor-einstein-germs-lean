module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_same_packet_admission_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_same_packet_quantization_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_given_quantized_cover_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_prescribed_cover_admission_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix


open Amplitude Metric

set_option maxHeartbeats 1500000

theorem S_h_1_same_packet_admission_v1_v1
    (packet : T_9_12_generated_same_packet_quantization_v1)
    (restrict : T_h_1_given_quantized_cover_v1)
    (admitCover : T_h_1_prescribed_cover_admission_v1) :
    T_h_1_same_packet_admission_v1 := by
  intro k P a u v B D ha hn hTc hsp Ω E M tube U A Φ Ψ H b φ G Assoc p t htp X
    C₀ hsub hφ hc ho hwin n ref C W skyFrame modPatch phiOp COp hu hov hpc hcc hfr hft
    r Y hC hd hw hwo hr hhol hsk hvis hstr
  obtain ⟨hamp,hpar,_,_,hquant⟩ := packet a u v B D ha hn hTc hsp
  obtain ⟨hq,htr,hiv⟩ := hquant (t,p) htp
  obtain ⟨_,_,hΩ,_,_,_,_,_,_,_,hid,hsh,_⟩ := hsp
  obtain ⟨_,_,_,_,_,_,_,_,hnor⟩ := hn
  have hgeom : IsStoredRayGeometry B.D (B.Y p t) X :=
    (hnor p (hΩ htp.2) t (hamp (t,p) htp)).2.2.2.2.1
  have he (i j) (q : F1PhasePt) (_ : q ∈ f1ConicSector)
      (h : f1PhaseToContact q ∈ C₀.O i j) :
      f1ContactSymplect (C₀.phi i j) (C₀.c i j) q = A i j p t q := by
    have hh := hgeom.2.2.2.2.2.2.2.2.2 i j _ (ho i j h)
    change _ = f1ContactSymplect (storedPoint (B.Y p t) i j) (B.Y p t (.multiplier i j false)) q
    rw [hφ,hc]
    unfold f1ContactSymplect
    rw [hh.1,hh.2.1]
  obtain ⟨h₂,h₃,h₄,hQ,hS,hT,hI⟩ :=
    restrict (t * a.label p) C₀ U D.O_par D.O D.O3 D.O4
      (fun i j => D.op i j (t,p)) (fun i j l => Assoc i j l 1 (t,p))
      (fun i j => A i j p t) (fun i _ h hh => ⟨h,hsub i hh⟩) he hwin
      hq hpar (fun i j => hsh i j (t,p) htp) htr hiv C ref hC hu hov hpc hcc
  have hid' (i) (z) : phiOp i i z = z := congrFun (hid (ref i) (t,p)) z
  obtain ⟨O,φ',st,hc',ho₂,ho₃,ho₄,hh⟩ :=
    admitCover (t * a.label p) n C modPatch W skyFrame phiOp COp hfr hft
      hQ hS hid' hT (fun a b => hI b a) r Y hC hd hw hwo hr hhol hsk hvis hstr
  exact ⟨O,φ',st,hc',fun i j => (ho₂ i j).trans (h₂ i j),
    fun i j l => (ho₃ i j l).trans (h₃ i j l),
    fun i j l m => (ho₄ i j l m).trans (h₄ i j l m),hh⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
