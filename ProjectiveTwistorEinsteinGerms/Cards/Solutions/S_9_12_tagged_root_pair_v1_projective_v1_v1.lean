module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_tagged_root_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_module_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pulled_original_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_return_windows_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem tagCone {q : H3ModQ} {W : Set H3ModQ} (hq : q ∈ W) {t : ℂ}
    (ht : t ≠ 0) : ((q 0,q 1),t) ∈ h1SymbolCone W := by
  have he : (![q 0,q 1] : H3ModQ) = q := by
    funext l
    fin_cases l <;> rfl
  exact ⟨by change (![q 0,q 1] : H3ModQ) ∈ W; rwa [he],ht⟩

private theorem tagProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext l
  fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

-- Work on the actual module overlap. The angular change preserves the
-- projective point, while the contact lift changes the momentum scale.
private theorem tagPhase {ι : Type} {Λ : ℂ} {Q : IndependentOperatorTuple ι}
    {x : MPt} {i j : ι} {σ τ : P1P1Chart} {q : H3ModQ} {t : ℂ}
    (obj : IsIndependentOperatorObjectV2 Λ Q)
    (sky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x)
    (mi : Q.modPatch i = σ) (mj : Q.modPatch j = τ)
    (ht : t ≠ 0) (hov : ((q 0,q 1),t) ∈ opModDomOv Q x i j)
    (hj : AtlasInChart Q.OY (Q.Q x τ.1 τ.2
      (h912OldAngleV1 σ τ q 0,h912OldAngleV1 σ τ q 1)) j) :
    let χ := h912OldAngleV1 σ τ
    let u := Q.Q x σ.1 σ.2 (q 0,q 1)
    let v := Q.Q x τ.1 τ.2 (χ q 0,χ q 1)
    let y := atlasCoord Q.phiY u i
    let z := atlasCoord Q.phiY v j
    let r := (Q.cY i j y)⁻¹ * t
    AtlasInChart Q.OY u i ∧ AtlasInChart Q.OY u j ∧ AtlasSame Q.OY Q.phiY u v ∧
    Q.phiY i j y = z ∧ r ≠ 0 ∧
    f1ContactSymplect (Q.phiY i j) (Q.cY i j) (f1ContactToPhase y t) =
      f1ContactToPhase z r := by
  subst σ τ
  intro χ u v y z r
  let σ := Q.modPatch i
  let τ := Q.modPatch j
  have h0 : σ.1 ≠ τ.1 → q 0 ≠ 0 := hov.2.1
  have h1 : σ.2 ≠ τ.2 → q 1 ≠ 0 := hov.2.2.1
  have hSame : P1P1Same σ.1 σ.2 (q 0,q 1) τ.1 τ.2 (p1p1Coord σ τ (q 0,q 1)) := by
    constructor
    · by_cases h : σ.1 = τ.1
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h,h0 h,by simp [p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : σ.2 = τ.2
      · exact Or.inl ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h,h1 h,by simp [p1p1Coord, p1FactorCoord, h]⟩
  have he : AtlasSame Q.OY Q.phiY u v := sky.1 _ _ _ _ _ _ hSame
  have hi : AtlasInChart Q.OY u i := hov.2.2.2.1
  have hu : AtlasInChart Q.OY u j := hov.2.2.2.2.1
  have hat : IsHoloAtlas 5 Q.UY Q.OY Q.phiY := obj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hy : y ∈ Q.OY i j := by
    have hin : y ∈ Q.OY i u.1 := hat.2.2.2.2.1 u.1 i hi
    exact (hat.2.2.2.2.2.2.1 i u.1 j y hin
      (by change Q.phiY i u.1 (Q.phiY u.1 i u.2) ∈ Q.OY u.1 j; rw [hat.2.2.2.2.2.1 u.1 i _ hi]; exact hu)).1
  have hcoord : Q.phiY i j y = z := by
    have h₁ := (hat.2.2.2.2.2.2.1 u.1 i j _ hi hy).2
    have h₂ := (hat.2.2.2.2.2.2.1 u.1 v.1 j _ he.1 (by rw [he.2]; exact hj)).2
    rw [he.2] at h₂
    exact h₁.trans h₂.symm
  have hphase : f1ContactSymplect (Q.phiY i j) (Q.cY i j) (f1ContactToPhase y t) =
      f1ContactToPhase z r := by
    rw [f1ContactSymplect, tagProject _ ht]
    exact congrArg (fun w => f1ContactToPhase w r) hcoord
  have hop : f1ContactToPhase y t ∈ Q.OOp i j := hov.2.2.2.2.2.1
  have hjop := (obj.2.2.2.2.2.1 i j).2 hop
  rw [hphase] at hjop
  exact ⟨hi,hu,he,hcoord,(obj.2.2.2.2.1 j).1 ((obj.1.2.1 j i).2.2 hjop),hphase⟩

/-- Use the tag of the original module pair, then the actual old edge
and its chosen local inverse. Put identities at the two ends when
comparing a second quantization over that same classical map. -/
theorem S_9_12_tagged_root_pair_v1_projective_v1_v1
    (pairs : T_9_12_actual_module_pair_v1_projective_v1)
    (edge : T_9_12_pulled_original_edge_v1_projective_v1)
    (win : T_9_12_pointed_return_windows_v1) :
    T_9_12_tagged_root_pair_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c d s₀ q₀ Q i j σ τ χ Φ φ
    hc hd h0 h1 Ω₀ hΩ₀ W₀ hW₀ Z₀ hZ₀
  obtain ⟨b,Ω,W,Z,H,hsΩ,hΩ,hqW,hW,hZq,hZ,han,_,hm,_,hinv,_⟩ :=
    pairs F c d s₀ q₀ hc hd h0 h1 Ω₀ hΩ₀ W₀ hW₀ Z₀ hZ₀
  refine ⟨b,Ω,W,Z,H,hsΩ,hΩ,hqW,hW,hZq,hZ,han,hm,hinv,?_⟩
  intro s hs q hq t ht p R' u v y z r x x'
  have hp : p ∈ F.param := (F.skyParent_subset (H.sky hs)).2.1
  have obj := F.base.fibre p (F.param_subset hp)
  have mi : R'.modPatch i = σ := H.patch_i s hs
  have mj : R'.modPatch j = τ := H.patch_j s hs
  have hi : x ∈ (F.base.opParent b).U_i := by
    have he : f1ContactToPhase (atlasCoord R'.phiY
        (R'.Q s.2 (R'.modPatch i).1 (R'.modPatch i).2 (q 0,q 1)) i) t ∈
        (F.base.opParent b).U_i :=
      ((H.lift_i s hs).2.2.2.2.2.2 _ (tagCone hq ht)).2
    rw [mi] at he
    exact he
  have hj (a : ℂ) (ha : a ≠ 0) : AtlasInChart R'.OY v j ∧
      f1ContactToPhase z a ∈ (F.base.opParent b).U_j := by
    have he : let w := R'.Q s.2 (R'.modPatch j).1 (R'.modPatch j).2 (χ q 0,χ q 1)
              AtlasInChart R'.OY w j ∧
                f1ContactToPhase (atlasCoord R'.phiY w j) a ∈ (F.base.opParent b).U_j :=
      (H.lift_j s hs).2.2.2.2.2.2 _ (tagCone (hm hq) ha)
    rw [mj] at he
    exact he
  have hov := (H.forward s hs).2.2.2.2.2.1 (tagCone hq ht)
  obtain ⟨hui,huj,hsame,hcoord,hr,he⟩ := tagPhase (q := q) obj
    (F.sky_at s (H.sky hs)) mi mj ht hov (hj t ht).1
  refine ⟨hp,H.old_param s hs,hui,huj,hsame,hcoord,hr,he,hi,(hj r hr).2,?_⟩
  obtain ⟨B,S,T,N,I,ψ,ho,hpB,hBF,hx,hact,hE,_⟩ :=
    (edge F).2 i j p x hp ⟨b,H.label_i,H.label_j,H.old_param s hs,hi⟩
  have heq : Φ i j p x = x' := he
  have hnext : x' ∈ N := heq ▸ hE.innerMaps p hpB hx
  refine ⟨B,S,T,N,I,ψ,ho,hpB,hBF,hx,hnext,hact,hE,?_⟩
  intro A hA
  have sec : I ⊆ f1ConicSector := hE.innerSub.trans
    ((hact p hpB).2.1.trans (((obj.1.2.1 i j).2.2).trans (obj.2.2.2.2.1 i).1))
  let P := H1PassiveParameterV1 k
  have hi' := (win (E := P)).1 B T ho hE.fwd.tgtOpen hE.fwd.tgtConic
  have hj' := (win (E := P)).1 B S ho hE.fwd.srcOpen hE.fwd.srcConic
  obtain ⟨Γ,G,oΓ,hpΓ,hΓ,oG,cG,hxG,hG,_,windows⟩ :=
    (win (E := P)).2 hA hi'.fwd hj' hE I hE.innerOpen hE.innerConic sec
      (fun _ _ _ _ => rfl) p hpB x hx (hE.innerSub hx) (hE.innerSub hx) hx
        (hE.revSub (hE.innerMaps p hpB hx))
  exact ⟨Γ,G,oΓ,hpΓ,hΓ,oG,cG,hxG,hG,windows⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
