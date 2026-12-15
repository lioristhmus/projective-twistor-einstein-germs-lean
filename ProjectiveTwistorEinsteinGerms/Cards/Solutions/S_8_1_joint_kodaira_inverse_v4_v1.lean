module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_joint_kodaira_inverse_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_analytic_linear_observation_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {k : ℕ}
private abbrev J := FixedTangent.Index
private abbrev Kod (s : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) (v : MPt) :=
  skyKod (r4Phi s) (r4Alpha s) (r4Q s) x v a b z i

private def K (s : RayTuple ι) (x : MPt) (a b : Bool) (z : R4Z) (i : ι) : MPt →L[ℂ] ℂ :=
  (r4Alpha s i (r4Coord s x a b z i)).comp
    (fderiv ℂ (fun y : MPt => r4Coord s y a b z i) x)

private theorem linearSum (B : MPt →L[ℂ] ℂ) (v : MPt) :
    (∑ j, B (Pi.single j 1) * v j) = B v := by
  have e : ∑ j, v j • Pi.single j (1 : ℂ) = v := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = B (∑ j, v j • Pi.single j (1 : ℂ)) := by
        simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg B e

private def flag (n : SpinIndex) := decide (n = 1)
private theorem corner (d : J) (v : MPt) :
    (∑ p, nullDir (flag d.1,flag d.2) 0 p * v p) = v d := by
  have ef (s : SpinIndex) : p1Hat (flag s) = s := by fin_cases s <;> rfl
  have nd (p : J) : nullDir (flag d.1,flag d.2) 0 p = if p = d then 1 else 0 := by
    simp only [nullDir,p1Spinor,ef,Prod.fst_zero,Prod.snd_zero,Prod.ext_iff]
    split_ifs <;> simp_all
  simp [nd]

private theorem diagonal (v : MPt) :
    (∑ p, nullDir (false,false) (1,1) p * v p) = ∑ p, v p := by
  simp [nullDir,p1Spinor]

private abbrev AtSky (s : RayTuple ι) (x : MPt) :=
  IsSkyAt (r4O s) (r4Phi s) (r4Alpha s) (r4C s) (r4Q s) x

private theorem nearSky {s : RayTuple ι} {l : ℂ} (h : IsRayObjectT l s) :
    ∀ᶠ x in 𝓝 (0 : MPt), AtSky s x ∧ ∀ a b z, ∃ i, r4Sees s x a b z i := by
  rcases s with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  obtain ⟨W,hW,w⟩ := h.1.1.2.2.1
  filter_upwards [hW,h.1.1.2.2.2] with x hx sk
  refine ⟨sk,?_⟩
  intro a b z
  obtain ⟨i,hi,_⟩ := w a b (x,z) ⟨hx,mem_univ _⟩
  exact ⟨i,hi.self_of_nhds⟩

private def row (s : RayTuple ι) (x : MPt) (i : J → ι) (i₀ : ι)
    (m d : J) : MPt →L[ℂ] ℂ :=
  if d = m then K s x false false (1,1) i₀
  else K s x (flag d.1) (flag d.2) 0 (i d)

private theorem recoverRows (seg : T_4_3_sky_segre_frame)
    (s : RayTuple ι) (x : MPt) (i : J → ι) (i₀ : ι)
    (sk : AtSky s x)
    (hi : ∀ d : J, r4Sees s x (flag d.1) (flag d.2) 0 (i d))
    (hi₀ : r4Sees s x false false (1,1) i₀) :
    (∀ m v, (∀ d, row s x i i₀ m d v = 0) → v = 0) ∧
    ∃ R : J → MPt, (∀ m d, row s x i i₀ m d (R m) = if d = m then 1 else 0) ∧
      ∀ a b z j, r4Sees s x a b z j → ∃ c : ℂ, c ≠ 0 ∧
        ∀ m, Kod s x a b z j (R m) = c * nullDir (a,b) z m := by
  obtain ⟨L,t,_,nt,eq⟩ := seg ι _ _ _ _ _ x sk
  let r := t false false (1,1) i₀
  have nr : r ≠ 0 := nt _ _ _ _ hi₀
  have e (m d : J) (v : MPt) :
      row s x i i₀ m d (L v) =
        if d = m then r * ∑ p, v p else t (flag d.1) (flag d.2) 0 (i d) * v d := by
    unfold row
    split
    · exact (eq v _ _ _ _ hi₀).trans (congrArg (r * ·) (diagonal v))
    · exact (eq v _ _ _ _ (hi d)).trans (congrArg (_ * ·) (corner d v))
  constructor
  · intro m w h
    obtain ⟨v,rfl⟩ := L.surjective w
    have off (d) (hd : d ≠ m) : v d = 0 := by
      have h' := h d
      rw [e,ite_eq_right hd] at h'
      exact (mul_eq_zero.mp h').resolve_left (nt _ _ _ _ (hi d))
    have hm := h m
    rw [e,ite_eq_left rfl,Finset.sum_eq_single m (fun d _ hd => off d hd)
      (by simp)] at hm
    have hv : v = 0 := by
      funext d
      by_cases hd : d = m
      · subst d
        exact (mul_eq_zero.mp hm).resolve_left nr
      exact off d hd
    rw [hv,map_zero]
  · refine ⟨fun m => L (Pi.single m r⁻¹),?_,?_⟩
    · intro m d
      rw [e]
      split
      · simp [Pi.single_apply,nr]
      · rename_i hd
        simp [hd]
    · intro a b z j hj
      refine ⟨t a b z j * r⁻¹,mul_ne_zero (nt _ _ _ _ hj) (inv_ne_zero nr),?_⟩
      intro m
      refine (eq (Pi.single m r⁻¹) a b z j hj).trans ?_
      simp [Pi.single_apply,mul_comm,mul_assoc]

private theorem osa {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (os : T_holo_osgood)
    {f : P → ℂ} {p : P} (h : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) :
    AnalyticAt ℂ f p := by
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  exact os _ U f ho (fun y hy => (hU hy : DifferentiableAt ℂ f y).differentiableWithinAt) p hx

private theorem kodreg (os : T_holo_osgood) (S : GenerationParam k → RayTuple ι)
    (a b : Bool) (i : ι) (p : GenerationParam k) (z : R4Z)
    (h : AnalyticAt ℂ (r4Chart S a b i) ((p,0),z))
    (ha : AnalyticAt ℂ (fun w : R4Base k × R4Z =>
       r4Alpha (S w.1.1) i (r4Chart S a b i w)) ((p,0),z)) (v : MPt) :
    AnalyticAt ℂ (fun w : R4Base k × R4Z => K (S w.1.1) w.1.2 a b w.2 i v) ((p,0),z) := by
  let I : MPt →L[ℂ] R4Base k × R4Z :=
    ((ContinuousLinearMap.inr ℂ (GenerationParam k) MPt).prod 0)
  have form : ∀ᶠ w in 𝓝 ((p,(0 : MPt)),z),
      K (S w.1.1) w.1.2 a b w.2 i v =
        r4Alpha (S w.1.1) i (r4Chart S a b i w) (fderiv ℂ (r4Chart S a b i) w (I v)) := by
    filter_upwards [h.eventually_analyticAt] with w hw
    have inc : HasFDerivAt (fun x : MPt => ((w.1.1,x),w.2)) I w.1.2 :=
      (hasFDerivAt_prodMk_right w.1.1 w.1.2).prodMk (hasFDerivAt_const w.2 _)
    have eq : fderiv ℂ (fun x => r4Coord (S w.1.1) x a b w.2 i) w.1.2 =
        (fderiv ℂ (r4Chart S a b i) w).comp I :=
      (HasFDerivAt.comp (g := r4Chart S a b i) (g' := fderiv ℂ (r4Chart S a b i) w)
        (f := fun x : MPt => ((w.1.1,x),w.2)) w.1.2 hw.differentiableAt.hasFDerivAt inc).fderiv
    simp only [K,eq,ContinuousLinearMap.comp_apply]
  apply osa os
  filter_upwards [ha.eventually_analyticAt,h.fderiv.eventually_analyticAt,
    form.eventually_nhds] with w hw hd he
  exact (hw.differentiableAt.clm_apply
    (hd.differentiableAt.clm_apply (differentiableAt_const (I v)))).congr_of_eventuallyEq he

theorem S_8_1_joint_kodaira_inverse_v4_v1
    (seg : T_4_3_sky_segre_frame) (lin : T_4_3_analytic_linear_observation_v4)
    (os : T_holo_osgood) : T_8_1_joint_kodaira_inverse_v4 := by
  intro ι k Ω L S h p hp ha
  let o : R4Base k := (p,0)
  have ko (a b z i) (hi : r4Sees (S p) 0 a b z i) :=
    kodreg os S a b i p z (((h.2.2.2 p hp).2 a b z i hi).2.1) (ha a b z i hi)
  refine ⟨fun a b z i hi j => ko _ _ _ _ hi (Pi.single j 1),?_⟩
  obtain ⟨sk,charts⟩ := (nearSky (h.2.2.1 p hp)).self_of_nhds
  choose i hi using fun d : J => charts (flag d.1) (flag d.2) 0
  obtain ⟨i₀,hi₀⟩ := charts false false (1,1)
  let A (m d : J) (t : R4Base k) := row (S t.1) t.2 i i₀ m d
  let b (m d : J) (_ : R4Base k) : ℂ := if d = m then 1 else 0
  have chooseR (m : J) : ∃ R : R4Base k → MPt, AnalyticAt ℂ R o ∧
      ∀ᶠ t in 𝓝 o, ∀ v, (∀ d, A m d t v = b m d t) → R t = v := by
    apply lin (ι := J) (J := J) o (fun d t j => A m d t (Pi.single j 1)) (b m)
      (fun t v => ∀ d, A m d t v = b m d t)
    · intro d j
      by_cases hd : d = m
      · simp only [A,row,ite_eq_left hd]
        exact (ko _ _ _ _ hi₀ (Pi.single j 1)).comp_of_eq
          (show AnalyticAt ℂ (fun t : R4Base k => (t,((1,1) : R4Z))) o from
            analyticAt_id.prod analyticAt_const) rfl
      · simp only [A,row,ite_eq_right hd]
        exact (ko _ _ _ _ (hi d) (Pi.single j 1)).comp_of_eq
          (show AnalyticAt ℂ (fun t : R4Base k => (t,(0 : R4Z))) o from
            analyticAt_id.prod analyticAt_const) rfl
    · exact fun _ => analyticAt_const
    · intro d
      filter_upwards with t v hv
      exact (linearSum _ _).trans (hv d)
    · intro v hv
      exact (recoverRows seg _ _ i i₀ sk hi hi₀).1 m v fun d =>
        (linearSum (A m d o) v).symm.trans (hv d)
  choose R hR using chooseR
  refine ⟨fun t m => R m t,analyticAt_pi_iff.mpr (fun j => (hR j).1),?_⟩
  have vis (a b z i) (hi : r4Sees (S p) 0 a b z i) :
      ∀ᶠ t in 𝓝 o, r4Sees (S t.1) t.2 a b z i := by
    have ct : Tendsto (fun t : R4Base k => (t,z)) (𝓝 o) (𝓝 (o,z)) :=
      continuousAt_id.prodMk continuousAt_const
    exact ct.eventually (((h.2.2.2 p hp).2 a b z i hi).1)
  have hr := (eventually_all.mpr (fun j => (hR j).2)).and
    ((eventually_all.mpr (fun d => vis _ _ _ _ (hi d))).and (vis _ _ _ _ hi₀))
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp hr
  filter_upwards [hu,h.1.mem_nhds hp] with q hq ho
  filter_upwards [hv,nearSky (h.2.2.1 q ho)] with x hx sky
  obtain ⟨huv,hiv,hi₀v⟩ := sub (show (q,x) ∈ U ×ˢ V from ⟨hq,hx⟩)
  obtain ⟨B,hB,hK⟩ := (recoverRows seg _ _ i i₀ sky.1 hiv hi₀v).2
  intro a b z j hj
  obtain ⟨c,hc,he⟩ := hK _ _ _ _ hj
  refine ⟨c,hc,?_⟩
  intro m
  change Kod (S q) x a b z j (R m (q,x)) = _
  rw [huv m (B m) (hB m)]
  exact he m

end ProjectiveTwistorEinsteinGerms.Cards
