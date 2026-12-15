module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_identity_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_4_optical_point_pencil_and_affine_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem actualAxes {ι : Type} {Λ : ℂ} {S : RayTuple ι} {V R}
    (hs : IsRayObjectT Λ S) (hv : IsContactDualTranslation S V R)
    (i : ι) (y : R4Y) (hy : y ∈ V i) :
    R i y ≠ 0 ∧ ∀ c b : ℂ,
      bundleForm (r4H S i y) (r4I S i y) (b • r4Y S i y + c • R i y) = b := by
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Y,T⟩
  obtain ⟨r,_,hr⟩ := hv.2.1
  have hu := (hv.1.1 i).2 hy
  have hn : R i y ≠ 0 := by
    rw [(hr i y hy).2]
    exact smul_ne_zero (hr i y hy).1 (hs.1.2.2.2.2.1.2.1 i y hu)
  obtain ⟨_,_,_,hY,hT⟩ := hs.1.2.2.2.2.2.2.1 i y hu
  refine ⟨hn,?_⟩
  intro a b
  change bundleForm (H i y) (I i y) (b • Y i y + a • R i y) = b
  unfold bundleForm at hY hT ⊢
  rw [(hr i y hy).2,Matrix.mulVec_add,dotProduct_add,smul_smul,
    Matrix.mulVec_smul,Matrix.mulVec_smul,dotProduct_smul,dotProduct_smul,hY,hT]
  simp

private theorem tractorAxes (Λ : ℂ) (m : Matrix Index Index ℂ) (k : Point) (hk : k ≠ 0) :
    trTheta k ≠ 0 ∧ ∀ c b : ℂ, trFormAt m (trI Λ) (b • trX + c • trTheta k) = b := by
  have mu (a : ℂ) (v : Point) (b : ℂ) : trMu (trVec a v b) = v := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨fun h => hk ((mu 0 k 0).symm.trans (congrArg trMu h)),?_⟩
  intro c b
  have h : trMu (trI Λ) = 0 := mu 1 0 _
  rw [trFormAt,h]
  simp [metricPair,trI,trX,trTheta,trVec]

/-- The moving frame has coordinates (b,c−tb). Recover b from the
distinguished functional, then c by the nonzero second generator. -/
private theorem parallelAxes (Y W : R4V) (H : R4V → ℂ) (t : ℂ)
    (hW : W ≠ 0) (hH : ∀ c b : ℂ, H (b • Y + c • W) = b) :
    ∃ e : R4Z ≃ₗ[ℂ] Submodule.span ℂ ({Y,W} : Set R4V),
      ∀ c b : ℂ, (e (c,b)).val = b • Y + (c-t*b) • W := by
  let L : R4Z →ₗ[ℂ] Submodule.span ℂ ({Y,W} : Set R4V) :=
    { toFun := fun z => ⟨z.2 • Y + (z.1-t*z.2) • W,
        Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩⟩
      map_add' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        apply Subtype.ext
        change (b+d) • Y + (a+c-t*(b+d)) • W =
          b • Y + (a-t*b) • W + (d • Y + (c-t*d) • W)
        rw [show a+c-t*(b+d) = a-t*b+(c-t*d) by ring,add_smul,add_smul,add_add_add_comm]
      map_smul' := by
        rintro r ⟨a,b⟩
        apply Subtype.ext
        change (r*b) • Y + (r*a-t*(r*b)) • W = r • (b • Y + (a-t*b) • W)
        rw [smul_add,smul_smul,smul_smul,show r*a-t*(r*b) = r*(a-t*b) by ring] }
  have hi : Function.Injective L := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have he : b • Y + (a-t*b) • W = d • Y + (c-t*d) • W := congrArg Subtype.val h
    have hb : b = d := (hH _ _).symm.trans ((congrArg H he).trans (hH _ _))
    subst d
    have ha : a - t*b = c - t*b := smul_left_injective ℂ hW (add_left_cancel he)
    have heq : a = c := by simpa using congrArg (fun z => z + t*b) ha
    exact Prod.ext heq rfl
  have ho : Function.Surjective L := by
    rintro ⟨v,hv⟩
    obtain ⟨b,a,rfl⟩ := Submodule.mem_span_pair.mp hv
    refine ⟨(a+t*b,b),Subtype.ext ?_⟩
    change b • Y + (a+t*b-t*b) • W = b • Y + a • W
    rw [add_sub_cancel_right]
  exact ⟨LinearEquiv.ofBijective L ⟨hi,ho⟩,fun _ _ => rfl⟩

private theorem readCauchy (p q b c t : ℂ) :
    let l := opticalCauchyJet (fun u => p + q*u) t
    b*l 0 + (c-t*b)*l 1 = p*b + q*c := by
  have hd : deriv (fun u : ℂ => p + q*u) t = q := by
    simp
  change b * (p + q*t) + (c-t*b)*deriv (fun u : ℂ => p+q*u) t = p*b+q*c
  rw [hd]
  ring

private theorem evalIdentity (Y W : R4V) (σ τ : ℂ) (hσ : σ ≠ 0) :
    σ⁻¹ • (σ • Y + (σ * τ) • W) = Y + τ • W := by
  rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ hσ,inv_mul_cancel_left₀ hσ,one_smul]

private theorem evalCoeffs (s z : ℂ → ℂ) (u t p q : ℂ)
    (hs : s u ≠ 0) (hz : z u = s u * t) :
    j4AffineEvalOnBasis s z u p q = p + q*t := by
  rw [j4AffineEvalOnBasis,hz,show p*s u+q*(s u*t) = s u*(p+q*t) by ring,inv_mul_cancel_left₀ hs]

private theorem wedgeRule {K : Type} [CommRing K] (s c : Fin 2 → K)
    (hw : opticalJetWedge s c = 1) (p q ν : K) :
    ν * opticalJetWedge s (p • s + q • c) = ν*q := by
  have h : opticalJetWedge s (p • s + q • c) = q * opticalJetWedge s c := by
    simp only [opticalJetWedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [h,hw,mul_one]

private theorem wronskianGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (τ σ : E × ℂ → ℂ) (x : E × ℂ) (ha : AnalyticAt ℂ τ x) (hb : AnalyticAt ℂ σ x)
    (hr : ∀ᶠ w in 𝓝 x, σ w ^ 2 * opticalDtV6 τ w = 1) :
    let z := fun w => σ w * τ w
    ∀ᶠ w in 𝓝 x,
      opticalJetWedge ![σ w,opticalDtV6 σ w] ![z w,opticalDtV6 z w] = 1 := by
  intro z
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,hr] with w hτ hσ h
  have slice (f : E × ℂ → ℂ) (hf : AnalyticAt ℂ f w) :
      AnalyticAt ℂ (fun r => f (w.1,r)) w.2 :=
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hd : opticalDtV6 z w = opticalDtV6 σ w * τ w + σ w * opticalDtV6 τ w :=
    ((slice σ hσ).differentiableAt.hasDerivAt.mul
      (slice τ hτ).differentiableAt.hasDerivAt).deriv
  change σ w * opticalDtV6 z w - opticalDtV6 σ w * (σ w * τ w) = 1
  rw [hd,← h]
  ring

/-- Use the two coordinate isomorphisms on the short ray. In particular
the Cauchy restriction of the selected section is (1,0) in the chosen
metric. In any other optical frame divide its evaluation by its own
density before comparing. Apply Taylor truncation after evaluating
the very same functions, including the translation on each leg. -/
theorem S_j_4_optical_identity_v6_v1 (j4 : T_j_4_optical_point_pencil_and_affine_slice_v1)
    (jet : T_6_jet_trunc_ring_hom) (germ : T_6_3_jet_trunc_congr_germ) :
    T_j_4_optical_identity_v6 := by
  unfold T_j_4_optical_identity_v6
  intro ι Λ S V R i y hs hv hy Y W A H P
  obtain ⟨hw,hH⟩ := actualAxes hs hv i y hy
  refine ⟨hH,?_,?_⟩
  · intro g η D op conn reg Z par
    have dA (t : ℂ) : HasDerivAt (fun u => A u 1) W t := by
      simpa [A] using (((hasDerivAt_id t).smul_const W).const_add Y)
    refine ⟨fun t _ => dA t,?_,?_⟩
    · intro j t₀ ht₀ h₀ dj t ht
      exact op.eqOn_of_deriv_eq conn
        (fun u hu => (dj u hu).differentiableAt.differentiableWithinAt)
        (fun u _ => (dA u).differentiableAt.differentiableWithinAt)
        (fun u hu => (dj u hu).deriv.trans (dA u).deriv.symm) ht₀ h₀ ht
    intro t ht k I
    obtain ⟨ne,hI⟩ := tractorAxes Λ (g (η t)) k (reg t ht)
    obtain ⟨p,hp⟩ := parallelAxes trX (trTheta k) I t ne hI
    obtain ⟨q,hq⟩ := parallelAxes Y W H 0 hw hH
    let e : j4OpticalPlane k ≃ₗ[ℂ] P := p.symm.trans q
    have he (c b : ℂ) : (e (p (c,b))).val = A c b := by
      change (q (p.symm (p (c,b)))).val = A c b
      rw [p.symm_apply_apply,hq,zero_mul,sub_zero]
    refine ⟨e,?_⟩
    intro sends
    have graph (c b : ℂ) : sends (Z c b t) (A c b) :=
      ⟨p (c,b),hp c b,he c b⟩
    have eval : sends (j4EvalSlicePt 1) (A t 1) := by
      have h : Z t 1 t = j4EvalSlicePt 1 := by simp [Z,j4EvalSlicePt]
      rw [← h]
      exact graph t 1
    have move (ν : ℂ) : sends (ν • trTheta k) (ν • W) := by
      have u : Z ν 0 t = ν • trTheta k := by simp [Z,k]
      have v : A ν 0 = ν • W := by simp [A]
      rw [← u,← v]
      exact graph ν 0
    refine ⟨fun c b => ⟨par c b t ht,graph c b,hI _ _,fun r s => readCauchy r s b c t⟩,
      ?_,?_,eval,by simpa only [one_smul] using move 1,?_,?_⟩
    · intro v
      have idI : I v.val = H (e v).val := by
        obtain ⟨⟨c,b⟩,rfl⟩ := p.surjective v
        rw [hp,he]
        exact (hI _ _).trans (hH _ _).symm
      exact ⟨idI,fun h => idI.symm.trans h.2,fun h => ⟨v.property,idI.trans h⟩⟩
    · have hX : I trX = 1 := by simpa using hI 0 1
      have hk : I (trTheta k) = 0 := by simpa using hI 1 0
      rw [hX,hk]
      simp [opticalCauchyJet]
    · intro J Y' W' d u B act
      refine ⟨fun c b => ⟨p (c,b),hp c b,?_⟩,?_,?_⟩
      · rw [he]
        exact act c b
      · simpa only [mul_one] using act t 1
      · simpa [A,B] using act 1 0
    intro E _ _ τ σ x hfr hx s z C B
    obtain ⟨_,_,_,_,nz,_,_,wr,_⟩ := hfr
    have hz : z x.2 = σ x * t := congrArg (σ x * ·) hx
    refine ⟨?_,?_,fun a b => evalCoeffs s z x.2 t a b nz hz,?_⟩
    · have h : Z (z x.2) (σ x) t = σ x • trX := by
        rw [hz]
        simp [Z,mul_comm t]
      rw [← h]
      exact graph _ _
    · have h : (σ x)⁻¹ • A (z x.2) (s x.2) = A t 1 := by
        rw [hz]
        exact (evalIdentity Y W (σ x) t nz).trans (by simp [A])
      rw [h]
      exact eval
    intro ν
    have wedge : opticalJetWedge C B = 1 := wr
    obtain ⟨h0,h1,_⟩ := j4.2.2.2.2.2.1 ν C B wedge
    rw [h0,h1]
    have eq : A ν 0 = ν • W := by simp [A]
    rw [eq]
    exact ⟨move ν,rfl⟩
  intro E _ _ τ σ x fr z f g N a ha hx j s c F
  obtain ⟨hτ,hσ,hz,_,nz,_,hr,_,_,_,_,_,_,fin⟩ := fr
  obtain ⟨un,_,ew,ez,_⟩ := (fin N).2.2 a ha hx
  have hwedge : opticalJetWedge s c = 1 := ew
  have ta : Tendsto a (𝓝 0) (𝓝 x) := hx ▸ ha.continuousAt.tendsto
  have hta := hτ.comp_of_eq ha hx
  have hsa := hσ.comp_of_eq ha hx
  have hza := hz.comp_of_eq ha hx
  have hconst (k : ℂ) : jetTrunc N (fun _ => k) = F k := (jet N _ _ hta hsa).2.2 k
  have hwg := ta.eventually (wronskianGerm τ σ x hτ hσ hr)
  have hwν (ν : E × ℂ → ℂ) : ∀ᶠ r in 𝓝 (0 : ℂ),
      j4WronskianTrans (ν (a r)) (f (a r)) (g (a r)) = ν (a r) := by
    filter_upwards [hwg] with r hr'
    exact (j4.2.2.2.2.2.1 _ _ _ hr').2.1
  refine ⟨un,hwedge,?_,?_,?_,?_⟩
  · intro p q ν
    refine ⟨?_,wedgeRule s c hwedge p q ν⟩
    change p*j σ + q*j z = j σ * (p+q*j τ)
    rw [show j z = j σ*j τ from ez]
    ring
  · intro n
    have hY : AnalyticAt ℂ (fun _ : ℂ => Y n) 0 := analyticAt_const
    have hW : AnalyticAt ℂ (fun _ : ℂ => W n) 0 := analyticAt_const
    trans jetTrunc N (fun r => Y n + τ (a r)*W n)
    · apply germ
      filter_upwards [ta.eventually (hσ.continuousAt.eventually_ne nz)] with r hr'
      exact congrFun (evalIdentity Y W (σ (a r)) (τ (a r)) hr') n
    exact (jet N _ _ hY (hta.fun_mul hW)).1.trans
      (congrArg₂ (· + ·) (hconst _) ((jet N _ _ hta hW).2.1.trans
        (congrArg (j τ * ·) (hconst _))))
  · intro ν hν
    refine ⟨?_,?_⟩
    · rw [hwedge,mul_one]
      exact germ N (hwν ν)
    intro n
    have hW : AnalyticAt ℂ (fun _ : ℂ => W n) 0 := analyticAt_const
    trans jetTrunc N (fun r => ν (a r)*W n)
    · apply germ
      filter_upwards [hwg] with r hr'
      obtain ⟨h0,h1,_⟩ := j4.2.2.2.2.2.1 (ν (a r)) (f (a r)) (g (a r)) hr'
      simp only [Function.comp_apply,h0,h1,A,zero_smul,zero_add,Pi.smul_apply,smul_eq_mul]
    exact (jet N _ _ (hν.comp_of_eq ha hx) hW).2.1.trans (congrArg (j ν * ·) (hconst _))
  intro d u hd hu nd τ'
  have hda := hd.comp_of_eq ha hx
  have hua := hu.comp_of_eq ha hx
  have nda : (d ∘ a) 0 ≠ 0 := by simpa [hx] using nd
  have nsa : (σ ∘ a) 0 ≠ 0 := by simpa [hx] using nz
  have unD := (j4.2.2.2.2.2.2.2.2 N _ _ _ _ hsa hza hda hua nsa nda).2.1
  refine ⟨unD,?_⟩
  intro h hh
  have ai : AnalyticAt ℂ (fun r => (d (a r))⁻¹) 0 := hda.inv nda
  let z' := jetTrunc N (fun r => (d (a r))⁻¹)
  have prod : z' * j d = 1 := by
    refine (jet N _ _ ai hda).2.1.symm.trans ?_
    refine (germ N ?_).trans ((hconst 1).trans (map_one F))
    filter_upwards [hda.continuousAt.eventually_ne nda] with r nr
    exact inv_mul_cancel₀ nr
  have zi : z' = (↑h⁻¹ : Amplitude.JetAlgebra N) := by
    calc
      z' = z' * ((h : Amplitude.JetAlgebra N) * (↑h⁻¹ : Amplitude.JetAlgebra N)) := by
        rw [h.mul_inv,mul_one]
      _ = _ := by rw [hh,← mul_assoc,prod,one_mul]
  constructor
  · exact (jet N _ _ (ai.fun_mul hta) hua).1.trans
      (congrArg (· + j u) ((jet N _ _ ai hta).2.1.trans (congrArg (· * j τ) zi)))
  intro ν hν
  trans jetTrunc N (fun r => (d (a r))⁻¹ * ν (a r))
  · apply germ
    filter_upwards [hwν ν] with r hr'
    exact congrArg ((d (a r))⁻¹ * ·) hr'
  exact (jet N _ _ ai (hν.comp_of_eq ha hx)).2.1.trans (congrArg (· * j ν) zi)

end ProjectiveTwistorEinsteinGerms.Cards
end
