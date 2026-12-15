module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_adjoint_mixed_powers_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology BigOperators
open Filter

private abbrev AG (q : F1PhasePt) := D1AnalyticGerm q
private def yd (i : Fin 3) : F1PhasePt := (Pi.single i 1,0)
private def pd (i : Fin 3) : F1PhasePt := (0,Pi.single i 1)
private def dd (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) := fderiv ℂ f q v

private theorem anDir {q : F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f q) (v : F1PhasePt) : AnalyticAt ℂ (dd v f) q :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hf.fderiv

private theorem anMix {q : F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (h5AdjMix f) q := by
  have h (i : Fin 3) : AnalyticAt ℂ (dd (yd i) (dd (pd i) f)) q :=
    anDir (anDir hf (pd i)) (yd i)
  unfold h5AdjMix
  rw [show (fun q => ∑ i : Fin 3, f1DY i (f1DP i f) q) =
      (fun u => dd (yd 0) (dd (pd 0) f) u + dd (yd 1) (dd (pd 1) f) u +
        dd (yd 2) (dd (pd 2) f) u) from funext fun u => Fin.sum_univ_three _]
  exact ((h 0).add (h 1)).add (h 2)

private theorem anIter (F : (F1PhasePt → ℂ) → F1PhasePt → ℂ) {q : F1PhasePt}
    (han : ∀ f, AnalyticAt ℂ f q → AnalyticAt ℂ (F f) q)
    (k : ℕ) {f : F1PhasePt → ℂ} (hf : AnalyticAt ℂ f q) : AnalyticAt ℂ (F^[k] f) q := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact han _ ih

private def eval (q : F1PhasePt) : AG q →ₗ[ℂ] ℂ where
  toFun g := g.val.liftOn (fun f => f q) (fun _ _ h => h.self_of_nhds)
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g,hg,rfl⟩ := d1_analyticGerm_exists_rep b
    rfl
  map_smul' c a := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    rfl

private def GD (q v : F1PhasePt) : Module.End ℂ (AG q) where
  toFun g := d1_analyticGerm_directional g v
  map_add' a b := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    obtain ⟨g,hg,rfl⟩ := d1_analyticGerm_exists_rep b
    change d1_analyticGerm_mk (dd v (fun u => f u + g u)) (anDir (hf.add hg) v) =
      d1_analyticGerm_mk (fun u => dd v f u + dd v g u) ((anDir hf v).add (anDir hg v))
    rw [d1_analyticGerm_mk_eq]
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with u hu hv
    unfold dd
    rw [fderiv_fun_add hu.differentiableAt hv.differentiableAt]
    rfl
  map_smul' c a := by
    obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep a
    change d1_analyticGerm_mk (dd v (fun u => c * f u)) (anDir (analyticAt_const.mul hf) v) =
      d1_analyticGerm_mk (fun u => c * dd v f u) (analyticAt_const.mul (anDir hf v))
    rw [d1_analyticGerm_mk_eq]
    filter_upwards [hf.eventually_analyticAt] with u hu
    unfold dd
    rw [(hu.differentiableAt.hasFDerivAt.const_mul c).fderiv]
    rfl

private theorem commGD (q v w : F1PhasePt) : Commute (GD q v) (GD q w) := by
  show GD q v * GD q w = GD q w * GD q v
  apply LinearMap.ext
  intro g
  obtain ⟨f,hf,rfl⟩ := d1_analyticGerm_exists_rep g
  change d1_analyticGerm_mk (dd v (dd w f)) (anDir (anDir hf w) v) =
    d1_analyticGerm_mk (dd w (dd v f)) (anDir (anDir hf v) w)
  rw [d1_analyticGerm_mk_eq]
  filter_upwards [hf.eventually_analyticAt] with u hu
  have hd := hu.fderiv.differentiableAt
  have reg : ∀ᶠ z in 𝓝 u, HasFDerivAt f (fderiv ℂ f z) z :=
    hu.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have ev (a b : F1PhasePt) : dd a (dd b f) u = fderiv ℂ (fderiv ℂ f) u a b := by
    unfold dd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [ev,ev]
  exact second_derivative_symmetric_of_eventually reg hd.hasFDerivAt v w

private def GM (q : F1PhasePt) (i : Fin 3) : Module.End ℂ (AG q) :=
  GD q (yd i) * GD q (pd i)

private theorem commGM (q : F1PhasePt) (i j : Fin 3) :
    Commute (GM q i) (GM q j) :=
  ((commGD q (yd i) (yd j)).mul_right (commGD q (yd i) (pd j))).mul_left
    ((commGD q (pd i) (yd j)).mul_right (commGD q (pd i) (pd j)))

private theorem applyGM (q : F1PhasePt) (f : F1PhasePt → ℂ) (hf : AnalyticAt ℂ f q) :
    (GM q 0 + (GM q 1 + GM q 2)) (d1_analyticGerm_mk f hf) =
      d1_analyticGerm_mk (h5AdjMix f) (anMix hf) := by
  have hshape : h5AdjMix f = fun u =>
      dd (yd 0) (dd (pd 0) f) u +
        (dd (yd 1) (dd (pd 1) f) u + dd (yd 2) (dd (pd 2) f) u) := by
    funext u
    rw [h5AdjMix, Fin.sum_univ_three]
    change dd (yd 0) (dd (pd 0) f) u + dd (yd 1) (dd (pd 1) f) u +
      dd (yd 2) (dd (pd 2) f) u = _
    exact add_assoc _ _ _
  change d1_analyticGerm_mk _ ((anDir (anDir hf (pd 0)) (yd 0)).add
    ((anDir (anDir hf (pd 1)) (yd 1)).add (anDir (anDir hf (pd 2)) (yd 2)))) = _
  rw [d1_analyticGerm_mk_eq]
  exact (Eventually.of_forall (congrFun hshape.symm))

private theorem powGerm {q : F1PhasePt} (L : Module.End ℂ (AG q))
    (F : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (han : ∀ f, AnalyticAt ℂ f q → AnalyticAt ℂ (F f) q)
    (eq : ∀ f (hf : AnalyticAt ℂ f q),
      L (d1_analyticGerm_mk f hf) = d1_analyticGerm_mk (F f) (han f hf))
    (k : ℕ) (f : F1PhasePt → ℂ) (hf : AnalyticAt ℂ f q) :
    (L^k) (d1_analyticGerm_mk f hf) = d1_analyticGerm_mk (F^[k] f) (anIter F han k hf) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, eq]
    apply (d1_analyticGerm_mk_eq _ _).2
    exact Eventually.of_forall (congrFun (Function.iterate_succ_apply' F k f).symm)

private theorem powGD {q : F1PhasePt} (v : F1PhasePt)
    (k : ℕ) (f : F1PhasePt → ℂ) (hf : AnalyticAt ℂ f q) :
    (GD q v ^ k) (d1_analyticGerm_mk f hf) =
      d1_analyticGerm_mk ((dd v)^[k] f) (anIter (dd v) (fun _ h => anDir h v) k hf) :=
  powGerm (GD q v) (dd v) (fun _ h => anDir h v) (fun _ _ => rfl) k f hf

private theorem swap {R : Type*} [Semigroup R] {a b : R} (h : Commute a b) (c : R) :
    a * (b*c) = b*(a*c) := by rw [← mul_assoc, h.eq, mul_assoc]

private theorem evalOrdered (q : F1PhasePt) (f : F1PhasePt → ℂ)
    (hf : AnalyticAt ℂ f q) (α : Fin 3 → ℕ) :
    eval q ((GM q 0 ^ α 0 * GM q 1 ^ α 1 * GM q 2 ^ α 2)
      (d1_analyticGerm_mk f hf)) = f1IterP α (f1IterY α f) q := by
  let P := fun i : Fin 3 => GD q (pd i)^α i
  let Y := fun i : Fin 3 => GD q (yd i)^α i
  have hswap (i j : Fin 3) : Commute (P i) (Y j) :=
    (commGD q (pd i) (yd j)).pow_pow (α i) (α j)
  have hmerge (i : Fin 3) : GM q i ^ α i = P i * Y i := by
    rw [GM, (commGD q (yd i) (pd i)).mul_pow, (hswap i i).eq]
  have e : GM q 0 ^ α 0 * GM q 1 ^ α 1 * GM q 2 ^ α 2 =
      P 2 * (P 1 * (P 0 * (Y 2 * (Y 1 * Y 0)))) := by
    calc
      _ = GM q 2 ^ α 2 * (GM q 1 ^ α 1 * GM q 0 ^ α 0) := by
        rw [(commGM q 0 1).pow_pow (α 0) (α 1) |>.eq, mul_assoc,
          (commGM q 0 2).pow_pow (α 0) (α 2) |>.eq, ← mul_assoc,
          (commGM q 1 2).pow_pow (α 1) (α 2) |>.eq,mul_assoc]
      _ = _ := by
        simp only [hmerge, mul_assoc]
        rw [swap (hswap 1 2).symm, swap (hswap 0 1).symm, swap (hswap 0 2).symm]
  rw [e]
  unfold P Y f1IterP f1IterY
  simp only [Module.End.mul_apply, powGD]
  rfl

private theorem factorialNorm (k a b : ℕ) (ha : a ≤ k) (hb : b ≤ k-a) :
    (k.factorial : ℂ)⁻¹ * (k.choose a : ℂ) * ((k-a).choose b : ℂ) =
      ((a.factorial : ℂ) * (b.factorial : ℂ) * ((k-a-b).factorial : ℂ))⁻¹ := by
  have h₁ : (k.choose a : ℂ) * (a.factorial : ℂ) * ((k-a).factorial : ℂ) = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  have h₂ : ((k-a).choose b : ℂ) * (b.factorial : ℂ) * ((k-a-b).factorial : ℂ) =
      (k-a).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have hf (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [hf]
  rw [← h₂] at h₁
  linear_combination h₁

private theorem evalBinom (q : F1PhasePt) (g : AG q) (k : ℕ) :
    (k.factorial : ℂ)⁻¹ *
      eval q (((GM q 0 + (GM q 1 + GM q 2))^k) g) =
      ∑ a ∈ Finset.range (k+1),
        ∑ b ∈ Finset.range (k+1-a),
          (((a.factorial : ℂ) * (b.factorial : ℂ) * ((k-a-b).factorial : ℂ))⁻¹) *
            eval q ((GM q 0^a * GM q 1^b * GM q 2^(k-a-b)) g) := by
  let X := GM q 0
  let Y := GM q 1
  let Z := GM q 2
  have hxy : Commute X (Y+Z) := (commGM q 0 1).add_right (commGM q 0 2)
  have hyz : Commute Y Z := commGM q 1 2
  change (k.factorial : ℂ)⁻¹ * eval q (((X+(Y+Z))^k) g) = _
  rw [hxy.add_pow]
  simp only [LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← nsmul_eq_mul', hyz.add_pow, Finset.mul_sum]
  simp only [LinearMap.sum_apply, map_sum, nsmul_eq_mul, Finset.mul_sum]
  have hr : k-a+1=k+1-a := by simp only [Finset.mem_range] at ha; omega
  rw [hr]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha' : a ≤ k := by simpa using Finset.mem_range.mp ha
  have hb' : b ≤ k-a := by rw [← hr] at hb; simpa using Finset.mem_range.mp hb
  rw [← factorialNorm k a b ha' hb']
  have order : X^a * (Y^b * Z^(k-a-b) * ((k-a).choose b : Module.End ℂ (AG q))) =
      (k-a).choose b • (X^a * Y^b * Z^(k-a-b)) := by
    simp only [nsmul_eq_mul', mul_assoc]
  rw [order, nsmul_eq_mul]
  have evN (n : ℕ) (L : Module.End ℂ (AG q)) :
      eval q (((n : Module.End ℂ (AG q)) * L) g) = (n : ℂ) * eval q (L g) := by
    rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [evN, evN]
  dsimp [X,Y,Z]
  ring

theorem S_h_5_adjoint_mixed_powers_v1_v1 : T_h_5_adjoint_mixed_powers_v1 := by
  intro q f hf k
  have h := evalBinom q (d1_analyticGerm_mk f hf) k
  rw [powGerm (GM q 0 + (GM q 1+GM q 2)) h5AdjMix (fun _ h => anMix h) (applyGM q)] at h
  change _ = (k.factorial : ℂ)⁻¹ * eval q
    (d1_analyticGerm_mk (h5AdjMix^[k] f) (anIter h5AdjMix (fun _ h => anMix h) k hf))
  rw [h]
  unfold f1MultiSum
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
  let α : Fin 3 → ℕ := ![a,b,k-a-b]
  change ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α f) q = _
  rw [← evalOrdered q f hf α]
  simp [α,f1MultiFact, Nat.cast_mul]

end ProjectiveTwistorEinsteinGerms.Cards
end
