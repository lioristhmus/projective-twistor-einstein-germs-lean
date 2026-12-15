module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_correction_chiral_span
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.List

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent OrderZeroCurvature SpinConnectionAlgebra

/-- The four-slot action of an arbitrary matrix (the body of `curvatureAction`). -/
def S_7_2_correction_chiral_span_v1.act (M : Matrix Index Index ℂ) (T : Tensor) : Tensor :=
  fun a b c d => ∑ k : Fin 4, ∑ e : Index, M e (![a, b, c, d] k) *
    T ((Function.update ![a, b, c, d] k e) 0) ((Function.update ![a, b, c, d] k e) 1)
      ((Function.update ![a, b, c, d] k e) 2) ((Function.update ![a, b, c, d] k e) 3)

/-- The raised first pair of a lower tensor, as a matrix acting on one slot. -/
def S_7_2_correction_chiral_span_v1.N (F : OrderedCurvature.RawFamily) (s : List Index)
    (a b : Index) : Matrix Index Index ℂ :=
  fun e c => ∑ d : Index, metricInverse e d * F s a b c d

/-- Curry a function of four slots into a tensor. -/
def S_7_2_correction_chiral_span_v1.tensL : ((Fin 4 → Index) → ℂ) →ₗ[ℂ] Tensor where
  toFun f := fun c₀ c₁ c₂ c₃ => f ![c₀, c₁, c₂, c₃]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem S_7_2_correction_chiral_span_v1.act_add (M : Matrix Index Index ℂ) (T₁ T₂ : Tensor) :
    S_7_2_correction_chiral_span_v1.act M (T₁ + T₂) =
      S_7_2_correction_chiral_span_v1.act M T₁ + S_7_2_correction_chiral_span_v1.act M T₂ := by
  funext a b c d
  simp only [S_7_2_correction_chiral_span_v1.act, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem S_7_2_correction_chiral_span_v1.act_scalar (M : Matrix Index Index ℂ) (hM : EtaSkew M)
    (Λ : ℂ) : S_7_2_correction_chiral_span_v1.act M (scalarPart Λ) = 0 := by
  funext a b c d
  have h1 := hM a d
  have h2 := hM a c
  have h3 := hM b c
  have h4 := hM b d
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h1 h2 h3 h4
  simp [S_7_2_correction_chiral_span_v1.act, ChiralCurvatureAction.update_four, Fin.sum_univ_four,
    scalarPart, Fintype.sum_prod_type, Fin.sum_univ_two]
  linear_combination (Λ / 3) * (metric b c * h1 - metric b d * h2 + metric a d * h3 -
    metric a c * h4)

theorem S_7_2_correction_chiral_span_v1.act_curvatureAction (M : Matrix Index Index ℂ)
    (hM : EtaSkew M) (T : Tensor) :
    S_7_2_correction_chiral_span_v1.act M T =
      ChiralCurvatureAction.curvatureAction (alpha M) (beta M) T := by
  calc S_7_2_correction_chiral_span_v1.act M T =
        S_7_2_correction_chiral_span_v1.act (tensorSum (alpha M) (beta M)) T := by
          rw [← decomposition M hM]
    _ = _ := rfl

theorem S_7_2_correction_chiral_span_v1.contrR (R : Tensor) (a b i j : Index) :
    ∑ k, metric i k * ∑ d, metricInverse k d * R a b j d = R a b j i := by
  have hm : ∀ d, ∑ k, metric i k * metric k d = if i = d then 1 else 0 := by
    intro d
    have h := congrFun (congrFun metric_mul_self i) d
    rw [Matrix.mul_apply] at h
    rw [h, Matrix.one_apply]
  calc ∑ k, metric i k * ∑ d, metricInverse k d * R a b j d
      = ∑ d, (∑ k, metric i k * metric k d) * R a b j d := by
        simp only [metricInverse_eq_metric, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm.trans
          (Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun k _ => by ring)))
    _ = R a b j i := by simp [hm]

theorem S_7_2_correction_chiral_span_v1.contrL (R : Tensor) (a b i j : Index) :
    ∑ k, metric k j * ∑ d, metricInverse k d * R a b i d = R a b i j := by
  rw [← S_7_2_correction_chiral_span_v1.contrR R a b j i]
  exact Finset.sum_congr rfl (fun k _ => by rw [metric_symmetric k j])

theorem S_7_2_correction_chiral_span_v1.skew (F : OrderedCurvature.RawFamily) (s : List Index)
    (hR : IsAlgebraic (F s)) (a b : Index) :
    EtaSkew (S_7_2_correction_chiral_span_v1.N F s a b) := by
  intro i j
  show (∑ k, metric k j * ∑ d, metricInverse k d * F s a b i d) +
      (∑ k, metric i k * ∑ d, metricInverse k d * F s a b j d) = 0
  rw [S_7_2_correction_chiral_span_v1.contrL (F s) a b i j,
    S_7_2_correction_chiral_span_v1.contrR (F s) a b i j, hR.last_swap a b i j, add_neg_cancel]

theorem S_7_2_correction_chiral_span_v1.routes_length (p : ℕ) :
    ∀ lr ∈ OrderedQuadraticRouting.routes p, lr.1.length + lr.2.length = p := by
  induction p with
  | zero =>
    intro lr hlr
    simp only [OrderedQuadraticRouting.routes, List.mem_singleton] at hlr
    subst hlr
    rfl
  | succ p ih =>
    intro lr hlr
    simp only [OrderedQuadraticRouting.routes, List.mem_flatMap, List.mem_cons] at hlr
    obtain ⟨lr', h', h | h | h⟩ := hlr
    · subst h
      have := ih lr' h'
      simp only [List.length_cons, List.length_map]
      omega
    · subst h
      have := ih lr' h'
      simp only [List.length_cons, List.length_map]
      omega
    · simp at h

theorem S_7_2_correction_chiral_span_v1.flist {ι α : Type*} (s : Finset ι) (L : List α)
    (f : ι → α → ℂ) :
    ∑ i ∈ s, (L.map (f i)).sum = (L.map (fun x => ∑ i ∈ s, f i x)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem S_7_2_correction_chiral_span_v1.evalC (F : OrderedCurvature.RawFamily) (c : ℂ) :
    OrderedCurvature.evaluate F (MvPolynomial.C c) = c := by
  simp [OrderedCurvature.evaluate]

/-- The evaluated correction, regrouped into lower tensors and matrix slot actions. -/
theorem S_7_2_correction_chiral_span_v1.expand (F : OrderedCurvature.RawFamily) (p : ℕ)
    (u : Fin p → Index) (suf : List Index) (a b : Index) :
    (fun q : Fin 4 → Index =>
        OrderedCurvature.evaluate F (OrderedCurvature.correction (List.ofFn u) suf a b q)) =
      -(∑ i : Fin suf.length, ∑ e : Index, ∑ d : Index,
        ((OrderedQuadraticRouting.routes p).map (fun lr =>
          (metricInverse e d * F (lr.1.map u) a b (suf.get i) d) •
            (fun q : Fin 4 → Index =>
              F (lr.2.map u ++ suf.set i e) (q 0) (q 1) (q 2) (q 3)))).sum) -
      ((OrderedQuadraticRouting.routes p).map (fun lr => fun q : Fin 4 → Index =>
        ∑ k : Fin 4, ∑ e : Index,
          S_7_2_correction_chiral_span_v1.N F (lr.1.map u) a b e (q k) *
            F (lr.2.map u ++ suf) (Function.update q k e 0) (Function.update q k e 1)
              (Function.update q k e 2) (Function.update q k e 3))).sum := by
  funext q
  simp only [OrderedQuadraticRouting.correction_routes, map_sub, map_neg, map_sum, map_mul,
    map_list_sum, List.map_map, Function.comp_def, OrderedCurvature.evaluate_symbol,
    S_7_2_correction_chiral_span_v1.evalC, Matrix.cons_val, Pi.sub_apply, Pi.neg_apply,
    Finset.sum_apply, Pi.list_sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · simp only [mul_assoc, List.sum_map_mul_left]
  · simp only [← List.sum_map_mul_left, S_7_2_correction_chiral_span_v1.flist]
    refine congrArg List.sum (List.map_congr_left (fun lr _ => ?_))
    simp only [S_7_2_correction_chiral_span_v1.N, Finset.sum_mul, mul_assoc]

theorem S_7_2_correction_chiral_span_v1 : T_7_2_correction_chiral_span := by
  intro F Λ n hA pre suf a b hlen
  obtain ⟨p, u, rfl⟩ : ∃ (p : ℕ) (u : Fin p → Index), pre = List.ofFn u :=
    ⟨pre.length, pre.get, (List.ofFn_get pre).symm⟩
  rw [List.length_ofFn] at hlen
  show S_7_2_correction_chiral_span_v1.tensL (fun q : Fin 4 → Index => OrderedCurvature.evaluate F
    (OrderedCurvature.correction (List.ofFn u) suf a b q)) ∈ _
  rw [S_7_2_correction_chiral_span_v1.expand F p u suf a b]
  simp only [map_sub, map_neg, map_sum, map_list_sum, List.map_map, Function.comp_def, map_smul]
  refine sub_mem (neg_mem (sum_mem fun i _ => sum_mem fun e _ => sum_mem fun d _ =>
    list_sum_mem ?_)) (list_sum_mem ?_)
  · intro x hx
    obtain ⟨lr, hlr, rfl⟩ := List.mem_map.mp hx
    have hl := S_7_2_correction_chiral_span_v1.routes_length p lr hlr
    have h2 : (lr.2.map u ++ suf.set i e).length = lr.2.length + suf.length := by simp
    have hi := i.isLt
    show (metricInverse e d * F (lr.1.map u) a b (suf.get i) d) • F (lr.2.map u ++ suf.set i e) ∈ _
    refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl
      ⟨lr.2.map u ++ suf.set i e, ?_, by omega, rfl⟩)))
    intro h
    rw [h, List.length_nil] at h2
    omega
  · intro x hx
    obtain ⟨lr, hlr, rfl⟩ := List.mem_map.mp hx
    have hl := S_7_2_correction_chiral_span_v1.routes_length p lr hlr
    have hR := hA (lr.1.map u) (by simp only [List.length_map]; omega)
    have hS := S_7_2_correction_chiral_span_v1.skew F (lr.1.map u) hR a b
    show S_7_2_correction_chiral_span_v1.act (S_7_2_correction_chiral_span_v1.N F (lr.1.map u) a b)
      (F (lr.2.map u ++ suf)) ∈ _
    by_cases hw : lr.2.map u ++ suf = []
    · rw [hw]
      have hsplit : S_7_2_correction_chiral_span_v1.act
          (S_7_2_correction_chiral_span_v1.N F (lr.1.map u) a b) (F []) =
          S_7_2_correction_chiral_span_v1.act
            (S_7_2_correction_chiral_span_v1.N F (lr.1.map u) a b) (F [] - scalarPart Λ) +
          S_7_2_correction_chiral_span_v1.act
            (S_7_2_correction_chiral_span_v1.N F (lr.1.map u) a b) (scalarPart Λ) := by
        rw [← S_7_2_correction_chiral_span_v1.act_add, sub_add_cancel]
      rw [hsplit, S_7_2_correction_chiral_span_v1.act_scalar _ hS Λ, add_zero,
        S_7_2_correction_chiral_span_v1.act_curvatureAction _ hS]
      exact Submodule.subset_span (Or.inr ⟨_, _, trace_alpha _ hS, trace_beta _ hS, rfl⟩)
    · rw [S_7_2_correction_chiral_span_v1.act_curvatureAction _ hS]
      have h2 : (lr.2.map u ++ suf).length = lr.2.length + suf.length := by simp
      exact Submodule.subset_span (Or.inl (Or.inr
        ⟨_, _, lr.2.map u ++ suf, trace_alpha _ hS, trace_beta _ hS, hw, by omega, rfl⟩))

end ProjectiveTwistorEinsteinGerms.Cards
