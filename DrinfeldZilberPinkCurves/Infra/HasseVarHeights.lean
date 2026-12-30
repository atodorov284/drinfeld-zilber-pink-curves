module

public import DrinfeldZilberPinkLowDim.Infra.GraphHeight

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# Elementary rules for projective heights over `\overline{𝔽_q(T)}` (for `lem:hassevar`)

* `pH_le_sum`: `h(1 : y) ≤ ∑ h(y_m)`.
* `pH_prodsum`: if `y_a = ∑_q u_{f₁ q} v_{f₂ q}` then `h(1 : y) ≤ h(1 : u) + h(1 : v)`.

Both follow from the local ultrametric inequality at every place of a common finite extension and
`GraphHeight.logHeight_option_eq_sum`.
-/

universe u v w

namespace ZilberPinkCurves.HasseVar

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPink.Infra.FFHeight TauCeti IntermediateField
  Module

noncomputable section

section Local

variable {L : Type*} [Field L]

theorem loc_prodsum (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) {n1 n2 N : ℕ}
    {α : Type*} (u : Fin n1 → L) (w : Fin n2 → L) (y : Fin N → L) (Q : Fin N → Finset α)
    (f1 : α → Fin n1) (f2 : α → Fin n2) (hy : ∀ a, y a = ∑ q ∈ Q a, u (f1 q) * w (f2 q)) :
    max 1 (⨆ a, v (y a)) ≤ max 1 (⨆ i, v (u i)) * max 1 (⨆ j, v (w j)) := by
  set M1 := max 1 (⨆ i, v (u i)) with hM1
  set M2 := max 1 (⨆ j, v (w j)) with hM2
  have h1 : 1 ≤ M1 := le_max_left _ _
  have h2 : 1 ≤ M2 := le_max_left _ _
  have hu : ∀ i, v (u i) ≤ M1 := fun i =>
    (le_ciSup (f := fun i => v (u i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  have hw : ∀ j, v (w j) ≤ M2 := fun j =>
    (le_ciSup (f := fun j => v (w j)) (Set.finite_range _).bddAbove j).trans (le_max_right _ _)
  have hM : 1 ≤ M1 * M2 := one_le_mul_of_one_le_of_one_le h1 h2
  refine max_le hM (Real.iSup_le (fun a => ?_) (by linarith))
  rw [hy a]
  rcases (Q a).eq_empty_or_nonempty with he | hs
  · rw [he, Finset.sum_empty, map_zero]; linarith
  · refine (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ fun q _ => ?_)
    rw [map_mul]
    exact mul_le_mul (hu _) (hw _) (by positivity) (by linarith)

theorem loc_sum (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) {N : ℕ} (y : Fin N → L) :
    max 1 (⨆ a, v (y a)) ≤ ∏ a, max (v (y a)) 1 := by
  refine max_le ?_ ?_
  · exact Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  · refine Real.iSup_le (fun a => ?_) (Finset.prod_nonneg fun _ _ => (v.nonneg _).trans (le_max_left _ _))
    rw [← Finset.mul_prod_erase Finset.univ (fun i => max (v (y i)) 1) (Finset.mem_univ a)]
    have : 1 ≤ ∏ i ∈ Finset.univ.erase a, max (v (y i)) 1 :=
      Finset.one_le_prod₀ fun _ _ => le_max_right _ _
    calc v (y a) ≤ max (v (y a)) 1 := le_max_left _ _
      _ = max (v (y a)) 1 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this (le_trans zero_le_one (le_max_right _ _))

end Local

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

variable (Fq Kb) in
/-- `h_{ℙ^N}(1 : y)` with the generic `𝔽_q`-algebra structure (equal to `projHeight`). -/
def pH {N : ℕ} (y : Fin N → Kb) : ℝ :=
  absProjHeight (IsFunctionField.ratFunc Fq) (Fintype.card Fq) (one_lt_card Fq) y

/-- `h(1 : y) ≤ ∑ h(y_m)`. -/
theorem pH_le_sum {N : ℕ} (y : Fin N → Kb) :
    pH Fq Kb y ≤ ∑ m, ratFuncAbsLogHeight Fq Kb (y m) := by
  classical
  have hF := IsFunctionField.ratFunc Fq
  have hc : (1 : ℝ) < Fintype.card Fq := one_lt_card Fq
  set L : IntermediateField (RatFunc Fq) Kb := adjoin (RatFunc Fq) (Set.range y) with hLdef
  haveI : FiniteDimensional (RatFunc Fq) L :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hy : ∀ m, y m ∈ L := fun m => subset_adjoin _ _ ⟨m, rfl⟩
  have hL := (IsFunctionField.ratFunc Fq).finite_extension (E := L)
  let yL : Fin N → L := fun m => ⟨y m, hy m⟩
  have hfin : (⋃ x ∈ Finset.univ.image yL, {P : Place Fq L | P.ord x ≠ 0}).Finite :=
    Set.Finite.biUnion (Finset.univ.image yL).finite_toSet fun x _ =>
      Place.finite_setOf_ord_ne_zero hL x
  set T := hfin.toFinset with hTdef
  have hT : ∀ m, ∀ P ∉ T, P.ord (yL m) = 0 := by
    intro m P hP
    by_contra h
    exact hP (hfin.mem_toFinset.2 (Set.mem_biUnion (Finset.mem_image_of_mem _ (Finset.mem_univ m)) h))
  unfold pH
  rw [GraphHeight.absProjHeight_eq_of_le (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) hc y L hy,
    GraphHeight.logHeight_option_eq_sum hL (Fintype.card Fq : ℝ) hc yL T (fun P hP m => hT m P hP)]
  have hn : (0 : ℝ) < finrank (RatFunc Fq) L := by exact_mod_cast Module.finrank_pos
  have hsum : ∀ m, ratFuncAbsLogHeight Fq Kb (y m) =
      (∑ P ∈ T, Real.log (max (placeAbsVal (Fintype.card Fq : ℝ) hc.le P (yL m)) 1)) /
        finrank (RatFunc Fq) L := by
    intro m
    rw [← GraphHeight.ffLogHeight_eq_sum hL (Fintype.card Fq : ℝ) hc (yL m) T (hT m)]
    exact absLogHeight_of_mem (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) hc L (hy m)
  simp only [hsum]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun P _ => ?_
  have h := loc_sum (placeAbsVal (Fintype.card Fq : ℝ) hc.le P)
    (isNonarchimedean_placeAbsVal (k := Fq) (F := L) _ hc.le P) yL
  have hpos : ∀ t : ℝ, 0 < max t 1 := fun t => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpos' : 0 < max 1 (⨆ m, placeAbsVal (Fintype.card Fq : ℝ) hc.le P (yL m)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (Real.log_le_log hpos' h).trans ?_
  rw [Real.log_prod fun m _ => (hpos _).ne']

/-- `y_a = ∑_{q ∈ Q a} u_{f₁ q} v_{f₂ q}` implies `h(1 : y) ≤ h(1 : u) + h(1 : v)`. -/
theorem pH_prodsum {n1 n2 N : ℕ} {α : Type*} (u : Fin n1 → Kb) (v : Fin n2 → Kb)
    (y : Fin N → Kb) (Q : Fin N → Finset α) (f1 : α → Fin n1) (f2 : α → Fin n2)
    (hy : ∀ a, y a = ∑ q ∈ Q a, u (f1 q) * v (f2 q)) :
    pH Fq Kb y ≤ pH Fq Kb u + pH Fq Kb v := by
  classical
  have hc : (1 : ℝ) < Fintype.card Fq := one_lt_card Fq
  set L : IntermediateField (RatFunc Fq) Kb :=
    adjoin (RatFunc Fq) (Set.range u ∪ Set.range v ∪ Set.range y) with hLdef
  haveI : FiniteDimensional (RatFunc Fq) L :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hu : ∀ i, u i ∈ L := fun i => subset_adjoin _ _ (Or.inl (Or.inl ⟨i, rfl⟩))
  have hv : ∀ i, v i ∈ L := fun i => subset_adjoin _ _ (Or.inl (Or.inr ⟨i, rfl⟩))
  have hyL' : ∀ i, y i ∈ L := fun i => subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have hL := (IsFunctionField.ratFunc Fq).finite_extension (E := L)
  let uL : Fin n1 → L := fun m => ⟨u m, hu m⟩
  let vL : Fin n2 → L := fun m => ⟨v m, hv m⟩
  let yL : Fin N → L := fun m => ⟨y m, hyL' m⟩
  let E : Finset L := Finset.univ.image uL ∪ Finset.univ.image vL ∪ Finset.univ.image yL
  have hfin : (⋃ x ∈ E, {P : Place Fq L | P.ord x ≠ 0}).Finite :=
    Set.Finite.biUnion E.finite_toSet fun x _ => Place.finite_setOf_ord_ne_zero hL x
  set T := hfin.toFinset with hTdef
  have hT : ∀ P ∉ T, ∀ x ∈ E, P.ord x = 0 := by
    intro P hP x hx
    by_contra h
    exact hP (hfin.mem_toFinset.2 (Set.mem_biUnion hx h))
  have hTu : ∀ P ∉ T, ∀ m, P.ord (uL m) = 0 := fun P hP m => hT P hP _
    (by simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; exact Or.inl (Or.inl ⟨m, rfl⟩))
  have hTv : ∀ P ∉ T, ∀ m, P.ord (vL m) = 0 := fun P hP m => hT P hP _
    (by simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; exact Or.inl (Or.inr ⟨m, rfl⟩))
  have hTy : ∀ P ∉ T, ∀ m, P.ord (yL m) = 0 := fun P hP m => hT P hP _
    (by simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; exact Or.inr ⟨m, rfl⟩)
  unfold pH
  rw [GraphHeight.absProjHeight_eq_of_le (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) hc y L hyL',
    GraphHeight.absProjHeight_eq_of_le (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) hc u L hu,
    GraphHeight.absProjHeight_eq_of_le (IsFunctionField.ratFunc Fq) (Fintype.card Fq : ℝ) hc v L hv,
    GraphHeight.logHeight_option_eq_sum hL (Fintype.card Fq : ℝ) hc yL T hTy,
    GraphHeight.logHeight_option_eq_sum hL (Fintype.card Fq : ℝ) hc uL T hTu,
    GraphHeight.logHeight_option_eq_sum hL (Fintype.card Fq : ℝ) hc vL T hTv, ← add_div]
  have hn : (0 : ℝ) < finrank (RatFunc Fq) L := by exact_mod_cast Module.finrank_pos
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun P _ => ?_
  have hyL : ∀ a, yL a = ∑ q ∈ Q a, uL (f1 q) * vL (f2 q) := by
    intro a
    apply Subtype.ext
    show y a = L.val (∑ q ∈ Q a, uL (f1 q) * vL (f2 q))
    rw [map_sum, hy a]
    simp only [map_mul]
    rfl
  have h := loc_prodsum (placeAbsVal (Fintype.card Fq : ℝ) hc.le P)
    (isNonarchimedean_placeAbsVal (k := Fq) (F := L) _ hc.le P) uL vL yL Q f1 f2 hyL
  have hpos : ∀ t : ℝ, 0 < max 1 t := fun t => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (Real.log_le_log (hpos _) h).trans ?_
  rw [Real.log_mul (hpos _).ne' (hpos _).ne']

end

end ZilberPinkCurves.HasseVar
