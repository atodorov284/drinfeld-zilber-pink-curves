module

public import DrinfeldZilberPinkCurves.Infra.HasseVarImpl
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# A basis of `K(w_1, …, w_t)` of monomials `∏ w_l^{e_l}` with `e_l < D₀` (for `lem:hassevar`)
-/

universe u v w

namespace ZilberPinkCurves.HasseVar

open IntermediateField Module

noncomputable section

section Mono

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {t : ℕ}

/-- The monomial `∏ w_l^{e_l}`. -/
def mono (wv : Fin t → F) (e : Fin t → ℕ) : F := ∏ l, wv l ^ e l

theorem mono_split (wv : Fin t → F) (e : Fin t → ℕ) (l : Fin t) :
    mono wv e = (∏ l' ∈ Finset.univ.erase l, wv l' ^ e l') * wv l ^ e l := by
  unfold mono
  rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun l' => wv l' ^ e l') (Finset.mem_univ l)]

theorem mono_update (wv : Fin t → F) (e : Fin t → ℕ) (l : Fin t) (j : ℕ) :
    mono wv (Function.update e l j) = (∏ l' ∈ Finset.univ.erase l, wv l' ^ e l') * wv l ^ j := by
  rw [mono_split wv _ l, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun l' hl' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]

theorem pow_D0_mem (w : F) (hw : IsIntegral K w) (D0 : ℕ) (hdeg : (minpoly K w).natDegree ≤ D0) :
    ∃ c : ℕ → K, w ^ D0 = ∑ j ∈ Finset.range D0, c j • w ^ j := by
  set f := minpoly K w
  have hm : f.Monic := minpoly.monic hw
  have hpos : 0 < f.natDegree := minpoly.natDegree_pos hw
  have hf1 : f ≠ 1 := by intro h; rw [h] at hpos; simp at hpos
  set p := (Polynomial.X ^ D0 : Polynomial K) %ₘ f with hp
  have hlt : p.natDegree < D0 :=
    (Polynomial.natDegree_modByMonic_lt _ hm hf1).trans_le hdeg
  refine ⟨fun j => p.coeff j, ?_⟩
  have h1 := Polynomial.modByMonic_add_div (Polynomial.X ^ D0 : Polynomial K) f
  have h2 : Polynomial.aeval w (Polynomial.X ^ D0 : Polynomial K) = Polynomial.aeval w p := by
    have hf0 : Polynomial.aeval w f = 0 := minpoly.aeval K w
    conv_lhs => rw [← h1]
    simp [hf0, hp]
  rw [← Polynomial.aeval_eq_sum_range' hlt w, ← h2]
  simp

variable (K) in
/-- The span of the monomials with exponents `< D₀`. -/
def monoSpan (wv : Fin t → F) (D0 : ℕ) : Submodule K F :=
  Submodule.span K {x | ∃ e : Fin t → ℕ, (∀ l, e l < D0) ∧ x = mono wv e}

theorem mono_mem_monoSpan (wv : Fin t → F) (D0 : ℕ) (e : Fin t → ℕ) (he : ∀ l, e l < D0) :
    mono wv e ∈ monoSpan K wv D0 := Submodule.subset_span ⟨e, he, rfl⟩

theorem mul_gen_mem (wv : Fin t → F) (D0 : ℕ) (hint : ∀ l, IsIntegral K (wv l))
    (hdeg : ∀ l, (minpoly K (wv l)).natDegree ≤ D0) (l : Fin t) :
    ∀ v ∈ monoSpan K wv D0, wv l * v ∈ monoSpan K wv D0 := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro x ⟨e, he, rfl⟩
    by_cases hlt : e l + 1 < D0
    · have : wv l * mono wv e = mono wv (Function.update e l (e l + 1)) := by
        rw [mono_update, mono_split wv e l]; ring
      rw [this]
      refine mono_mem_monoSpan wv D0 _ fun l' => ?_
      by_cases h : l' = l
      · subst h; simpa using hlt
      · rw [Function.update_of_ne h]; exact he l'
    · have heq : e l + 1 = D0 := by have := he l; omega
      obtain ⟨c, hc⟩ := pow_D0_mem (wv l) (hint l) D0 (hdeg l)
      have : wv l * mono wv e = ∑ j ∈ Finset.range D0, c j • mono wv (Function.update e l j) := by
        rw [mono_split wv e l]
        have : (∏ l' ∈ Finset.univ.erase l, wv l' ^ e l') * wv l ^ e l * wv l
            = (∏ l' ∈ Finset.univ.erase l, wv l' ^ e l') * wv l ^ D0 := by
          rw [← heq]; ring
        rw [mul_comm, this, hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mono_update, mul_smul_comm]
      rw [this]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      refine mono_mem_monoSpan wv D0 _ fun l' => ?_
      by_cases h : l' = l
      · subst h; simpa using Finset.mem_range.1 hj
      · rw [Function.update_of_ne h]; exact he l'
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact add_mem hx hy
  · intro a x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

theorem adjoin_sub_monoSpan (wv : Fin t → F) (D0 : ℕ) (hint : ∀ l, IsIntegral K (wv l))
    (hdeg : ∀ l, (minpoly K (wv l)).natDegree ≤ D0) :
    ∀ x ∈ Algebra.adjoin K (Set.range wv), x ∈ monoSpan K wv D0 := by
  intro x hx
  have hmul : ∀ x ∈ Algebra.adjoin K (Set.range wv), ∀ v ∈ monoSpan K wv D0,
      x * v ∈ monoSpan K wv D0 := by
    intro x hx
    refine Algebra.adjoin_induction (p := fun x _ => ∀ v ∈ monoSpan K wv D0, x * v ∈ monoSpan K wv D0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨l, rfl⟩; exact mul_gen_mem wv D0 hint hdeg l
    · intro r v hv; rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ hv
    · intro x y _ _ hx hy v hv; rw [add_mul]; exact add_mem (hx v hv) (hy v hv)
    · intro x y _ _ hx hy v hv; rw [mul_assoc]; exact hx _ (hy v hv)
  have h1 : (1 : F) ∈ monoSpan K wv D0 := by
    have : mono wv (fun _ => 0) = 1 := by simp [mono]
    rw [← this]
    exact mono_mem_monoSpan wv D0 _ (fun l => lt_of_lt_of_le (minpoly.natDegree_pos (hint l)) (hdeg l))
  simpa using hmul x hx 1 h1

theorem exists_mono_basis (wv : Fin t → F) (D0 : ℕ) (hint : ∀ l, IsIntegral K (wv l))
    (hdeg : ∀ l, (minpoly K (wv l)).natDegree ≤ D0)
    [FiniteDimensional K (IntermediateField.adjoin K (Set.range wv))] :
    ∃ B : Module.Basis (Fin (Module.finrank K (IntermediateField.adjoin K (Set.range wv)))) K
        (IntermediateField.adjoin K (Set.range wv)),
      ∀ i, ∃ e : Fin t → ℕ, (∀ l, e l < D0) ∧ ((B i : IntermediateField.adjoin K (Set.range wv)) : F) = mono wv e := by
  classical
  set L := IntermediateField.adjoin K (Set.range wv) with hL
  have hmonoL : ∀ e : Fin t → ℕ, mono wv e ∈ L := fun e =>
    prod_mem fun l _ => pow_mem (IntermediateField.subset_adjoin K (Set.range wv) ⟨l, rfl⟩) _
  set Ms : Set L := {x | ∃ e : Fin t → ℕ, (∀ l, e l < D0) ∧ (x : F) = mono wv e} with hMs
  have hspan : Submodule.span K Ms = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (x : F) ∈ Algebra.adjoin K (Set.range wv) := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun y hy => by obtain ⟨l, rfl⟩ := hy; exact (hint l).isAlgebraic)]
      exact x.2
    have h1 := adjoin_sub_monoSpan wv D0 hint hdeg _ hx
    have hmap : monoSpan K wv D0 = Submodule.map L.val.toLinearMap (Submodule.span K Ms) := by
      rw [Submodule.map_span]
      unfold monoSpan
      congr 1
      ext y
      constructor
      · rintro ⟨e, he, rfl⟩; exact ⟨⟨mono wv e, hmonoL e⟩, ⟨e, he, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨e, he, hz⟩, rfl⟩; exact ⟨e, he, hz⟩
    rw [hmap] at h1
    obtain ⟨y, hy, hyx⟩ := h1
    have : y = x := Subtype.ext hyx
    rwa [this] at hy
  obtain ⟨b, hbM, hbspan, hli⟩ := exists_linearIndependent K Ms
  let B0 : Module.Basis b K L := Module.Basis.mk hli (by
    rw [Subtype.range_coe, hbspan, hspan])
  haveI : Finite b := Module.Finite.finite_basis B0
  haveI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank K L := (Module.finrank_eq_card_basis B0).symm
  let eq : Fin (Module.finrank K L) ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨B0.reindex eq.symm, fun i => ?_⟩
  have : (B0.reindex eq.symm) i = (eq i : L) := by
    simp [Module.Basis.reindex_apply, B0]
  rw [this]
  exact hbM (eq i).2

end Mono

end

end ZilberPinkCurves.HasseVar
