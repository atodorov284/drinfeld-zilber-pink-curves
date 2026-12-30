module

public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Pivot form of the parametrization (helper of `lem:normal`)

`param_construction_ext` is a copy of `ZilberPinkLowDim.ParamConstr.param_construction_proof`
(`ZilberPinkLowDim/Proofs/ParamConstruction.lean`) whose conclusion exposes the matrix entries:
the free coordinates `emb R k` are the pivot rows, with a triangular structure.
-/

universe u v w

namespace ZilberPinkLowDim

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink MvPolynomial

noncomputable section

namespace ParamConstr

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- Adapted from `param_construction_proof`: explicit pivot data. -/
theorem param_construction_ext (hG : IsNormalized G) (hmax : HasMaxOrders G) (R : G.RelSys) :
    ∃ (a : Polynomial Fq) (B₁ : ℕ) (M : Fin G.n → Fin R.dim → ℕ → Kb)
      (Bk : Fin R.dim → ℕ → Kb) (gJ : Fin G.n → MvPolynomial (Fin R.dim) Kb),
      a ≠ 0 ∧ (∀ j k l, B₁ < l → M j k l = 0) ∧ (∃ B₂, ∀ k l, B₂ < l → Bk k l = 0) ∧
      (∀ j k, IsMorphG (G.φ (emb R k)) (G.φ j) (M j k)) ∧
      (∀ k k', k' ≠ k → M (emb R k) k' = 0) ∧ (∀ k, M (emb R k) k 0 ≠ 0) ∧
      (∀ k, IsMorphG (G.φ (emb R k)) (G.φ (emb R k)) (Bk k)) ∧
      (∀ (k : Fin R.dim) (z : C), evalAdd (Fintype.card Fq) (Bk k)
        (evalAdd (Fintype.card Fq) (M (emb R k) k) z) =
          evalAdd (Fintype.card Fq) (phiAG (G.φ (emb R k)) a) z) ∧
      (∀ (v : Fin R.dim → C) (j : Fin G.n), polyMap gJ C v j =
        ∑ k, evalAdd (Fintype.card Fq) (M j k) (v k)) ∧
      (∀ x y : Fin R.dim → C, polyMap gJ C (x + y) = polyMap gJ C x + polyMap gJ C y) ∧
      (∀ (a' : Polynomial Fq) (x : Fin R.dim → C),
        polyMap gJ C (fun k => evalAdd (Fintype.card Fq) (phiAG (G.φ (emb R k)) a') (x k)) =
          G.Phi C a' (polyMap gJ C x)) ∧
      Set.range (polyMap gJ C) = R.specialSet C ∧
      {v : Fin R.dim → C | ∀ k, evalAdd (Fintype.card Fq) (phiAG (G.φ (emb R k)) a) (v k) = 0}.Finite := by
  classical
  set e := emb R
  set GH := subProd G e
  have hφψ : ∀ j, G.φ j = G.cd.ψ (G.cd.cls j) := hG.2
  have hGHφ : ∀ k, GH.φ k = G.cd.ψ (G.cd.cls (e k)) := fun k => hφψ (e k)
  -- the common denominator `a`
  obtain ⟨a, ha0, hden⟩ := exists_A_denom G hmax (ι := Fin R.dim × Fin G.n)
    (fun p => G.cd.cls p.2) (fun p => xco R p.1 p.2) (fun p => xco_mem R hG p.1 p.2)
  choose n hn hn0 using fun (k : Fin R.dim) (j : Fin G.n) => hden (k, j)
  choose Bk hBk hBk0 using fun k : Fin R.dim => beta_mem_endDiffs G hG (e k)
  set aK := polyToK (Fq := Fq) (Kb := Kb) a
  -- zero entries
  have hn_zero : ∀ k j, G.cd.cls (e k) ≠ G.cd.cls j → n k j = 0 := by
    intro k j h
    funext l
    refine morph_eq_zero_of_diff _ (hn k j) ?_ l
    rw [hn0, xco_eq_zero_of_cls_ne R k h, mul_zero]
  have hn_emb : ∀ k k', k' ≠ k → n k' (e k) = 0 := by
    intro k k' hk
    funext l
    refine morph_eq_zero_of_diff _ (hn k' (e k)) ?_ l
    rw [hn0]
    change aK * xco R k' (emb R k) = 0
    rw [xco_emb, if_neg hk, mul_zero]
  -- the maps
  obtain ⟨B₁, hB₁⟩ := exists_bound (ι := Fin G.n × Fin R.dim) (fun p => n p.2 p.1)
    (fun p => (hn p.2 p.1).2.2.1)
  obtain ⟨B₂, hB₂⟩ := exists_bound (ι := Fin R.dim × Fin G.n)
    (fun p => if p.2 = e p.1 then Bk p.1 else 0) (fun p => by
      by_cases h : p.2 = e p.1
      · simp only [h, if_true]; exact (hBk p.1).2.2.1
      · exact ⟨0, fun l _ => by simp [h]⟩)
  let M : Fin G.n → Fin GH.n → ℕ → Kb := fun j k => n k j
  let M' : Fin GH.n → Fin G.n → ℕ → Kb := fun k j => if j = e k then Bk k else 0
  have hMB : ∀ j k l, B₁ < l → M j k l = 0 := fun j k l hl => hB₁ (j, k) l hl
  have hM'B : ∀ k j l, B₂ < l → M' k j l = 0 := fun k j l hl => hB₂ (k, j) l hl
  have hMmorph : ∀ j k, IsMorphG (GH.φ k) (G.φ j) (M j k) := by
    intro j k
    by_cases h : G.cd.cls (e k) = G.cd.cls j
    · change IsMorphG (GH.φ k) (G.φ j) (n k j)
      rw [hGHφ k, hφψ j, h]
      exact hn k j
    · change IsMorphG (GH.φ k) (G.φ j) (n k j)
      rw [hn_zero k j h]
      exact isMorphG_zero_any _ _ (GH.s_eq k) (G.s_eq j)
  have hinv : ∀ w, polyMap (endoPoly G GH M' B₂) C (polyMap (endoPoly GH G M B₁) C w) =
      GH.Phi C a w := by
    intro w
    funext k
    rw [polyMap_endoPoly hM'B]
    rw [Finset.sum_eq_single (e k)]
    · change evalAdd _ (if e k = e k then Bk k else 0) _ = evalAdd _ (phiAG (GH.φ k) a) (w k)
      rw [if_pos rfl, polyMap_endoPoly hMB, Finset.sum_eq_single k]
      · let _ := algRC (Fq := Fq) (Kb := Kb) (C := C)
        obtain ⟨N₁, hN₁⟩ := (hBk k).2.2.1
        obtain ⟨N₂, hN₂⟩ := (hn k (e k)).2.2.1
        change evalAdd _ (Bk k) (evalAdd _ (n k (e k)) (w k)) = _
        rw [← evalAdd_addCompG_K (Ω := C) hN₁ hN₂]
        congr 1
        rw [hGHφ k]
        refine morph_eq_of_diff _ (isMorphG_comp_any (hn k (e k)) (hBk k))
          (SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s _) a) ?_
        rw [addCompG_zero_apply, show Bk k 0 = G.β (e k) from hBk0 k,
          show n k (e k) 0 = aK * xco R k (emb R k) from hn0 k (e k)]
        refine Eq.trans ?_ (Invariant.phiAG_zero _ a).symm
        change G.β (e k) * (aK * xco R k (emb R k)) = aK
        erw [xco_emb_self R k]
        rw [mul_comm aK, ← mul_assoc, mul_inv_cancel₀ (G.β_ne_zero _), one_mul]
      · intro k' _ hk'
        change evalAdd _ (n k' (e k)) _ = 0
        rw [hn_emb k k' hk']
        simp [evalAdd]
      · simp
    · intro j _ hj
      change evalAdd _ (if j = e k then Bk k else 0) _ = 0
      rw [if_neg hj]
      simp [evalAdd]
    · simp
  have hrange := range_eq_of_subset G ha0 hinv R rfl (range_subset_of_sat G hG R M B₁ hMB hMmorph
      fun lam c hc k => by
        have h := xco_sat R k lam c hc
        rw [← mul_zero aK, ← h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (c i : Kb) * (G.β i.1 * n k i.1 0) = _
        rw [show n k i.1 0 = aK * xco R k i.1 from hn0 k i.1]
        ring)
  have hlinJ : IsALinear GH G C (endoPoly GH G M B₁) := by
    refine isALinear_endoPoly hMB fun j k => ?_
    by_cases h : G.cd.cls (e k) = G.cd.cls j
    · refine Or.inr ⟨(hGHφ k).trans (by rw [h, hφψ j]), ?_⟩
      change IsMorphG (GH.φ k) (GH.φ k) (n k j)
      rw [hGHφ k, h]
      exact hn k j
    · exact Or.inl (hn_zero k j h)
  have haK : aK ≠ 0 := by
    have : Function.Injective (polyToK (Fq := Fq) (Kb := Kb)) :=
      (algebraMap (RatFunc Fq) Kb).injective.comp
        (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))
    exact fun h => ha0 (this (h.trans (map_zero _).symm))
  refine ⟨a, B₁, M, Bk, endoPoly GH G M B₁, ha0, hMB, ⟨B₂, fun k l hl => ?_⟩,
    fun j k => hMmorph j k, fun k k' hk => hn_emb k k' hk, fun k => ?_, fun k => ?_,
    fun k z => ?_, fun v j => polyMap_endoPoly hMB v j, fun x y => hlinJ.1 x y,
    fun a' x => hlinJ.2 a' x, hrange, ?_⟩
  · simpa [M'] using hM'B k (e k) l hl
  · show n k (e k) 0 ≠ 0
    rw [hn0 k (e k)]
    change aK * xco R k (emb R k) ≠ 0
    rw [xco_emb_self R k]
    exact mul_ne_zero haK (inv_ne_zero (G.β_ne_zero _))
  · rw [hφψ (e k)]
    exact hBk k
  · let _ := algRC (Fq := Fq) (Kb := Kb) (C := C)
    obtain ⟨N₁, hN₁⟩ := (hBk k).2.2.1
    obtain ⟨N₂, hN₂⟩ := (hn k (e k)).2.2.1
    change evalAdd _ (Bk k) (evalAdd _ (n k (e k)) z) = _
    rw [← evalAdd_addCompG_K (Ω := C) hN₁ hN₂]
    congr 1
    rw [hφψ (e k)]
    refine morph_eq_of_diff _ (isMorphG_comp_any (hn k (e k)) (hBk k))
      (SubmoduleLinear.isMorphG_phiAG _ (G.cd.ψ_s _) a) ?_
    rw [addCompG_zero_apply, show Bk k 0 = G.β (e k) from hBk0 k,
      show n k (e k) 0 = aK * xco R k (emb R k) from hn0 k (e k)]
    refine Eq.trans ?_ (Invariant.phiAG_zero _ a).symm
    change G.β (e k) * (aK * xco R k (emb R k)) = aK
    erw [xco_emb_self R k]
    rw [mul_comm aK, ← mul_assoc, mul_inv_cancel₀ (G.β_ne_zero _), one_mul]
  · have hc := Infra.card_ker_Phi (G := GH) (C := C) ha0
    have hne : Nat.card {x : Fin GH.n → C // GH.Phi C a x = 0} ≠ 0 := by
      rw [hc]
      exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ Fintype.card_ne_zero
    have hfin0 : {x : Fin GH.n → C | GH.Phi C a x = 0}.Finite :=
      Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero hne)
    exact hfin0.subset fun v hv => (funext hv : GH.Phi C a v = 0)

end ParamConstr

end

end ZilberPinkLowDim
