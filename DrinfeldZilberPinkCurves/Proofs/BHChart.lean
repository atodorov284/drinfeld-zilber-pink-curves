module

public import DrinfeldZilberPinkLowDim.Infra.Sec7Chart

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# The chart of one block with pivots in a prescribed set of columns (`prop:bh`, *Charts*)

`exists_block_chart_S`: adapted from `ZilberPinkLowDim.Rigid.exists_block_chart`
(`Infra/Sec7Chart.lean`). The pivot minor is the one of largest absolute value among the minors
whose columns satisfy `p`; it is nonzero when the rows restricted to these columns are
independent, and Cramer's rule bounds the entries of `W = A_piv^{-1} A` by `1` on the
non-pivot columns satisfying `p`.
-/

universe u v w

namespace ZilberPinkCurves.BHChart

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid
open scoped IntermediateField

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **The chart of one block, pivots satisfying `p`** (adapted from
`ZilberPinkLowDim.Rigid.exists_block_chart`, `Infra/Sec7Chart.lean`). -/
theorem exists_block_chart_S (lam : Fin G.cd.ℓ) {k : ℕ} (A : Fin k → G.Idx lam → Kb)
    (hA : ∀ i j, A i j ∈ endDiffs (G.cd.ψ lam)) (p : G.Idx lam → Prop) [DecidablePred p]
    (hli : LinearIndependent (G.E lam) (fun i (j : {j // p j}) => A i j.1)) :
    ∃ (piv : Fin k ↪ G.Idx lam) (W : Fin k → G.Idx lam → Kb) (B : Fin k → Fin k → Kb)
      (m₀ : Polynomial Fq), (∀ i', p (piv i')) ∧
      (∀ i j, W i j ∈ G.E lam) ∧
      (∀ i (c : G.Idx lam), p c → c ∉ Set.range piv → ‖algebraMap Kb Ki (W i c)‖ ≤ 1) ∧
      (∀ i i', W i (piv i') = if i = i' then 1 else 0) ∧
      (∀ i j, W i j = ∑ i', B i i' * A i' j) ∧
      (∀ i i'', ∑ i', A i (piv i') * B i' i'' = if i = i'' then 1 else 0) ∧
      m₀ ≠ 0 ∧ (∀ i i', polyToK (Fq := Fq) (Kb := Kb) m₀ * B i i' ∈ endDiffs (G.cd.ψ lam)) ∧
      ∀ X : ℝ, 1 ≤ X → (∀ i j, absE (G.E lam) (A i j) ≤ X) →
        (Fintype.card Fq : ℝ) ^ m₀.natDegree ≤ X ^ (k * eDeg G lam) := by
  classical
  have hs := G.cd.ψ_s lam
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) hs
  have hAE : ∀ i j, A i j ∈ G.E lam := fun i j => ParamConstr.endDiffs_subset_endField _ (hA i j)
  let S : Subring Kb :=
    { carrier := endDiffs (G.cd.ψ lam)
      mul_mem' := endDiffs_mul
      add_mem' := endDiffs_add
      one_mem' := by simpa using ParamConstr.polyToK_mem_endDiffs _ hs 1
      zero_mem' := by simpa using ParamConstr.polyToK_mem_endDiffs _ hs 0
      neg_mem' := fun {x} hx => by
        simpa using endDiffs_mul (ParamConstr.polyToK_mem_endDiffs _ hs (-1)) hx }
  have hpS : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f ∈ S :=
    fun f => ParamConstr.polyToK_mem_endDiffs _ hs f
  have hSE : ∀ x ∈ S, x ∈ G.E lam := fun x hx => ParamConstr.endDiffs_subset_endField _ hx
  set minor : (Fin k ↪ G.Idx lam) → Kb := fun e => (Matrix.of fun i i' => A i (e i')).det
  obtain ⟨e₀', he₀'⟩ := exists_minor_ne_zero (G.E lam) (fun i (j : {j // p j}) => A i j.1)
    (fun i j => hAE i j.1) hli
  set e₀ : Fin k ↪ G.Idx lam := e₀'.trans (Function.Embedding.subtype p)
  have he₀ : minor e₀ ≠ 0 := he₀'
  have he₀S : e₀ ∈ Finset.univ.filter (fun e : Fin k ↪ G.Idx lam => ∀ i, p (e i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i => (e₀' i).2
  obtain ⟨piv, hpivS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun e : Fin k ↪ G.Idx lam => ∀ i, p (e i)))
    (fun e => ‖algebraMap Kb Ki (minor e)‖) ⟨e₀, he₀S⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpivS
  set Am : Matrix (Fin k) (Fin k) Kb := Matrix.of fun i i' => A i (piv i')
  set D := Am.det with hDdef
  have hDpos : 0 < ‖algebraMap Kb Ki D‖ := by
    have := hmax e₀ he₀S
    have hpos : 0 < ‖algebraMap Kb Ki (minor e₀)‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap Kb Ki).injective).mpr he₀)
    exact lt_of_lt_of_le hpos this
  have hD : D ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero] at hDpos; exact lt_irrefl _ hDpos
  have hDu : IsUnit D := Ne.isUnit hD
  set B := Am⁻¹ with hBdef
  -- entries in `S`
  set AmS : Matrix (Fin k) (Fin k) S := Matrix.of fun i i' => ⟨A i (piv i'), hA i (piv i')⟩
  have hAmS : S.subtype.mapMatrix AmS = Am := by ext i i'; rfl
  have hadj : ∀ i i', Am.adjugate i i' ∈ S := by
    intro i i'
    rw [← hAmS, ← RingHom.map_adjugate]
    exact (AmS.adjugate i i').2
  have hDS : D ∈ S := by
    rw [hDdef, ← hAmS, ← RingHom.map_det]
    exact (AmS.det).2
  have hB : ∀ i i', B i i' = D⁻¹ * Am.adjugate i i' := by
    intro i i'
    rw [hBdef, Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  have hBAm : B * Am = 1 := Matrix.nonsing_inv_mul Am hDu
  have hAmB : Am * B = 1 := Matrix.mul_nonsing_inv Am hDu
  set W : Fin k → G.Idx lam → Kb := fun i j => ∑ i', B i i' * A i' j with hWdef
  -- `m₀`
  letI alg : Algebra (Polynomial Fq) Kb := (polyToK (Fq := Fq) (Kb := Kb)).toAlgebra
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : IsIntegral (Polynomial Fq) D := by
    obtain ⟨b, hb, hbD⟩ := hDS
    rw [← hbD]
    exact Infra.EndoDegree.endDiff_isIntegral (G.cd.ψ lam) hs hb
  set P := minpoly (Polynomial Fq) D with hPdef
  have hPk : minpoly (RatFunc Fq) D = P.map (algebraMap (Polynomial Fq) (RatFunc Fq)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc Fq) hint
  have hintk : IsIntegral (RatFunc Fq) D := Algebra.IsIntegral.isIntegral D
  have hm₀k : algebraMap (Polynomial Fq) (RatFunc Fq) (P.coeff 0) =
      (minpoly (RatFunc Fq) D).coeff 0 := by rw [hPk, Polynomial.coeff_map]
  have hm₀ : P.coeff 0 ≠ 0 := fun h => minpoly.coeff_zero_ne_zero hintk hD (by
    rw [← hm₀k, h, map_zero])
  have hsplit : polyToK (Fq := Fq) (Kb := Kb) (P.coeff 0) = -(Polynomial.aeval D P.divX * D) := by
    have h := congrArg (Polynomial.aeval D) (Polynomial.divX_mul_X_add P)
    rw [minpoly.aeval, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    change Polynomial.aeval D P.divX * D + polyToK (P.coeff 0) = 0 at h
    linear_combination h
  have hqS : Polynomial.aeval D P.divX ∈ S := by
    rw [Polynomial.aeval_eq_sum_range]
    refine S.sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact S.mul_mem (hpS _) (S.pow_mem hDS _)
  refine ⟨piv, W, B, P.coeff 0, hpivS, ?_, ?_, ?_, fun i j => rfl, ?_, hm₀, ?_, ?_⟩
  · -- entries in `E`
    intro i j
    refine (G.E lam).sum_mem fun i' _ => (G.E lam).mul_mem ?_ (hAE _ _)
    rw [hB]
    exact (G.E lam).mul_mem ((G.E lam).inv_mem (hSE _ hDS)) (hSE _ (hadj _ _))
  · -- Cramer
    intro i c hpc hc
    have hinj : Function.Injective (Function.update (⇑piv) i c) := by
      intro a b hab
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact absurd ⟨b, hab.symm⟩ hc
      · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact absurd ⟨a, hab⟩ hc
      · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact piv.injective hab
    let piv' : Fin k ↪ G.Idx lam := ⟨Function.update (⇑piv) i c, hinj⟩
    have hupd : Am.updateCol i (fun i'' => A i'' c) = Matrix.of fun i'' i' => A i'' (piv' i') := by
      ext i'' i'
      simp only [Matrix.updateCol_apply, Matrix.of_apply, piv', Function.Embedding.coeFn_mk,
        Function.update_apply, Am]
      split_ifs <;> rfl
    have hWc : W i c = D⁻¹ * minor piv' := by
      have h1 : W i c = D⁻¹ * Matrix.mulVec Am.adjugate (fun i'' => A i'' c) i := by
        simp only [hWdef, hB, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [h1, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, hupd]
    rw [hWc, map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hDpos, mul_one]
    refine hmax piv' ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i'
    simp only [piv', Function.Embedding.coeFn_mk, Function.update_apply]
    split_ifs
    · exact hpc
    · exact hpivS i'
  · intro i i'
    have := congrFun (congrFun hBAm i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  · intro i i''
    have := congrFun (congrFun hAmB i) i''
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  · intro i i'
    rw [hB, hsplit]
    have : -(Polynomial.aeval D P.divX * D) * (D⁻¹ * Am.adjugate i i') =
        -(Polynomial.aeval D P.divX * Am.adjugate i i') := by
      field_simp
    rw [this]
    exact S.neg_mem (S.mul_mem hqS (hadj i i'))
  · -- degree bound
    intro X hX hAX
    have hq1 : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
    have hDE : D ∈ G.E lam := hSE D hDS
    set DE : G.E lam := ⟨D, hDE⟩
    -- `|D| ≤ X^k`
    set AmE : Matrix (Fin k) (Fin k) (G.E lam) := Matrix.of fun i i' => ⟨A i (piv i'), hAE _ _⟩
    have hAmE : ((G.E lam).val : G.E lam →+* Kb).mapMatrix AmE = Am := by ext i i'; rfl
    have hdetE : AmE.det = DE := by
      apply Subtype.ext
      change ((G.E lam).val : G.E lam →+* Kb) AmE.det = D
      rw [RingHom.map_det, hAmE]
    have habs : absE (G.E lam) D ≤ X ^ k := by
      change Sec5.absEAbv G lam DE ≤ X ^ k
      rw [← hdetE, Matrix.det_apply]
      refine Sec5.absEAbv_sum_le G lam _ _ (by positivity) fun σ _ => ?_
      have hprod : Sec5.absEAbv G lam (∏ i, AmE (σ i) i) ≤ X ^ k := by
        rw [map_prod]
        calc ∏ i, Sec5.absEAbv G lam (AmE (σ i) i) ≤ ∏ _i : Fin k, X :=
              Finset.prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg _ _) fun i _ => hAX _ _
          _ = X ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
      · rwa [one_smul]
      · rwa [Units.neg_smul, one_smul, AbsoluteValue.map_neg]
    -- `q^{deg m₀} ≤ |D|^{[E:k]}`
    have hDE0 : DE ≠ 0 := fun h => hD (congrArg Subtype.val h)
    have hintE : IsIntegral (RatFunc Fq) DE := Algebra.IsIntegral.isIntegral DE
    set Pk := minpoly (RatFunc Fq) DE
    have hPkD : Pk = minpoly (RatFunc Fq) D :=
      (minpoly.algebraMap_eq (algebraMap (G.E lam) Kb).injective DE).symm
    set d := Pk.natDegree
    have : Module.Free (RatFunc Fq)⟮DE⟯ (G.E lam) := Module.Free.of_divisionRing _ _
    have : Module.Finite (RatFunc Fq)⟮DE⟯ (G.E lam) :=
      Module.Finite.of_restrictScalars_finite (RatFunc Fq) _ _
    set mm := Module.finrank (RatFunc Fq)⟮DE⟯ (G.E lam)
    have hnorm : Algebra.norm (RatFunc Fq) DE = ((-1) ^ d * Pk.coeff 0) ^ mm := by
      rw [Algebra.norm_eq_norm_adjoin (RatFunc Fq) DE]
      congr 1
      have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
        (IntermediateField.adjoin.powerBasis hintE)
      simpa [IntermediateField.adjoin.powerBasis, IntermediateField.minpoly_gen] using this
    have hm0 : 0 < mm := Module.finrank_pos
    have hc0 : Pk.coeff 0 = algebraMap (Polynomial Fq) (RatFunc Fq) (P.coeff 0) := by
      rw [hPkD, hm₀k]
    have hdeg : RatFunc.intDegree (Algebra.norm (RatFunc Fq) DE) = mm * (P.coeff 0).natDegree := by
      rw [hnorm, hc0]
      have h1 : ∀ j : ℕ, RatFunc.intDegree ((-1 : RatFunc Fq) ^ j) = 0 := by
        intro j
        rcases neg_one_pow_eq_or (RatFunc Fq) j with h | h <;> rw [h]
        · exact RatFunc.intDegree_one
        · rw [RatFunc.intDegree_neg, RatFunc.intDegree_one]
      have hne : algebraMap (Polynomial Fq) (RatFunc Fq) (P.coeff 0) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hm₀
      have hpow : ∀ (z : RatFunc Fq), z ≠ 0 → ∀ j : ℕ,
          RatFunc.intDegree (z ^ j) = j * RatFunc.intDegree z := by
        intro z hz j
        induction j with
        | zero => simp [RatFunc.intDegree_one]
        | succ j ih =>
          rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hz) hz, ih]; push_cast; ring
      rw [hpow _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne),
        RatFunc.intDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne, h1, zero_add,
        RatFunc.intDegree_polynomial]
    have he0 : (0 : ℝ) < Module.finrank (RatFunc Fq) (G.E lam) := by
      exact_mod_cast Module.finrank_pos
    have habsE : absE (G.E lam) D ^ (eDeg G lam) =
        (Fintype.card Fq : ℝ) ^ (mm * (P.coeff 0).natDegree) := by
      have hmem : D ∈ G.E lam ∧ D ≠ 0 := ⟨hDE, hD⟩
      unfold absE
      rw [dif_pos hmem]
      have ex : (⟨D, hmem.1⟩ : G.E lam) = DE := rfl
      rw [ex, hdeg, eDeg, ← Real.rpow_natCast _ (Module.finrank (RatFunc Fq) (G.E lam)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_natCast _ (mm * (P.coeff 0).natDegree)]
      congr 1
      rw [div_mul_cancel₀ _ he0.ne']
      push_cast
      ring
    calc (Fintype.card Fq : ℝ) ^ (P.coeff 0).natDegree
        ≤ (Fintype.card Fq : ℝ) ^ (mm * (P.coeff 0).natDegree) :=
          pow_le_pow_right₀ hq1.le (Nat.le_mul_of_pos_left _ hm0)
      _ = absE (G.E lam) D ^ (eDeg G lam) := habsE.symm
      _ ≤ (X ^ k) ^ (eDeg G lam) := pow_le_pow_left₀ (Sec5.absE_nonneg _ _) habs _
      _ = X ^ (k * eDeg G lam) := (pow_mul X k _).symm

end

end ZilberPinkCurves.BHChart
