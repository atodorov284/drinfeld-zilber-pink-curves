module

public import DrinfeldZilberPinkLowDim.Proofs.Sec7Parameters

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:parameters`(a) for given block charts with `|W| ≤ c_W`

`parameters_chart_gen`: adapted from `ZilberPinkLowDim.Sec7Proofs.parameters_chart`
(`Proofs/Sec7Parameters.lean`). The block charts are supplied (`hblock`, pivots in the
`G_J`-columns, entries `≤ c_W` instead of `≤ 1`), and the constants scale with `c_W`.
-/

universe u v w

namespace ZilberPinkCurves.BHParamChart

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid ZilberPinkLowDim.Sec7Proofs

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- Adapted from `ZilberPinkLowDim.Sec7Proofs.parameters_chart`. -/
theorem parameters_chart_gen (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K) (P : PeriodData G Ki)
    (qQ : Fin G.n → Bool) (cW : ℝ) (hcW : 1 ≤ cW) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (x : Fin G.n → Kb) (k : Fin G.cd.ℓ → ℕ)
      (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq) (t : Fin G.n → Kb),
      IsTorsRelBasis G Kb x k N → a ≠ 0 → G.Phi Kb a t = 0 →
      x ∈ transl t (idComp (kerRows G Kb N)) →
      (∀ lam, ∃ (piv : Fin (k lam) ↪ G.Idx lam) (W : Fin (k lam) → G.Idx lam → Kb)
        (B : Fin (k lam) → Fin (k lam) → Kb) (m₀ : Polynomial Fq),
        (∀ i', qQ (piv i').1 = false) ∧ (∀ i j, W i j ∈ G.E lam) ∧
        (∀ i (c : G.Idx lam), c ∉ Set.range piv → ‖algebraMap Kb Ki (W i c)‖ ≤ cW) ∧
        (∀ i i', W i (piv i') = if i = i' then 1 else 0) ∧
        (∀ i j, W i j = ∑ i', B i i' * N lam i' j 0) ∧
        (∀ i i'', ∑ i', N lam i (piv i') 0 * B i' i'' = if i = i'' then 1 else 0) ∧
        m₀ ≠ 0 ∧ (∀ i i', polyToK (Fq := Fq) (Kb := Kb) m₀ * B i i' ∈ endDiffs (G.cd.ψ lam)) ∧
        ∀ X : ℝ, 1 ≤ X → (∀ i j, absE (G.E lam) (N lam i j 0) ≤ X) →
          (Fintype.card Fq : ℝ) ^ m₀.natDegree ≤ X ^ (k lam * eDeg G lam)) →
      ∃ (ch : Chart G) (M : ch.MIdx → RatFunc Fq) (δ : Polynomial Fq),
        (∀ lam i, qQ (ch.piv lam i).1 = false) ∧ (∀ lam, ch.s lam = k lam) ∧
        (∀ lam i c', ‖ch.Mof P (ch.ptK (Sum.elim M 0)) lam i c'‖ ≤ cW) ∧
        (∀ z : Fin G.n → Ki,
          (∀ lam (i : Fin (k lam)), ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i j 0) * z j.1 = 0) ↔
            ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z = 0) ∧
        (∀ b, ‖algebraMap (RatFunc Fq) Ki (M b)‖ ≤ c) ∧
        multHeightT Fq M ≤ c * cxPair' G N a ^ c ∧
        δ ≠ 0 ∧ (Fintype.card Fq : ℝ) ^ δ.natDegree ≤ c * cxPair' G N a ^ c ∧
        ∀ (r : ch.RIdx), ∃ C : Fin (k r.1) → Kb,
          (∀ i, algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) δ) * C i ∈ endDiffs (G.cd.ψ r.1)) ∧
          ∀ z : Fin G.n → Ki, ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z r =
            ∑ i, algebraMap Kb Ki (C i) *
              ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i j 0) * z j.1 := by
  classical
  obtain ⟨cε, hcε, hnormε⟩ := exists_norm_le_eps G P
  have hcεW : 0 ≤ cε * cW := mul_nonneg hcε.le (by linarith)
  obtain ⟨d₀, hd₀, hden⟩ := exists_denom_eps G P
  have hq1 : (1 : ℝ) < Fintype.card Fq := ZilberPink.Infra.FFHeight.one_lt_card Fq
  set q : ℝ := (Fintype.card Fq : ℝ)
  set K₀ : ℕ := G.cd.ℓ * (G.n * ∑ lam, eDeg G lam)
  set Dq : ℝ := q ^ d₀.natDegree
  have hDq : 1 ≤ Dq := one_le_pow₀ hq1.le
  have hDq2 : 1 ≤ Dq ^ 2 := one_le_pow₀ hDq
  set c : ℝ := max (K₀ : ℝ) (Dq ^ 2 * (1 + cε * cW))
  have hc1 : 1 ≤ c := le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_right hDq2 (by linarith : (0:ℝ) ≤ 1 + cε * cW)])
  have hcK : (K₀ : ℝ) ≤ c := le_max_left _ _
  have hcD : Dq ^ 2 * (1 + cε * cW) ≤ c := le_max_right _ _
  refine ⟨c, hc1, fun x k N a t hN ha ht hx hblock => ?_⟩
  -- blocks
  have hA : ∀ lam i j, N lam i j 0 ∈ endDiffs (G.cd.ψ lam) := fun lam i j =>
    ⟨N lam i j, (hN lam).1 i j, rfl⟩
  choose piv W B m₀ hpivJ hWE hW1 hWpiv hWB hBinv hm₀ hm₀B hm₀deg using hblock
  let ch : Chart G := ⟨k, piv⟩
  choose coord hcoord using fun lam (w : G.E lam) => eps_coord_exists G P lam w.1 w.2
  let M : ch.MIdx → RatFunc Fq := fun b => coord b.1 ⟨W b.1 b.2.2.1 b.2.2.2.1, hWE _ _ _⟩ b.2.1
  set δ : Polynomial Fq := d₀ * ∏ lam, m₀ lam with hδdef
  have hδ0 : δ ≠ 0 := mul_ne_zero hd₀ (Finset.prod_ne_zero_iff.mpr fun lam _ => hm₀ lam)
  have hMof : ∀ lam i (c' : ch.NP lam), ch.Mof P (ch.ptK (Sum.elim M 0)) lam i c' =
      algebraMap Kb Ki (W lam i c'.1) := by
    intro lam i c'
    have h := hcoord lam ⟨W lam i c'.1, hWE _ _ _⟩
    unfold Chart.Mof
    conv_rhs => rw [show W lam i c'.1 = _ from h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply (RatFunc Fq) Kb Ki, mul_comm]
    rfl
  have hrowEq : ∀ (r : ch.RIdx) (z : Fin G.n → Ki),
      ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z r =
        ∑ i', algebraMap Kb Ki (B r.1 r.2 i') *
          ∑ j : G.Idx r.1, algebraMap Kb Ki (N r.1 i' j 0) * z j.1 := fun r z =>
    rowEq_eq_of_block G ch _ r (fun i j => N r.1 i j 0) (W r.1) (B r.1)
      (fun c' => hMof r.1 r.2 c') (fun i' => hWpiv r.1 r.2 i') (fun j => hWB r.1 r.2 j) z
  -- `X = cxPair`
  set X := cxPair' G N a
  have hX1 : 1 ≤ X := one_le_cxPair' G N a
  have hNX : ∀ lam i j, absE (G.E lam) (N lam i j 0) ≤ X := by
    intro lam i j
    refine le_trans ?_ (le_max_left _ _)
    unfold rowsNorm
    refine le_trans ?_ (le_ciSup (f := fun lam : Fin G.cd.ℓ => ⨆ (i : Fin (k lam)) (j : G.Idx lam),
      absE (G.E lam) (N lam i j 0)) (Set.finite_range _).bddAbove lam)
    refine le_trans ?_ (le_ciSup (f := fun i : Fin (k lam) => ⨆ (j : G.Idx lam),
      absE (G.E lam) (N lam i j 0)) (Set.finite_range _).bddAbove i)
    exact le_ciSup (f := fun j : G.Idx lam => absE (G.E lam) (N lam i j 0))
      (Set.finite_range _).bddAbove j
  have hk : ∀ lam, k lam ≤ G.n := fun lam => by
    have h1 := Fintype.card_le_of_embedding (piv lam)
    rw [Fintype.card_fin] at h1
    exact h1.trans ((Fintype.card_subtype_le _).trans (Fintype.card_fin G.n).le)
  have hm₀X : ∀ lam, q ^ (m₀ lam).natDegree ≤ X ^ (G.n * ∑ lam, eDeg G lam) := by
    intro lam
    refine (hm₀deg lam X hX1 (hNX lam)).trans (pow_le_pow_right₀ hX1 ?_)
    exact Nat.mul_le_mul (hk lam) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ lam))
  have hprod : q ^ (∏ lam, m₀ lam).natDegree ≤ X ^ K₀ := by
    rw [Polynomial.natDegree_prod _ _ fun lam _ => hm₀ lam, ← Finset.prod_pow_eq_pow_sum]
    calc ∏ lam, q ^ (m₀ lam).natDegree ≤ ∏ _lam : Fin G.cd.ℓ, X ^ (G.n * ∑ lam, eDeg G lam) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun lam _ => hm₀X lam)
      _ = X ^ K₀ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
            mul_comm]
  have hXK : X ^ K₀ ≤ X ^ c := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hX1 hcK
  have hδdeg : q ^ δ.natDegree ≤ Dq * X ^ K₀ := by
    rw [hδdef, Polynomial.natDegree_mul hd₀ (Finset.prod_ne_zero_iff.mpr fun lam _ => hm₀ lam),
      pow_add]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  -- `δ B` has entries in `B_λ`
  have hpolyK : ∀ (lam : Fin G.cd.ℓ) (f : Polynomial Fq),
      polyToK (Fq := Fq) (Kb := Kb) f ∈ endDiffs (G.cd.ψ lam) :=
    fun lam f => ParamConstr.polyToK_mem_endDiffs _ (G.cd.ψ_s lam) f
  have hδB : ∀ lam i i', polyToK (Fq := Fq) (Kb := Kb) δ * B lam i i' ∈ endDiffs (G.cd.ψ lam) := by
    intro lam i i'
    have : δ = (d₀ * ∏ μ ∈ Finset.univ.erase lam, m₀ μ) * m₀ lam := by
      rw [hδdef, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ lam)]
    rw [this, map_mul, mul_assoc]
    exact endDiffs_mul (hpolyK lam _) (hm₀B lam i i')
  refine ⟨ch, M, δ, fun lam i => hpivJ lam i, fun lam => rfl, ?_, ?_, ?_, ?_, hδ0, ?_, ?_⟩
  · intro lam i c'
    rw [hMof]; exact hW1 lam i c'.1 c'.2
  · intro z
    constructor
    · intro h0
      funext r
      rw [hrowEq]
      simp [h0 r.1]
    · intro h0 lam i
      have hr : ∀ i', ∑ i'', algebraMap Kb Ki (B lam i' i'') *
          ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i'' j 0) * z j.1 = 0 := fun i' => by
        rw [← hrowEq ⟨lam, i'⟩ z]; exact congrFun h0 ⟨lam, i'⟩
      set v : Fin (k lam) → Ki := fun i'' =>
        ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i'' j 0) * z j.1 with hv
      change v i = 0
      calc v i
          = ∑ i'', (∑ i', algebraMap Kb Ki (N lam i (piv lam i') 0) *
              algebraMap Kb Ki (B lam i' i'')) * v i'' := by
            have hAB : ∀ i'', ∑ i', algebraMap Kb Ki (N lam i (piv lam i') 0) *
                algebraMap Kb Ki (B lam i' i'') = if i = i'' then 1 else 0 := fun i'' => by
              have := congrArg (algebraMap Kb Ki) (hBinv lam i i'')
              rw [map_sum] at this
              simp only [map_mul] at this
              rw [this]; split_ifs <;> simp
            simp only [hAB]
            rw [Finset.sum_eq_single i]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · simp
        _ = ∑ i', algebraMap Kb Ki (N lam i (piv lam i') 0) *
              ∑ i'', algebraMap Kb Ki (B lam i' i'') * v i'' := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := Finset.sum_eq_zero fun i' _ => by
            rw [show (∑ i'', algebraMap Kb Ki (B lam i' i'') * v i'') = 0 from hr i', mul_zero]
  · -- `|M| ≤ c`
    intro b
    obtain ⟨lam, j, i, c'⟩ := b
    have h := hnormε lam (coord lam ⟨W lam i c'.1, hWE _ _ _⟩) j
    have hW : ∑ j, algebraMap Kb Ki (P.ε lam j) *
        algebraMap (RatFunc Fq) Ki (coord lam ⟨W lam i c'.1, hWE _ _ _⟩ j) =
        algebraMap Kb Ki (W lam i c'.1) := by
      rw [← hMof lam i c']; rfl
    rw [hW] at h
    calc ‖algebraMap (RatFunc Fq) Ki (M ⟨lam, j, i, c'⟩)‖ ≤ cε * cW :=
          h.trans (mul_le_mul_of_nonneg_left (hW1 lam i c'.1 c'.2) hcε.le)
      _ ≤ Dq ^ 2 * (1 + cε * cW) := by nlinarith [mul_le_mul_of_nonneg_right hDq2 (by linarith : (0:ℝ) ≤ 1 + cε * cW)]
      _ ≤ c := hcD
  · -- heights of `M`
    have hterm : ∀ b : ch.MIdx, q ^ max (M b).num.natDegree (M b).denom.natDegree ≤
        Dq ^ 2 * (1 + cε * cW) * X ^ K₀ := by
      intro b
      obtain ⟨lam, j, i, c'⟩ := b
      set w : Kb := W lam i c'.1
      set m := coord lam ⟨w, hWE _ _ _⟩
      have hm : w = ∑ j, algebraMap (RatFunc Fq) Kb (m j) * P.ε lam j := hcoord lam ⟨w, hWE _ _ _⟩
      have hY : polyToK (Fq := Fq) (Kb := Kb) δ * w ∈ endDiffs (G.cd.ψ lam) := by
        rw [show w = W lam i c'.1 from rfl, hWB, Finset.mul_sum]
        refine Finset.sum_induction _ (· ∈ endDiffs (G.cd.ψ lam)) (fun _ _ => endDiffs_add)
          (by simpa using hpolyK lam 0) fun i' _ => ?_
        rw [← mul_assoc]
        exact endDiffs_mul (hδB lam i i') (hA lam i' c'.1)
      obtain ⟨aa, haa⟩ := hden lam _ hY
      have hcoef : m = fun j => algebraMap (Polynomial Fq) (RatFunc Fq) (aa j) /
          algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ) := by
        have hd : algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mul_ne_zero hd₀ hδ0)
        apply eps_coord_unique G P lam
        have hk2 : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f =
            algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) f) := fun _ => rfl
        apply mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).mpr hd)
        rw [← hm]
        have hc : algebraMap (RatFunc Fq) Kb (algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ)) * w =
            polyToK (Fq := Fq) (Kb := Kb) d₀ * (polyToK (Fq := Fq) (Kb := Kb) δ * w) := by
          simp only [hk2, map_mul]; ring
        rw [hc, haa, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hd]
        rfl
      have hMb : M ⟨lam, j, i, c'⟩ = m j := rfl
      have hmj : algebraMap (Polynomial Fq) (RatFunc Fq) (d₀ * δ) * m j =
          algebraMap (Polynomial Fq) (RatFunc Fq) (aa j) := by
        rw [hcoef]
        exact mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
          (mul_ne_zero hd₀ hδ0))
      rw [hMb]
      refine (Rigid.pow_max_num_denom_le (d₀ * δ) (aa j) (mul_ne_zero hd₀ hδ0) (m j) hmj).trans ?_
      have hdδ : q ^ (d₀ * δ).natDegree ≤ Dq ^ 2 * X ^ K₀ := by
        rw [Polynomial.natDegree_mul hd₀ hδ0, pow_add]
        calc q ^ d₀.natDegree * q ^ δ.natDegree ≤ Dq * (Dq * X ^ K₀) :=
              mul_le_mul_of_nonneg_left hδdeg (by positivity)
          _ = Dq ^ 2 * X ^ K₀ := by ring
      have hXK0 : 0 ≤ X ^ K₀ := by positivity
      refine max_le ?_ ?_
      · by_cases ha0 : aa j = 0
        · rw [ha0, Polynomial.natDegree_zero, pow_zero]
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hDq2 (by linarith [hcεW]))
            (one_le_pow₀ hX1)
        have hnm : ‖algebraMap (RatFunc Fq) Ki (m j)‖ ≤ cε * cW := by
          have h := hnormε lam m j
          have hW : ∑ j, algebraMap Kb Ki (P.ε lam j) * algebraMap (RatFunc Fq) Ki (m j) =
              algebraMap Kb Ki w := by rw [← hMof lam i c']; rfl
          rw [hW] at h
          exact h.trans (mul_le_mul_of_nonneg_left (hW1 lam i c'.1 c'.2) hcε.le)
        have h1 : q ^ (aa j).natDegree =
            q ^ (d₀ * δ).natDegree * ‖algebraMap (RatFunc Fq) Ki (m j)‖ := by
          rw [← CinfField.norm_algebraMap_polynomial (K := Ki) _ ha0,
            ← CinfField.norm_algebraMap_polynomial (K := Ki) _ (mul_ne_zero hd₀ hδ0), ← hmj,
            map_mul, norm_mul]
        rw [h1]
        calc _ ≤ (Dq ^ 2 * X ^ K₀) * (cε * cW) := mul_le_mul hdδ hnm (norm_nonneg _) (by positivity)
          _ ≤ (Dq ^ 2 * X ^ K₀) * (1 + cε * cW) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = _ := by ring
      · calc _ ≤ Dq ^ 2 * X ^ K₀ := hdδ
          _ ≤ (Dq ^ 2 * X ^ K₀) * (1 + cε * cW) :=
              le_mul_of_one_le_right (by positivity) (by nlinarith)
          _ = _ := by ring
    refine max_le (one_le_mul_of_one_le_of_one_le hc1 (Real.one_le_rpow hX1 (by linarith)))
      (Real.iSup_le (fun b => ?_) (by positivity))
    exact (hterm b).trans (mul_le_mul hcD hXK (by positivity) (by linarith))
  · exact hδdeg.trans (mul_le_mul (by nlinarith [mul_le_mul_of_nonneg_right hDq2 (by linarith : (0:ℝ) ≤ 1 + cε * cW)]) hXK (by positivity) (by linarith))
  · intro r
    exact ⟨B r.1 r.2, fun i => hδB r.1 r.2 i, fun z => hrowEq r z⟩

end

end ZilberPinkCurves.BHParamChart
