module

public import DrinfeldZilberPinkCurves.Infra.ReducedHt

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# A basis of maximal determinant in the unit ball of `Hgt` (`cor:reduced`)

Given `Hgt ≥ κ |·|^r`, the unit ball `U = {Hgt ≤ 1}` of `E_λ^t` is bounded, so `|det(v_1, …, v_t)|`
is bounded on `U^t`. Its values lie in `q^{ℤ/d}`, so a maximum is attained. With `p(x) = |V⁻¹ x|`
(coordinates in the basis `v`), Cramer's rule gives `p ≤ 1` on `U`, hence `p^r ≤ q^r Hgt`, and
`Hgt ≤ t p^r` by subadditivity. (Manuscript, proof of `cor:reduced`; here over `E_λ` instead of
`E_{λ,∞}`, using the discreteness of `|·|` on `E_λ` in place of compactness.)
-/

universe v w

namespace ZilberPinkCurves.ReducedBasis

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5 ReducedHt
open scoped Matrix

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable {G : ProdModule Fq Kb} {lam : Fin G.cd.ℓ} {t : ℕ} (u : Fin t → Kb)

/-- The matrix with columns `v_l`. -/
def colMat (v : Fin t → Fin t → G.E lam) : Matrix (Fin t) (Fin t) (G.E lam) :=
  Matrix.of fun i l => v l i

/-- The unit ball of `Hgt`. -/
def InU (x : Fin t → G.E lam) : Prop := Hgt G lam u x ≤ 1

theorem bdd_of_InU {κ : ℝ} (hκ : 0 < κ)
    (hpd : ∀ x : Fin t → G.E lam, κ * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r ≤ Hgt G lam u x)
    {x : Fin t → G.E lam} (hx : InU u x) : ‖coeVec G lam x‖ ≤ max 1 κ⁻¹ := by
  by_contra h
  push Not at h
  have h1 : 1 < ‖coeVec G lam x‖ := (le_max_left _ _).trans_lt h
  have h2 : κ⁻¹ < ‖coeVec G lam x‖ := (le_max_right _ _).trans_lt h
  have h3 : ‖coeVec G lam x‖ ≤ ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r :=
    le_self_pow₀ h1.le (G.cd.ψ lam).r_pos.ne'
  have h4 : 1 < κ * ‖coeVec G lam x‖ := by
    rw [← mul_inv_cancel₀ hκ.ne']; exact mul_lt_mul_of_pos_left h2 hκ
  have := hpd x
  unfold InU at hx
  nlinarith

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] in
/-- `|e| = q^{k/d}` with `k ∈ ℤ` for `e ≠ 0`. -/
theorem absEAbv_eq (e : G.E lam) (he : e ≠ 0) :
    absEAbv G lam e = (Fintype.card Fq : ℝ) ^
      ((RatFunc.intDegree (Algebra.norm (RatFunc Fq) e) : ℝ) /
        (Module.finrank (RatFunc Fq) (G.E lam) : ℝ)) := by
  have h : (e : Kb) ∈ G.E lam ∧ (e : Kb) ≠ 0 := ⟨e.2, fun h0 => he (Subtype.ext h0)⟩
  show absE (G.E lam) (e : Kb) = _
  unfold absE
  rw [dif_pos h]

theorem absEAbv_polyE_X : absEAbv G lam (Sec5PosCurves.polyE G lam Polynomial.X) =
    (Fintype.card Fq : ℝ) := by
  rw [← norm_coeE_eq, Sec5PosCurves.norm_coeE_polyE G lam _ Polynomial.X_ne_zero,
    Polynomial.natDegree_X, pow_one]

theorem polyE_X_ne_zero : Sec5PosCurves.polyE G lam Polynomial.X ≠ 0 := by
  intro h
  have := absEAbv_polyE_X (G := G) (lam := lam)
  rw [h, AbsoluteValue.map_zero] at this
  have hq : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  linarith

/-- An element of `E_λ` of absolute value `q^k`, `k ∈ ℤ`. -/
theorem absEAbv_thetaZpow (k : ℤ) :
    absEAbv G lam (Sec5PosCurves.polyE G lam Polynomial.X ^ k) = (Fintype.card Fq : ℝ) ^ k := by
  rw [map_zpow₀, absEAbv_polyE_X]

theorem colMat_updateCol (v : Fin t → Fin t → G.E lam) (l : Fin t) (x : Fin t → G.E lam) :
    (colMat v).updateCol l x = colMat (Function.update v l x) := by
  ext i k
  simp only [Matrix.updateCol_apply, colMat, Matrix.of_apply, Function.update_apply]
  split_ifs <;> rfl

theorem colMat_mulVec (v : Fin t → Fin t → G.E lam) (c : Fin t → G.E lam) :
    colMat v *ᵥ c = ∑ l, c l • v l := by
  funext i
  simp [Matrix.mulVec, dotProduct, colMat, Finset.sum_apply, mul_comm]

/-- A basis of maximal determinant in `U^t`. -/
theorem exists_maxdet (hmax : HasMaxOrders G) {κ : ℝ} (hκ : 0 < κ)
    (hpd : ∀ x : Fin t → G.E lam, κ * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r ≤ Hgt G lam u x) :
    ∃ v : Fin t → Fin t → G.E lam, (∀ l, InU u (v l)) ∧ (colMat v).det ≠ 0 ∧
      ∀ v' : Fin t → Fin t → G.E lam, (∀ l, InU u (v' l)) →
        absEAbv G lam (colMat v').det ≤ absEAbv G lam (colMat v).det := by
  classical
  have : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  set d : ℝ := (Module.finrank (RatFunc Fq) (G.E lam) : ℝ) with hd
  have hd0 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hq1 : (1 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.one_lt_card
  set kdeg : G.E lam → ℤ := fun e => RatFunc.intDegree (Algebra.norm (RatFunc Fq) e)
  set Rb := max 1 κ⁻¹
  set Bd : ℝ := (Fintype.card (Fin t)).factorial • Rb ^ Fintype.card (Fin t)
  have hdetle : ∀ v' : Fin t → Fin t → G.E lam, (∀ l, InU u (v' l)) →
      absEAbv G lam (colMat v').det ≤ Bd := by
    intro v' hv'
    refine Matrix.det_le fun i l => ?_
    exact (norm_coeVec_ge (v' l) i).trans (bdd_of_InU u hκ hpd (hv' l))
  obtain ⟨N2, hN2⟩ := pow_unbounded_of_one_lt Bd hq1
  set Kset : Set ℤ := {k | ∃ v' : Fin t → Fin t → G.E lam, (∀ l, InU u (v' l)) ∧
    (colMat v').det ≠ 0 ∧ kdeg (colMat v').det = k}
  have hbdd : ∀ k ∈ Kset, k ≤ (N2 : ℤ) * Module.finrank (RatFunc Fq) (G.E lam) := by
    rintro k ⟨v', hv', hdet, rfl⟩
    have h1 := hdetle v' hv'
    rw [absEAbv_eq _ hdet] at h1
    have h2 : (Fintype.card Fq : ℝ) ^ ((kdeg (colMat v').det : ℝ) / d) <
        (Fintype.card Fq : ℝ) ^ ((N2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact h1.trans_lt hN2
    rw [Real.rpow_lt_rpow_left_iff hq1, div_lt_iff₀ hd0] at h2
    have : (kdeg (colMat v').det : ℝ) ≤ ((N2 : ℤ) * Module.finrank (RatFunc Fq) (G.E lam) : ℤ) := by
      push_cast; rw [hd] at h2; linarith
    exact_mod_cast this
  -- a point of `U^t` with nonzero determinant
  set Sh := ∑ l, hhatBlock G lam (u l)
  have hS0 : 0 ≤ Sh := Finset.sum_nonneg fun l _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Sh + 1) hq1
  set c : G.E lam := (Sec5PosCurves.polyE G lam (Polynomial.X ^ N))⁻¹
  have hc : absEAbv G lam c = ((Fintype.card Fq : ℝ) ^ N)⁻¹ := by
    rw [map_inv₀, ← norm_coeE_eq,
      Sec5PosCurves.norm_coeE_polyE G lam _ (pow_ne_zero _ Polynomial.X_ne_zero),
      Polynomial.natDegree_X_pow]
  have hc1 : absEAbv G lam c ≤ 1 := by
    rw [hc]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
  have hcS : absEAbv G lam c * Sh ≤ 1 := by
    rw [hc, inv_mul_le_iff₀ (by positivity)]; linarith
  have hc0 : c ≠ 0 := by
    intro h; rw [h, AbsoluteValue.map_zero] at hc
    exact (inv_pos.mpr (pow_pos (by linarith) N)).ne hc
  set v0 : Fin t → Fin t → G.E lam := fun l => c • (Pi.single l 1 : Fin t → G.E lam)
  have hv0U : ∀ l, InU u (v0 l) := by
    intro l
    refine (Hgt_le_norm u hmax _).trans ?_
    have hn : ‖coeVec G lam (v0 l)‖ ≤ absEAbv G lam c := by
      refine (pi_norm_le_iff_of_nonneg (AbsoluteValue.nonneg _ _)).mpr fun i => ?_
      rw [show coeVec G lam (v0 l) i = coeE G (v0 l i) from rfl, norm_coeE_eq]
      by_cases h : i = l
      · subst h; simp [v0]
      · simp [v0, h]
    calc ‖coeVec G lam (v0 l)‖ ^ (G.cd.ψ lam).r * Sh ≤ absEAbv G lam c ^ 1 * Sh := by
          refine mul_le_mul_of_nonneg_right ?_ hS0
          exact (pow_le_pow_left₀ (norm_nonneg _) hn _).trans
            (pow_le_pow_of_le_one (AbsoluteValue.nonneg _ _) hc1 (G.cd.ψ lam).r_pos)
      _ ≤ 1 := by rw [pow_one]; exact hcS
  have hv0det : (colMat v0).det ≠ 0 := by
    have : colMat v0 = c • (1 : Matrix (Fin t) (Fin t) (G.E lam)) := by
      ext i k
      simp only [colMat, v0, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
        Matrix.one_apply, Pi.single_apply]
    rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hc0
  obtain ⟨kmax, ⟨vm, hvmU, hvmdet, hvmk⟩, hkmax⟩ :=
    Int.exists_greatest_of_bdd ⟨_, hbdd⟩ ⟨_, v0, hv0U, hv0det, rfl⟩
  refine ⟨vm, hvmU, hvmdet, fun v' hv' => ?_⟩
  by_cases h0 : (colMat v').det = 0
  · rw [h0, AbsoluteValue.map_zero]; exact AbsoluteValue.nonneg _ _
  · have hk := hkmax _ ⟨v', hv', h0, rfl⟩
    rw [absEAbv_eq _ h0, absEAbv_eq _ hvmdet]
    refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
    refine div_le_div_of_nonneg_right ?_ hd0.le
    change (kdeg (colMat v').det : ℝ) ≤ (kdeg (colMat vm).det : ℝ)
    rw [hvmk]; exact_mod_cast hk

section Pnorm

variable (v : Fin t → Fin t → G.E lam)

/-- `p(x) = |V⁻¹ x|`. -/
def pnorm (x : Fin t → G.E lam) : ℝ := ‖coeVec G lam ((colMat v)⁻¹ *ᵥ x)‖

variable {u v}

theorem inv_mulVec_eq (x : Fin t → G.E lam) :
    (colMat v)⁻¹ *ᵥ x = ((colMat v).det)⁻¹ • Matrix.cramer (colMat v) x := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']

/-- **Cramer.** Coordinates of points of `U` in a basis of maximal determinant are `≤ 1`. -/
theorem cramer_le (hvdet : (colMat v).det ≠ 0)
    (hvmax : ∀ v' : Fin t → Fin t → G.E lam, (∀ l, InU u (v' l)) →
      absEAbv G lam (colMat v').det ≤ absEAbv G lam (colMat v).det)
    (hvU : ∀ l, InU u (v l)) {x : Fin t → G.E lam} (hx : InU u x) (l : Fin t) :
    absEAbv G lam (((colMat v)⁻¹ *ᵥ x) l) ≤ 1 := by
  rw [inv_mulVec_eq, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, colMat_updateCol, map_mul,
    map_inv₀]
  have hpos : 0 < absEAbv G lam (colMat v).det := (AbsoluteValue.pos_iff _).mpr hvdet
  rw [inv_mul_le_iff₀ hpos, mul_one]
  refine hvmax _ fun k => ?_
  by_cases h : k = l
  · subst h; rw [Function.update_self]; exact hx
  · rw [Function.update_of_ne h]; exact hvU k

theorem pnorm_le_one (hvdet : (colMat v).det ≠ 0)
    (hvmax : ∀ v' : Fin t → Fin t → G.E lam, (∀ l, InU u (v' l)) →
      absEAbv G lam (colMat v').det ≤ absEAbv G lam (colMat v).det)
    (hvU : ∀ l, InU u (v l)) {x : Fin t → G.E lam} (hx : InU u x) : pnorm v x ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_
  rw [show coeVec G lam ((colMat v)⁻¹ *ᵥ x) l = coeE G (((colMat v)⁻¹ *ᵥ x) l) from rfl,
    norm_coeE_eq]
  exact cramer_le hvdet hvmax hvU hx l

theorem pnorm_smul (e : G.E lam) (x : Fin t → G.E lam) :
    pnorm v (e • x) = absEAbv G lam e * pnorm v x := by
  unfold pnorm
  rw [Matrix.mulVec_smul, coeVec_smul, norm_smul, norm_coeE_eq]

theorem pnorm_nonneg (x : Fin t → G.E lam) : 0 ≤ pnorm v x := norm_nonneg _

/-- `p(x)^r ≤ q^r Hgt x`. -/
theorem pnorm_pow_le (hmax : HasMaxOrders G) {κ : ℝ} (hκ : 0 < κ)
    (hpd : ∀ x : Fin t → G.E lam, κ * ‖coeVec G lam x‖ ^ (G.cd.ψ lam).r ≤ Hgt G lam u x)
    (hvdet : (colMat v).det ≠ 0)
    (hvmax : ∀ v' : Fin t → Fin t → G.E lam, (∀ l, InU u (v' l)) →
      absEAbv G lam (colMat v').det ≤ absEAbv G lam (colMat v).det)
    (hvU : ∀ l, InU u (v l)) (x : Fin t → G.E lam) :
    pnorm v x ^ (G.cd.ψ lam).r ≤ (Fintype.card Fq : ℝ) ^ (G.cd.ψ lam).r * Hgt G lam u x := by
  classical
  set r := (G.cd.ψ lam).r
  have hr0 : r ≠ 0 := (G.cd.ψ lam).r_pos.ne'
  by_cases hx0 : x = 0
  · subst hx0
    rw [pnorm, Matrix.mulVec_zero]
    have : coeVec G lam (0 : Fin t → G.E lam) = 0 := by
      funext l; exact ReducedLattice.coeE_zero G lam
    rw [this, norm_zero, zero_pow hr0]
    exact mul_nonneg (by positivity) (Hgt_nonneg u 0)
  have hcx : 0 < ‖coeVec G lam x‖ := norm_pos_iff.mpr fun h => hx0 (coeVec_eq_zero h)
  set h := Hgt G lam u x
  have hh : 0 < h := lt_of_lt_of_le (by positivity) (hpd x)
  set Q : ℕ := Fintype.card Fq ^ r with hQ
  have hQ1 : 1 < Q := Nat.one_lt_pow hr0 Fintype.one_lt_card
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast (zero_lt_one.trans hQ1)
  set k : ℤ := Int.log Q (1 / h)
  have hk1 : (Q : ℝ) ^ k ≤ 1 / h := Int.zpow_log_le_self hQ1 (by positivity)
  have hk2 : 1 / h < (Q : ℝ) ^ (k + 1) := Int.lt_zpow_succ_log_self hQ1 _
  set e := Sec5PosCurves.polyE G lam Polynomial.X ^ k
  have he : absEAbv G lam e ^ r = (Q : ℝ) ^ k := by
    rw [absEAbv_thetaZpow, hQ, Nat.cast_pow, ← zpow_natCast, ← zpow_mul, ← zpow_natCast,
      ← zpow_mul, mul_comm]
  have hU : InU u (e • x) := by
    refine (Hgt_smul_le u hmax e x).trans ?_
    rw [he]
    calc (Q : ℝ) ^ k * h ≤ 1 / h * h := mul_le_mul_of_nonneg_right hk1 hh.le
      _ = 1 := by field_simp
  have hp := pnorm_le_one hvdet hvmax hvU hU
  rw [pnorm_smul] at hp
  have hp' : (absEAbv G lam e * pnorm v x) ^ r ≤ 1 :=
    pow_le_one₀ (mul_nonneg (AbsoluteValue.nonneg _ _) (pnorm_nonneg x)) hp
  rw [mul_pow, he] at hp'
  have hQk : 0 < (Q : ℝ) ^ k := zpow_pos hQ0 k
  have hfin : pnorm v x ^ r ≤ 1 / (Q : ℝ) ^ k := by
    rw [le_div_iff₀ hQk]; linarith
  have hlt : 1 / (Q : ℝ) ^ k < Q * h := by
    rw [zpow_add_one₀ hQ0.ne'] at hk2
    rw [div_lt_iff₀ hQk]
    rw [div_lt_iff₀ hh] at hk2
    linarith
  have hQr : (Fintype.card Fq : ℝ) ^ r = Q := by rw [hQ, Nat.cast_pow]
  rw [hQr]
  linarith

/-- `Hgt x ≤ t p(x)^r`. -/
theorem Hgt_le_pnorm (hmax : HasMaxOrders G) (hvdet : (colMat v).det ≠ 0)
    (hvU : ∀ l, InU u (v l)) (x : Fin t → G.E lam) :
    Hgt G lam u x ≤ t * pnorm v x ^ (G.cd.ψ lam).r := by
  classical
  set c := (colMat v)⁻¹ *ᵥ x
  have hx : x = ∑ l, c l • v l := by
    rw [← colMat_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hvdet), Matrix.one_mulVec]
  conv_lhs => rw [hx]
  refine (Hgt_sum_le u hmax _ _).trans ?_
  calc ∑ l, Hgt G lam u (c l • v l) ≤ ∑ _l : Fin t, pnorm v x ^ (G.cd.ψ lam).r := by
        refine Finset.sum_le_sum fun l _ => (Hgt_smul_le u hmax _ _).trans ?_
        calc absEAbv G lam (c l) ^ (G.cd.ψ lam).r * Hgt G lam u (v l) ≤
            pnorm v x ^ (G.cd.ψ lam).r * 1 := by
              refine mul_le_mul (pow_le_pow_left₀ (AbsoluteValue.nonneg _ _)
                (norm_coeVec_ge c l) _) (hvU l) (Hgt_nonneg u _) (pow_nonneg (pnorm_nonneg x) _)
          _ = _ := mul_one _
    _ = t * pnorm v x ^ (G.cd.ψ lam).r := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Pnorm

end

end ZilberPinkCurves.ReducedBasis
