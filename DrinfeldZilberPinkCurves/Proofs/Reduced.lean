module

public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Infra.ReducedLattice
public import DrinfeldZilberPinkCurves.Infra.ReducedCor

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# `lem:reduced` and `cor:reduced`

`reduced_proof` is `ReducedLattice.reduced_gen` for `ι = Fin t`.
-/

universe v w

namespace ZilberPinkCurves.Reduced

open DenisAxSchanuel WeakZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5 ReducedHt ReducedBasis
  ReducedCor
open scoped Matrix

noncomputable section

variable (Fq : Type w) [Field Fq] [Fintype Fq]
variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`lem:reduced`.** -/
theorem reduced_proof : ReducedStmt Fq Kb := by
  intro G lam t
  obtain ⟨C, a₀, ha₀, hC, h⟩ := ReducedLattice.reduced_gen G lam t
  refine ⟨C, a₀, ha₀, fun P hB hdisc hcocpt => ?_⟩
  obtain ⟨wv, hwP, hli, hrep, horth⟩ :=
    h (Fin t) (Fintype.card_fin t) P ⟨hB, hdisc, hcocpt⟩
  exact ⟨wv, hwP, hli, hrep, fun c => Real.iSup_le (fun l => horth c l)
    (mul_nonneg hC (norm_nonneg _))⟩

/-- **`cor:reduced`** from `lem:reduced`. -/
theorem reduced_cor_of_deps (hr : ReducedStmt Fq Kb) : ReducedCorStmt Fq Kb := by
  classical
  intro G hG hmax lam m
  choose C a₀ ha₀ hR using fun t => hr G lam t
  set r := (G.cd.ψ lam).r
  set q : ℝ := (Fintype.card Fq : ℝ)
  set a₀t : Polynomial Fq := ∏ t ∈ Finset.range (m + 1), a₀ t
  set Ct : ℝ := ∑ t ∈ Finset.range (m + 1), (t : ℝ) * (max (C t) 0) ^ r * q ^ r
  have ha₀t : a₀t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => ha₀ t
  refine ⟨Ct, a₀t, ha₀t, fun S hS => ?_⟩
  obtain ⟨t, u, ht, hu, hind, a₁, ha₁, hrep⟩ := exists_basis (lam := lam) hmax S
  have htm : t ≤ m := ht.trans hS
  obtain ⟨δ, hδ, hδz⟩ := exists_delta (G := G) (lam := lam) S
  have hlow : ∀ g : Fin t → G.E lam, (∀ l, g l ∈ intE G lam) → g ≠ 0 → δ ≤ Hgt G lam u g := by
    intro g hg hg0
    have hgE : ∀ l, (g l : Kb) ∈ endDiffs (G.cd.ψ lam) := fun l => hmax lam _ (g l).2 (hg l)
    rw [Hgt_int u hmax hgE]
    refine hδz _ (coord_comb (a₁ := a₁) hu g hgE).1 fun htor => hg0 ?_
    have := hind _ hgE htor
    funext l; exact Subtype.ext (congrFun this l)
  obtain ⟨κ, hκ, hpd⟩ := posdef u hmax hδ hlow
  obtain ⟨v, hvU, hvdet, hvmax⟩ := exists_maxdet u hmax hκ hpd
  obtain ⟨hB, hdisc, hcocpt⟩ := latL_isLat hmax hind ha₁ hu hδ hδz hvdet hvU (S := S) (a₁ := a₁)
  obtain ⟨wv, hwL, hli, hrepL, horth⟩ := hR t (latL u S a₁ v) hB hdisc hcocpt
  choose zl xl hcl hwl using hwL
  have hdvd : a₀ t ∣ a₀t := Finset.dvd_prod_of_mem a₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le htm))
  obtain ⟨e, he⟩ := hdvd
  set be : (Fin t → Kb) → Fin t → G.E lam := fun b l =>
    if h : b l ∈ endDiffs (G.cd.ψ lam) then
      ⟨b l, ParamConstr.endDiffs_subset_endField _ h⟩ else 0
  have hbe : ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) → ∀ l, ((be b l : G.E lam) : Kb) = b l :=
    fun b hb l => by simp [be, hb l]
  have hcoordY : ∀ b : Fin t → Kb, (∀ l, b l ∈ endDiffs (G.cd.ψ lam)) →
      IsCoord u S a₁ (∑ l, psiEnd G lam (b l) (zl l)) (∑ l, be b l • xl l) := by
    intro b hb
    have := coord_sum (u := u) (S := S) (a₁ := a₁) Finset.univ (be b)
      (fun l => by rw [hbe b hb l]; exact hb l) zl xl hcl
    simpa only [hbe b hb] using this
  have hwY : ∀ b : Fin t → Kb, coeVec G lam ((colMat v)⁻¹ *ᵥ ∑ l, be b l • xl l) =
      ∑ l, coeE G (be b l) • wv l := fun b => by
    rw [coeVec_mulVec_sum]; simp_rw [← hwl]
  refine ⟨t, zl, fun l => (hcl l).1, ?_, ?_, ?_⟩
  · intro b hb htor
    have h0 := coord_tors hind ha₁ (hcoordY b hb) htor
    have h1 : ∑ l, coeE G (be b l) • wv l = 0 := by
      rw [← hwY, h0, Matrix.mulVec_zero, coeVec_zero]
    have h2 := Fintype.linearIndependent_iff.mp hli _ h1
    funext l
    rw [← hbe b hb l, coeE_eq_zero (h2 l)]; rfl
  · intro z hz
    obtain ⟨x, hx⟩ := coord_exists ha₁ hrep hz
    obtain ⟨bb, hbb, hbbeq⟩ := hrepL _ ⟨z, x, hx, rfl⟩
    set b : Fin t → Kb := fun l => ((Sec5PosCurves.polyE G lam e * bb l : G.E lam) : Kb)
    have hbE : ∀ l, b l ∈ endDiffs (G.cd.ψ lam) := fun l =>
      hmax lam _ (Sec5PosCurves.polyE G lam e * bb l).2
        (ReducedLattice.mul_mem_intE G lam (ReducedLattice.polyE_mem_intE G lam e) (hbb l))
    refine ⟨b, hbE, ?_⟩
    have hA : IsCoord u S a₁ (psiAct (G.cd.ψ lam) a₀t z) (Sec5PosCurves.polyE G lam a₀t • x) := by
      rw [BdFinPsi.psiAct_eq]
      exact coord_smul (e := Sec5PosCurves.polyE G lam a₀t) (BdFinPsi.polyToK_mem G lam a₀t) hx
    have hbeb : ∀ l, be b l = Sec5PosCurves.polyE G lam e * bb l := fun l =>
      Subtype.ext (hbe b hbE l)
    have heq : Sec5PosCurves.polyE G lam a₀t • x = ∑ l, be b l • xl l := by
      refine mulVec_inj hvdet ?_
      rw [hwY, Matrix.mulVec_smul, coeVec_smul]
      simp_rw [hbeb, ReducedLattice.coeE_mul, mul_smul, ← Finset.smul_sum, ← hbbeq,
        ← ReducedLattice.polyEinf_eq_coeE, smul_smul, ReducedLattice.polyEinf_eq, ← map_mul, he,
        mul_comm]
    have := coord_sub hA (hcoordY b hbE)
    rw [← heq, sub_self] at this
    exact coord_zero_tors ha₁ this
  · intro b hb
    set Y := ∑ l, psiEnd G lam (b l) (zl l)
    have hY := hcoordY b hb
    have hY1 := Hgt_coord hmax ha₁ hY
    have hY2 := pnorm_pow_le hmax hκ hpd hvdet hvmax hvU (∑ l, be b l • xl l)
    rw [hY1] at hY2
    have hpY : pnorm v (∑ l, be b l • xl l) = ‖∑ l, coeE G (be b l) • wv l‖ := by
      unfold pnorm; rw [hwY]
    have hCt : (t : ℝ) * (max (C t) 0) ^ r * q ^ r ≤ Ct :=
      Finset.single_le_sum (f := fun t' : ℕ => (t' : ℝ) * (max (C t') 0) ^ r * q ^ r)
        (fun t' _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le htm))
    have hh0 : 0 ≤ hhatBlock G lam Y := ZilberPink.Infra.FFHeight.canHeight_nonneg _ _
    refine Real.iSup_le (fun l => ?_) (mul_nonneg (le_trans (by positivity) hCt) hh0)
    have hzl : hhatBlock G lam (zl l) ≤ t * ‖wv l‖ ^ r := by
      rw [← Hgt_coord hmax ha₁ (hcl l), hwl l]
      exact Hgt_le_pnorm hmax hvdet hvU (xl l)
    have hor := (le_ciSup (f := fun l => ‖coeE G (be b l)‖ * ‖wv l‖)
      (Set.finite_range _).bddAbove l).trans (horth fun l => coeE G (be b l))
    have habs : absE (G.E lam) (b l) = ‖coeE G (be b l)‖ := by
      rw [norm_coeE_eq, ← hbe b hb l]; rfl
    rw [habs]
    set X := ‖∑ l, coeE G (be b l) • wv l‖
    have hor' : ‖coeE G (be b l)‖ * ‖wv l‖ ≤ max (C t) 0 * X :=
      hor.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    calc ‖coeE G (be b l)‖ ^ r * hhatBlock G lam (zl l)
        ≤ ‖coeE G (be b l)‖ ^ r * (t * ‖wv l‖ ^ r) :=
          mul_le_mul_of_nonneg_left hzl (by positivity)
      _ = t * (‖coeE G (be b l)‖ * ‖wv l‖) ^ r := by ring
      _ ≤ t * (max (C t) 0 * X) ^ r := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hor' _) (by positivity)
      _ = t * (max (C t) 0) ^ r * X ^ r := by ring
      _ ≤ t * (max (C t) 0) ^ r * (q ^ r * hhatBlock G lam Y) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hpY]; exact hY2
      _ = (t * (max (C t) 0) ^ r * q ^ r) * hhatBlock G lam Y := by ring
      _ ≤ Ct * hhatBlock G lam Y := mul_le_mul_of_nonneg_right hCt hh0

/-- **`cor:reduced`**, unconditionally. -/
theorem reduced_cor_proof : ReducedCorStmt Fq Kb := reduced_cor_of_deps Fq Kb (reduced_proof Fq Kb)

end

end ZilberPinkCurves.Reduced
