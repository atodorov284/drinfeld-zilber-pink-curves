module

public import DrinfeldZilberPinkCurves.Infra.RowHt
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Dirichlet

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Dirichlet's lemma with polynomial scalars

Adapted from `ZilberPinkLowDim.Sec5.dirichlet_core` (`Proofs/Sec5Dirichlet.lean`): same pigeonhole,
but the scalar is returned as an element `a` of `A ∖ 0` (it is `T^i - T^j`), over an arbitrary
finite index type.
-/

universe v w

namespace ZilberPinkCurves.GammaDir

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkCurves.RowHt

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- `lem:dirichlet` from local compactness and cocompactness. -/
theorem dirichlet_poly (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ)
    [FiniteDimensional (RatFunc Fq) (G.E lam)] [ProperSpace (Einf G lam)] {ι : Type} [Fintype ι]
    (Γ : AddSubgroup (ι → Einf G lam))
    (hcocpt : ∃ R : ℝ, ∀ x : ι → Einf G lam, ∃ γ ∈ Γ, ‖x - γ‖ ≤ R)
    (u : ι → Einf G lam) (hu : u ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ ∈ Γ, γ ≠ 0 ∧ ∃ a : Polynomial Fq, a ≠ 0 ∧ ‖γ - coeE G (polyE G lam a) • u‖ < ε := by
  classical
  obtain ⟨R, hR⟩ := hcocpt
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set ε' := min ε ‖u‖ with hε'
  have hε'0 : 0 < ε' := lt_min hε hu0
  have hcpt : IsCompact (Metric.closedBall (0 : ι → Einf G lam) R) :=
    isCompact_closedBall _ _
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.mp hcpt.totallyBounded (ε' / 2)
    (half_pos hε'0)
  set tF := ht.toFinset
  set N := tF.card
  -- the scalars `c_j = T^j`
  let xs : Fin (N + 1) → G.E lam := fun j =>
    algebraMap (RatFunc Fq) (G.E lam)
      (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ (j : ℕ)))
  have hγ : ∀ j : Fin (N + 1), ∃ γ ∈ Γ, ‖coeE G (xs j) • u - γ‖ ≤ R := fun j => hR _
  choose γs hγs hγR using hγ
  have hmem : ∀ j, coeE G (xs j) • u - γs j ∈ Metric.closedBall (0 : ι → Einf G lam) R := by
    intro j; rw [Metric.mem_closedBall, dist_zero_right]; exact hγR j
  have hy : ∀ j, ∃ y : tF, coeE G (xs j) • u - γs j ∈ Metric.ball (y : ι → Einf G lam)
      (ε' / 2) := by
    intro j
    have := hcov (hmem j)
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hyt, hy⟩ := this
    exact ⟨⟨y, ht.mem_toFinset.mpr hyt⟩, hy⟩
  choose ys hys using hy
  obtain ⟨i, j, hij, hyij⟩ : ∃ i j, i ≠ j ∧ ys i = ys j := by
    apply Fintype.exists_ne_map_eq_of_card_lt
    simp [N]
  have hsub : ∀ e c : G.E lam, coeE G e - coeE G c = coeE G (e - c) := fun e c =>
    (AbsoluteValue.Completion.coe_sub (WithAbs.toAbs _ e) (WithAbs.toAbs _ c)).symm
  set ri := coeE G (xs i) • u - γs i
  set rj := coeE G (xs j) • u - γs j
  have hclose : ‖ri - rj‖ < ε' := by
    have h1 := hys i
    have h2 := hys j
    rw [hyij] at h1
    rw [Metric.mem_ball] at h1 h2
    calc ‖ri - rj‖ = dist ri rj := (dist_eq_norm _ _).symm
      _ ≤ dist ri (ys j) + dist rj (ys j) := dist_triangle_right _ _ _
      _ < ε' / 2 + ε' / 2 := add_lt_add h1 h2
      _ = ε' := add_halves ε'
  have hc : 1 ≤ ‖coeE G (xs i) - coeE G (xs j)‖ := by
    rw [hsub, norm_coeE]
    have hne : (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : Polynomial Fq) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      have := congrArg Polynomial.natDegree h
      simp only [Polynomial.natDegree_X_pow] at this
      exact hij (Fin.ext this)
    have := one_le_absE_polyToK (G.E lam) _ hne
    simpa [xs, polyToK, map_sub] using this
  have hcc : coeE G (polyE G lam (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ))) =
      coeE G (xs i) - coeE G (xs j) := by
    rw [hsub]; simp only [polyE, xs, map_sub]
  have hne : (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : Polynomial Fq) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have := congrArg Polynomial.natDegree h
    simp only [Polynomial.natDegree_X_pow] at this
    exact hij (Fin.ext this)
  refine ⟨γs i - γs j, Γ.sub_mem (hγs i) (hγs j), ?_, Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ),
    hne, ?_⟩
  · intro h0
    have heq : (coeE G (xs i) - coeE G (xs j)) • u = ri - rj := by
      rw [sub_eq_zero] at h0
      simp only [ri, rj, sub_smul, h0]
      abel
    have h1 : ‖u‖ ≤ ‖(coeE G (xs i) - coeE G (xs j)) • u‖ := by
      rw [norm_smul]; exact le_mul_of_one_le_left (norm_nonneg _) hc
    rw [heq] at h1
    exact absurd (lt_of_le_of_lt h1 (hclose.trans_le (min_le_right _ _))) (lt_irrefl _)
  · rw [hcc]
    have heq : γs i - γs j - (coeE G (xs i) - coeE G (xs j)) • u = -(ri - rj) := by
      simp only [ri, rj, sub_smul]; abel
    rw [heq, norm_neg]
    exact hclose.trans_le (min_le_left _ _)

end

end ZilberPinkCurves.GammaDir
