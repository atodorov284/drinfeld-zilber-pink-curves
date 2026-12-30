module

public import DrinfeldZilberPinkCurves.Infra.IndepRel
public import DrinfeldZilberPinkCurves.Infra.IndepCramer
public import DrinfeldZilberPinkCurves.Infra.IndepStruct
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseHeight
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseC
public import DrinfeldZilberPinkLowDim.Proofs.Sec9DetKernel

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The analytic heart of `prop:indep`: `R D_σ` is a relation (`rel_rho`, leaf I-INDEP)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
proof of Proposition 6.5 (`prop:indep`, `main.tex` l. 352-358). Split:

* `rel_rate`: a relation `R[x] = 0` with `R ∈ 𝒟^ι` has partial sums `S_N` with
  `𝔥(S_N) ≤ C p^{-N}` (the tail of `S_N` in `\widehat{𝓜}`; deviation M-INDEP2).
* `trunc_lip`: the partial sums of `f ∈ 𝒟` are Lipschitz for `𝔥`, uniformly in `N`.
* `trunc_comp`: partial sums of `f` applied to partial sums of `g` approximate the partial sums of
  `f g` (`g` without positive exponents).
* `cramer_cstar`: the Hasse-derivative Cramer step ([LD, Lemmas 9.4(b,c), 9.5(a)]): for
  `E = ∑_ν c_ν β_ν ∈ K^*` with poles in a fixed finite set, `c_ν ∈ C^*`, `β_ν ∈ K^sep`,
  `𝔥(∑_ν c_ν σ(β_ν)) ≤ b^2 𝔥(E)` for `σ` of Weil degree `0`.
* `trunc_struct`: the data `u_{l,N}`, `σu_{l,N}` of [LD, Lemma 9.6] (`truncML_proof`) and the
  representation `e_N^{p^{l_N}} = ∑ c_ν β_ν`, `(σe_N)^{p^{l_N}} = ∑ c_ν σ(β_ν)` with
  `b_N = O((N+1)^2)` terms (paper l. 354).

Author: `kummer-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.Indep

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

section Rho

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (U : Ultrafilter ℕ)

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

local notation "s₀" => (frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U))

/-- The difference of two partial sums is the tail `∑_{-N' ≤ k < -N}` once `N ≥ B`. -/
theorem trunc_diff (f : LL p U (Kb := Kb)) (B : ℤ) (hB : ∀ k, B < k → f.coeff k = 0) (N N' : ℕ)
    (hBN : B ≤ N) (hNN : N ≤ N') (y : Kst (Kb := Kb) U) :
    truncApply f N' y - truncApply f N y = ∑ k ∈ Finset.Icc (-(N' : ℤ)) N',
      if k < -(N : ℤ) then f.coeff k * (s₀ ^ k) y else 0 := by
  classical
  have h1 : truncApply f N y = ∑ k ∈ Finset.Icc (-(N' : ℤ)) N',
      if -(N : ℤ) ≤ k then f.coeff k * (s₀ ^ k) y else 0 := by
    rw [← Finset.sum_filter]
    unfold truncApply
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      omega
    · intro k hk hk'
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk hk'
      rw [hB k (by omega), zero_mul]
  rw [h1]
  unfold truncApply
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k < -(N : ℤ)
  · rw [if_pos hk, if_neg (by omega), sub_zero]
  · rw [if_neg hk, if_pos (by omega), sub_self]

/-- `𝔥` of a tail is at most `p^{-N} 𝔥(y)`. -/
theorem hgt_tail_le (M : ℕ → ℝ) (hU : UltraSetting U M) (f : LF p Kb) (N N' : ℕ)
    (y : Kst (Kb := Kb) U) :
    frakH hS M U (∑ k ∈ Finset.Icc (-(N' : ℤ)) N',
      if k < -(N : ℤ) then (dgL p U f).coeff k * (s₀ ^ k) y else 0) ≤
      ((p : ℝ≥0∞) ^ N)⁻¹ * frakH hS M U y := by
  classical
  refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hU.2.1 _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (-(N' : ℤ)) N',
      hgt (Fq := Fq) U M (if k < -(N : ℤ) then (dgL p U f).coeff k * (s₀ ^ k) y else 0) ≤
      (if k < -(N : ℤ) then (p : ℝ≥0∞) ^ k else 0) * frakH hS M U y := by
    intro k _
    split_ifs with hk
    · exact Sec9RowsStable.frakH_term_le p U M hU _ y
        (Sec9RowsStable.algebraMap_mem_F0 (Fq := Fq) U M hU _) k
    · rw [zero_mul]
      exact (Sec9Proofs.frakH_zero (Fq := Fq) U M).le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc (-(N' : ℤ)) N').filter (fun k => k < -(N : ℤ)) ⊆
      Finset.Icc (-(N' : ℤ)) (-(N : ℤ) - 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    omega
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  have := Sec9RowsStable.geom_Icc_le p (-(N : ℤ)) (-(N' : ℤ))
  rwa [ENNReal.zpow_neg, zpow_natCast] at this

/-- **Rate of a relation.** If `R[x] = 0`, the partial sums satisfy `𝔥(S_N) ≤ C p^{-N}` for large
`N`: `𝔥(S_N) ≤ 𝔥(S_N - S_{N'}) + 𝔥(S_{N'})`, the first term is a tail `∑_{k < -N} R_k x^{p^k}`
of `𝔥 ≤ p^{-N} ∑_l 𝔥(x_l)`, the second tends to `0`. -/
theorem rel_rate (M : ℕ → ℝ) (hU : UltraSetting U M) {ι : Type*} [Fintype ι]
    (x : ι → Kst (Kb := Kb) U) (hxh : ∀ l, hgt (Fq := Fq) U M (x l) < ⊤)
    (R : ι → LF p Kb) (hR : Rel Fq p U M x R) :
    ∃ (C : ℝ≥0∞) (B : ℕ), C ≠ ⊤ ∧ ∀ N, B ≤ N →
      frakH hS M U (∑ l, truncApply (dgL p U (R l)) N (x l)) ≤ C * ((p : ℝ≥0∞) ^ N)⁻¹ := by
  classical
  choose Bl hBl0 hBl using fun l => (R l).bdd_nonneg
  set B : ℕ := (Finset.univ.sup fun l => (Bl l).toNat) with hBdef
  have hBle : ∀ l, Bl l ≤ (B : ℤ) := fun l => by
    have : (Bl l).toNat ≤ B := Finset.le_sup (f := fun l => (Bl l).toNat) (Finset.mem_univ l)
    omega
  refine ⟨∑ l, frakH hS M U (x l), B, ENNReal.sum_ne_top.2 fun l _ => (hxh l).ne, fun N hN => ?_⟩
  set S : ℕ → Kst (Kb := Kb) U := fun N => ∑ l, truncApply (dgL p U (R l)) N (x l) with hSdef
  have hR' : Tendsto (fun N => frakH hS M U (S N)) atTop (𝓝 0) := hR
  have hbound : ∀ N', N ≤ N' → frakH hS M U (S N) ≤
      (∑ l, frakH hS M U (x l)) * ((p : ℝ≥0∞) ^ N)⁻¹ + frakH hS M U (S N') := by
    intro N' hNN'
    have hdiff : S N' - S N = ∑ l, ∑ k ∈ Finset.Icc (-(N' : ℤ)) N',
        if k < -(N : ℤ) then (dgL p U (R l)).coeff k * (s₀ ^ k) (x l) else 0 := by
      simp only [hSdef, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact trunc_diff p U _ (Bl l) (fun k hk => by rw [dgL_coeff, hBl l k hk, map_zero]) N N'
        (by have := hBle l; omega) hNN' _
    have h1 : frakH hS M U (S N' - S N) ≤ (∑ l, frakH hS M U (x l)) * ((p : ℝ≥0∞) ^ N)⁻¹ := by
      rw [hdiff]
      refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hU.2.1 _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [mul_comm]
      exact hgt_tail_le p U M hU (R l) N N' (x l)
    calc frakH hS M U (S N) = frakH hS M U (S N' - (S N' - S N)) := by rw [sub_sub_cancel]
      _ ≤ frakH hS M U (S N') + frakH hS M U (S N' - S N) :=
          Sec9Proofs.TruncMLParts.hgt_sub_le (Fq := Fq) hU.2.1 _ _
      _ ≤ _ := by rw [add_comm]; exact add_le_add h1 le_rfl
  have hlim : Tendsto (fun N' => (∑ l, frakH hS M U (x l)) * ((p : ℝ≥0∞) ^ N)⁻¹ +
      frakH hS M U (S N')) atTop (𝓝 ((∑ l, frakH hS M U (x l)) * ((p : ℝ≥0∞) ^ N)⁻¹)) := by
    have := (tendsto_const_nhds (x := (∑ l, frakH hS M U (x l)) * ((p : ℝ≥0∞) ^ N)⁻¹)).add hR'
    rwa [add_zero] at this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨N, hbound⟩)

/-- **Lipschitz bound for partial sums** of `f ∈ 𝒟`: `𝔥(f_N(z)) ≤ L 𝔥(z)` uniformly in `N`
(a monomial `c τ_0^k`, `c ∈ F_0`, has Lipschitz constant `p^k`). -/
theorem trunc_lip (M : ℕ → ℝ) (hU : UltraSetting U M) (f : LF p Kb) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (N : ℕ) (z : Kst (Kb := Kb) U),
      frakH hS M U (truncApply (dgL p U f) N z) ≤ L * frakH hS M U z := by
  classical
  obtain ⟨B, hB0, hB⟩ := f.bdd_nonneg
  refine ⟨(p : ℝ≥0∞) ^ (B + 1), ENNReal.zpow_ne_top (Sec9RowsStable.p_ne_zero' p)
    (Sec9RowsStable.p_ne_top' p) _, fun N z => ?_⟩
  unfold truncApply
  refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hU.2.1 _ _).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (-(N : ℤ)) N,
      hgt (Fq := Fq) U M ((dgL p U f).coeff k *
        ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut (Kst (Kb := Kb) U)) ^ k) z) ≤
      (if k ≤ B then (p : ℝ≥0∞) ^ k else 0) * frakH hS M U z := by
    intro k _
    split_ifs with hk
    · exact Sec9RowsStable.frakH_term_le p U M hU _ z
        (Sec9RowsStable.algebraMap_mem_F0 (Fq := Fq) U M hU _) k
    · rw [dgL_coeff, hB k (not_le.1 hk), map_zero, zero_mul]
      exact (Sec9Proofs.frakH_zero (Fq := Fq) U M).le.trans zero_le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc (-(N : ℤ)) N).filter (fun k => k ≤ B) ⊆ Finset.Icc (-(N : ℤ)) (B + 1 - 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    omega
  exact (Finset.sum_le_sum_of_subset hsub).trans (Sec9RowsStable.geom_Icc_le p (B + 1) (-(N : ℤ)))

/-- Partial sums are additive in the argument (characteristic `p`). -/
theorem truncApply_sub_arg (f : LL p U (Kb := Kb)) (N : ℕ) (a b : Kst (Kb := Kb) U) :
    truncApply f N (a - b) = truncApply f N a - truncApply f N b := by
  unfold truncApply
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sub, mul_sub]

theorem frakH_pow_char (M : ℕ → ℝ) (hM : ∀ n, 0 < M n) (e : ℕ) (y : Kst (Kb := Kb) U) :
    frakH hS M U (y ^ (p ^ e)) = (p : ℝ≥0∞) ^ e * frakH hS M U y := by
  have := Sec9Proofs.frakH_frob (Fq := Fq) (p := p) U M hM y (e : ℤ)
  rw [zpow_natCast, zpow_natCast, frob_pow_apply] at this
  exact this

/-- `(N+1)^4 p^{-N} → 0`. -/
theorem tendsto_poly_div_pow :
    Tendsto (fun N : ℕ => ((N : ℝ≥0∞) + 1) ^ 4 * ((p : ℝ≥0∞) ^ N)⁻¹) atTop (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 4 hp1).comp (tendsto_add_atTop_nat 1)
  have h2 := h1.const_mul (p : ℝ)
  rw [mul_zero] at h2
  have h3 : (fun n : ℕ => (p : ℝ) * ((fun n : ℕ => (n : ℝ) ^ 4 / (p : ℝ) ^ n) ∘ (· + 1)) n) =
      fun N : ℕ => ((N : ℝ) + 1) ^ 4 / (p : ℝ) ^ N := by
    funext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  rw [h3] at h2
  have h4 := ENNReal.tendsto_ofReal h2
  rw [ENNReal.ofReal_zero] at h4
  refine h4.congr fun N => ?_
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_natCast]

/-- **Composition of partial sums.** For `f ∈ 𝒟` and `g ∈ 𝕃` with coefficients in `F_0` and no
positive exponents, `f_N(g_{N'}(y))` approximates `(fg)_N(y)` once `N' ≥ N + B`, with an error
`ε_N → 0` (the discarded terms have exponents `< -N`). -/
theorem trunc_comp (M : ℕ → ℝ) (hU : UltraSetting U M) (f : LF p Kb) (g : LL p U (Kb := Kb))
    (hg0 : ∀ k, g.coeff k ∈ F0 hS M U) (hgpos : ∀ k, 0 < k → g.coeff k = 0)
    (y : Kst (Kb := Kb) U) (hy : frakH hS M U y < ⊤) :
    ∃ (B : ℕ) (ε : ℕ → ℝ≥0∞), Tendsto ε atTop (𝓝 0) ∧ ∀ N N', N + B ≤ N' →
      frakH hS M U (truncApply (dgL p U f) N (truncApply g N' y) -
        truncApply (dgL p U f * g) N y) ≤ ε N := by
  classical
  have hM := hU.2.1
  set F := dgL p U f with hFdef
  obtain ⟨B, hB0, hB⟩ := F.bdd_nonneg
  have hF0 : ∀ k, F.coeff k ∈ F0 hS M U := fun k =>
    Sec9RowsStable.algebraMap_mem_F0 (Fq := Fq) U M hU _
  set T : ℤ → ℤ → Kst (Kb := Kb) U := fun k j => F.coeff k * (s₀ ^ k) (g.coeff j) * (s₀ ^ (k + j)) y
    with hT
  have hTle : ∀ k j, frakH hS M U (T k j) ≤ (p : ℝ≥0∞) ^ (k + j) * frakH hS M U y := by
    intro k j
    have hc : F.coeff k * (s₀ ^ k) (g.coeff j) ∈ F0 hS M U :=
      Sec9RowsStable.F0_mul U M hU (hF0 k)
        (Sec9RowsStable.F0_frob p U M hU k _ (hg0 j))
    exact Sec9RowsStable.frakH_term_le p U M hU _ y hc (k + j)
  have hsk : ∀ (k j : ℤ) (z : Kst (Kb := Kb) U), (s₀ ^ k) ((s₀ ^ j) z) = (s₀ ^ (k + j)) z := by
    intro k j z
    rw [← RingAut.mul_apply, ← zpow_add]
  -- the main identity
  have hdiff : ∀ N N' : ℕ, B ≤ N → (N : ℤ) + B ≤ N' →
      truncApply F N (truncApply g N' y) - truncApply (F * g) N y =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) B, ∑ j ∈ Finset.Icc (-(N' : ℤ)) N',
          if k + j < -(N : ℤ) then T k j else 0 := by
    intro N N' hBN hNN'
    have h1 : truncApply F N (truncApply g N' y) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) B, ∑ j ∈ Finset.Icc (-(N' : ℤ)) N', T k j := by
      unfold truncApply
      rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) B) (fun k hk => by
          simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk hk' => by
          simp only [Finset.mem_Icc] at hk hk'; rw [hB k (by omega), zero_mul])]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hsk, hT]
      ring
    have h2 : truncApply (F * g) N y =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) B, ∑ j ∈ Finset.Icc (-(N' : ℤ)) N',
          if -(N : ℤ) ≤ k + j ∧ k + j ≤ N then T k j else 0 := by
      unfold truncApply
      have hc : ∀ m ∈ Finset.Icc (-(N : ℤ)) N, (F * g).coeff m * (s₀ ^ m) y =
          ∑ k ∈ Finset.Icc (-(N : ℤ)) B, F.coeff k * (s₀ ^ k) (g.coeff (m - k)) * (s₀ ^ m) y := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [SkewLaurent.coeff_mul_eq_sum F g hB (Bg := 0) (fun k hk => hgpos k hk) m
          (a := -(N : ℤ)) (b := B) (by omega) le_rfl, Finset.sum_mul]
      rw [Finset.sum_congr rfl hc, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      rw [← Finset.sum_filter]
      rw [← Finset.sum_filter_of_ne (p := fun m => m - k ≤ (N' : ℤ)) (fun m _ hne => by
        by_contra hlt
        apply hne
        rw [hgpos (m - k) (by omega), map_zero, mul_zero, zero_mul])]
      refine Finset.sum_nbij' (fun m => m - k) (fun j => k + j) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        omega
      · intro m _; simp
      · intro j _; simp
      · intro m _
        simp only [hT]
        rw [show k + (m - k) = m by ring]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hk hj
    by_cases h3 : k + j < -(N : ℤ)
    · rw [if_pos h3, if_neg (by omega), sub_zero]
    · rw [if_neg h3]
      by_cases h4 : k + j ≤ N
      · rw [if_pos ⟨by omega, h4⟩, sub_self]
      · rw [if_neg (by omega), sub_zero]
        simp only [hT]
        rw [hgpos j (by omega), map_zero, mul_zero, zero_mul]
  -- the bound
  have hbound : ∀ N N' : ℕ, B ≤ N → (N : ℤ) + B ≤ N' →
      frakH hS M U (truncApply F N (truncApply g N' y) - truncApply (F * g) N y) ≤
        ((Finset.Icc (-(N : ℤ)) B).card : ℝ≥0∞) * ((p : ℝ≥0∞) ^ N)⁻¹ * frakH hS M U y := by
    intro N N' hBN hNN'
    rw [hdiff N N' hBN hNN']
    refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hM _ _).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k _ => ?_
    refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hM _ _).trans ?_
    have hterm : ∀ j ∈ Finset.Icc (-(N' : ℤ)) N',
        hgt (Fq := Fq) U M (if k + j < -(N : ℤ) then T k j else 0) ≤
          (if k + j < -(N : ℤ) then (p : ℝ≥0∞) ^ k * (p : ℝ≥0∞) ^ j else 0) * frakH hS M U y := by
      intro j _
      split_ifs
      · rw [← ENNReal.zpow_add (Sec9RowsStable.p_ne_zero' p) (Sec9RowsStable.p_ne_top' p)]
        exact hTle k j
      · rw [zero_mul]; exact (Sec9Proofs.frakH_zero (Fq := Fq) U M).le
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hsub : (Finset.Icc (-(N' : ℤ)) N').filter (fun j => k + j < -(N : ℤ)) ⊆
        Finset.Icc (-(N' : ℤ)) (-(N : ℤ) - k - 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      omega
    calc (p : ℝ≥0∞) ^ k * ∑ j ∈ (Finset.Icc (-(N' : ℤ)) N').filter (fun j => k + j < -(N : ℤ)),
          (p : ℝ≥0∞) ^ j
        ≤ (p : ℝ≥0∞) ^ k * (p : ℝ≥0∞) ^ (-(N : ℤ) - k) := by
          refine mul_le_mul_right ?_ _
          refine (Finset.sum_le_sum_of_subset hsub).trans ?_
          exact Sec9RowsStable.geom_Icc_le p (-(N : ℤ) - k) (-(N' : ℤ))
      _ = ((p : ℝ≥0∞) ^ N)⁻¹ := by
          rw [← ENNReal.zpow_add (Sec9RowsStable.p_ne_zero' p) (Sec9RowsStable.p_ne_top' p),
            show k + (-(N : ℤ) - k) = -(N : ℤ) by ring, ENNReal.zpow_neg, zpow_natCast]
  refine ⟨B.toNat, fun N => if B ≤ N then ((B.toNat : ℝ≥0∞) + 1) *
    (((N : ℝ≥0∞) + 1) ^ 4 * ((p : ℝ≥0∞) ^ N)⁻¹) * frakH hS M U y else ⊤, ?_, ?_⟩
  · have h1 := ENNReal.Tendsto.const_mul (tendsto_poly_div_pow p)
      (Or.inr (by simp : ((B.toNat : ℝ≥0∞) + 1) ≠ ⊤))
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hy.ne)
    rw [mul_zero, zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop B.toNat] with N hN
    rw [if_pos (by omega)]
  · intro N N' hNN'
    dsimp only
    by_cases hBN : B ≤ N
    · rw [if_pos hBN]
      refine (hbound N N' hBN (by omega)).trans ?_
      have hcard : (Finset.Icc (-(N : ℤ)) B).card ≤ (B.toNat + 1) * (N + 1) ^ 4 := by
        rw [Int.card_Icc]
        have h4 : N + 1 ≤ (N + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
        have he : (B + 1 - -(N : ℤ)).toNat = B.toNat + 1 + N := by omega
        rw [he]
        have : B.toNat + 1 + N ≤ (B.toNat + 1) * (N + 1) := by nlinarith
        exact this.trans (Nat.mul_le_mul_left _ h4)
      have hc : ((Finset.Icc (-(N : ℤ)) B).card : ℝ≥0∞) ≤ ((B.toNat : ℝ≥0∞) + 1) * ((N : ℝ≥0∞) + 1) ^ 4 := by
        have : (((Finset.Icc (-(N : ℤ)) B).card : ℕ) : ℝ≥0∞) ≤ (((B.toNat + 1) * (N + 1) ^ 4 : ℕ) : ℝ≥0∞) :=
          by exact_mod_cast hcard
        simpa using this
      calc ((Finset.Icc (-(N : ℤ)) B).card : ℝ≥0∞) * ((p : ℝ≥0∞) ^ N)⁻¹ * frakH hS M U y
          ≤ (((B.toNat : ℝ≥0∞) + 1) * ((N : ℝ≥0∞) + 1) ^ 4) * ((p : ℝ≥0∞) ^ N)⁻¹ * frakH hS M U y :=
            mul_le_mul_left (mul_le_mul_left hc _) _
        _ = _ := by ring
    · rw [if_neg hBN]; exact le_top

/-- **The analytic heart of `prop:indep`** (paper, l. 352-358: truncations `e_N`
([LD, Lemma 9.6] = `truncML_proof`), the Hasse-derivative Cramer step ([LD, Lemmas 9.4(c), 9.5(a)],
`Sec9CstarSpan`, `Sec9DetKernel.cstar_kernel`) giving `𝔥(σ e_N) = O(N^4 p^{-N})`, and the limit
`σ e_N → ∑_l R_l ρ_l(σ) u_l` ([LD, Lemma 9.6(iii)])). A relation `R` with coefficients in
`K^perf` gives the relation `R D_σ` for every `σ ∈ Aut(k̄/K)` of Weil degree `0`. -/
theorem rel_rho (w : ℕ) (hq : Fintype.card Fq = p ^ w) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam))
    {ι : Type} [Fintype ι] (blk : ι → Fin G.cd.ℓ) (Λ : ι → Set Kb)
    (hΛ : ∀ l, IsFGPsiModuleIn (G.cd.ψ (blk l)) K (Λ l))
    (x : ι → Kst (Kb := Kb) U) (hx : ∀ l, x l ∈ upowOf U (Λ l))
    (hxh : ∀ l, hgt (Fq := Fq) U M (x l) < ⊤)
    (R : ι → LF p Kb) (hRK : ∀ l k, (R l).coeff k ∈ perfSet Fq Kb p K)
    (hR : Rel Fq p U M x R) (σ : Kb ≃ₐ[K] Kb) (hσ : IsWeilDeg Fq σ 0) :
    Rel Fq p U M x (fun l => R l * embedL p w Kb (rho p w (Zc (blk l)) σ 0)) := by
  classical
  have hM := hU.2.1
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, pow_zero] at hq
      exact absurd hq (Fintype.one_lt_card (α := Fq)).ne'
    · exact h
  obtain ⟨t₀, ht₀, D, hD, u, uσ, Cx, Cb, hCx, hCb, hux, huσ, hstr⟩ :=
    trunc_struct p U w hq M hU G hG hmax K hK Zc hZc blk Λ hΛ x hx hxh R hRK σ hσ
  obtain ⟨Cs, Bs, hCs, hSN⟩ := rel_rate p U M hU x hxh R hR
  choose L hL hLip using fun l => trunc_lip (Fq := Fq) p U M hU (R l)
  set ρL : ι → LL p U (Kb := Kb) := fun l => embedL p w (Kst (Kb := Kb) U) (rho p w (Zc (blk l)) σ 0)
    with hρL
  have hρ0 : ∀ l k, (ρL l).coeff k ∈ F0 hS M U := fun l k =>
    Sec9StabLimit.embedL_coeff_hgt (Fq := Fq) p hU w _ k
  have hρpos : ∀ l k, 0 < k → (ρL l).coeff k = 0 := by
    intro l k hk
    refine Sec9StabLimit.embedL_coeff_pos p U w hw _ ?_ k hk
    intro m hm
    obtain ⟨Zinv, hZi0, h1, h2, -⟩ :=
      Sec9Proofs.uniformizer_inv_proof G hG K hK (blk l) (Zc (blk l)) (hZc (blk l))
    exact Sec9Proofs.TruncMLParts.rho_coeff_pos p w hq (Zc (blk l)) Zinv (hZc (blk l)).1 hZi0 h1 h2
      σ m hm
  choose Bc εc hεc hcomp using fun l =>
    trunc_comp p U M hU (R l) (ρL l) (hρ0 l) (hρpos l) (x l) (hxh l)
  -- the bound on `σ e_N`
  set Lsum : ℝ≥0∞ := ∑ l, L l with hLsum
  have hLsum_top : Lsum ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => hL l
  set K1 : ℝ≥0∞ := Cb ^ 2 * (Cs + Lsum * Cx) with hK1
  have hK1top : K1 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hCb)
      (ENNReal.add_ne_top.2 ⟨hCs, ENNReal.mul_ne_top hLsum_top hCx⟩)
  have heσ : ∀ N, Bs ≤ N → frakH hS M U (eN p U R uσ N) ≤
      K1 * (((N : ℝ≥0∞) + 1) ^ 4 * ((p : ℝ≥0∞) ^ N)⁻¹) := by
    intro N hN
    obtain ⟨e, b, β, c, S, hb, hβ, hc, he, hES, heσ⟩ := hstr N
    have hfrob : ∀ y : Kst (Kb := Kb) U, frakH hS M U (y ^ (p ^ e)) =
        (p : ℝ≥0∞) ^ e * frakH hS M U y := fun y => frakH_pow_char (Fq := Fq) p U M hM e y
    have hcr := cramer_cstar U M hU K hK.1 t₀ ht₀ D hD S σ hσ β hβ c hc hES
    rw [← heσ, ← he, hfrob, hfrob] at hcr
    have hpe0 : (p : ℝ≥0∞) ^ e ≠ 0 := pow_ne_zero _ (Sec9RowsStable.p_ne_zero' p)
    have hpet : (p : ℝ≥0∞) ^ e ≠ ⊤ := ENNReal.pow_ne_top (Sec9RowsStable.p_ne_top' p)
    have h1 : frakH hS M U (eN p U R uσ N) ≤ (b : ℝ≥0∞) ^ 2 * frakH hS M U (eN p U R u N) := by
      rw [mul_left_comm] at hcr
      exact (ENNReal.mul_le_mul_iff_right hpe0 hpet).1 hcr
    -- `e_N = S_N - ∑_l R_{l,N}(x_l - u_{l,N})`
    have hEN : eN p U R u N = ∑ l, truncApply (dgL p U (R l)) N (x l) -
        ∑ l, truncApply (dgL p U (R l)) N (x l - u l N) := by
      simp only [eN, truncApply_sub_arg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have h2 : frakH hS M U (eN p U R u N) ≤ (Cs + Lsum * Cx) * ((p : ℝ≥0∞) ^ N)⁻¹ := by
      rw [hEN]
      refine (Sec9Proofs.TruncMLParts.hgt_sub_le (Fq := Fq) hM _ _).trans ?_
      rw [add_mul]
      refine add_le_add (hSN N hN) ?_
      refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hM _ _).trans ?_
      rw [hLsum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      refine (hLip l N _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_right (hux l N) _
    have hb2 : (b : ℝ≥0∞) ^ 2 ≤ Cb ^ 2 * ((N : ℝ≥0∞) + 1) ^ 4 := by
      calc (b : ℝ≥0∞) ^ 2 ≤ (Cb * ((N : ℝ≥0∞) + 1) ^ 2) ^ 2 := pow_le_pow_left' hb 2
        _ = Cb ^ 2 * ((N : ℝ≥0∞) + 1) ^ 4 := by ring
    calc frakH hS M U (eN p U R uσ N) ≤ (b : ℝ≥0∞) ^ 2 * frakH hS M U (eN p U R u N) := h1
      _ ≤ (Cb ^ 2 * ((N : ℝ≥0∞) + 1) ^ 4) * ((Cs + Lsum * Cx) * ((p : ℝ≥0∞) ^ N)⁻¹) :=
          mul_le_mul' hb2 h2
      _ = K1 * (((N : ℝ≥0∞) + 1) ^ 4 * ((p : ℝ≥0∞) ^ N)⁻¹) := by rw [hK1]; ring
  have hlim1 : Tendsto (fun N : ℕ => K1 * (((N : ℝ≥0∞) + 1) ^ 4 * ((p : ℝ≥0∞) ^ N)⁻¹)) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (tendsto_poly_div_pow p) (Or.inr hK1top)
    rwa [mul_zero] at this
  have hlim2 : Tendsto (fun N => ∑ l, εc l N) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun l _ => hεc l
    simpa using this
  -- the target
  unfold Rel IsZeroInCompl
  have hdg : ∀ l, dgL p U (R l * embedL p w Kb (rho p w (Zc (blk l)) σ 0)) =
      dgL p U (R l) * ρL l := fun l => by rw [map_mul, dgL_embedL]
  simp only [hdg]
  refine Sec9StabLimit.tendsto_of_forall_le_mul (2 + Lsum) (ENNReal.add_ne_top.2 ⟨by simp,
    hLsum_top⟩) _ fun η hη => ?_
  choose N0 hN0 using fun l => huσ l η hη
  set N1 : ℕ := Finset.univ.sup N0 with hN1
  set B1 : ℕ := Finset.univ.sup Bc with hB1
  have hN0le : ∀ l, N0 l ≤ N1 := fun l => Finset.le_sup (f := N0) (Finset.mem_univ l)
  have hBle : ∀ l, Bc l ≤ B1 := fun l => Finset.le_sup (f := Bc) (Finset.mem_univ l)
  filter_upwards [hlim1.eventually (ge_mem_nhds hη), hlim2.eventually (ge_mem_nhds hη),
    eventually_ge_atTop Bs, eventually_ge_atTop N1] with N hN1' hN2' hNB hNN1
  set N' : ℕ := N + B1 + N1
  set A : Kst (Kb := Kb) U := ∑ l, (truncApply (dgL p U (R l)) N (uσ l N) -
    truncApply (dgL p U (R l)) N (truncApply (ρL l) N' (x l)))
  set Bs' : Kst (Kb := Kb) U := ∑ l, (truncApply (dgL p U (R l)) N (truncApply (ρL l) N' (x l)) -
    truncApply (dgL p U (R l) * ρL l) N (x l))
  have hdec : ∑ l, truncApply (dgL p U (R l) * ρL l) N (x l) = eN p U R uσ N - A - Bs' := by
    simp only [eN, A, Bs', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hA : frakH hS M U A ≤ Lsum * η := by
    refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hM _ _).trans ?_
    rw [hLsum, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← truncApply_sub_arg]
    refine (hLip l N _).trans (mul_le_mul_right ?_ _)
    have := hN0 l N (le_trans (hN0le l) hNN1) N' (by have := hN0le l; omega)
    unfold truncApplyRow at this
    rw [Fin.sum_univ_one] at this
    exact this.le
  have hB : frakH hS M U Bs' ≤ ∑ l, εc l N := by
    refine (Sec9Proofs.TruncMLParts.hgt_sum_le (Fq := Fq) hM _ _).trans ?_
    exact Finset.sum_le_sum fun l _ => hcomp l N N' (by have := hBle l; omega)
  rw [hdec]
  calc frakH hS M U (eN p U R uσ N - A - Bs')
      ≤ frakH hS M U (eN p U R uσ N) + frakH hS M U A + frakH hS M U Bs' := by
        refine (Sec9Proofs.TruncMLParts.hgt_sub_le (Fq := Fq) hM _ _).trans ?_
        exact add_le_add (Sec9Proofs.TruncMLParts.hgt_sub_le (Fq := Fq) hM _ _) le_rfl
    _ ≤ η + Lsum * η + η := add_le_add (add_le_add ((heσ N hNB).trans hN1') hA) (hB.trans hN2')
    _ = (2 + Lsum) * η := by ring


end Rho

end

end ZilberPinkCurves.Indep
