module

public import DrinfeldZilberPinkCurves.Infra.HasseVarAlg
public import DrinfeldZilberPinkCurves.Infra.HasseVarVec

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v w

namespace ZilberPinkCurves.HasseVar

open ZilberPinkLowDim ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Proofs ZilberPinkLowDim.Sec9Draft
  ZilberPink.Infra.FFHeight TauCeti IntermediateField Module

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb]
variable (K : IntermediateField (RatFunc Fq) Kb)

section Basic

variable (Fq) in
/-- Height of an element of `K^sep`. -/
def hR (x : Ksep K) : ℝ := ratFuncAbsLogHeight Fq Kb (x : Kb)

variable {K}

theorem hR_nonneg (x : Ksep K) : 0 ≤ hR (Fq := Fq) K x :=
  absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _

theorem hR_add (x y : Ksep K) : hR (Fq := Fq) K (x + y) ≤ hR (Fq := Fq) K x + hR (Fq := Fq) K y := by
  unfold hR; push_cast; exact absLogHeight_add_le _ _ _ _ _

theorem hR_mul (x y : Ksep K) : hR (Fq := Fq) K (x * y) ≤ hR (Fq := Fq) K x + hR (Fq := Fq) K y := by
  unfold hR; push_cast; exact absLogHeight_mul_le _ _ _ _ _

theorem hR_neg (x : Ksep K) : hR (Fq := Fq) K (-x) = hR (Fq := Fq) K x := by
  unfold hR; push_cast; exact absLogHeight_neg _ _ _ _

theorem hR_inv (x : Ksep K) : hR (Fq := Fq) K x⁻¹ = hR (Fq := Fq) K x := by
  unfold hR; push_cast; exact absLogHeight_inv _ _ _ _

theorem hR_pow (x : Ksep K) (n : ℕ) : hR (Fq := Fq) K (x ^ n) = n * hR (Fq := Fq) K x := by
  unfold hR; push_cast; exact absLogHeight_pow _ _ _ _ _

theorem hR_natCast (n : ℕ) : hR (Fq := Fq) K (n : Ksep K) = 0 := by
  unfold hR; push_cast
  exact absLogHeight_eq_zero_of_isAlgebraic _ _ _ (isAlgebraic_natCast n)

theorem hR_sum {ι : Type*} (s : Finset ι) (f : ι → Ksep K) :
    hR (Fq := Fq) K (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hR (Fq := Fq) K (f i) := by
  unfold hR; push_cast; exact absLogHeight_sum_le _ _ _ _ _

theorem hR_zero : hR (Fq := Fq) K (0 : Ksep K) = 0 := by
  unfold hR; simp

end Basic

section Leibniz

variable (D : HasseStr ℤ (Ksep K))

theorem hasse_zero_apply (x : Ksep K) : D.hasse 0 x = x := by
  simp [HasseStr.hasse, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, D.constantCoeff_apply']

theorem hasse_zero_zero (i : ℕ) : D.hasse i (0 : Ksep K) = 0 := by
  simp [HasseStr.hasse]

theorem hasse_one_pos {i : ℕ} (hi : 0 < i) : D.hasse i (1 : Ksep K) = 0 := by
  simp only [HasseStr.hasse, map_one]
  rw [MvPowerSeries.coeff_one]
  rw [if_neg]
  intro h
  have := congrArg (fun f => f ()) h
  simp at this
  omega

/-- Leibniz rule for `w^(k+1)` with the extreme terms separated. -/
theorem hasse_pow_succ (w : Ksep K) (k ν : ℕ) :
    D.hasse (ν + 1) (w ^ (k + 1)) =
      w ^ k * D.hasse (ν + 1) w +
        ∑ i ∈ Finset.range ν, D.hasse (i + 1) (w ^ k) * D.hasse (ν - i) w +
          D.hasse (ν + 1) (w ^ k) * w := by
  rw [pow_succ, D.hasse_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [hasse_zero_apply, Nat.sub_zero, Nat.sub_self, pow_zero]
  have : ∀ i ∈ Finset.range ν, D.hasse (i + 1) (w ^ k) * D.hasse (ν + 1 - (i + 1)) w =
      D.hasse (i + 1) (w ^ k) * D.hasse (ν - i) w := fun i _ => by
    rw [Nat.add_sub_add_right]
  rw [Finset.sum_congr rfl this]
  ring

end Leibniz

section Bound

variable [FiniteDimensional (RatFunc Fq) K]

/-- Uniform linear bound for the first `c+1` Hasse derivatives of elements of `K`. -/
theorem hasse_height_uniform (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (c : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ j ≤ c, ∀ x : K,
      hR (Fq := Fq) K (D.hasse j (algebraMap K (Ksep K) x)) ≤
        B * ratFuncAbsLogHeight Fq Kb (x : Kb) + C := by
  have h := fun j : ℕ => hasseheight_b_gen K t₀ ht₀ D hD j
  choose cj Cj hc0 hcj using h
  refine ⟨∑ j ∈ Finset.range (c + 1), (1 + cj j), ∑ j ∈ Finset.range (c + 1), |Cj j|,
    Finset.sum_nonneg fun j _ => by linarith [hc0 j], Finset.sum_nonneg fun j _ => abs_nonneg _,
    fun j hj x => ?_⟩
  have hx0 : 0 ≤ ratFuncAbsLogHeight Fq Kb (x : Kb) := absLogHeight_nonneg _ _ _ _
  have hjm : j ∈ Finset.range (c + 1) := Finset.mem_range.2 (by omega)
  have h1 : 1 + cj j ≤ ∑ j ∈ Finset.range (c + 1), (1 + cj j) :=
    Finset.single_le_sum (f := fun j => 1 + cj j) (fun j _ => by linarith [hc0 j]) hjm
  have h2 : |Cj j| ≤ ∑ j ∈ Finset.range (c + 1), |Cj j| :=
    Finset.single_le_sum (f := fun j => |Cj j|) (fun j _ => abs_nonneg _) hjm
  have := hcj j x
  show ratFuncAbsLogHeight Fq Kb (hasseKK K D j x) ≤ _
  nlinarith [le_abs_self (Cj j), mul_le_mul_of_nonneg_right h1 hx0]

end Bound

section Equation

variable (D : HasseStr ℤ (Ksep K))

/-- `D^{(c)}(w^k) - k w^{k-1} D^{(c)} w`. -/
def Ek (w : Ksep K) (c k : ℕ) : Ksep K :=
  D.hasse c (w ^ k) - (k : Ksep K) * w ^ (k - 1) * D.hasse c w

theorem Ek_zero (w : Ksep K) (ν : ℕ) : Ek K D w (ν + 1) 0 = 0 := by
  simp [Ek, hasse_one_pos K D (Nat.succ_pos ν)]

theorem Ek_succ (w : Ksep K) (ν k : ℕ) :
    Ek K D w (ν + 1) (k + 1) = w * Ek K D w (ν + 1) k +
      ∑ i ∈ Finset.range ν, D.hasse (i + 1) (w ^ k) * D.hasse (ν - i) w := by
  unfold Ek
  rw [hasse_pow_succ]
  have hk : (k : Ksep K) * w ^ (k - 1) * w = k * w ^ k := by
    cases k with
    | zero => simp
    | succ k => simp [pow_succ]; ring
  have hk' : ((k + 1 : ℕ) : Ksep K) * w ^ (k + 1 - 1) = (k : Ksep K) * w ^ (k - 1) * w + w ^ k := by
    rw [hk, Nat.add_sub_cancel]; push_cast; ring
  rw [hk']
  ring

theorem hasse_mul_split (a y : Ksep K) (ν : ℕ) :
    D.hasse (ν + 1) (a * y) = a * D.hasse (ν + 1) y +
      ∑ j ∈ Finset.range (ν + 1), D.hasse (j + 1) a * D.hasse (ν - j) y := by
  rw [D.hasse_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [hasse_zero_apply, Nat.sub_zero]
  have : ∀ j ∈ Finset.range (ν + 1), D.hasse (j + 1) a * D.hasse (ν + 1 - (j + 1)) y =
      D.hasse (j + 1) a * D.hasse (ν - j) y := fun j _ => by rw [Nat.add_sub_add_right]
  rw [Finset.sum_congr rfl this]
  ring

theorem hasse_sum_ksep {ι : Type*} (s : Finset ι) (f : ι → Ksep K) (n : ℕ) :
    D.hasse n (∑ i ∈ s, f i) = ∑ i ∈ s, D.hasse n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasseStr.hasse]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.hasse_add, ih]

/-- The key equation: `f'(w) D^{(ν+1)} w` in terms of lower derivatives. -/
theorem deriv_eq (f : Polynomial K) (w : Ksep K) (hf : Polynomial.aeval w f = 0) (ν : ℕ) :
    Polynomial.aeval w (Polynomial.derivative f) * D.hasse (ν + 1) w =
      -(∑ k ∈ Finset.range (f.natDegree + 1), algebraMap K (Ksep K) (f.coeff k) * Ek K D w (ν + 1) k)
      - ∑ k ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (ν + 1),
          D.hasse (j + 1) (algebraMap K (Ksep K) (f.coeff k)) * D.hasse (ν - j) (w ^ k) := by
  have h0 := hf
  rw [Polynomial.aeval_eq_sum_range] at h0
  have h1 : D.hasse (ν + 1) (∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • w ^ k) = 0 := by
    rw [h0]; exact hasse_zero_zero K D _
  rw [hasse_sum_ksep K D] at h1
  have h2 : ∀ k ∈ Finset.range (f.natDegree + 1), D.hasse (ν + 1) (f.coeff k • w ^ k) =
      algebraMap K (Ksep K) (f.coeff k) * (Ek K D w (ν + 1) k +
        (k : Ksep K) * w ^ (k - 1) * D.hasse (ν + 1) w) +
      ∑ j ∈ Finset.range (ν + 1),
          D.hasse (j + 1) (algebraMap K (Ksep K) (f.coeff k)) * D.hasse (ν - j) (w ^ k) := by
    intro k _
    rw [Algebra.smul_def, hasse_mul_split]
    congr 2
    unfold Ek; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib] at h1
  have hd : Polynomial.aeval w (Polynomial.derivative f) =
      ∑ k ∈ Finset.range (f.natDegree + 1),
        algebraMap K (Ksep K) (f.coeff k) * ((k : Ksep K) * w ^ (k - 1)) := by
    conv_lhs => rw [Polynomial.as_sum_range' f (f.natDegree + 1) (Nat.lt_succ_self _)]
    rw [Polynomial.derivative_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    simp
    ring
  rw [hd, Finset.sum_mul]
  have : ∀ k ∈ Finset.range (f.natDegree + 1),
      algebraMap K (Ksep K) (f.coeff k) * (Ek K D w (ν + 1) k + (k : Ksep K) * w ^ (k - 1) * D.hasse (ν + 1) w) =
      algebraMap K (Ksep K) (f.coeff k) * Ek K D w (ν + 1) k +
      algebraMap K (Ksep K) (f.coeff k) * ((k : Ksep K) * w ^ (k - 1)) * D.hasse (ν + 1) w :=
    fun k _ => by ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib] at h1
  linear_combination h1

end Equation

section Main

variable [FiniteDimensional (RatFunc Fq) K]

theorem sum_le_const {ι : Type*} (s : Finset ι) (f : ι → ℝ) (b : ℝ) (h : ∀ i ∈ s, f i ≤ b) :
    ∑ i ∈ s, f i ≤ s.card * b := by
  have := Finset.sum_le_card_nsmul s f b h
  rwa [nsmul_eq_mul] at this

theorem aeval_derivative_eq (f : Polynomial K) (w : Ksep K) :
    Polynomial.aeval w (Polynomial.derivative f) =
      ∑ k ∈ Finset.range (f.natDegree + 1),
        algebraMap K (Ksep K) (f.coeff k) * ((k : Ksep K) * w ^ (k - 1)) := by
  conv_lhs => rw [Polynomial.as_sum_range' f (f.natDegree + 1) (Nat.lt_succ_self _)]
  rw [Polynomial.derivative_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial]
  simp
  ring

set_option maxHeartbeats 3200000 in
/-- Implicit differentiation: heights of `D^{(i)}(w^k)`, `i ≤ c`, `k ≤ D₀`. -/
theorem impl1 (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (D0 : ℕ) (hD0 : 1 ≤ D0) (c : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Ksep K, (minpoly K w).natDegree ≤ D0 → ∀ i ≤ c, ∀ k ≤ D0,
      hR (Fq := Fq) K (D.hasse i (w ^ k)) ≤ A * (1 + hR (Fq := Fq) K w) := by
  induction c with
  | zero =>
    refine ⟨D0, by positivity, fun w _ i hi k hk => ?_⟩
    have : i = 0 := by omega
    subst this
    rw [hasse_zero_apply, hR_pow]
    have := hR_nonneg (Fq := Fq) w
    nlinarith [(by exact_mod_cast hk : (k : ℝ) ≤ D0)]
  | succ ν ih =>
    obtain ⟨a, ha0, ha⟩ := ih
    obtain ⟨B, C, hB0, hC0, hBC⟩ := hasse_height_uniform K t₀ ht₀ D hD (ν + 1)
    set Hc : ℝ := 2 ^ D0 * D0 with hHc
    have hHc0 : 0 ≤ Hc := by positivity
    set Mx : ℝ := B * Hc + C with hMx
    have hMx0 : 0 ≤ Mx := by positivity
    set Ad : ℝ := (D0 + 1) * (Hc + D0) + (D0 + 1) * ((Hc + D0 * (1 + 2 * ν * a)) +
      (ν + 1) * (Mx + a)) with hAd
    have hAd0 : 0 ≤ Ad := by positivity
    set Ak : ℝ := D0 * (1 + 2 * ν * a) + D0 + Ad with hAk
    have hAk0 : 0 ≤ Ak := by positivity
    clear_value Hc Mx Ad Ak
    refine ⟨a + Ad + Ak, by positivity, fun w hdeg i hi k hk => ?_⟩
    set hw := hR (Fq := Fq) K w with hhw
    have hw0 : 0 ≤ hw := hR_nonneg w
    have hu : 0 < 1 + hw := by linarith
    set f := minpoly K w with hf
    have hmin : minpoly K ((w : Ksep K) : Kb) = f := minpoly.algebraMap_eq (algebraMap (Ksep K) Kb).injective w
    have hcoefK : ∀ k, ratFuncAbsLogHeight Fq Kb ((f.coeff k : K) : Kb) ≤ Hc * hw := by
      intro k
      have := h_minpoly_coeff K D0 (w : Kb) (by rw [hmin]; exact hdeg) k
      rw [hmin] at this
      rw [hHc]; exact this
    have hcoef : ∀ k, hR (Fq := Fq) K (algebraMap K (Ksep K) (f.coeff k)) ≤ Hc * hw := fun k => hcoefK k
    have hDcoef : ∀ j ≤ ν + 1, ∀ k, hR (Fq := Fq) K (D.hasse j (algebraMap K (Ksep K) (f.coeff k))) ≤
        Mx * (1 + hw) := by
      intro j hj k
      refine (hBC j hj (f.coeff k)).trans ?_
      have := mul_le_mul_of_nonneg_left (hcoefK k) hB0
      nlinarith [mul_nonneg hC0 hw0, mul_nonneg hB0 hHc0]
    have hP1 : ∀ j ≤ ν, hR (Fq := Fq) K (D.hasse j w) ≤ a * (1 + hw) := by
      intro j hj
      have := ha w hdeg j hj 1 hD0
      rwa [pow_one] at this
    have hmid : ∀ k ≤ D0, hR (Fq := Fq) K (∑ i ∈ Finset.range ν, D.hasse (i + 1) (w ^ k) *
        D.hasse (ν - i) w) ≤ ν * (2 * a * (1 + hw)) := by
      intro k hk
      refine (hR_sum _ _).trans ?_
      have := sum_le_const (Finset.range ν) (fun i => hR (Fq := Fq) K (D.hasse (i + 1) (w ^ k) *
        D.hasse (ν - i) w)) (2 * a * (1 + hw)) (fun i hi => by
          refine (hR_mul _ _).trans ?_
          have h1 := ha w hdeg (i + 1) (by have := Finset.mem_range.1 hi; omega) k hk
          have h2 := hP1 (ν - i) (by omega)
          linarith)
      simpa using this
    have hE : ∀ k ≤ D0, hR (Fq := Fq) K (Ek K D w (ν + 1) k) ≤ k * ((1 + hw) * (1 + 2 * ν * a)) := by
      intro k
      induction k with
      | zero => intro _; simp [Ek_zero, hR_zero]
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        rw [Ek_succ]
        refine (hR_add _ _).trans ?_
        have h2 := hR_mul (Fq := Fq) w (Ek K D w (ν + 1) k)
        have h3 := hmid k (by omega)
        push_cast
        nlinarith [mul_nonneg ha0 hu.le]
    have hder : hR (Fq := Fq) K (Polynomial.aeval w (Polynomial.derivative f)) ≤
        (D0 + 1) * ((Hc + D0) * (1 + hw)) := by
      rw [aeval_derivative_eq]
      refine (hR_sum _ _).trans ?_
      refine (sum_le_const _ _ ((Hc + D0) * (1 + hw)) fun k hk => ?_).trans ?_
      · refine (hR_mul _ _).trans ?_
        have hk' : k ≤ D0 := by have := Finset.mem_range.1 hk; omega
        have h2 := hR_mul (Fq := Fq) (k : Ksep K) (w ^ (k - 1))
        rw [hR_natCast, hR_pow] at h2
        have : ((k - 1 : ℕ) : ℝ) ≤ D0 := by exact_mod_cast (Nat.sub_le _ _).trans hk'
        have := hcoef k
        nlinarith [mul_le_mul_of_nonneg_right ‹((k - 1 : ℕ) : ℝ) ≤ D0› hw0]
      · rw [Finset.card_range]
        have : ((f.natDegree + 1 : ℕ) : ℝ) ≤ D0 + 1 := by exact_mod_cast Nat.succ_le_succ hdeg
        exact mul_le_mul_of_nonneg_right this (by positivity)
    have hnz : Polynomial.aeval w (Polynomial.derivative f) ≠ 0 :=
      (Algebra.IsSeparable.isSeparable K w).aeval_derivative_ne_zero (minpoly.aeval K w)
    have heq := deriv_eq K D f w (minpoly.aeval K w) ν
    obtain ⟨X, hX⟩ : ∃ X : Ksep K, X = -(∑ k ∈ Finset.range (f.natDegree + 1),
        algebraMap K (Ksep K) (f.coeff k) * Ek K D w (ν + 1) k) -
      ∑ k ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (ν + 1),
          D.hasse (j + 1) (algebraMap K (Ksep K) (f.coeff k)) * D.hasse (ν - j) (w ^ k) := ⟨_, rfl⟩
    rw [← hX] at heq
    have hδ : D.hasse (ν + 1) w = (Polynomial.aeval w (Polynomial.derivative f))⁻¹ * X := by
      rw [← heq]; field_simp
    have hS1 : hR (Fq := Fq) K (∑ k ∈ Finset.range (f.natDegree + 1),
        algebraMap K (Ksep K) (f.coeff k) * Ek K D w (ν + 1) k) ≤
        (D0 + 1) * ((Hc + D0 * (1 + 2 * ν * a)) * (1 + hw)) := by
      refine (hR_sum _ _).trans ?_
      refine (sum_le_const _ _ ((Hc + D0 * (1 + 2 * ν * a)) * (1 + hw)) fun k hk => ?_).trans ?_
      · refine (hR_mul _ _).trans ?_
        have hk' : k ≤ D0 := by have := Finset.mem_range.1 hk; omega
        have h1 := hcoef k
        have h2 := hE k hk'
        have : (k : ℝ) ≤ D0 := by exact_mod_cast hk'
        have h4 : 0 ≤ (1 + hw) * (1 + 2 * ν * a) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right this h4]
      · rw [Finset.card_range]
        have : ((f.natDegree + 1 : ℕ) : ℝ) ≤ D0 + 1 := by exact_mod_cast Nat.succ_le_succ hdeg
        exact mul_le_mul_of_nonneg_right this (by positivity)
    have hS2 : hR (Fq := Fq) K (∑ k ∈ Finset.range (f.natDegree + 1), ∑ j ∈ Finset.range (ν + 1),
          D.hasse (j + 1) (algebraMap K (Ksep K) (f.coeff k)) * D.hasse (ν - j) (w ^ k)) ≤
        (D0 + 1) * ((ν + 1) * ((Mx + a) * (1 + hw))) := by
      refine (hR_sum _ _).trans ?_
      refine (sum_le_const _ _ ((ν + 1) * ((Mx + a) * (1 + hw))) fun k hk => ?_).trans ?_
      · refine (hR_sum _ _).trans ?_
        refine (sum_le_const _ _ ((Mx + a) * (1 + hw)) fun j hj => ?_).trans ?_
        · refine (hR_mul _ _).trans ?_
          have hk' : k ≤ D0 := by have := Finset.mem_range.1 hk; omega
          have hj' := Finset.mem_range.1 hj
          have h1 := hDcoef (j + 1) (by omega) k
          have h2 := ha w hdeg (ν - j) (by omega) k hk'
          nlinarith
        · rw [Finset.card_range]; push_cast; exact le_rfl
      · rw [Finset.card_range]
        have : ((f.natDegree + 1 : ℕ) : ℝ) ≤ D0 + 1 := by exact_mod_cast Nat.succ_le_succ hdeg
        exact mul_le_mul_of_nonneg_right this (by positivity)
    have hXb : hR (Fq := Fq) K X ≤ (D0 + 1) * ((Hc + D0 * (1 + 2 * ν * a)) * (1 + hw)) +
        (D0 + 1) * ((ν + 1) * ((Mx + a) * (1 + hw))) := by
      rw [hX, sub_eq_add_neg]
      refine (hR_add _ _).trans ?_
      rw [hR_neg, hR_neg]
      linarith
    have hδb : hR (Fq := Fq) K (D.hasse (ν + 1) w) ≤ Ad * (1 + hw) := by
      rw [hδ]
      refine (hR_mul _ _).trans ?_
      rw [hR_inv]
      have : Ad * (1 + hw) = (D0 + 1) * ((Hc + D0) * (1 + hw)) +
          ((D0 + 1) * ((Hc + D0 * (1 + 2 * ν * a)) * (1 + hw)) +
            (D0 + 1) * ((ν + 1) * ((Mx + a) * (1 + hw)))) := by rw [hAd]; ring
      rw [this]
      linarith
    -- conclusion
    have hAdle : Ad * (1 + hw) ≤ (a + Ad + Ak) * (1 + hw) :=
      mul_le_mul_of_nonneg_right (by linarith) hu.le
    by_cases hiν : i ≤ ν
    · refine (ha w hdeg i hiν k hk).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hu.le
    · have hic : i = ν + 1 := by omega
      subst hic
      have hPE : D.hasse (ν + 1) (w ^ k) = Ek K D w (ν + 1) k +
          (k : Ksep K) * w ^ (k - 1) * D.hasse (ν + 1) w := by unfold Ek; ring
      rw [hPE]
      refine (hR_add _ _).trans ?_
      have h1 := hE k hk
      have h2 := hR_mul (Fq := Fq) ((k : Ksep K) * w ^ (k - 1)) (D.hasse (ν + 1) w)
      have h3 := hR_mul (Fq := Fq) (k : Ksep K) (w ^ (k - 1))
      rw [hR_natCast, hR_pow] at h3
      have hk1 : ((k - 1 : ℕ) : ℝ) ≤ D0 := by exact_mod_cast (Nat.sub_le _ _).trans hk
      have hk2 : (k : ℝ) ≤ D0 := by exact_mod_cast hk
      have h4 : 0 ≤ (1 + hw) * (1 + 2 * ν * a) := by positivity
      have e1 : (k : ℝ) * ((1 + hw) * (1 + 2 * ν * a)) ≤ D0 * ((1 + hw) * (1 + 2 * ν * a)) :=
        mul_le_mul_of_nonneg_right hk2 h4
      have e2 : ((k - 1 : ℕ) : ℝ) * hw ≤ D0 * (1 + hw) := by
        have h5 := mul_le_mul_of_nonneg_right hk1 hw0
        have h6 : (D0 : ℝ) * hw ≤ D0 * (1 + hw) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        linarith
      have e3 : Ad * (1 + hw) ≤ (a + Ad + Ak) * (1 + hw) := hAdle
      have e4 : Ak * (1 + hw) = D0 * ((1 + hw) * (1 + 2 * ν * a)) + D0 * (1 + hw) + Ad * (1 + hw) := by
        rw [hAk]; ring
      have e5 : Ak * (1 + hw) ≤ (a + Ad + Ak) * (1 + hw) :=
        mul_le_mul_of_nonneg_right (by linarith) hu.le
      linarith

end Main

section Product

variable [FiniteDimensional (RatFunc Fq) K]

omit [FiniteDimensional (RatFunc Fq) K] in
theorem hasseKb_eq (D : HasseStr ℤ (Ksep K)) (ν : ℕ) (x : Ksep K) :
    hasseKb K D ν (x : Kb) = (D.hasse ν x : Kb) := by
  unfold hasseKb
  rw [dif_pos x.2]

/-- Growth of the bound for products of `m` factors. -/
def Gm (ν : ℕ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (ν + 1) * (1 + Gm ν m)

theorem Gm_nonneg (ν m : ℕ) : 0 ≤ Gm ν m := by
  induction m with
  | zero => simp [Gm]
  | succ m ih => simp only [Gm]; positivity

theorem Gm_succ_le (ν n : ℕ) : Gm ν n ≤ Gm ν (n + 1) := by
  induction n with
  | zero => simp only [Gm]; positivity
  | succ n ih =>
    show (ν + 1) * (1 + Gm ν n) ≤ (ν + 1) * (1 + Gm ν (n + 1))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem Gm_mono (ν : ℕ) {m n : ℕ} (h : m ≤ n) : Gm ν m ≤ Gm ν n :=
  monotone_nat_of_le_succ (Gm_succ_le ν) h

theorem hR_hasse_prod (D : HasseStr ℤ (Ksep K)) (ν : ℕ) (M : ℝ) (hM : 0 ≤ M) {ι : Type*}
    (x : ι → Ksep K) (hx : ∀ i, ∀ c ≤ ν, hR (Fq := Fq) K (D.hasse c (x i)) ≤ M) (s : Multiset ι) :
    ∀ c ≤ ν, hR (Fq := Fq) K (D.hasse c (s.map x).prod) ≤ Gm ν (Multiset.card s) * M := by
  induction s using Multiset.induction_on with
  | empty =>
    intro c hc
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, Gm, zero_mul]
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · rw [hasse_zero_apply]; unfold hR; simp
    · rw [hasse_one_pos K D hpos, hR_zero]
  | cons a s ih =>
    intro c hc
    rw [Multiset.map_cons, Multiset.prod_cons, D.hasse_mul, Multiset.card_cons, Gm]
    refine (hR_sum _ _).trans ?_
    have := sum_le_const (Finset.HasAntidiagonal.antidiagonal c)
      (fun p => hR (Fq := Fq) K (D.hasse p.1 (x a) * D.hasse p.2 (s.map x).prod))
      (M + Gm ν (Multiset.card s) * M) (fun p hp => by
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        refine (hR_mul _ _).trans ?_
        have h1 := hx a p.1 (by omega)
        have h2 := ih p.2 (by omega)
        linarith)
    refine this.trans ?_
    have hcard : ((Finset.HasAntidiagonal.antidiagonal c).card : ℝ) ≤ ν + 1 := by
      rw [Finset.Nat.card_antidiagonal]; exact_mod_cast Nat.succ_le_succ hc
    have : 0 ≤ M + Gm ν (Multiset.card s) * M := by have := Gm_nonneg ν (Multiset.card s); positivity
    calc _ ≤ ((ν : ℝ) + 1) * (M + Gm ν (Multiset.card s) * M) :=
          mul_le_mul_of_nonneg_right hcard this
      _ = _ := by ring

theorem natDegree_minpoly_le_fullDeg {t : ℕ} (wv : Fin t → Kb) (hw : ∀ l, wv l ∈ Ksep K) (l : Fin t) :
    (minpoly K (⟨wv l, hw l⟩ : Ksep K)).natDegree ≤ fullDeg K wv := by
  haveI : Algebra.IsAlgebraic K Kb := Algebra.IsAlgebraic.tower_top (K := RatFunc Fq) K
  set L : IntermediateField K Kb := IntermediateField.adjoin K (Set.range wv) with hL
  haveI : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : L := ⟨wv l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have h1 : (minpoly K x).natDegree ≤ Module.finrank K L := minpoly.natDegree_le (A := K) x
  have e1 : minpoly K (algebraMap L Kb x) = minpoly K x :=
    minpoly.algebraMap_eq (algebraMap L Kb).injective x
  have e2 : minpoly K (algebraMap (Ksep K) Kb (⟨wv l, hw l⟩ : Ksep K)) =
      minpoly K (⟨wv l, hw l⟩ : Ksep K) :=
    minpoly.algebraMap_eq (algebraMap (Ksep K) Kb).injective _
  have e3 : minpoly K (⟨wv l, hw l⟩ : Ksep K) = minpoly K x := by
    rw [← e2, ← e1]; rfl
  rw [e3]
  exact h1

end Product

section Impl

variable [FiniteDimensional (RatFunc Fq) K]

theorem impl_of_impl1 (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (D0 t ν : ℕ) :
    ∃ A : ℝ, ∀ wv : Fin t → Kb, (∀ l, wv l ∈ Ksep K) → fullDeg K wv ≤ D0 →
      ∀ s : Multiset (Fin t), Multiset.card s ≤ t * D0 → ∀ c ≤ ν,
        ratFuncAbsLogHeight Fq Kb (hasseKb K D c (s.map wv).prod) ≤
          A * (1 + ∑ l, ratFuncAbsLogHeight Fq Kb (wv l)) := by
  obtain ⟨A1, hA1, hA1'⟩ := impl1 K t₀ ht₀ D hD (max D0 1) (le_max_right _ _) ν
  refine ⟨Gm ν (t * D0) * A1, fun wv hw hdeg s hs c hc => ?_⟩
  let wR : Fin t → Ksep K := fun l => ⟨wv l, hw l⟩
  have hprod : (s.map wv).prod = (((s.map wR).prod : Ksep K) : Kb) := by
    have := map_multiset_prod (Ksep K).val (s.map wR)
    rw [Multiset.map_map] at this
    simp [Function.comp_def, wR]
  rw [hprod, hasseKb_eq]
  have hSw0 : 0 ≤ ∑ l, ratFuncAbsLogHeight Fq Kb (wv l) :=
    Finset.sum_nonneg fun l _ => absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _
  set M : ℝ := A1 * (1 + ∑ l, ratFuncAbsLogHeight Fq Kb (wv l)) with hM
  have hM0 : 0 ≤ M := by positivity
  have hx : ∀ l, ∀ c ≤ ν, hR (Fq := Fq) K (D.hasse c (wR l)) ≤ M := by
    intro l c hc
    have hdeg' : (minpoly K (wR l)).natDegree ≤ max D0 1 :=
      (natDegree_minpoly_le_fullDeg K wv hw l).trans (hdeg.trans (le_max_left _ _))
    have h1 := hA1' (wR l) hdeg' c hc 1 (le_max_right _ _)
    rw [pow_one] at h1
    refine h1.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hA1
    have : ratFuncAbsLogHeight Fq Kb (wv l) ≤ ∑ l, ratFuncAbsLogHeight Fq Kb (wv l) :=
      Finset.single_le_sum (f := fun l => ratFuncAbsLogHeight Fq Kb (wv l))
        (fun l _ => absLogHeight_nonneg (IsFunctionField.ratFunc Fq) _ (one_lt_card Fq) _)
        (Finset.mem_univ l)
    show 1 + ratFuncAbsLogHeight Fq Kb (wv l) ≤ _
    linarith
  have := hR_hasse_prod K D ν M hM0 wR hx s c hc
  have hmono : Gm ν (Multiset.card s) * M ≤ Gm ν (t * D0) * M :=
    mul_le_mul_of_nonneg_right (Gm_mono ν hs) hM0
  have e : Gm ν (t * D0) * M = Gm ν (t * D0) * A1 * (1 + ∑ l, ratFuncAbsLogHeight Fq Kb (wv l)) := by
    rw [hM]; ring
  rw [← e]
  exact this.trans hmono

end Impl


end

end ZilberPinkCurves.HasseVar
