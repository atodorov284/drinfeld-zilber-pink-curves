module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Local bound at one nonarchimedean absolute value (`lem:curveheight`)

If `z b^i = ∑_{j<J, t} c_{ijt} a^j α_t` for `i ≤ NB`, the `α_t` are roots of monic polynomials
`Y^m + ∑_{k<m} p_{tk}(a) Y^k` with `deg p_{tk} ≤ s₀`, and all coefficients have absolute value
`≤ K` (`K ≥ 1`), then `v(z) max(1, v b)^{NB} ≤ K² max(1, v a)^{J - 1 + s₀}`.
-/

namespace ZilberPinkCurves.CurveHeightLocal

noncomputable section

variable {L : Type*} [Field L]

theorem nonarch_sum_le (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) {ι : Type*}
    (s : Finset ι) (g : ι → L) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (g i) ≤ B) :
    v (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem eval_bound (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) (P : Polynomial L) (a : L)
    (K : ℝ) (hK : 1 ≤ K) (hP : ∀ n, v (P.coeff n) ≤ K) (s₀ : ℕ) (hd : P.natDegree ≤ s₀) :
    v (P.eval a) ≤ K * (max 1 (v a)) ^ s₀ := by
  have hA : 1 ≤ max 1 (v a) := le_max_left _ _
  rw [Polynomial.eval_eq_sum_range]
  refine nonarch_sum_le v hv _ _ _ (by positivity) fun n hn => ?_
  have hn' : n ≤ s₀ := by
    have := Finset.mem_range.mp hn
    omega
  rw [map_mul, map_pow]
  have h1 : v a ^ n ≤ (max 1 (v a)) ^ s₀ :=
    (pow_le_pow_left₀ (v.nonneg a) (le_max_right _ _) n).trans
      (pow_le_pow_right₀ hA hn')
  exact mul_le_mul (hP n) h1 (by positivity) (by linarith)

theorem root_bound (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) {m : ℕ} (hm : 1 ≤ m)
    (p : ℕ → L) (α : L) (R : ℝ) (hR : 1 ≤ R) (hp : ∀ k < m, v (p k) ≤ R)
    (h : α ^ m + ∑ k ∈ Finset.range m, p k * α ^ k = 0) : v α ≤ R := by
  by_contra hlt
  push_neg at hlt
  have h1 : 1 < v α := lt_of_le_of_lt hR hlt
  have hsum : v (∑ k ∈ Finset.range m, p k * α ^ k) ≤ R * v α ^ (m - 1) := by
    refine nonarch_sum_le v hv _ _ _ (by positivity) fun k hk => ?_
    have hk' : k ≤ m - 1 := by have := Finset.mem_range.mp hk; omega
    rw [map_mul, map_pow]
    exact mul_le_mul (hp k (Finset.mem_range.mp hk)) (pow_le_pow_right₀ h1.le hk') (by positivity)
      (by linarith)
  have h2 : v (α ^ m) = v (∑ k ∈ Finset.range m, p k * α ^ k) := by
    have : α ^ m = -(∑ k ∈ Finset.range m, p k * α ^ k) := by linear_combination h
    rw [this, AbsoluteValue.map_neg]
  rw [map_pow] at h2
  have h3 : v α ^ m = v α * v α ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : R * v α ^ (m - 1) < v α * v α ^ (m - 1) :=
    mul_lt_mul_of_pos_right hlt (by positivity)
  linarith

theorem local_bound (v : AbsoluteValue L ℝ) (hv : IsNonarchimedean v) {T J NB : ℕ}
    (m : Fin T → ℕ) (hm : ∀ t, 1 ≤ m t) (s₀ : ℕ) (a b z : L) (α : Fin T → L)
    (c : ℕ → ℕ → Fin T → L) (π : Fin T → ℕ → Polynomial L)
    (hdeg : ∀ t, ∀ k < m t, (π t k).natDegree ≤ s₀)
    (hR1 : ∀ i ≤ NB, z * b ^ i = ∑ j ∈ Finset.range J, ∑ t, c i j t * a ^ j * α t)
    (hR2 : ∀ t, α t ^ m t + ∑ k ∈ Finset.range (m t), (π t k).eval a * α t ^ k = 0)
    (hJ : 1 ≤ J) (K : ℝ) (hK : 1 ≤ K)
    (hKc : ∀ i ≤ NB, ∀ j < J, ∀ t, v (c i j t) ≤ K)
    (hKπ : ∀ t, ∀ k < m t, ∀ n, v ((π t k).coeff n) ≤ K) :
    v z * (max 1 (v b)) ^ NB ≤ K ^ 2 * (max 1 (v a)) ^ (J - 1 + s₀) := by
  set A := max 1 (v a) with hAdef
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA
  have hα : ∀ t, v (α t) ≤ K * A ^ s₀ := by
    intro t
    refine root_bound v hv (hm t) (fun k => (π t k).eval a) (α t) (K * A ^ s₀)
      (by nlinarith [one_le_pow₀ (n := s₀) hA]) (fun k hk => ?_) (hR2 t)
    exact eval_bound v hv _ a K hK (hKπ t k hk) s₀ (hdeg t k hk)
  have hzb : ∀ i ≤ NB, v z * v b ^ i ≤ K ^ 2 * A ^ (J - 1 + s₀) := by
    intro i hi
    rw [← map_pow, ← map_mul, hR1 i hi]
    refine nonarch_sum_le v hv _ _ _ (by positivity) fun j hj => ?_
    refine nonarch_sum_le v hv _ _ _ (by positivity) fun t _ => ?_
    have hj' : j ≤ J - 1 := by have := Finset.mem_range.mp hj; omega
    rw [map_mul, map_mul, map_pow]
    have h1 : v a ^ j ≤ A ^ (J - 1) :=
      (pow_le_pow_left₀ (v.nonneg a) (le_max_right _ _) j).trans (pow_le_pow_right₀ hA hj')
    calc v (c i j t) * v a ^ j * v (α t) ≤ K * A ^ (J - 1) * (K * A ^ s₀) := by
          refine mul_le_mul (mul_le_mul (hKc i hi j (Finset.mem_range.mp hj) t) h1
            (by positivity) (by linarith)) (hα t) (by positivity) (by positivity)
      _ = K ^ 2 * A ^ (J - 1 + s₀) := by ring
  by_cases hb : v b ≤ 1
  · have : max 1 (v b) = 1 := max_eq_left hb
    rw [this, one_pow, mul_one]
    simpa using hzb 0 (Nat.zero_le _)
  · push_neg at hb
    have : max 1 (v b) = v b := max_eq_right hb.le
    rw [this]
    exact hzb NB le_rfl

/-- `local_bound` for data living in a field `Kb` and an absolute value on a subfield `L`
(all the data lie in `L`). -/
theorem local_bound_sub {Kb : Type*} [Field Kb] (L : Subfield Kb) (v : AbsoluteValue L ℝ)
    (hv : IsNonarchimedean v) {T J NB : ℕ}
    (m : Fin T → ℕ) (hm : ∀ t, 1 ≤ m t) (s₀ : ℕ) (a b z : Kb) (α : Fin T → Kb)
    (c : ℕ → ℕ → Fin T → Kb) (π : Fin T → ℕ → Polynomial Kb)
    (haL : a ∈ L) (hbL : b ∈ L) (hzL : z ∈ L) (hαL : ∀ t, α t ∈ L)
    (hcL : ∀ i j t, c i j t ∈ L) (hπL : ∀ t k n, (π t k).coeff n ∈ L)
    (hdeg : ∀ t, ∀ k < m t, (π t k).natDegree ≤ s₀)
    (hR1 : ∀ i ≤ NB, z * b ^ i = ∑ j ∈ Finset.range J, ∑ t, c i j t * a ^ j * α t)
    (hR2 : ∀ t, α t ^ m t + ∑ k ∈ Finset.range (m t), (π t k).eval a * α t ^ k = 0)
    (hJ : 1 ≤ J) (K : ℝ) (hK : 1 ≤ K)
    (hKc : ∀ i ≤ NB, ∀ j < J, ∀ t, v ⟨c i j t, hcL i j t⟩ ≤ K)
    (hKπ : ∀ t, ∀ k < m t, ∀ n, v ⟨(π t k).coeff n, hπL t k n⟩ ≤ K) :
    v ⟨z, hzL⟩ * (max 1 (v ⟨b, hbL⟩)) ^ NB ≤ K ^ 2 * (max 1 (v ⟨a, haL⟩)) ^ (J - 1 + s₀) := by
  classical
  have hlift : ∀ t k, ∃ p : Polynomial L, p.map L.subtype = π t k := by
    intro t k
    have : π t k ∈ Polynomial.lifts L.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, hπL t k n⟩, rfl⟩
    exact Polynomial.mem_lifts _ |>.mp this
  choose π' hπ' using hlift
  have hcoef : ∀ t k n, ((π' t k).coeff n : Kb) = (π t k).coeff n := by
    intro t k n
    rw [← hπ' t k, Polynomial.coeff_map]; rfl
  have hdeg' : ∀ t, ∀ k < m t, (π' t k).natDegree ≤ s₀ := by
    intro t k hk
    have := Polynomial.natDegree_map_eq_of_injective (L.subtype_injective) (π' t k)
    rw [hπ' t k] at this
    rw [← this]; exact hdeg t k hk
  let a' : L := ⟨a, haL⟩
  have hev : ∀ t k, (((π' t k).eval a' : L) : Kb) = (π t k).eval a := by
    intro t k
    rw [← hπ' t k, Polynomial.eval_map]
    show _ = Polynomial.eval₂ (algebraMap L Kb) a ((π' t k))
    exact (Polynomial.eval₂_at_apply (p := π' t k) (algebraMap L Kb) a').symm
  have key := local_bound v hv (T := T) (J := J) (NB := NB) m hm s₀ a' ⟨b, hbL⟩ ⟨z, hzL⟩
    (fun t => ⟨α t, hαL t⟩) (fun i j t => ⟨c i j t, hcL i j t⟩) π' hdeg'
    (fun i hi => by
      apply L.subtype_injective
      simpa using hR1 i hi)
    (fun t => by
      apply L.subtype_injective
      simpa [hev] using hR2 t)
    hJ K hK hKc (fun t k hk n => by
      have e : (⟨(π t k).coeff n, hπL t k n⟩ : L) = (π' t k).coeff n :=
        Subtype.ext (hcoef t k n).symm
      rw [← e]; exact hKπ t k hk n)
  exact key

end

end ZilberPinkCurves.CurveHeightLocal
