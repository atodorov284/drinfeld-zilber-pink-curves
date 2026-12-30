module

public import DrinfeldZilberPinkLowDim.Infra.ConvSubst
public import DrinfeldZilberPinkLowDim.Infra.RigidGeomComp

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Small power-series facts for `exists_logChart`

* `coeff_single_subst`: the linear coefficients of `f(a)` (for `a` without constant term) are the
  chain rule `∑_j ∂_j f(0) · ∂_k a_j(0)`.
* `evalPS_C`, `evalPS_C_add_X`: values of constants and of `c + X_k`.
* `exists_pos_lt_norm_le`: elements of small positive norm in a nontrivially normed field.
-/

namespace ZilberPinkCurves.LogChart

open MvPowerSeries TauCeti.MvPowerSeries ZilberPinkLowDim

noncomputable section

section Coeff

variable {R : Type*} [CommRing R]

/-- **Chain rule for linear coefficients.** -/
theorem coeff_single_subst {σ τ : Type*} [Fintype σ] (a : σ → MvPowerSeries τ R)
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) (k : τ) :
    coeff (Finsupp.single k 1) (subst a f) =
      ∑ j, coeff (Finsupp.single j 1) f * coeff (Finsupp.single k 1) (a j) := by
  classical
  have hsa : HasSubst a := hasSubst_of_constantCoeff_zero ha
  set flow : MvPowerSeries σ R :=
    C (constantCoeff f) + ∑ j, C (coeff (Finsupp.single j 1) f) * X j with hflow
  have hlow0 : ∀ t : σ →₀ ℕ, t.degree ≤ 1 → coeff t (f - flow) = 0 := by
    intro t ht
    rcases Rigid.eq_zero_or_single_of_degree_le_one t ht with rfl | ⟨m, rfl⟩
    · simp [hflow, map_sum, coeff_zero_eq_constantCoeff]
    · rw [map_sub, hflow, map_add, map_sum]
      simp only [coeff_C, coeff_C_mul, coeff_X]
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj
        rw [if_neg]
        · simp
        · intro h
          exact hj (Finsupp.single_left_injective one_ne_zero h).symm
      · simp
  have hsplit : f = flow + (f - flow) := by ring
  have hz := Rigid.coeff_subst_eq_zero_of_degree_le_one a ha (f - flow) hlow0
    (Finsupp.single k 1) (by simp)
  have hC : ∀ c : R, subst a (C c : MvPowerSeries σ R) = C c := fun c => by
    have := (substAlgHom (R := R) hsa).commutes c
    simpa [MvPowerSeries.algebraMap_apply] using this
  have hadd : subst a f = subst a flow + subst a (f - flow) := by
    simp only [← coe_substAlgHom hsa, ← map_add, add_sub_cancel]
  have hflow' : subst a flow = C (constantCoeff f) +
      ∑ j, C (coeff (Finsupp.single j 1) f) * a j := by
    rw [hflow, ← coe_substAlgHom hsa, map_add, map_sum]
    simp only [map_mul, coe_substAlgHom, hC, subst_X hsa]
  rw [hadd, map_add, hz, add_zero, hflow', map_add, map_sum, coeff_C, if_neg (by simp), zero_add]
  simp only [coeff_C_mul]

end Coeff

section Coeff2

theorem coeff_single_mul {σ R : Type*} [CommRing R] (s : σ) (f g : MvPowerSeries σ R) :
    coeff (Finsupp.single s 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single s 1) g + coeff (Finsupp.single s 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rw [show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} by rfl]
  rw [Finset.sum_pair (by simp)]
  simp [coeff_zero_eq_constantCoeff_apply]

theorem coeff_aeval_translate {Kb Ki : Type*} [Field Kb] [Field Ki] [Algebra Kb Ki] {ι σ : Type*}
    (P : MvPolynomial ι Kb) (a : ι → Kb) (e : ι → σ) (he : Function.Injective e) (i : ι) :
    constantCoeff (MvPolynomial.aeval (fun o => (C (algebraMap Kb Ki (a o)) + X (e o) :
        MvPowerSeries σ Ki)) P) = algebraMap Kb Ki (MvPolynomial.eval a P) ∧
    coeff (Finsupp.single (e i) 1) (MvPolynomial.aeval (fun o => (C (algebraMap Kb Ki (a o)) +
        X (e o) : MvPowerSeries σ Ki)) P) =
      algebraMap Kb Ki (MvPolynomial.eval a (MvPolynomial.pderiv i P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hne : Finsupp.single (e i) 1 ≠ 0 := by simp
    simp [MvPowerSeries.algebraMap_apply, coeff_C, hne]
  | add p q hp hq =>
    simp only [map_add, hp.1, hq.1, hp.2, hq.2, and_self]
  | mul_X p o hp =>
    have hne : Finsupp.single (e i) 1 ≠ 0 := by simp
    refine ⟨?_, ?_⟩
    · simp [hp.1]
    · rw [map_mul, coeff_single_mul, hp.1, hp.2, MvPolynomial.aeval_X, map_add, map_add,
        coeff_C, if_neg hne, zero_add, coeff_X, Derivation.leibniz, MvPolynomial.pderiv_X]
      simp only [map_add, constantCoeff_C, constantCoeff_X, add_zero, smul_eq_mul, map_mul,
        MvPolynomial.eval_X, Finsupp.single_left_inj one_ne_zero, he.eq_iff]
      by_cases h : i = o
      · subst h; simp; ring
      · simp [h, Pi.single_apply]; ring

end Coeff2

section Eval

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem evalPS_C {σ : Type*} (c : K) (v : σ → K) : evalPS (C c : MvPowerSeries σ K) v = c := by
  rw [← MvPolynomial.coe_C, Rigid.evalPS_coe_poly', MvPolynomial.eval_C]

theorem evalPS_C_add_X {σ : Type*} (c : K) (k : σ) (v : σ → K) :
    evalPS (C c + X k : MvPowerSeries σ K) v = c + v k := by
  rw [← MvPolynomial.coe_C, ← MvPolynomial.coe_X, ← MvPolynomial.coe_add, Rigid.evalPS_coe_poly',
    map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]

end Eval

section Poly

variable {Kb : Type*} [Field Kb] {K : Type*} [NormedField K] [IsUltrametricDist K] [Algebra Kb K]

/-- Polynomials over `k̄` in convergent series are convergent. -/
theorem aeval_mem_convPS {ι τ : Type*} (v : ι → MvPowerSeries τ K)
    (hv : ∀ i, v i ∈ Rigid.convPS K τ) (p : MvPolynomial ι Kb) :
    MvPolynomial.aeval v p ∈ Rigid.convPS K τ := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply]
    simpa using Rigid.coe_mem_convPS (K := K) (MvPolynomial.C (algebraMap Kb K c))
  | add p q hp hq => rw [map_add]; exact Subring.add_mem _ hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact Subring.mul_mem _ hp (hv i)

variable [CompleteSpace K]

/-- Evaluation of a polynomial in restricted series. -/
theorem evalPS_aeval {ι τ : Type*} [Fintype τ] {ρ : ℝ} (v : ι → MvPowerSeries τ K)
    (hv : ∀ i, IsRestricted (fun _ => ρ) (v i)) (z : τ → K) (hz : ∀ k, ‖z k‖ ≤ ρ)
    (p : MvPolynomial ι Kb) :
    IsRestricted (fun _ => ρ) (MvPolynomial.aeval v p) ∧
      evalPS (MvPolynomial.aeval v p) z = MvPolynomial.aeval (fun i => evalPS (v i) z) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply]
    exact ⟨isRestricted_C _ _, by simpa using evalPS_C (algebraMap Kb K c) z⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨hp.1.add hq.1, by rw [Rigid.evalPS_add_of_isRestricted hp.1 hq.1 z hz, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨hp.1.mul (hv i), by rw [Rigid.evalPS_mul_of_isRestricted hp.1 (hv i) z hz, hp.2]⟩

end Poly

end

end ZilberPinkCurves.LogChart
