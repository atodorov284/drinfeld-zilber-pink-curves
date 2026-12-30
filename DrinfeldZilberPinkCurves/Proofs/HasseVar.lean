module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec9HasseHeight
public import DrinfeldZilberPinkLowDim.Infra.GraphHeight
public import DrinfeldZilberPinkCurves.Infra.HasseVarHeights
public import DrinfeldZilberPinkCurves.Infra.HasseVarVec
public import DrinfeldZilberPinkCurves.Infra.HasseVarImpl
public import DrinfeldZilberPinkCurves.Infra.HasseVarVandMain

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `lem:hassevar` (Lemma 8.3): heights of Hasse derivatives in `O_{K,S}[w_1, …, w_t]`

Route (paper, proof of Lemma 8.3), statement-first split:

* `pH_le_sum`, `pH_prodsum`: elementary rules for the projective height (local, ultrametric).
* `hasse_vec_K`: the vector `(D^{(a)} b_i)` of Hasse derivatives of elements of `K` regular outside a
  finite set `T` of places has height `≤ h(b) + ν (log q / [K:F]) deg T + C` (local analysis
  `Sec9Proofs.hasse_poles_le`).
* `vand`: Vandermonde/Cramer step (trace form of a monomial `K`-basis of `K(w)`).
* `impl`: implicit differentiation of the minimal polynomial, `h(D^{(c)} w^e) = O(1 + h(w))`.
* assembly `hassevar_main` (Leibniz rule and `pH_prodsum`).
-/

universe u v w

namespace ZilberPinkCurves.HasseVar

open DenisAxSchanuel WeakZilberPink ZilberPink ZilberPinkLowDim ZilberPinkLowDim.Sec5
  ZilberPinkLowDim.Sec9Draft ZilberPink.Infra.FFHeight TauCeti

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb] [Algebra Fq Kb] [IsScalarTower Fq (RatFunc Fq) Kb]

/-! ### Assembly -/

theorem hasse_sum_R (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K)) (ν : ℕ)
    {ι : Type*} (s : Finset ι) (f : ι → Ksep K) :
    D.hasse ν (∑ i ∈ s, f i) = ∑ i ∈ s, D.hasse ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasseStr.hasse]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.hasse_add, ih]

/-- Leibniz rule for a sum of products of elements of `K^sep`. -/
theorem hasseKb_sum_mul (K : IntermediateField (RatFunc Fq) Kb) (D : HasseStr ℤ (Ksep K))
    {n : ℕ} (b ω : Fin n → Kb) (hb : ∀ i, b i ∈ Ksep K) (hω : ∀ i, ω i ∈ Ksep K) (a : ℕ) :
    hasseKb K D a (∑ i, b i * ω i) =
      ∑ i, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, hasseKb K D p.1 (b i) * hasseKb K D p.2 (ω i) := by
  let B : Fin n → Ksep K := fun i => ⟨b i, hb i⟩
  let W : Fin n → Ksep K := fun i => ⟨ω i, hω i⟩
  have h1 : (∑ i, b i * ω i) = ((∑ i, B i * W i : Ksep K) : Kb) := by
    push_cast; rfl
  rw [h1, hasseKb_eq, hasse_sum_R]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.hasse_mul]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show b i = ((B i : Ksep K) : Kb) from rfl, show ω i = ((W i : Ksep K) : Kb) from rfl,
    hasseKb_eq, hasseKb_eq]

theorem hassevar_main (D0 : ℕ) (hD0 : 1 ≤ D0) :
    ∃ cD : ℝ, ∀ (K : IntermediateField (RatFunc Fq) Kb) (_ : FiniteDimensional (RatFunc Fq) K)
      (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
      (_ : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (S : Finset (ValuationSubring K))
      (t ν : ℕ), 1 ≤ t → ∃ B : ℝ, ∀ wv : Fin t → Kb, (∀ l, wv l ∈ Ksep K) → fullDeg K wv ≤ D0 →
        ∀ z ∈ okSAdj K S wv,
          pH Fq Kb (fun k : Fin (ν + 1) => hasseKb K D k z) ≤
            cD * ratFuncAbsLogHeight Fq Kb z +
              B * (1 + ∑ l, ratFuncAbsLogHeight Fq Kb (wv l)) := by
  refine ⟨(D0 : ℝ) ^ 3, fun K hKf t₀ ht₀ D hD S t ν _ => ?_⟩
  haveI := hKf
  obtain ⟨Av, hv⟩ := vand (Fq := Fq) (Kb := Kb) K S D0 t
  obtain ⟨Ai, hi⟩ := impl_of_impl1 K t₀ ht₀ D hD D0 t ν
  obtain ⟨C1, hC1⟩ := hasse_vec_K K t₀ ht₀ D hD ν
  set q : ℝ := Real.log (Fintype.card Fq) / Module.finrank (RatFunc Fq) K with hq
  have hq0 : 0 ≤ q := by
    have : (0 : ℝ) ≤ Real.log (Fintype.card Fq) := Real.log_nonneg (one_lt_card Fq).le
    positivity
  refine ⟨|Av| + ν * q * |Av| + |C1| + D0 * (ν + 1) * |Ai|, fun wv hw hdeg z hz => ?_⟩
  obtain ⟨n, b, ω, T, hn, hωK, hωm, hzeq, hbh, hbp, hTd⟩ := hv wv hw hdeg z hz
  set Sw : ℝ := ∑ l, ratFuncAbsLogHeight Fq Kb (wv l) with hSw
  have hSw0 : 0 ≤ Sw := Finset.sum_nonneg fun l _ => absLogHeight_nonneg _ _ _ _
  set y : Fin (ν + 1) → Kb := fun k => hasseKb K D k z with hy
  let u : Fin (n * (ν + 1)) → Kb := hvec K D ν (fun i => (b i : Kb))
  let v : Fin (n * (ν + 1)) → Kb := hvec K D ν ω
  have step1 : pH Fq Kb y ≤ pH Fq Kb u + pH Fq Kb v := by
    refine pH_prodsum u v y (fun a => Finset.univ ×ˢ Finset.HasAntidiagonal.antidiagonal (a : ℕ))
      (fun r => finProdFinEquiv (r.1, ⟨min r.2.1 ν, by omega⟩))
      (fun r => finProdFinEquiv (r.1, ⟨min r.2.2 ν, by omega⟩)) ?_
    intro a
    have hb : ∀ i, ((b i : K) : Kb) ∈ Ksep K := fun i => Sec9Proofs.mem_ksep_of_mem K (b i).2
    have hL := hasseKb_sum_mul K D (fun i => ((b i : K) : Kb)) ω hb hωK a
    simp only [hy]
    rw [hzeq, hL, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp => ?_
    have hp' : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have ha : (a : ℕ) ≤ ν := by omega
    simp only [u, v, hvec, Equiv.symm_apply_apply]
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  have step2 : pH Fq Kb v ≤ D0 * (ν + 1) * (|Ai| * (1 + Sw)) := by
    refine (pH_le_sum v).trans ?_
    have hterm : ∀ r : Fin (n * (ν + 1)), ratFuncAbsLogHeight Fq Kb (v r) ≤ |Ai| * (1 + Sw) := by
      intro r
      obtain ⟨s, hs, hs2⟩ := hωm (finProdFinEquiv.symm r).1
      have := hi wv hw hdeg s hs (finProdFinEquiv.symm r).2 (by have := (finProdFinEquiv.symm r).2.2; omega)
      simp only [v, hvec]
      rw [hs2]
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((n * (ν + 1) : ℕ) : ℝ) ≤ D0 * (ν + 1) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have step3 := hC1 n b T hbp
  have step4 : pH Fq Kb (fun i => (b i : Kb)) ≤ ∑ i, ratFuncAbsLogHeight Fq Kb (b i : Kb) :=
    pH_le_sum _
  have step5 : (ν : ℝ) * q * ∑ P ∈ T, (P.degree : ℝ) ≤ ν * q * (|Av| * (1 + Sw)) := by
    have : ∑ P ∈ T, (P.degree : ℝ) ≤ |Av| * (1 + Sw) :=
      hTd.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hC1' : C1 ≤ |C1| * (1 + Sw) := by
    have := le_abs_self C1
    nlinarith [abs_nonneg C1]
  have hAv : Av * (1 + Sw) ≤ |Av| * (1 + Sw) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  nlinarith [step1, step2, step3, step4, step5, hbh, hC1', hAv]

section Frozen

variable (Fq : Type w) [Field Fq] [Fintype Fq]
variable (Kb : Type v) [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- **`lem:hassevar`** (frozen statement `ZilberPinkCurves.hassevar`). -/
theorem hassevar_proof : HassevarStmt Fq Kb := by
  intro D0 hD0
  letI : Algebra Fq Kb := ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq))).toAlgebra
  haveI : IsScalarTower Fq (RatFunc Fq) Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨cD, h⟩ := hassevar_main (Fq := Fq) (Kb := Kb) D0 hD0
  refine ⟨cD, fun K hKf t₀ ht₀ D hD S hS t ν ht => ?_⟩
  obtain ⟨B, hB⟩ := h K hKf t₀ ht₀ D hD S t ν ht
  exact ⟨B, hB⟩

end Frozen

end

end ZilberPinkCurves.HasseVar
