module

public import DrinfeldZilberPinkCurves.Infra.MovingDefs
public import DrinfeldZilberPinkLowDim.Proofs.Sec9TruncML

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:moving`: [LD, Lemma 9.6] (`lem:truncML`) with moving representatives

Manuscript: release v0.1.0, proof of `prop:moving`, first change: "in [LD, Lemma 9.6] the
representative `b_{j,n}` of a class of `Λ_j/Φ_j^{k_n}Λ_j` is replaced by `r_{j,n}`. With
`Y_j = (y_{j,n}^{q^{r_j k_n}})` and `u_{j,N}`, `s_{j,N} = x_j - u_{j,N}` defined from `Y_j` and the
coefficients of `Z_{λ(j)}^{±1}` as there, statement (i) becomes `u_{j,N}, s_{j,N} ∈ ∏_n ℛ_n/𝒰`,
`𝔥(s_{j,N}) ≤ 𝔥(Y_j) q^{-N}/(q-1)` ... Statements (ii) and (iii) are unchanged."

`truncML_moving`: the threshold `κ` (MANUSCRIPT_ISSUES M1) and, for every `k_n → ∞` with
`k_n ≤ κ_n`, the data `Y = TruncMLParts.Yof`, `c = TruncMLParts.cof` with `TruncMLCore`, the
finiteness `𝔥(x_j) < ∞`, and statement (i) in the form `s_{j,N} ∈ ∏_n O_{K,S'}[w_n]/𝒰` for one
finite `S' ⊇ S` (the poles of the coefficients of the `Φ_j = ψ_{λ(j),T}` added to `S`; the
coefficients of `Φ_j^k` are polynomials in those of `Φ_j`, so `S'` does not depend on `k`).

The costs of the proof of [LD, Lemma 9.6] in the moving setting (each `o(M_n)` once `k_n ≤ κ_n`):
the heights of the coefficients of `Φ_j^{k}` (`k = k_n`), the error `E_k` in
`h(Φ_j^k y) ≤ q^{r_j k} h(y) + E_k`, and `q^{r_j k} h(b_{j,-a}^{q^a})` for `a ≤ k`
(`b_{j,-a}` the coefficients of `Z^{-1}`). With `B_k` the maximum of these over `k' ≤ k` and all
`j`, `κ_n` is the largest `k ≤ n` with `k B_k ≤ M_n` (or `1`). The representatives `r_{j,n}` cost
`h(r_{j,n}) = o(M_n)` by hypothesis; nothing depends on `w_{l,n}` except through `ℛ_n`.

Author: `arago-opus` (2026-12-30).
-/

universe v w

namespace ZilberPinkCurves.MovingTrunc

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec9Draft Filter
open ZilberPinkLowDim.Sec9Proofs ZilberPinkLowDim.Sec9Proofs.TruncMLParts
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] [IsAlgClosed Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (p : ℕ) [Fact p.Prime] [CharP Kb p] (w : ℕ) (U : Ultrafilter ℕ) (M : ℕ → ℝ)

/-- `O_{K,S}[w_1, …, w_t] ⊆ K^sep` when every `w_l ∈ K^sep`. -/
theorem okSAdj_subset_ksep (K : IntermediateField (RatFunc Fq) Kb)
    (S : Finset (ValuationSubring K)) {t : ℕ} (wv : Fin t → Kb) (hw : ∀ l, wv l ∈ Ksep K) :
    okSAdj K S wv ⊆ (Ksep K : Set Kb) := by
  unfold okSAdj
  have h : okS K S ∪ Set.range wv ⊆ ((Ksep K).toSubalgebra.toSubring : Set Kb) := by
    refine Set.union_subset ?_ ?_
    · rintro y ⟨hy, -⟩
      exact IntermediateField.algebraMap_mem (Ksep K) (⟨y, hy⟩ : K)
    · rintro _ ⟨l, rfl⟩
      exact hw l
  exact Subring.closure_le.2 h

/-- `O_{K,S}[w] ⊆ O_{K,S'}[w]` for `S ⊆ S'`. -/
theorem okSAdj_mono (K : IntermediateField (RatFunc Fq) Kb) {S S' : Finset (ValuationSubring K)}
    (hSS : S ⊆ S') {t : ℕ} (wv : Fin t → Kb) : okSAdj K S wv ⊆ okSAdj K S' wv := by
  unfold okSAdj
  refine Subring.closure_mono (Set.union_subset_union_left _ ?_)
  rintro y ⟨hy, hP⟩
  exact ⟨hy, fun O h1 h2 => hP O h1 fun h => h2 (hSS h)⟩

/-- **The threshold.** For a cost function `B ≥ 0` there is `κ_n → ∞` with `B(k_n) = o(M_n)` for
every `k_n ≤ κ_n` ("`κ_n` maximal in `[1, n]` with `κ_n B'(κ_n) ≤ M_n`", `B'` the monotone
majorant `B'(k) = ∑_{i ≤ k} B(i)`). -/
theorem exists_kappa (hU : UltraSetting U M) (B : ℕ → ℝ) (hB0 : ∀ k, 0 ≤ B k) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ k : ℕ → ℕ, (∀ n, k n ≤ κ n) →
      Tendsto (fun n => B (k n) / M n) atTop (𝓝 0) := by
  classical
  set Bm : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), B i with hBm
  have hBm_mono : Monotone Bm := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
      (fun i _ _ => hB0 i)
  have hBBm : ∀ k, B k ≤ Bm k := fun k =>
    Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.self_mem_range_succ k)
  let P : ℕ → ℕ → Prop := fun n k => 1 ≤ k ∧ (k : ℝ) * Bm k ≤ M n
  let κ : ℕ → ℕ := fun n => max 1 (Nat.findGreatest (P n) n)
  have hev : ∀ K₀, 1 ≤ K₀ → ∀ᶠ n in atTop, K₀ ≤ Nat.findGreatest (P n) n := by
    intro K₀ hK₀
    filter_upwards [eventually_ge_atTop K₀,
      hU.2.2.eventually_ge_atTop ((K₀ : ℝ) * Bm K₀)] with n hn hM
    exact Nat.le_findGreatest hn ⟨hK₀, hM⟩
  have hκ : Tendsto κ atTop atTop := by
    refine tendsto_atTop.2 fun K₀ => ?_
    filter_upwards [hev (max K₀ 1) (le_max_right _ _)] with n hn
    exact le_trans (le_max_left _ _) (hn.trans (le_max_right _ _))
  refine ⟨κ, hκ, fun k hk => ?_⟩
  have hinv : Tendsto (fun n => ((κ n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hκ)
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (hB0 _) (hU.2.1 n).le) ?_ hinv
  filter_upwards [hev 1 le_rfl] with n hn
  have hspec : P n (Nat.findGreatest (P n) n) := Nat.findGreatest_of_ne_zero rfl (by omega)
  have hκe : κ n = Nat.findGreatest (P n) n := max_eq_right hn
  have hκ0 : (0 : ℝ) < κ n := by rw [hκe]; exact_mod_cast hspec.1
  have h1 : (κ n : ℝ) * Bm (κ n) ≤ M n := by rw [hκe]; exact hspec.2
  have h2 : B (k n) ≤ Bm (κ n) := (hBBm _).trans (hBm_mono (hk n))
  rw [div_le_iff₀ (hU.2.1 n), inv_mul_eq_div, le_div_iff₀ hκ0]
  nlinarith

/-- **[LD, Lemma 9.6] with moving representatives** (proof of `prop:moving`, first change). -/
theorem truncML_moving (hq : Fintype.card Fq = p ^ w) (hU : UltraSetting U M)
    (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (K : IntermediateField (RatFunc Fq) Kb) (hK : IsGoodField G K)
    (t₀ : Kb) (ht₀ : IsSeparating Fq K t₀) (D : HasseStr ℤ (Ksep K))
    (hD : D.IsTaylor (algebraMap K (Ksep K) ⟨t₀, ht₀.1⟩)) (S : Finset (ValuationSubring K))
    (hS : ∀ O : ValuationSubring K, O ≠ ⊤ → O ∉ S → (⟨t₀, ht₀.1⟩ : K) ∈ O)
    {t : ℕ} (wv : Fin t → ℕ → Kb) (hw : ∀ l n, wv l n ∈ Ksep K) (Bc : ℝ)
    (Zc : Fin G.cd.ℓ → ℤ → Kb) (hZc : ∀ lam, IsAdmissibleSeries (G.cd.ψ lam) K (Zc lam)) :
    ∃ κ : ℕ → ℕ, Tendsto κ atTop atTop ∧ ∀ k : ℕ → ℕ, Tendsto k atTop atTop → (∀ n, k n ≤ κ n) →
      ∀ yv rv : Fin G.n → ℕ → Kb,
        (∀ j n, yv j n ∈ okSAdj K S (fun l => wv l n) ∧ rv j n ∈ okSAdj K S (fun l => wv l n)) →
        (∀ j, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rv j n) / M n) atTop
          (𝓝 0)) →
        (∀ j n, (Fintype.card Fq : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
          ZilberPink.Infra.FFHeight.stdHeight Fq Kb (yv j n) ≤ Bc * M n) →
        let xv : Fin G.n → Kst (Kb := Kb) U := fun j => uSeq U (fun n =>
          evalAdd (Fintype.card Fq) (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) +
            rv j n)
        (∀ j, hgt (Fq := Fq) U M (xv j) < ⊤) ∧
        ∃ S' : Finset (ValuationSubring K), S ⊆ S' ∧
          ∃ (Y : Fin G.n → Kst (Kb := Kb) U) (c : Fin G.n → ℕ → Kst (Kb := Kb) U),
            MovingDefs.TruncMLCore p w U M G K D Zc xv Y c ∧
            ∀ j N, xv j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
                (fun j => Zc (G.cd.cls j)) c Y j N ∈
              MovingDefs.seqIn U (fun n => okSAdj K S' (fun l => wv l n)) := by
  classical
  set q := Fintype.card Fq with hqdef
  have hq1 : 1 < q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hM := hU.2.1
  have hpw : p ^ w = q := hq.symm
  have hUa : (U : Filter ℕ) ≤ atTop := hU.1.trans Nat.cofinite_eq_atTop.le
  choose Zinv hZinv using fun lam =>
    Sec9Proofs.uniformizer_inv_proof G hG K hK lam (Zc lam) (hZc lam)
  -- `|h(Φ^k z) - q^{r k} h(z)| ≤ E`
  have hE : ∀ (j : Fin G.n) (k : ℕ), ∃ E : ℝ, 0 ≤ E ∧ ∀ z : Kb,
      |ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          (evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k)) z) -
        (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb z| ≤
        E := by
    intro j k
    have hX : (Polynomial.X ^ k : Polynomial Fq) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hdeg := ZilberPink.Infra.FFHeight.phiAG_degree (G.cd.ψ (G.cd.cls j)) hX
    rw [Polynomial.natDegree_X_pow] at hdeg
    obtain ⟨C, hC⟩ := exists_abs_stdHeight_evalAdd_sub_le (Fq := Fq) hdeg.1 hdeg.2
    exact ⟨|C|, abs_nonneg _, fun z => (hC z).trans (le_abs_self C)⟩
  choose E hE0 hE using hE
  -- the cost function
  let Bj : Fin G.n → ℕ → ℝ := fun j k =>
    E j k + ∑ m ∈ Finset.range ((G.cd.ψ (G.cd.cls j)).r * k + 1),
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k) m) +
      ∑ a ∈ Finset.range (k + 1), (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k) *
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a))
  have hS2 : ∀ j k, 0 ≤ ∑ m ∈ Finset.range ((G.cd.ψ (G.cd.cls j)).r * k + 1),
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k) m) :=
    fun j k => Finset.sum_nonneg fun m _ => stdH_nonneg (Fq := Fq) (Kb := Kb) _
  have hS3 : ∀ j k, 0 ≤ ∑ a ∈ Finset.range (k + 1), (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k) *
      ZilberPink.Infra.FFHeight.stdHeight Fq Kb (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)) :=
    fun j k => Finset.sum_nonneg fun a _ => mul_nonneg (pow_nonneg hq0.le _)
      (stdH_nonneg (Fq := Fq) (Kb := Kb) _)
  have hBj0 : ∀ j k, 0 ≤ Bj j k := fun j k => by
    have := hE0 j k; have := hS2 j k; have := hS3 j k
    simp only [Bj]; linarith
  let B : ℕ → ℝ := fun k => ∑ j, Bj j k
  have hBjB : ∀ j k, Bj j k ≤ B k := fun j k =>
    Finset.single_le_sum (fun j _ => hBj0 j k) (Finset.mem_univ j)
  obtain ⟨κ, hκ, hκcost⟩ := exists_kappa U M hU B (fun k => Finset.sum_nonneg fun j _ => hBj0 j k)
  refine ⟨κ, hκ, fun k hk hkκ yv rv hyr hrh hyh => ?_⟩
  intro xv
  have hkU : Tendsto k (U : Filter ℕ) atTop := hk.mono_left hUa
  have hcost : Tendsto (fun n => B (k n) / M n) (U : Filter ℕ) (𝓝 0) :=
    (hκcost k hkκ).mono_left hUa
  have hrU : ∀ j, Tendsto (fun n => ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rv j n) / M n)
      (U : Filter ℕ) (𝓝 0) := fun j => (hrh j).mono_left hUa
  have hcost2 : ∀ j, Tendsto (fun n => (B (k n) + ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rv j n))
      / M n) (U : Filter ℕ) (𝓝 0) := fun j => by
    simpa [add_div] using hcost.add (hrU j)
  set Y := Yof p w U G k yv with hYdef
  set c := cof p w U G Zinv k with hcdef
  have hYeq : ∀ j, Y j = Ultraproduct.mk U _ (fun n => yv j n ^
      (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) := fun j => by
    show Yof p w U G k yv j = _
    unfold Yof; rw [hpw]
  have hhY : ∀ j n, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
      (yv j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) =
      (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (yv j n) :=
    fun j n => by rw [stdH_pow]; push_cast; rfl
  -- `𝔥(Y_j) ≤ B_c`
  have hYle : ∀ j, hgt (Fq := Fq) U M (Y j) ≤ ENNReal.ofReal (max Bc 0) := by
    intro j
    rw [hYeq, hgt, frakH_mk]
    unfold seqHt
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hhY, div_le_iff₀ (hM n)]
    exact (hyh j n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM n).le)
  have hYh : ∀ j, hgt (Fq := Fq) U M (Y j) < ⊤ := fun j =>
    lt_of_le_of_lt (hYle j) ENNReal.ofReal_lt_top
  -- `𝔥(x_j) ≤ 𝔥(Y_j)`
  have hxeq : ∀ j, xv j = Ultraproduct.mk U _ (fun n =>
      evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) + rv j n) :=
    fun j => rfl
  have hxh : ∀ j, hgt (Fq := Fq) U M (xv j) < ⊤ := by
    intro j
    refine lt_of_le_of_lt ?_ (hYh j)
    rw [hxeq, hYeq, hgt, hgt, frakH_mk, frakH_mk]
    have := seqHt_le_of_cost (Fq := Fq) U M hM (fun n =>
      evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) + rv j n)
      (fun n => yv j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) 1 zero_le_one _ (hcost2 j)
      (Eventually.of_forall fun n => by
        rw [hhY, one_mul]
        have h1 := stdH_add_le (Fq := Fq) (Kb := Kb)
          (evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n)) (rv j n)
        have h2 := (abs_le.1 (hE j (k n) (yv j n))).2
        have h3 : E j (k n) ≤ B (k n) := by
          have ha1 := hBjB j (k n); have ha2 := hS2 j (k n); have ha3 := hS3 j (k n)
          simp only [Bj] at ha1; linarith
        linarith)
    rwa [ENNReal.ofReal_one, one_mul] at this
  -- `𝔥(c_{j,a}) = 0`
  have hch : ∀ j a, hgt (Fq := Fq) U M (c j a) = 0 := by
    intro j a
    refine le_antisymm ?_ (zero_le)
    have hceq : c j a = Ultraproduct.mk U _ (fun n => (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)) ^
        (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n - a))) := by
      show cof p w U G Zinv k j a = _
      unfold cof; rw [hpw]
    rw [hceq, hgt, frakH_mk]
    have := seqHt_le_of_cost (Fq := Fq) U M hM (fun n => (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)) ^
        (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n - a))) (fun _ => (0 : Kb)) 0 le_rfl _ hcost ?_
    · rwa [ENNReal.ofReal_zero, zero_mul] at this
    filter_upwards [hkU.eventually_ge_atTop a] with n hn
    rw [stdH_pow, zero_mul, zero_add]
    have h1 : ((q ^ ((G.cd.ψ (G.cd.cls j)).r * k n - a) : ℕ) : ℝ) ≤
        (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) := by
      push_cast
      exact pow_le_pow_right₀ hqR.le (Nat.sub_le _ _)
    have h2 : (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)) ≤
        Bj j (k n) := by
      have h3 := Finset.single_le_sum (f := fun a : ℕ => (q : ℝ) ^ ((G.cd.ψ (G.cd.cls j)).r * k n) *
        ZilberPink.Infra.FFHeight.stdHeight Fq Kb (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a)))
        (fun a _ => mul_nonneg (pow_nonneg hq0.le _)
          (stdH_nonneg (Fq := Fq) (Kb := Kb) _)) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      have := hE0 j (k n); have := hS2 j (k n)
      simp only [Bj]
      linarith
    have h6 := stdH_nonneg (Fq := Fq) (Kb := Kb) (Zinv (G.cd.cls j) (-(a : ℤ)) ^ (q ^ a))
    nlinarith [hBjB j (k n)]
  -- the pole set of the coefficients
  obtain ⟨Sφ, -, -, hSφ⟩ := exists_poleSet G K hK (fun _ => ({0} : Set Kb)) (fun j =>
    ⟨fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact K.zero_mem, by
      refine ⟨rfl, fun a ha b hb => by
        rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb, add_zero]; rfl,
        fun a z hz => by
          rw [Set.mem_singleton_iff.1 hz]
          exact ZilberPinkLowDim.Infra.TorsionExponent.psiAct_zero _ _⟩, ∅, by
      ext y
      refine ⟨fun hy => Set.mem_sInter.2 fun T hT => by
        rw [Set.mem_singleton_iff.1 hy]; exact hT.1.1, fun hy => Set.mem_sInter.1 hy _
          ⟨⟨rfl, fun a ha b hb => by
            rw [Set.mem_singleton_iff.1 ha, Set.mem_singleton_iff.1 hb, add_zero]; rfl,
            fun a z hz => by
              rw [Set.mem_singleton_iff.1 hz]
              exact ZilberPinkLowDim.Infra.TorsionExponent.psiAct_zero _ _⟩,
          by simp⟩⟩⟩)
  set S' := S ∪ Sφ with hS'
  have hSS : S ⊆ S' := Finset.subset_union_left
  have hφS' : ∀ lam (a : Polynomial Fq) m, phiAG (G.cd.ψ lam) a m ∈ okS K S' := by
    intro lam a m
    obtain ⟨h1, h2⟩ := hSφ lam a m
    exact ⟨h1, fun O hO hOS => h2 O hO fun h => hOS (Finset.mem_union_right _ h)⟩
  have hR : ∀ n, okS K S' ⊆ okSAdj K S' (fun l => wv l n) := fun n =>
    fun y hy => Subring.subset_closure (Or.inl hy)
  set uval : Fin G.n → ℕ → ℕ → Kb := fun j N n => ∑ ℓ ∈ Finset.range (N + 1),
    phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n) ((G.cd.ψ (G.cd.cls j)).r * k n - ℓ) *
      yv j n ^ (Fintype.card Fq ^ ((G.cd.ψ (G.cd.cls j)).r * k n - ℓ)) with huval
  have hu : ∀ j N, uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j)) c Y j N
      = Ultraproduct.mk U _ (uval j N) := fun j N =>
    uTrunc_Yof_cof p w U G hq K Zc hZc Zinv (fun lam => (hZinv lam).1) (fun lam => (hZinv lam).2.1)
      k hkU yv j N
  have hyS' : ∀ j n, yv j n ∈ okSAdj K S' (fun l => wv l n) := fun j n =>
    okSAdj_mono K hSS _ (hyr j n).1
  have hrS' : ∀ j n, rv j n ∈ okSAdj K S' (fun l => wv l n) := fun j n =>
    okSAdj_mono K hSS _ (hyr j n).2
  have huS' : ∀ j N n, uval j N n ∈ okSAdj K S' (fun l => wv l n) := fun j N n =>
    Subring.sum_mem _ fun ℓ _ => Subring.mul_mem _ (hR n (hφS' _ _ _)) (Subring.pow_mem _ (hyS' j n) _)
  have hφx : ∀ j n, evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) ∈
      okSAdj K S' (fun l => wv l n) := by
    intro j n
    have hX : (Polynomial.X ^ k n : Polynomial Fq) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    have hdeg := ZilberPink.Infra.FFHeight.phiAG_degree (G.cd.ψ (G.cd.cls j)) hX
    rw [DenisAxSchanuel.evalAdd_eq_sum hdeg.1]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hR n (hφS' _ _ _))
      (Subring.pow_mem _ (hyS' j n) _)
  have hxS' : ∀ j n, evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) + rv j n
      ∈ okSAdj K S' (fun l => wv l n) := fun j n => Subring.add_mem _ (hφx j n) (hrS' j n)
  have hsep : ∀ n, okSAdj K S' (fun l => wv l n) ⊆ (Ksep K : Set Kb) := fun n =>
    okSAdj_subset_ksep K S' _ (fun l => hw l n)
  have hxu : ∀ j N, xv j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb) (fun j => Zc (G.cd.cls j))
      c Y j N = Ultraproduct.mk U _ (fun n =>
        (evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) + rv j n) -
          uval j N n) := fun j N => by
    rw [hxeq j, hu j N, ← map_sub]; rfl
  -- the height bound of (i)
  have hbound : ∀ j N, hgt (Fq := Fq) U M (xv j - uTrunc p w U G (AlgEquiv.refl : Kb ≃ₐ[K] Kb)
      (fun j => Zc (G.cd.cls j)) c Y j N) ≤
      hgt (Fq := Fq) U M (Y j) * ((Fintype.card Fq : ℝ≥0∞) ^ N)⁻¹ /
        ((Fintype.card Fq : ℝ≥0∞) - 1) := by
    intro j N
    have hjN : ∀ᶠ n in (U : Filter ℕ), N ≤ (G.cd.ψ (G.cd.cls j)).r * k n := by
      filter_upwards [hkU.eventually_ge_atTop N] with n hn
      exact le_trans hn (Nat.le_mul_of_pos_left _ (G.cd.ψ (G.cd.cls j)).r_pos)
    set cN : ℝ := ((q : ℝ) ^ N)⁻¹ / ((q : ℝ) - 1) with hcN
    have hcN0 : 0 ≤ cN := div_nonneg (inv_nonneg.2 (pow_nonneg hq0.le _)) (by linarith)
    have key : ∀ᶠ n in (U : Filter ℕ), ZilberPink.Infra.FFHeight.stdHeight Fq Kb
        ((evalAdd q (phiAG (G.cd.ψ (G.cd.cls j)) (Polynomial.X ^ k n)) (yv j n) + rv j n) -
          uval j N n) ≤ cN * ZilberPink.Infra.FFHeight.stdHeight Fq Kb
          (yv j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) +
          (B (k n) + ZilberPink.Infra.FFHeight.stdHeight Fq Kb (rv j n)) := by
      filter_upwards [hjN] with n hNn
      set ψ := G.cd.ψ (G.cd.cls j) with hψ
      set r := ψ.r with hr
      set L := r * k n - N with hL
      set F : ℕ → Kb := fun m => phiAG ψ (Polynomial.X ^ k n) m * yv j n ^ (q ^ m) with hF
      have hpsi : evalAdd q (phiAG ψ (Polynomial.X ^ k n)) (yv j n) =
          ∑ m ∈ Finset.range (r * k n + 1), F m := by
        have hX : (Polynomial.X ^ k n : Polynomial Fq) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
        have hdeg := ZilberPink.Infra.FFHeight.phiAG_degree ψ hX
        rw [Polynomial.natDegree_X_pow] at hdeg
        rw [DenisAxSchanuel.evalAdd_eq_sum hdeg.1]
        simp only [F, Algebra.algebraMap_self, RingHom.id_apply]
        rfl
      have hsplit : ∑ m ∈ Finset.range (r * k n + 1), F m =
          ∑ m ∈ Finset.range L, F m + uval j N n := by
        rw [show r * k n + 1 = L + (N + 1) by omega, Finset.sum_range_add]
        congr 1
        rw [huval]
        simp only
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓN : ℓ ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
        simp only [F]
        rw [show L + (N + 1 - 1 - ℓ) = r * k n - ℓ by omega]
      have hs : (evalAdd q (phiAG ψ (Polynomial.X ^ k n)) (yv j n) + rv j n) - uval j N n =
          rv j n + ∑ m ∈ Finset.range L, F m := by
        rw [hpsi, hsplit]; ring
      rw [hs, hhY]
      have hy0 := stdH_nonneg (Fq := Fq) (Kb := Kb) (yv j n)
      have h1 := stdH_add_le (Fq := Fq) (Kb := Kb) (rv j n) (∑ m ∈ Finset.range L, F m)
      have h2 := stdH_sum_le' (Fq := Fq) (Finset.range L) F
      have h3 : ∀ m, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (F m) ≤
          ZilberPink.Infra.FFHeight.stdHeight Fq Kb (phiAG ψ (Polynomial.X ^ k n) m) +
            (q : ℝ) ^ m * ZilberPink.Infra.FFHeight.stdHeight Fq Kb (yv j n) := fun m => by
        refine (stdH_mul_le _ _).trans (le_of_eq ?_)
        rw [stdH_pow]; push_cast; rfl
      have h4 : ∑ m ∈ Finset.range L, ZilberPink.Infra.FFHeight.stdHeight Fq Kb (F m) ≤
          ∑ m ∈ Finset.range L, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
            (phiAG ψ (Polynomial.X ^ k n) m) +
          (∑ m ∈ Finset.range L, (q : ℝ) ^ m) *
            ZilberPink.Infra.FFHeight.stdHeight Fq Kb (yv j n) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ => h3 m
      have h5 : ∑ m ∈ Finset.range L, ZilberPink.Infra.FFHeight.stdHeight Fq Kb
            (phiAG ψ (Polynomial.X ^ k n) m) ≤
          ∑ m ∈ Finset.range (r * k n + 1), ZilberPink.Infra.FFHeight.stdHeight Fq Kb
            (phiAG ψ (Polynomial.X ^ k n) m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun m _ _ => stdH_nonneg (Fq := Fq) (Kb := Kb) _
      have h6 : ∑ m ∈ Finset.range L, (q : ℝ) ^ m ≤ (q : ℝ) ^ L / ((q : ℝ) - 1) := by
        rw [geom_sum_eq (ne_of_gt hqR)]
        exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have h7 : (q : ℝ) ^ L / ((q : ℝ) - 1) = cN * (q : ℝ) ^ (r * k n) := by
        rw [hcN, hL, pow_sub₀ _ hq0.ne' hNn]
        ring
      have h9 : ∑ m ∈ Finset.range (r * k n + 1), ZilberPink.Infra.FFHeight.stdHeight Fq Kb
            (phiAG ψ (Polynomial.X ^ k n) m) ≤ B (k n) := by
        have := hE0 j (k n); have := hS3 j (k n)
        have := hBjB j (k n)
        simp only [Bj] at this
        linarith
      have h10 := mul_le_mul_of_nonneg_right h6 hy0
      rw [h7] at h10
      nlinarith
    rw [hxu j N, hgt, frakH_mk]
    have hYm : hgt (Fq := Fq) U M (Y j) = seqHt (ZilberPink.Infra.FFHeight.stdHeight Fq Kb) M U
        (fun n => yv j n ^ (q ^ ((G.cd.ψ (G.cd.cls j)).r * k n))) := by
      rw [hYeq, hgt, frakH_mk]
    have := seqHt_le_of_cost (Fq := Fq) U M hM _ _ cN hcN0 _ (hcost2 j) key
    rw [← hYm] at this
    refine this.trans (le_of_eq ?_)
    have hc : ENNReal.ofReal cN = ((q : ℝ≥0∞) ^ N)⁻¹ / ((q : ℝ≥0∞) - 1) := by
      rw [hcN, ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_natCast, ENNReal.ofReal_sub _ zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [hc, mul_comm, mul_div_assoc]
  -- (ii), as in `TruncMLParts.truncML_proof`
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, pow_zero] at hq
      exact absurd hq (Fintype.one_lt_card (α := Fq)).ne'
    · exact h
  have hyK : ∀ j, ∀ᶠ n in (U : Filter ℕ), yv j n ∈ Ksep K := fun j =>
    Eventually.of_forall fun n => hsep n (hyS' j n)
  have hbK : ∀ j (a : ℕ), Zinv (G.cd.cls j) (-(a : ℤ)) ^ ((p ^ w) ^ a) ∈ Ksep K := fun j a => by
    have := (hZinv (G.cd.cls j)).2.2.2 a
    rw [show Fintype.card Fq = p ^ w from hq] at this
    exact mem_separableClosure_iff.mpr this
  have hlim : ∀ j (e : ℕ), Tendsto (fun n => (G.cd.ψ (G.cd.cls j)).r * k n - e)
      (U : Filter ℕ) atTop := fun j e => by
    have hr := (G.cd.ψ (G.cd.cls j)).r_pos
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hkU.eventually_ge_atTop (b + e)] with n hn
    have : k n ≤ (G.cd.ψ (G.cd.cls j)).r * k n := Nat.le_mul_of_pos_left _ hr
    omega
  have hcY : ∀ j (a i : ℕ), qz p w U (-(i : ℤ)) (c j a) ∈ Cstar U K D := fun j a i => by
    show qz p w U (-(i : ℤ)) (cof p w U G Zinv k j a) ∈ _
    rw [cof, qz_neg_mk_pow p w U _ _ i ((hlim j a).eventually_ge_atTop i)]
    exact mem_cstar_of_pow p w U hw0 K D _ (Eventually.of_forall fun n => hbK j a) _
      (by simpa only [Nat.sub_sub] using hlim j (a + i))
  have hYc : ∀ j (e : ℕ), qz p w U (-(e : ℤ)) (Y j) ∈ Cstar U K D := fun j e => by
    show qz p w U (-(e : ℤ)) (Yof p w U G k yv j) ∈ _
    have hge : ∀ᶠ n in (U : Filter ℕ), e ≤ (G.cd.ψ (G.cd.cls j)).r * k n := by
      simpa using (hlim j 0).eventually_ge_atTop e
    rw [Yof, qz_neg_mk_pow p w U (yv j) (fun n => (G.cd.ψ (G.cd.cls j)).r * k n) e hge]
    exact mem_cstar_of_pow p w U hw0 K D _ (hyK j) _ (hlim j e)
  have hcY' : ∀ j (a : ℕ) (i : ℤ), qz p w U (-i) (c j a) ∈ Cstar U K D := fun j a i => by
    cases i with
    | ofNat i => exact hcY j a i
    | negSucc m =>
      have h0 := hcY j a 0
      have e0 : qz p w U (-((0 : ℕ) : ℤ)) (c j a) = c j a := by simp [qz]
      rw [e0] at h0
      rw [show -(Int.negSucc m) = ((m + 1 : ℕ) : ℤ) by simp [Int.negSucc_eq], qz_natCast]
      exact (cstarFld (U := U) (K := K) D).pow_mem h0 _
  refine ⟨hxh, S', hSS, Y, c, ⟨fun j => ⟨⟨_, rfl, ?_⟩, hYh j⟩, fun j a => ⟨⟨_, rfl, ?_⟩, hch j a⟩,
    fun j N => ⟨⟨uval j N, hu j N, ?_⟩, ⟨_, hxu j N, ?_⟩⟩, hbound, hcY', hYc, fun j N => ?_,
    fun σ hσ => ⟨fun j N => hgt_uTrunc_lt_top p w U M G hU σ _ c Y
      (fun j a => by rw [hch j a]; exact ENNReal.zero_lt_top) hYh j N,
      fun j => truncML_conv p w U M G hq hU K Zc hZc Zinv (fun lam => ⟨(hZinv lam).1,
        (hZinv lam).2.1, (hZinv lam).2.2.1⟩) xv _ _ hYh hch hbound σ hσ j⟩⟩,
    fun j N => ⟨_, hxu j N, Eventually.of_forall fun n =>
      Subring.sub_mem _ (hxS' j n) (huS' j N n)⟩⟩
  · filter_upwards [hyK j] with n hn
    exact pow_mem hn _
  · exact Eventually.of_forall fun n => pow_mem (hbK j a) _
  · exact Eventually.of_forall fun n => hsep n (huS' j N n)
  · exact Eventually.of_forall fun n => hsep n (Subring.sub_mem _ (hxS' j n) (huS' j N n))
  · let γ : ℕ → Kst (Kb := Kb) U := fun i => ∑ a ∈ Finset.range (N + 1 - i),
      qz p w U (-(i : ℤ)) (c j a) * qz p w U (-((a + i : ℕ) : ℤ)) (Y j)
    refine ⟨γ, fun i => ?_, ?_⟩
    · exact (cstarFld (U := U) (K := K) D).sum_mem fun a _ =>
        (cstarFld (U := U) (K := K) D).mul_mem (hcY j a i) (hYc j (a + i))
    · simp only [uTrunc, γ, Finset.sum_mul, AlgEquiv.coe_refl, id_eq]
      rw [Finset.sum_comm' (t' := Finset.range (N + 1))
        (s' := fun i => Finset.range (N + 1 - i))]
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        ring
      · intro a i
        simp only [Finset.mem_range]
        omega

end

end ZilberPinkCurves.MovingTrunc
