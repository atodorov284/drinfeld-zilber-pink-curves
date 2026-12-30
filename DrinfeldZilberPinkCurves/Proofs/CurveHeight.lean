module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosCurves
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Continuity
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.ZilberPink.Infra.Height.Canonical
public import DrinfeldZilberPinkCurves.Infra.RowHt
public import DrinfeldZilberPinkCurves.Infra.CurveFF
public import DrinfeldZilberPinkCurves.Infra.CurveHeightCmp

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `lem:curveheight` (Lemma 6.1): heights on curves

Leaf I-CURVEHT of the goal `zp-curves`. See `goals/zp-curves/MANUSCRIPT_ISSUES.md` for deviations.
-/

universe u v w z

namespace ZilberPinkCurves.CurveHeight

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter ZilberPink.Infra.FFHeight
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## 1. Sorried building blocks (statement-first split) -/

/-- **Height comparison on a curve** (the height machine step of the proof of `lem:curveheight`).
For nonconstant `f, g` on an irreducible curve `Γ` and `ε > 0` there is a constant `C` with
`deg f · h(g(y)) ≤ (1 + ε) deg g · h(f(y)) + C` for all `y ∈ Γ`. Route: Riemann-Roch on the
function field `k̄(Γ)` gives `φ ≠ 0` with `div φ ≥ N B (g)_∞ - N A (f)_∞` when
`B deg g < A deg f`, then `φ g^i ∈ L(N A (f)_∞)` for `i ≤ N B`; the section ring pencil
(`TauCeti.riemannRochSpace_add_nsmul_poles_eq_span`) and integrality over `k̄[f]` give local bounds,
and `GraphHeight.height_le_of_local` (product formula) the global one. Here `deg = genDeg`.
(Manuscript: Weil height machine, Bombieri-Gubler Ch. 2.) -/
theorem height_cmp {N : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1)
    (f g : MvPolynomial (Fin N) Kb)
    (hf : 0 < genDeg Γ (fun _ : Unit => f)) (hg : 0 < genDeg Γ (fun _ : Unit => g))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ y ∈ Γ, (genDeg Γ (fun _ : Unit => f) : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y g) ≤
      (1 + ε) * (genDeg Γ (fun _ : Unit => g) : ℝ) * stdHeight Fq Kb (MvPolynomial.eval y f) + C := by
  haveI : Fact (MvPolynomial.vanishingIdeal Kb Γ).IsPrime := ⟨hΓ.2⟩
  have hv : vdim Γ = 1 := by
    have := Sec5BH.varDim_eq_vdim hΓ
    rw [hd] at this
    exact_mod_cast this.symm
  exact CurveHeightCmp.height_cmp_main Γ hΓ hv f g hf hg ε hε

/-- A polynomial has `genDeg = 0` on an irreducible curve iff it is constant on it
(`k̄(Γ)/k̄(f)` is finite iff `f` is transcendental; `k̄` is algebraically closed). -/
theorem genDeg_eq_zero_iff {N : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1)
    (f : MvPolynomial (Fin N) Kb) :
    genDeg Γ (fun _ : Unit => f) = 0 ↔ ∃ z : Kb, ∀ y ∈ Γ, MvPolynomial.eval y f = z := by
  have hv : vdim Γ = 1 := by
    have := Sec5BH.varDim_eq_vdim hΓ
    rw [hd] at this
    exact_mod_cast this.symm
  exact CurveFF.genDeg_eq_zero_iff' Γ hΓ hv f

/-- Some coordinate is nonconstant on a curve. -/
theorem exists_nonconst_coord {N : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1) :
    ∃ j : Fin N, 0 < genDeg Γ (fun _ : Unit => (MvPolynomial.X j : MvPolynomial (Fin N) Kb)) := by
  have hv : vdim Γ = 1 := by
    have := Sec5BH.varDim_eq_vdim hΓ
    rw [hd] at this
    exact_mod_cast this.symm
  exact CurveFF.exists_nonconst_coord' Γ hΓ hv

theorem rowNorm_eq_norm (G : ProdModule Fq Kb) (lam : Fin G.cd.ℓ) (v : G.Idx lam → Einf G lam) :
    rowNorm G v = ‖v‖ := by
  unfold rowNorm
  apply le_antisymm
  · exact Real.iSup_le (fun i => norm_le_pi_norm v i) (norm_nonneg _)
  · refine (pi_norm_le_iff_of_nonneg (by
      exact Real.iSup_nonneg fun _ => norm_nonneg _)).2 fun i => ?_
    exact le_ciSup (f := fun i => ‖v i‖) (Set.finite_range _).bddAbove i

/-- Lipschitz estimate for row heights, from `RowHt.rowHt_lipschitz` (constant `1`). -/
theorem rowHt_lipschitz (G : ProdModule Fq Kb) (hG : IsNormalized G) (hmax : HasMaxOrders G) :
    ∃ K : ℝ, 0 < K ∧ ∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam) (c : G.Idx lam → G.E lam)
      (y : Fin G.n → Kb),
      |rowHtInf G lam b y - rowHtE G lam c y| ≤
        K * (rowNorm G (fun i => b i - coeE G (c i))) ^ (G.cd.ψ lam).r * hhat G y := by
  refine ⟨1, one_pos, fun lam b c y => ?_⟩
  rw [one_mul, rowNorm_eq_norm]
  exact RowHt.rowHt_lipschitz G hG hmax lam b c y

/-! ## 2. Abstract analysis -/

theorem tendsto_sub_of_cmp {U : Ultrafilter ℕ} {u v M : ℕ → ℝ} (hM : Tendsto M (U : Filter ℕ) atTop)
    (hMpos : ∀ i, 0 < M i) (B : ℝ) (hu : ∀ᶠ i in (U : Filter ℕ), |u i| ≤ B)
    (hv : ∀ᶠ i in (U : Filter ℕ), |v i| ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i, v i ≤ (1 + ε) * u i + C / M i ∧
      u i ≤ (1 + ε) * v i + C / M i) :
    Tendsto (fun i => u i - v i) (U : Filter ℕ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hB : 0 ≤ B := by
    obtain ⟨i, hi⟩ := (hu.and hv).exists
    exact (abs_nonneg _).trans hi.1
  set ε : ℝ := δ / (2 * (B + 1)) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := h ε hεpos
  have hCM : Tendsto (fun i => C / M i) (U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop hM
  have hsmall : ∀ᶠ i in (U : Filter ℕ), |C / M i| < δ / 4 := by
    have := (Metric.tendsto_nhds.mp hCM) (δ / 4) (by positivity)
    simpa only [Real.dist_eq, sub_zero] using this
  filter_upwards [hu, hv, hsmall] with i hui hvi hsi
  have h1 := (hC i).1
  have h2 := (hC i).2
  have hεB : ε * B ≤ δ / 2 := by
    rw [hε]
    have : B / (B + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc δ / (2 * (B + 1)) * B = δ / 2 * (B / (B + 1)) := by field_simp
      _ ≤ δ / 2 * 1 := by gcongr
      _ = δ / 2 := by ring
  rw [Real.dist_eq, sub_zero, abs_lt]
  have := (abs_le.mp hui); have := (abs_le.mp hvi); have := abs_lt.mp hsi
  constructor <;> nlinarith [abs_le.mp hui, abs_le.mp hvi, abs_lt.mp hsi]

/-- Every coordinate height is bounded by a multiple of the height of a fixed nonconstant
coordinate, up to a constant. -/
theorem coord_height_le {N : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1)
    (g : MvPolynomial (Fin N) Kb) (hg : 0 < genDeg Γ (fun _ : Unit => g)) :
    ∃ K C : ℝ, 0 < K ∧ ∀ y ∈ Γ, ∑ j, stdHeight Fq Kb (y j) ≤ K * stdHeight Fq Kb (MvPolynomial.eval y g) + C := by
  have hj : ∀ j : Fin N, ∃ a C : ℝ, 0 ≤ a ∧ ∀ y ∈ Γ,
      stdHeight Fq Kb (y j) ≤ a * stdHeight Fq Kb (MvPolynomial.eval y g) + C := by
    intro j
    by_cases h0 : genDeg Γ (fun _ : Unit => (MvPolynomial.X j : MvPolynomial (Fin N) Kb)) = 0
    · obtain ⟨z, hz⟩ := (genDeg_eq_zero_iff Γ hΓ hd _).1 h0
      refine ⟨0, stdHeight Fq Kb z, le_rfl, fun y hy => ?_⟩
      have := hz y hy
      rw [MvPolynomial.eval_X] at this
      rw [this]; simp
    · have hpos := Nat.pos_of_ne_zero h0
      obtain ⟨C, hC⟩ := height_cmp (Fq := Fq) Γ hΓ hd g (MvPolynomial.X j) hg hpos 1 one_pos
      have hgR : (0 : ℝ) < genDeg Γ (fun _ : Unit => g) := by exact_mod_cast hg
      refine ⟨2 * (genDeg Γ (fun _ : Unit => (MvPolynomial.X j : MvPolynomial (Fin N) Kb)) : ℝ) /
        genDeg Γ (fun _ : Unit => g), C / genDeg Γ (fun _ : Unit => g), by positivity, fun y hy => ?_⟩
      have h1 := hC y hy
      rw [MvPolynomial.eval_X] at h1
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hgR]
      nlinarith [h1]
  choose a C ha hC using hj
  refine ⟨∑ j, a j + 1, ∑ j, C j, by
    have : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
    linarith, fun y hy => ?_⟩
  calc ∑ j, stdHeight Fq Kb (y j) ≤ ∑ j, (a j * stdHeight Fq Kb (MvPolynomial.eval y g) + C j) :=
        Finset.sum_le_sum fun j _ => hC j y hy
    _ = (∑ j, a j) * stdHeight Fq Kb (MvPolynomial.eval y g) + ∑ j, C j := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by
        have := stdHeight_nonneg (Fq := Fq) (Kb := Kb) (MvPolynomial.eval y g)
        nlinarith

/-- **Ratio of heights along an ultrafilter.** On a curve, along a sequence with `H(w_i)/M_i`
bounded above and below, `h(f(w_i))/M_i → deg f · c_𝒰` for every polynomial `f`, with one `c_𝒰 > 0`. -/
theorem exists_cU {N : ℕ} (Γ : Set (Fin N → Kb)) (hΓ : IsIrred Γ) (hd : varDim Γ = 1)
    (Hh : (Fin N → Kb) → ℝ) (hH : ∃ C0 : ℝ, ∀ y, |Hh y - ∑ j, stdHeight Fq Kb (y j)| ≤ C0)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hMU : Tendsto M (U : Filter ℕ) atTop) (hMpos : ∀ i, 0 < M i)
    (wq : ℕ → Fin N → Kb) (hw : ∀ i, wq i ∈ Γ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbd : ∀ i, c₁ * M i ≤ Hh (wq i) ∧ Hh (wq i) ≤ c₂ * M i) :
    ∃ cU : ℝ, 0 < cU ∧ ∀ f : MvPolynomial (Fin N) Kb,
      Tendsto (fun i => stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / M i) (U : Filter ℕ)
        (𝓝 ((genDeg Γ (fun _ : Unit => f) : ℝ) * cU)) := by
  classical
  obtain ⟨j0, hj0⟩ := exists_nonconst_coord Γ hΓ hd
  set g : MvPolynomial (Fin N) Kb := MvPolynomial.X j0 with hgdef
  set dg : ℝ := (genDeg Γ (fun _ : Unit => g) : ℝ) with hdg
  have hdgpos : 0 < dg := by rw [hdg]; exact_mod_cast hj0
  obtain ⟨K, C1, hK, hKC⟩ := coord_height_le (Fq := Fq) Γ hΓ hd g hj0
  obtain ⟨C0, hC0⟩ := hH
  set s : ℕ → ℝ := fun i => stdHeight Fq Kb (MvPolynomial.eval (wq i) g) / (dg * M i) with hs
  have hMevent : ∀ᶠ i in (U : Filter ℕ), (C0 + C1 + 1) / M i ≤ c₁ / 2 := by
    have := hMU.eventually_ge_atTop ((C0 + C1 + 1) * 2 / c₁ + 1)
    filter_upwards [this] with i hi
    have hMi := hMpos i
    rw [div_le_iff₀ hMi]
    have : (C0 + C1 + 1) * 2 / c₁ < M i := by linarith
    rw [div_lt_iff₀ hc₁] at this
    nlinarith
  -- bounds on `s`
  have hs_up : ∀ i, s i ≤ (c₂ + C0 / M i) / dg := by
    intro i
    have hMi := hMpos i
    have h1 := (abs_le.mp (hC0 (wq i))).1
    have h2 : stdHeight Fq Kb (MvPolynomial.eval (wq i) g) ≤ ∑ j, stdHeight Fq Kb (wq i j) := by
      have : MvPolynomial.eval (wq i) g = wq i j0 := by rw [hgdef, MvPolynomial.eval_X]
      rw [this]
      exact Finset.single_le_sum (f := fun j => stdHeight Fq Kb (wq i j))
        (fun j _ => stdHeight_nonneg _) (Finset.mem_univ j0)
    have h3 := (hbd i).2
    rw [hs]
    simp only
    rw [div_le_div_iff₀ (by positivity) hdgpos, ← sub_nonneg]
    have : (c₂ + C0 / M i) * (dg * M i) = dg * (c₂ * M i + C0) := by field_simp
    rw [this]
    have h5 : 0 ≤ c₂ * M i + C0 - stdHeight Fq Kb (MvPolynomial.eval (wq i) g) := by linarith
    nlinarith [mul_nonneg hdgpos.le h5]
  have hs_low : ∀ᶠ i in (U : Filter ℕ), c₁ / (2 * K * dg) ≤ s i := by
    filter_upwards [hMevent] with i hi
    have hMi := hMpos i
    have h1 := (abs_le.mp (hC0 (wq i))).2
    have h3 := (hbd i).1
    have h4 := hKC (wq i) (hw i)
    rw [hs]; simp only
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : c₁ * M i ≤ K * stdHeight Fq Kb (MvPolynomial.eval (wq i) g) + C1 + C0 := by linarith
    have hiM : C0 + C1 + 1 ≤ c₁ / 2 * M i := by
      rw [div_le_iff₀ hMi] at hi; linarith
    nlinarith
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i => by
    rw [hs]; exact div_nonneg (stdHeight_nonneg _) (by have := hMpos i; positivity)
  -- limit along `U`
  have hs_ev_up : ∀ᶠ i in (U : Filter ℕ), s i ≤ (c₂ + 1) / dg := by
    filter_upwards [hMU.eventually_ge_atTop (|C0| + 1)] with i hi
    have hMi := hMpos i
    refine (hs_up i).trans ?_
    gcongr
    have : C0 / M i ≤ 1 := by
      rw [div_le_one hMi]; linarith [le_abs_self C0]
    linarith
  have hlow_pos : 0 < c₁ / (2 * K * dg) := by positivity
  have hmem : Set.Icc (c₁ / (2 * K * dg)) ((c₂ + 1) / dg) ∈ (U.map s : Ultrafilter ℝ) := by
    rw [Ultrafilter.mem_map]
    filter_upwards [hs_low, hs_ev_up] with i h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨x, hxI, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map s) (by
    rw [Ultrafilter.coe_map]; exact (Ultrafilter.mem_map.mp hmem) |> fun h => by
      simpa [Filter.le_principal_iff] using hmem)
  have hxlim : Tendsto s (U : Filter ℕ) (𝓝 x) := by
    rw [Ultrafilter.coe_map] at hx; exact hx
  refine ⟨x, lt_of_lt_of_le hlow_pos hxI.1, fun f => ?_⟩
  by_cases hf0 : genDeg Γ (fun _ : Unit => f) = 0
  · obtain ⟨z, hz⟩ := (genDeg_eq_zero_iff Γ hΓ hd f).1 hf0
    rw [hf0, Nat.cast_zero, zero_mul]
    have : Tendsto (fun i => stdHeight Fq Kb z / M i) (U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hMU
    refine this.congr fun i => ?_
    rw [hz _ (hw i)]
  · have hfpos : 0 < genDeg Γ (fun _ : Unit => f) := Nat.pos_of_ne_zero hf0
    set df : ℝ := (genDeg Γ (fun _ : Unit => f) : ℝ) with hdf
    have hdfpos : 0 < df := by rw [hdf]; exact_mod_cast hfpos
    set u : ℕ → ℝ := fun i => stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / M i with hu
    set v : ℕ → ℝ := fun i => df * s i with hv
    have hvlim : Tendsto v (U : Filter ℕ) (𝓝 (df * x)) := hxlim.const_mul df
    have hvb : ∀ᶠ i in (U : Filter ℕ), |v i| ≤ df * ((c₂ + 1) / dg) := by
      filter_upwards [hs_ev_up] with i hi
      rw [hv]; simp only
      rw [abs_of_nonneg (mul_nonneg hdfpos.le (hs_nonneg i))]
      exact mul_le_mul_of_nonneg_left hi hdfpos.le
    have hcmp : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i, v i ≤ (1 + ε) * u i + C / M i ∧
        u i ≤ (1 + ε) * v i + C / M i := by
      intro ε hε
      obtain ⟨C1', hC1'⟩ := height_cmp (Fq := Fq) Γ hΓ hd f g hfpos hj0 ε hε
      obtain ⟨C2', hC2'⟩ := height_cmp (Fq := Fq) Γ hΓ hd g f hj0 hfpos ε hε
      refine ⟨max C1' C2' / dg, fun i => ?_⟩
      have hMi := hMpos i
      have e1 := hC1' (wq i) (hw i)
      have e2 := hC2' (wq i) (hw i)
      have m1 : C1' ≤ max C1' C2' := le_max_left _ _
      have m2 : C2' ≤ max C1' C2' := le_max_right _ _
      set hf' := stdHeight Fq Kb (MvPolynomial.eval (wq i) f)
      set hg' := stdHeight Fq Kb (MvPolynomial.eval (wq i) g)
      have key1 : v i = df * hg' / (dg * M i) := by rw [hv, hs]; simp only; field_simp; try rfl
      have key2 : u i = hf' / M i := rfl
      constructor
      · rw [key1, key2]
        rw [div_le_iff₀ (by positivity)]
        have : ((1 + ε) * (hf' / M i) + max C1' C2' / dg / M i) * (dg * M i) =
            (1 + ε) * dg * hf' + max C1' C2' := by field_simp
        rw [this]; linarith
      · rw [key1, key2]
        rw [div_le_iff₀ hMi]
        have : ((1 + ε) * (df * hg' / (dg * M i)) + max C1' C2' / dg / M i) * M i =
            ((1 + ε) * df * hg' + max C1' C2') / dg := by field_simp
        rw [this, le_div_iff₀ hdgpos]
        nlinarith
    have hub : ∀ᶠ i in (U : Filter ℕ), |u i| ≤ 2 * (df * ((c₂ + 1) / dg)) + 1 := by
      obtain ⟨C, hC⟩ := hcmp 1 one_pos
      filter_upwards [hvb, hMU.eventually_ge_atTop (|C| + 1)] with i hvi hi
      have hMi := hMpos i
      have h2 := (hC i).2
      have hCM : C / M i ≤ 1 := by
        rw [div_le_one hMi]; linarith [le_abs_self C]
      have hu0 : 0 ≤ u i := div_nonneg (stdHeight_nonneg _) hMi.le
      rw [abs_of_nonneg hu0]
      have := (abs_le.mp hvi).2
      nlinarith [(abs_le.mp hvi).1]
    have hnn : 0 ≤ df * ((c₂ + 1) / dg) := by positivity
    have hvb' : ∀ᶠ i in (U : Filter ℕ), |v i| ≤ 2 * (df * ((c₂ + 1) / dg)) + 1 := by
      filter_upwards [hvb] with i hi using by linarith
    have hsub := tendsto_sub_of_cmp hMU hMpos _ hub hvb' hcmp
    have := hsub.add hvlim
    simp only [zero_add, sub_add_cancel] at this
    exact this

/-! ## 3. Rows over `E_λ` -/

section Rows

variable (G : ProdModule Fq Kb)

theorem clearDen_spec (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    IsClearing G G.cd.cls (fun _ : Unit => lam) (fun _ => c) (fun _ => clearDen G lam c) := by
  obtain ⟨a, ha⟩ := exists_clearing G hmax G.cd.cls (fun _ : Unit => lam) (fun _ => c)
  have hex : ∃ a0 : Polynomial Fq, a0 ≠ 0 ∧ ∀ i, polyToK a0 * (c i : Kb) ∈ endDiffs (G.cd.ψ lam) :=
    ⟨a (), ha ()⟩
  have := Classical.epsilon_spec hex
  intro j
  exact this

theorem one_le_absApow (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : 1 ≤ absApow G lam a := by
  unfold absApow
  exact one_le_pow₀ (by exact_mod_cast Fintype.one_lt_card.le)

theorem rowHtE_near_std (lam : Fin G.cd.ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb),
      |rowHtE G lam c y - stdHeight Fq Kb (MvPolynomial.eval y
          (rowPolyB G G.cd.cls (fun i => polyToK (clearDen G lam c) * (c i : Kb)))) /
        absApow G lam (clearDen G lam c)| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_canHeight_sub_stdHeight_le (G.cd.ψ lam)
  refine ⟨|C|, abs_nonneg _, fun c y => ?_⟩
  have hA := one_le_absApow G lam (clearDen G lam c)
  have hApos : 0 < absApow G lam (clearDen G lam c) := lt_of_lt_of_le one_pos hA
  have h1 := hC (MvPolynomial.eval y (rowPolyB G G.cd.cls (fun i => polyToK (clearDen G lam c) * (c i : Kb))))
  unfold rowHtE
  rw [← sub_div, abs_div, abs_of_pos hApos, div_le_iff₀ hApos]
  have : hhatBlock G lam (rowEvalB G G.cd.cls (fun i => polyToK (clearDen G lam c) * (c i : Kb)) y) =
      canHeight (G.cd.ψ lam) (MvPolynomial.eval y
        (rowPolyB G G.cd.cls (fun i => polyToK (clearDen G lam c) * (c i : Kb)))) := rfl
  rw [this]
  have h2 : |canHeight (G.cd.ψ lam) (MvPolynomial.eval y
      (rowPolyB G G.cd.cls (fun i => polyToK (clearDen G lam c) * (c i : Kb)))) -
      stdHeight Fq Kb (MvPolynomial.eval y
      (rowPolyB G G.cd.cls (fun i => polyToK (clearDen G lam c) * (c i : Kb))))| ≤ |C| :=
    h1.trans (le_abs_self C)
  nlinarith [abs_nonneg C]

theorem rowHtE_tendsto (hmax : HasMaxOrders G) (Γ : Set (Fin G.n → Kb)) (hΓ : IsIrred Γ)
    (hv1 : vdim Γ = 1) (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hMU : Tendsto M (U : Filter ℕ) atTop)
    (hMpos : ∀ i, 0 < M i) (wq : ℕ → Fin G.n → Kb) (cU : ℝ)
    (hlim : ∀ f : MvPolynomial (Fin G.n) Kb,
      Tendsto (fun i => stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / M i) (U : Filter ℕ)
        (𝓝 ((genDeg Γ (fun _ : Unit => f) : ℝ) * cU)))
    (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    Tendsto (fun i => rowHtE G lam c (wq i) / M i) (U : Filter ℕ)
      (𝓝 (cU * deltaE G G.cd.cls Γ (ι := Unit) (fun _ => lam) (fun _ => c))) := by
  obtain ⟨C, hC0, hC⟩ := rowHtE_near_std G lam
  set a := clearDen G lam c with ha
  set f := rowPolyB G G.cd.cls (fun i => polyToK a * (c i : Kb)) with hf
  have hA := one_le_absApow G lam a
  have hApos : 0 < absApow G lam a := lt_of_lt_of_le one_pos hA
  have hdelta : deltaE G G.cd.cls Γ (ι := Unit) (fun _ => lam) (fun _ => c) =
      (genDeg Γ (fun _ : Unit => f) : ℝ) / absApow G lam a := by
    have := deltaE_eq_of_clearing G G.cd.cls Γ hΓ (ι := Unit)
      (by simpa using hv1.symm) (fun _ => lam) (fun _ => c) (fun _ => a) (clearDen_spec G hmax lam c)
    rw [this]
    simp [normDeg, hf, ha]
  rw [hdelta]
  have h1 : Tendsto (fun i => stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / M i / absApow G lam a)
      (U : Filter ℕ) (𝓝 ((genDeg Γ (fun _ : Unit => f) : ℝ) * cU / absApow G lam a)) :=
    (hlim f).div_const _
  have h2 : Tendsto (fun i => (rowHtE G lam c (wq i) / M i) -
      stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / M i / absApow G lam a) (U : Filter ℕ) (𝓝 0) := by
    have hb : ∀ i, |(rowHtE G lam c (wq i) / M i) -
        stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / M i / absApow G lam a| ≤ C / M i := by
      intro i
      have := hC c (wq i)
      have e : (rowHtE G lam c (wq i) / M i) -
          stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / M i / absApow G lam a =
          (rowHtE G lam c (wq i) - stdHeight Fq Kb (MvPolynomial.eval (wq i) f) / absApow G lam a) / M i := by
        ring
      rw [e, abs_div, abs_of_pos (hMpos i)]
      exact div_le_div_of_nonneg_right this (hMpos i).le
    have hCM : Tendsto (fun i => C / M i) (U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop hMU
    exact squeeze_zero_norm (fun i => by simpa [Real.norm_eq_abs] using hb i) hCM
  have := h2.add h1
  simp only [zero_add, sub_add_cancel] at this
  convert this using 2
  ring

theorem entry_dist_lt (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam) (c : G.Idx lam → G.E lam)
    (ρ : ℝ) (hρ : 0 < ρ)
    (h : dist (show RowsInf G (fun _ : Unit => lam) from fun _ => b)
      (coeRows G G.cd.cls (fun _ : Unit => lam) (fun _ => c)) < ρ) :
    ∀ i, ‖b i - coeE G (c i)‖ < ρ := by
  intro i
  have h1 := (dist_pi_lt_iff hρ).mp h ()
  have h2 := (dist_pi_lt_iff hρ).mp h1 i
  rwa [dist_eq_norm] at h2

theorem exists_close (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : G.Idx lam → G.E lam,
      dist (coeRows G G.cd.cls (fun _ : Unit => lam) (fun _ => c))
        (show RowsInf G (fun _ : Unit => lam) from fun _ => b) < ρ ∧
      ∀ i, ‖b i - coeE G (c i)‖ < ρ := by
  obtain ⟨x, hx⟩ := (denseRange_coeRows G (fun _ : Unit => lam)).exists_dist_lt
    (show RowsInf G (fun _ : Unit => lam) from fun _ => b) hρ
  obtain ⟨c, rfl⟩ : ∃ c : G.Idx lam → G.E lam, x = fun _ => c :=
    ⟨x (), by funext u; cases u; rfl⟩
  refine ⟨c, ?_, ?_⟩
  · rw [dist_comm]; exact hx
  · exact entry_dist_lt G lam b c ρ hρ hx

end Rows

/-! ## 4. The parent statement -/

theorem curveheight_proof : CurveheightStmt Fq Kb := by
  intro G hG hmax Γ hΓ hd U M hU wq hw hbd
  classical
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := hbd
  have hv1 : vdim Γ = 1 := by
    have := Sec5BH.varDim_eq_vdim hΓ
    rw [hd] at this
    exact_mod_cast this.symm
  have hMU : Tendsto M (U : Filter ℕ) atTop := by
    have h := hU.2.2
    exact h.mono_left (by rw [← Nat.cofinite_eq_atTop]; exact hU.1)
  have hMpos : ∀ i, 0 < M i := hU.2.1
  obtain ⟨C0, hC0⟩ := exists_abs_canHeightProd_sub_le (Fq := Fq) (Kb := Kb) G.φ
  obtain ⟨cU, hcU, hlim⟩ := exists_cU (Fq := Fq) Γ hΓ hd (hhat G) ⟨C0, hC0⟩ U M hMU hMpos wq hw c₁ c₂
    hc₁ hc₂ hbd
  obtain ⟨K, hK, hLip⟩ := rowHt_lipschitz G hG hmax
  obtain ⟨cL, hcL, hrow⟩ := Sec5PosCurves.deltaExt_row_ge G hG hmax Γ hΓ hd
  refine ⟨cU, hcU, ?_, ?_⟩
  · intro lam b
    obtain ⟨-, hcont, hext, -⟩ := continuity_proof G hG hmax Γ hΓ (by omega)
      (ι := Unit) (by simpa using hv1.symm) (fun _ => lam)
    set bb : (∀ j : Unit, G.Idx ((fun _ : Unit => lam) j) → Einf G ((fun _ : Unit => lam) j)) := fun _ => b
      with hbb
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hr : (G.cd.ψ lam).r ≠ 0 := (G.cd.ψ lam).r_pos.ne'
    set η : ℝ := ε / (4 * (cU + 1)) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := bb)) η hηpos
    set ρ : ℝ := min (min δ 1) (ε / (4 * (K * c₂ + 1))) with hρ
    have hρpos : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hρδ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hρε : ρ ≤ ε / (4 * (K * c₂ + 1)) := min_le_right _ _
    obtain ⟨c, hx, hdist⟩ := exists_close G lam b ρ hρpos
    have hnorm : rowNorm G (fun i => b i - coeE G (c i)) ≤ ρ := by
      unfold rowNorm
      exact Real.iSup_le (fun i => (hdist i).le) hρpos.le
    have hdelta : |deltaExt G G.cd.cls Γ (fun _ : Unit => lam)
          (coeRows G G.cd.cls (fun _ : Unit => lam) (fun _ => c)) -
        deltaExt G G.cd.cls Γ (fun _ : Unit => lam) bb| < η := by
      have := hδc (x := coeRows G G.cd.cls (fun _ : Unit => lam) (fun _ => c))
        (lt_of_lt_of_le hx hρδ)
      simpa [Real.dist_eq] using this
    have hxE : deltaExt G G.cd.cls Γ (fun _ : Unit => lam)
        (coeRows G G.cd.cls (fun _ : Unit => lam) (fun _ => c)) =
        deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c) := by
      rw [hext (fun _ => c)]
    have hE := rowHtE_tendsto G hmax Γ hΓ hv1 U M hMU hMpos wq cU hlim lam c
    have hEε := (Metric.tendsto_nhds.mp hE) (ε / 4) (by positivity)
    filter_upwards [hEε] with i hi
    rw [Real.dist_eq] at hi ⊢
    have hMi := hMpos i
    have hL := hLip lam b c (wq i)
    have hpow : (rowNorm G (fun i => b i - coeE G (c i))) ^ (G.cd.ψ lam).r ≤ ρ := by
      calc _ ≤ ρ ^ (G.cd.ψ lam).r := pow_le_pow_left₀ (by
              unfold rowNorm
              exact Real.iSup_nonneg fun _ => norm_nonneg _) hnorm _
        _ ≤ ρ := pow_le_of_le_one hρpos.le hρ1 hr
    have hh : hhat G (wq i) ≤ c₂ * M i := (hbd i).2
    have hhn : 0 ≤ hhat G (wq i) := (hc₁.le.trans_eq rfl |> fun _ => (mul_nonneg hc₁.le hMi.le).trans (hbd i).1)
    have hstep : |rowHtInf G lam b (wq i) - rowHtE G lam c (wq i)| ≤ K * ρ * (c₂ * M i) := by
      refine hL.trans ?_
      have h0 : 0 ≤ (rowNorm G (fun i => b i - coeE G (c i))) ^ (G.cd.ψ lam).r := by
        unfold rowNorm
        exact pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _
      calc K * (rowNorm G fun i => b i - coeE G (c i)) ^ (G.cd.ψ lam).r * hhat G (wq i)
          ≤ K * ρ * hhat G (wq i) := by gcongr
        _ ≤ K * ρ * (c₂ * M i) := by gcongr
    have hρK : K * ρ * c₂ ≤ ε / 4 := by
      have : ρ * (K * c₂ + 1) ≤ ε / 4 := by
        have := mul_le_mul_of_nonneg_right hρε (by positivity : (0:ℝ) ≤ K * c₂ + 1)
        calc ρ * (K * c₂ + 1) ≤ ε / (4 * (K * c₂ + 1)) * (K * c₂ + 1) := this
          _ = ε / 4 := by field_simp
      nlinarith [mul_pos hK hρpos]
    have e1 : |rowHtInf G lam b (wq i) / M i - rowHtE G lam c (wq i) / M i| ≤ ε / 4 := by
      rw [← sub_div, abs_div, abs_of_pos hMi, div_le_iff₀ hMi]
      nlinarith [hstep]
    have e3 : cU * |deltaExt G G.cd.cls Γ (fun _ : Unit => lam) bb -
        deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c)| ≤ ε / 4 := by
      rw [← hxE, abs_sub_comm]
      have := mul_le_mul_of_nonneg_left hdelta.le hcU.le
      calc _ ≤ cU * η := this
        _ ≤ (cU + 1) * η := by nlinarith
        _ = ε / 4 := by rw [hη]; field_simp
    have : rowHtInf G lam b (wq i) / M i - cU * deltaExt G G.cd.cls Γ (fun _ : Unit => lam) bb =
        (rowHtInf G lam b (wq i) / M i - rowHtE G lam c (wq i) / M i) +
        (rowHtE G lam c (wq i) / M i - cU * deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c)) +
        cU * (deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c) -
          deltaExt G G.cd.cls Γ (fun _ : Unit => lam) bb) := by ring
    rw [this]
    have e3' : |cU * (deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c) -
          deltaExt G G.cd.cls Γ (fun _ : Unit => lam) bb)| ≤ ε / 4 := by
      rw [abs_mul, abs_of_pos hcU, abs_sub_comm]; exact e3
    have a1 := abs_add_le (rowHtInf G lam b (wq i) / M i - rowHtE G lam c (wq i) / M i +
      (rowHtE G lam c (wq i) / M i - cU * deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c)))
      (cU * (deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c) -
          deltaExt G G.cd.cls Γ (fun _ : Unit => lam) bb))
    have a2 := abs_add_le (rowHtInf G lam b (wq i) / M i - rowHtE G lam c (wq i) / M i)
      (rowHtE G lam c (wq i) / M i - cU * deltaE G G.cd.cls Γ (fun _ : Unit => lam) (fun _ => c))
    linarith
  · set cmin : ℝ := 1 / (1 + ∑ lam, 1 / cL lam) with hcmin
    have hsum : 0 ≤ ∑ lam, 1 / cL lam := Finset.sum_nonneg fun lam _ => by
      have := hcL lam; positivity
    have hcminpos : 0 < cmin := by rw [hcmin]; positivity
    have hcmin_le : ∀ lam, cmin ≤ cL lam := by
      intro lam
      rw [hcmin, div_le_iff₀ (by positivity)]
      have h1 : 1 / cL lam ≤ ∑ l, 1 / cL l :=
        Finset.single_le_sum (f := fun l => 1 / cL l) (fun l _ => by have := hcL l; positivity)
          (Finset.mem_univ lam)
      have := hcL lam
      have : 1 ≤ cL lam * (1 + ∑ l, 1 / cL l) := by
        have : cL lam * (1 / cL lam) = 1 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left h1 (hcL lam).le]
      linarith
    refine ⟨cU * cmin, mul_pos hcU hcminpos, fun lam b => ?_⟩
    have h := hrow (ι := Unit) (by simp) (fun _ => lam) (fun _ => b) ()
    have hd0 : 0 ≤ Sec5PosCurves.distInf G (Sec5PosCurves.constSub G Γ lam) b ^ (G.cd.ψ lam).r := by
      unfold Sec5PosCurves.distInf
      refine pow_nonneg (Real.sInf_nonneg ?_) _
      rintro t ⟨c, -, rfl⟩
      unfold rowNorm
      exact Real.iSup_nonneg fun _ => norm_nonneg _
    have h2 : cmin * Sec5PosCurves.distInf G (Sec5PosCurves.constSub G Γ lam) b ^ (G.cd.ψ lam).r ≤
        deltaExt G G.cd.cls Γ (ι := Unit) (fun _ => lam) (fun _ => b) :=
      (mul_le_mul_of_nonneg_right (hcmin_le lam) hd0).trans h
    calc cU * cmin * distInfC G (constSubC G Γ lam) b ^ (G.cd.ψ lam).r
        = cU * (cmin * Sec5PosCurves.distInf G (Sec5PosCurves.constSub G Γ lam) b ^ (G.cd.ψ lam).r) := by
          rw [mul_assoc]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hcU.le

end

end ZilberPinkCurves.CurveHeight
