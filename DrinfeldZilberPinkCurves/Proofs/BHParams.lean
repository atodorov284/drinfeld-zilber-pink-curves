module

public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkCurves.Proofs.BHChart
public import DrinfeldZilberPinkCurves.Proofs.BHQBound
public import DrinfeldZilberPinkCurves.Proofs.BHParamChart
public import DrinfeldZilberPinkCurves.Proofs.BHParamLog
public import DrinfeldZilberPinkCurves.Proofs.BHIso

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Charts with pivots in `G_J` (`prop:bh`, *Charts* and *Parameters*)

`parameters_J_proof`: for an optimal point `x` of `C = C_0 × {γ}` with `ĥ(x) ≤ h₀` and a pair
`(N, a)`, a chart with pivots in the `G_J`-columns, `|M'| ≤ c`, heights `≤ c cx^c`, and the
parameters `u_σ` of the conjugates of height `≤ c (1 + R)^c cx^c`.

* `liJ`: by `lem:nfrel` the rows of `N` restricted to the `G_J`-columns stay independent;
* `exists_block_chart_S` (`BHChart`) gives the block charts, with `|W| ≤ 1` on the `G_J`-columns;
* `absE_Q_le` (`BHQBound`, with `lem:gammanorm`) bounds `W` on the `G_Q`-columns;
* `norm_algebraMap_eq_absE` (sorried): the norm of `C_∞` restricted to `E_λ` is `absE`;
* `parameters_chart_gen`, `parameters_log_gen` do the rest of [LD, Lemma 7.2].
-/

universe u v w

namespace ZilberPinkCurves.BHParams

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Rigid ZilberPinkLowDim.Sec7Proofs ZilberPinkLowDim.Sec5

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (G : ProdModule Fq Kb)
variable {Ki : Type u} [NormedField Ki] [IsUltrametricDist Ki] [Algebra (RatFunc Fq) Ki]
  [CinfField Fq Ki] [Algebra Kb Ki] [IsScalarTower (RatFunc Fq) Kb Ki]

/-- **The norm of `C_∞` on `E_λ` is `absE`** (proved in `BHIso.lean`). Route: the norm of `Ki` restricted to
`E_λ ⊆ k̄ ⊆ Ki` is an absolute value extending `|·|_∞` on `k` (`CinfField`); the infinite place
has a unique extension to `E_λ` (`Sec5.minpoly_map_kinf_irreducible`), so the restriction is
`absE` (`Sec5.absE_eq_spectralNorm` and Mathlib `spectralNorm_unique`). The same fact is the
sorried `PosOpenmap.norm_iotaE_sub_le`. -/
theorem norm_algebraMap_eq_absE (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (x : Kb)
    (hx : x ∈ G.E lam) : ‖algebraMap Kb Ki x‖ = absE (G.E lam) x := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  exact BHIso.norm_algebraMap_eq_absE_proof (G.cd.ψ lam) (G.cd.ψ_s lam) x hx

/-- Families over `E_λ` have clearing denominators (maximal orders). -/
theorem exists_clear' (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) {ι : Type*} [Fintype ι]
    (c : ι → G.E lam) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a, ha0, ha⟩ :=
    exists_integral_multiples (Polynomial Fq) (RatFunc Fq) (Finset.univ.image c)
  refine ⟨a, ha0, fun i => ?_⟩
  set α : G.E lam := algebraMap (Polynomial Fq) (G.E lam) a with hα
  have hαK : (α : Kb) = polyToK a := rfl
  have hint : α * c i ∈ intE G lam := (isIntegral_iff_elem _ _).mp (by
    rw [hα, ← Algebra.smul_def]
    exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have := hmax lam _ (α * c i).2 hint
  simpa [hαK] using this

/-- **`lem:nfrel` in matrix form**: the rows of `N` restricted to the `G_J`-columns are
`E_λ`-independent. -/
theorem liJ (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (qQ : Fin G.n → Bool) (x : Fin G.n → Kb)
    (hinj : ∀ (lam : Fin G.cd.ℓ), ∀ c ∈ torsRel G Kb lam x,
      (∀ j : G.Idx lam, qQ j.1 = false → c j = 0) → c = 0)
    (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (hN : IsTorsRelBasis G Kb x k N) (lam : Fin G.cd.ℓ) :
    LinearIndependent (G.E lam)
      (fun i (j : {j : G.Idx lam // qQ j.1 = false}) => N lam i j.1 0) := by
  classical
  obtain ⟨hcl, -, -⟩ := PointClosureProof.normalized_point_closure_proof G (C := Kb) hP hT hG hmax x
  obtain ⟨hadd, hsmul, -⟩ := hcl lam
  rw [Fintype.linearIndependent_iff]
  intro e he
  rcases Nat.eq_zero_or_pos (k lam) with hk0 | hkpos
  · intro i; exact absurd i.2 (by omega)
  obtain ⟨a, ha0, ha⟩ := exists_clear' G hmax lam e
  have hpolyE : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f ∈ endDiffs (G.cd.ψ lam) :=
    fun f => ParamConstr.polyToK_mem_endDiffs _ (G.cd.ψ_s lam) f
  have hrow : ∀ i, rowDiff G (N lam i) ∈ torsRel G Kb lam x := fun i =>
    ⟨N lam i, (hN lam).1 i, rfl, (hN lam).2.1 i⟩
  have h0 : (0 : G.Idx lam → Kb) ∈ torsRel G Kb lam x := by
    have := hsmul 0 (by simpa using hpolyE 0) _ (hrow ⟨0, hkpos⟩)
    simp only [zero_mul] at this
    exact this
  set v : G.Idx lam → Kb := ∑ i, fun j => (polyToK a * (e i : Kb)) * N lam i j 0 with hv
  have hvT : v ∈ torsRel G Kb lam x := by
    rw [hv]
    refine Finset.sum_induction _ (· ∈ torsRel G Kb lam x) (fun _ _ h1 h2 => hadd _ h1 _ h2) h0
      fun i _ => hsmul _ (ha i) _ (hrow i)
  have hvJ : ∀ j : G.Idx lam, qQ j.1 = false → v j = 0 := by
    intro j hj
    have := congrFun he ⟨j, hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
    rw [hv, Finset.sum_apply]
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    have e2 : ∑ i, (e i : Kb) * N lam i j 0 = 0 := by
      rw [← this]; rfl
    rw [e2, mul_zero]
  have hv0 := hinj lam v hvT hvJ
  set α : G.E lam := algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a)
    with hα
  have hαK : (α : Kb) = polyToK a := rfl
  have hα0 : α ≠ 0 := by
    intro h
    have : (algebraMap (Polynomial Fq) (RatFunc Fq) a) = 0 := by
      have := congrArg (fun y : G.E lam => (y : Kb)) h
      simp only [hα, ZeroMemClass.coe_zero] at this
      exact (map_eq_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).mp this
    exact ha0 ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp this)
  have hli := Fintype.linearIndependent_iff.mp (hN lam).2.2.1 (fun i => α * e i) (by
    rw [← hv0, hv]
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, rowDiff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [IntermediateField.smul_def, ← hαK]
    push_cast; ring)
  intro i
  exact (mul_eq_zero.mp (hli i)).resolve_left hα0

/-- The bound `c_W` on the entries of the charts. -/
def cWOf (cγ h₀ : ℝ) : ℝ := 1 + ∑ lam, max h₀ 0 / cγ ^ (G.cd.ψ lam).r

theorem one_le_cWOf (cγ h₀ : ℝ) (hcγ : 0 < cγ) : 1 ≤ cWOf G cγ h₀ := by
  unfold cWOf
  have : 0 ≤ ∑ lam, max h₀ 0 / cγ ^ (G.cd.ψ lam).r :=
    Finset.sum_nonneg fun lam _ => div_nonneg (le_max_right _ _) (pow_pos hcγ _).le
  linarith

/-- **The block charts with pivots in `G_J` and `|W| ≤ c_W`** (manuscript, *Charts*). -/
theorem block_J (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb)) (hnf : IsNormalFormCurve G qQ γ Cv)
    (cγ : ℝ) (hcγ : 0 < cγ)
    (hγ : ∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam), IsQRow G qQ b →
      (cγ * rowNorm G b) ^ (G.cd.ψ lam).r ≤ rowHtInf G lam b γ)
    (h₀ : ℝ) (x : Fin G.n → Kb) (hxC : x ∈ Cv) (hxh : hhat G x ≤ h₀)
    (hinj : ∀ (lam : Fin G.cd.ℓ), ∀ c ∈ torsRel G Kb lam x,
      (∀ j : G.Idx lam, qQ j.1 = false → c j = 0) → c = 0)
    (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb)
    (hN : IsTorsRelBasis G Kb x k N) (lam : Fin G.cd.ℓ) :
    ∃ (piv : Fin (k lam) ↪ G.Idx lam) (W : Fin (k lam) → G.Idx lam → Kb)
        (B : Fin (k lam) → Fin (k lam) → Kb) (m₀ : Polynomial Fq),
        (∀ i', qQ (piv i').1 = false) ∧ (∀ i j, W i j ∈ G.E lam) ∧
        (∀ i (c : G.Idx lam), c ∉ Set.range piv →
          ‖algebraMap Kb Ki (W i c)‖ ≤ cWOf G cγ h₀) ∧
        (∀ i i', W i (piv i') = if i = i' then 1 else 0) ∧
        (∀ i j, W i j = ∑ i', B i i' * N lam i' j 0) ∧
        (∀ i i'', ∑ i', N lam i (piv i') 0 * B i' i'' = if i = i'' then 1 else 0) ∧
        m₀ ≠ 0 ∧ (∀ i i', polyToK (Fq := Fq) (Kb := Kb) m₀ * B i i' ∈ endDiffs (G.cd.ψ lam)) ∧
        ∀ X : ℝ, 1 ≤ X → (∀ i j, absE (G.E lam) (N lam i j 0) ≤ X) →
          (Fintype.card Fq : ℝ) ^ m₀.natDegree ≤ X ^ (k lam * eDeg G lam) := by
  classical
  obtain ⟨hG, hmax, -, -, hγQ, hxQ, -, -⟩ := hnf
  have hA : ∀ i j, N lam i j 0 ∈ endDiffs (G.cd.ψ lam) := fun i j =>
    ⟨N lam i j, (hN lam).1 i j, rfl⟩
  obtain ⟨piv, W, B, m₀, hpivS, hWE, hW1, hWpiv, hWB, hBinv, hm₀, hm₀B, hm₀deg⟩ :=
    BHChart.exists_block_chart_S (Ki := Ki) G lam (fun i j => N lam i j 0) hA
      (fun j => qQ j.1 = false) (liJ G hP hT hG hmax qQ x hinj k N hN lam)
  refine ⟨piv, W, B, m₀, hpivS, hWE, ?_, hWpiv, hWB, hBinv, hm₀, hm₀B, hm₀deg⟩
  have hcW := one_le_cWOf G cγ h₀ hcγ
  have hpolyE : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f ∈ endDiffs (G.cd.ψ lam) :=
    fun f => ParamConstr.polyToK_mem_endDiffs _ (G.cd.ψ_s lam) f
  -- `B` has entries in `E_λ`
  have hBE : ∀ i i', B i i' ∈ G.E lam := fun i i' => by
    have h1 := ParamConstr.endDiffs_subset_endField _ (hm₀B i i')
    have h2 := ParamConstr.endDiffs_subset_endField _ (hpolyE m₀)
    have hne : polyToK (Fq := Fq) (Kb := Kb) m₀ ≠ 0 := by
      intro h
      apply hm₀
      have : algebraMap (Polynomial Fq) (RatFunc Fq) m₀ = 0 :=
        (map_eq_zero_iff _ (algebraMap (RatFunc Fq) Kb).injective).mp h
      exact (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp this
    have : B i i' = (polyToK (Fq := Fq) (Kb := Kb) m₀)⁻¹ * (polyToK m₀ * B i i') := by
      field_simp
    rw [this]
    exact (G.E lam).mul_mem ((G.E lam).inv_mem h2) h1
  have hiso := fun y hy => norm_algebraMap_eq_absE (Ki := Ki) G hG lam y hy
  intro i c hc
  by_cases hq : qQ c.1 = false
  · exact (hW1 i c hq hc).trans hcW
  have hq' : qQ c.1 = true := by simpa using hq
  rw [hiso _ (hWE i c)]
  set w : G.Idx lam → G.E lam := fun j => ⟨W i j, hWE i j⟩ with hw
  have hspan : (fun j => (w j : Kb)) ∈ Submodule.span (G.E lam) (torsRel G Kb lam x) := by
    rw [← (hN lam).2.2.2]
    have e : (fun j => (w j : Kb)) =
        ∑ i', (⟨B i i', hBE i i'⟩ : G.E lam) • rowDiff G (N lam i') := by
      funext j
      simp only [hw, Finset.sum_apply, Pi.smul_apply, rowDiff, hWB i j]
      rfl
    rw [e]
    exact Submodule.sum_mem _ fun i' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i', rfl⟩)
  have hwJ : ∀ j : G.Idx lam, qQ j.1 = false → absE (G.E lam) (w j : Kb) ≤ 1 := by
    intro j hj
    by_cases hjp : j ∈ Set.range piv
    · obtain ⟨i', rfl⟩ := hjp
      simp only [hw, hWpiv i i']
      split_ifs
      · exact (absEAbv G lam).map_one.le
      · simp [absE]
    · rw [← hiso _ (hWE i j)]
      exact hW1 i j hj hjp
  have hb := BHQBound.absE_Q_le G hG hmax qQ γ hγQ cγ hcγ hγ x (hxQ x hxC) lam w hspan hwJ c hq'
  refine hb.trans (max_le hcW ?_)
  have hr : 0 < cγ ^ (G.cd.ψ lam).r := pow_pos hcγ _
  have h1 : hhat G x / cγ ^ (G.cd.ψ lam).r ≤ max h₀ 0 / cγ ^ (G.cd.ψ lam).r :=
    div_le_div_of_nonneg_right (hxh.trans (le_max_left _ _)) hr.le
  have h2 : max h₀ 0 / cγ ^ (G.cd.ψ lam).r ≤ ∑ μ, max h₀ 0 / cγ ^ (G.cd.ψ μ).r :=
    Finset.single_le_sum (f := fun μ => max h₀ 0 / cγ ^ (G.cd.ψ μ).r)
      (fun μ _ => div_nonneg (le_max_right _ _) (pow_pos hcγ _).le) (Finset.mem_univ lam)
  unfold cWOf
  linarith

omit [IsAlgClosed Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] [CinfField Fq Ki]
  [IsScalarTower (RatFunc Fq) Kb Ki] in
/-- `|[I | M] z| ≤ c_W R` for `|M| ≤ c_W`, `|z| ≤ R`. -/
theorem norm_rowEq_le_c (ch : Chart G) (Mp : ∀ lam, Fin (ch.s lam) → ch.NP lam → Ki) (cW : ℝ)
    (hcW : 1 ≤ cW) (hM : ∀ lam i c', ‖Mp lam i c'‖ ≤ cW) (z : Fin G.n → Ki) {R : ℝ}
    (hR : 0 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (r : ch.RIdx) : ‖ch.rowEq Mp z r‖ ≤ cW * R := by
  unfold Chart.rowEq
  have hRc : R ≤ cW * R := le_mul_of_one_le_left hR hcW
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hz _).trans hRc) ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c' _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hM _ _ _) (hz _) (norm_nonneg _) (by linarith)

/-- **`parameters_J`** (exact statement of `ZilberPinkCurves.BH.parameters_J`). -/
theorem parameters_J_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) (hgam : GammanormStmt Fq Kb)
    (hrel : NfrelStmt Fq Kb) (qQ : Fin G.n → Bool) (γ : Fin G.n → Kb) (Cv : Set (Fin G.n → Kb))
    (hnf : IsNormalFormCurve G qQ γ Cv) (K : IntermediateField (RatFunc Fq) Kb)
    (hK : IsGoodField G K) (P : PeriodData G Ki) (h₀ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Fin G.n → Kb), x ∈ optimalPoints G Kb Cv → hhat G x ≤ h₀ →
      ∀ (k : Fin G.cd.ℓ → ℕ) (N : ∀ lam, Fin (k lam) → G.Idx lam → ℕ → Kb) (a : Polynomial Fq)
        (t : Fin G.n → Kb), IsTorsRelBasis G Kb x k N → a ≠ 0 → G.Phi Kb a t = 0 →
        x ∈ transl t (idComp (kerRows G Kb N)) →
        ∃ (ch : Chart G) (M : ch.MIdx → RatFunc Fq),
          (∀ lam (i : Fin (ch.s lam)), qQ (ch.piv lam i).1 = false) ∧
          (∀ lam, ch.s lam = k lam) ∧
          (∀ z : Fin G.n → Ki,
            (∀ lam (i : Fin (k lam)), ∑ j : G.Idx lam, algebraMap Kb Ki (N lam i j 0) * z j.1 = 0) ↔
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z = 0) ∧
          (∀ b, ‖algebraMap (RatFunc Fq) Ki (M b)‖ ≤ c) ∧
          ∀ (R : ℝ) (x' : Fin G.n → Kb) (z : Fin G.n → Ki), 0 ≤ R → x' ∈ conjSet K x →
            G.expPt Ki z = embPt x' → (∀ i, ‖z i‖ ≤ R) →
            (∃ uσ : ch.UIdx → RatFunc Fq,
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
                ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b))) ∧
            ∀ uσ : ch.UIdx → RatFunc Fq,
              ch.rowEq (ch.Mof P (ch.ptK (Sum.elim M 0))) z =
                  ch.omegaMap P (fun b => algebraMap (RatFunc Fq) Ki (uσ b)) →
                multHeightT Fq (Sum.elim M uσ) ≤ c * (1 + R) ^ c * cxPair' G N a ^ c := by
  obtain ⟨hG, hmax, -⟩ := id hnf
  obtain ⟨cγ, hcγ, hγ⟩ := hgam G hP hT qQ γ Cv hnf
  set cW := cWOf G cγ h₀ with hcWdef
  have hcW : 1 ≤ cW := one_le_cWOf G cγ h₀ hcγ
  obtain ⟨c₁, hc₁, hchart⟩ := BHParamChart.parameters_chart_gen (Ki := Ki) G hG hmax K hK P qQ cW hcW
  obtain ⟨c₂, hc₂, hlog⟩ := BHParamLog.parameters_log_gen (Ki := Ki) G hG hmax P
  set E : ℝ := (2 * c₁ + 1) * c₂ with hEdef
  set c : ℝ := c₁ + c₂ * cW ^ c₂ * c₁ ^ (2 * c₂) + E with hc
  have hE1 : 1 ≤ E := by nlinarith
  have hcWc : 1 ≤ cW ^ c₂ := Real.one_le_rpow hcW (by linarith)
  have hc₂pow : 0 ≤ c₂ * cW ^ c₂ * c₁ ^ (2 * c₂) := by positivity
  have hc₁c : c₁ ≤ c := by linarith
  have hc₂c : c₂ ≤ c := by
    have : c₂ ≤ E := by nlinarith
    linarith
  refine ⟨c, by linarith, fun x hxo hxh k N a t hN ha ht hx => ?_⟩
  have hxC : x ∈ Cv := hxo.2.1 rfl
  have hinj := ((hrel G hP hT qQ γ Cv hnf).1 x hxo).2.1
  obtain ⟨ch, M, δ, hpivJ, hs, hnorm, hrow, hMb, hMh, hδ, hδh, hC⟩ := hchart x k N a t hN ha ht hx
    (fun lam => block_J (Ki := Ki) G hP hT qQ γ Cv hnf cγ hcγ hγ h₀ x hxC hxh hinj k N hN lam)
  have hconj := parameters_conj_proof G hG K hK x k N a t hN ht hx
  refine ⟨ch, M, hpivJ, hs, hrow, fun b => (hMb b).trans hc₁c, fun R x' z hR hx' hexp hz => ?_⟩
  obtain ⟨t', hN', ht', hx''⟩ := hconj x' hx'
  have hR' : 0 ≤ cW * R := by positivity
  have hzR' : ∀ i, ‖z i‖ ≤ cW * R := fun i => (hz i).trans (le_mul_of_one_le_left hR hcW)
  obtain ⟨hex, hall⟩ := hlog k N a ch M δ ha hδ hC (cW * R) x' t' z hR' hN' ht' hx'' hexp hzR'
    (norm_rowEq_le_c G ch _ cW hcW hnorm z hR hz)
  refine ⟨hex.exists, fun uσ huσ => ?_⟩
  obtain ⟨-, -, hht⟩ := hall uσ huσ
  refine hht.trans ?_
  set X := cxPair' G N a with hXdef
  have hX : 1 ≤ X := one_le_cxPair' G N a
  have hqa : (Fintype.card Fq : ℝ) ^ a.natDegree ≤ X := le_max_right _ _
  have hR1 : 1 ≤ 1 + R := by linarith
  have hM0 : 0 ≤ multHeightT Fq M := le_trans zero_le_one (le_max_left _ _)
  have hprod : multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree ≤ c₁ ^ 2 * X ^ (2 * c₁ + 1) := by
    have h1 : multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree ≤
        (c₁ * X ^ c₁) * (c₁ * X ^ c₁) :=
      mul_le_mul hMh hδh (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hqa (by positivity) (by positivity)
    calc _ ≤ (c₁ * X ^ c₁) * (c₁ * X ^ c₁) * X := h2
      _ = c₁ ^ 2 * X ^ (2 * c₁ + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, two_mul, Real.rpow_add (by linarith)]
        ring
  have hpos : 0 ≤ multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree := by positivity
  have h3 : (multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
      (Fintype.card Fq : ℝ) ^ a.natDegree) ^ c₂ ≤ c₁ ^ (2 * c₂) * X ^ E := by
    calc _ ≤ (c₁ ^ 2 * X ^ (2 * c₁ + 1)) ^ c₂ :=
          Real.rpow_le_rpow hpos hprod (by linarith)
      _ = c₁ ^ (2 * c₂) * X ^ E := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c₁ 2,
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), hEdef]
        norm_num
  have hRW : (1 + cW * R) ^ c₂ ≤ cW ^ c₂ * (1 + R) ^ c₂ := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  have h4 : (1 + R) ^ c₂ ≤ (1 + R) ^ c := Real.rpow_le_rpow_of_exponent_le hR1 hc₂c
  have h5 : X ^ E ≤ X ^ c := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hX0 : 0 ≤ X ^ E := by positivity
  have hR0 : 0 ≤ (1 + R) ^ c₂ := by positivity
  calc c₂ * (1 + cW * R) ^ c₂ * (multHeightT Fq M * (Fintype.card Fq : ℝ) ^ δ.natDegree *
        (Fintype.card Fq : ℝ) ^ a.natDegree) ^ c₂
      ≤ c₂ * (cW ^ c₂ * (1 + R) ^ c₂) * (c₁ ^ (2 * c₂) * X ^ E) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRW (by linarith)) h3 (by positivity)
          (by positivity)
    _ = (c₂ * cW ^ c₂ * c₁ ^ (2 * c₂)) * (1 + R) ^ c₂ * X ^ E := by ring
    _ ≤ c * (1 + R) ^ c * X ^ c := by
        apply mul_le_mul (mul_le_mul (by linarith) h4 hR0 (by linarith)) h5 hX0
        positivity

end

end ZilberPinkCurves.BHParams
