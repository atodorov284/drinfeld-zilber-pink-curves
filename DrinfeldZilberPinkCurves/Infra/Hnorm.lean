module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkCurves.Infra.Stmts
public import DrinfeldZilberPinkLowDim.Proofs.Sec9RowsStable
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx
public import DrinfeldZilberPinkLowDim.Proofs.Sec5PosCurves
public import DrinfeldZilberPinkLowDim.Proofs.PointClosure
public import DrinfeldZilberPinkLowDim.Infra.ThetaFacts
public import DrinfeldZilberPinkLowDim.Infra.ThetaAlg
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Algind
public import DrinfeldZilberPinkLowDim.Proofs.Sec9Wiring
public import DrinfeldZilberPinkLowDim.Proofs.Sec5HahnA

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# `eq:hnorm`: rows over `E_{λ,∞}` acting on sequences of points (leaf D-LIMIT)

Manuscript: *The Zilber-Pink Conjecture for Curves in Products of Drinfeld Modules*, release v0.1.0,
Section 2.2, `eq:hnorm` (l. 147-151): `𝔥(b[y]) = lim_U ‖b‖_{y_i}^r / M_i`. The completed space is
not built (`IsZeroInCompl`, `RowEqU` encode `b[y] = 0`, `b[y] = [z]` through partial sums), and
`eq:hnorm` is used through its two halves, proved here:

* `rowEqU_criterion`: a sufficient condition for `b[y] = [z]` in terms of canonical heights of
  integral approximations of `T^m b` (used for `A_∞[y] = u` in `lem:limit`);
* `rowHt_tendsto_zero_of_isZero`: `b[y] = 0` implies `‖b‖_{y_i}^r = o(M_i)` along `U` (used in
  `lem:limit` and `prop:rigid`);
* `isZero_comb`: `\widehat{𝓜}` is a left module and `Θ` is multiplicative.
-/

universe v w

namespace ZilberPinkCurves.Hnorm

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec9Draft Filter
open scoped ENNReal Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

local notation "hS" => ZilberPink.Infra.FFHeight.stdHeight Fq Kb

section Defs

variable (G : ProdModule Fq Kb)

/-- A row over `E_λ` with entries in `B_λ = R_λ`. -/
def IsIntRow {lam : Fin G.cd.ℓ} (c : G.Idx lam → G.E lam) : Prop :=
  ∀ j, ((c j : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam)

/-- `T^m ∈ E_{λ,∞}`. -/
def Tpow (lam : Fin G.cd.ℓ) (m : ℕ) : Einf G lam := polyEinf G lam (Polynomial.X ^ m)

/-- `R_{y,λ} ⊗ E_λ`. -/
def relSpan (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) : Submodule (G.E lam) (G.Idx lam → Kb) :=
  Submodule.span (G.E lam) (torsRel G Kb lam y)

/-- A row over `E_λ` as a row over `E_{λ,∞}`. -/
def coeRow {lam : Fin G.cd.ℓ} (c : G.Idx lam → G.E lam) : G.Idx lam → Einf G lam :=
  fun j => coeE G (c j)

end Defs

section Main

variable (G : ProdModule Fq Kb)

/-- **Integral elements are differentials of endomorphisms** (maximal orders). -/
theorem mem_endDiffs_of_intE (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.E lam) (hc : c ∈ intE G lam) : ((c : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  hmax lam _ c.2 hc

/-- `-c` is the differential of an endomorphism if `c` is. -/
theorem endDiffs_neg (lam : Fin G.cd.ℓ) (c : Kb) (hc : c ∈ endDiffs (G.cd.ψ lam)) :
    -c ∈ endDiffs (G.cd.ψ lam) :=
  (HahnA.endoOf_neg' G lam hc).1

/-- `𝔥([z]) ≤ C` if `ĥ(z_i) ≤ C M_i` along `U` (`ĥ = h + O(1)` and `M_i → ∞`). -/
theorem hgtSeq_le_of_canHeight (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (ψ : DrinfeldData Fq Kb) (z : ℕ → Kb) (C : ℝ)
    (h : ∀ᶠ i in (U : Filter ℕ), ZilberPink.Infra.FFHeight.canHeight ψ (z i) ≤ C * M i) :
    hgtSeq (Fq := Fq) U M z ≤ ENNReal.ofReal C := by
  obtain ⟨C0, hC0⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeight_sub_stdHeight_le ψ
  unfold hgtSeq hgt uSeq
  rw [frakH_mk, seqHt]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ i in (U : Filter ℕ), (C0 : ℝ) ≤ ε * M i := by
    have hM := hU.2.2.eventually_ge_atTop (C0 / ε)
    have hM' : ∀ᶠ i in (U : Filter ℕ), C0 / ε ≤ M i := hU.1 (by rw [Nat.cofinite_eq_atTop]; exact hM)
    exact hM'.mono fun i hi => by
      have hε' : (0 : ℝ) < ε := hε
      rwa [div_le_iff₀ hε', mul_comm] at hi
  have hfin : ENNReal.ofReal (C + ε) ≤ ENNReal.ofReal C + ε := by
    refine ENNReal.ofReal_add_le.trans_eq ?_
    rw [ENNReal.ofReal_coe_nnreal]
  refine (Filter.limsup_le_of_le (by isBoundedDefault) ?_).trans hfin
  filter_upwards [h, hev] with i hi hiε
  refine ENNReal.ofReal_le_ofReal ?_
  have hMi := hU.2.1 i
  rw [div_le_iff₀ hMi, add_mul]
  have := (abs_le.1 (hC0 (z i))).1
  linarith

/-- `f_{c + c'} = f_c + f_{c'}` and `f_{T^m c} = ψ_{T^m} f_c` for integral rows. -/
theorem rowEvalB_add (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (c c' : G.Idx lam → Kb) (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam))
    (hc' : ∀ j, c' j ∈ endDiffs (G.cd.ψ lam)) (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (c + c') y = rowEvalB G G.cd.cls c y + rowEvalB G G.cd.cls c' y := by
  unfold rowEvalB
  rw [Sec5PolarProof.rowPolyB_add G G.cd.cls c c' hc hc', map_add]

theorem rowEvalB_poly (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (a : Polynomial Fq) (c : G.Idx lam → Kb) (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam))
    (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (fun j => polyToK a * c j) y = psiAct (G.cd.ψ lam) a (rowEvalB G G.cd.cls c y) :=
  rowEvalB_polySmul G lam a c hc y

/-- A row supported on the `G_Q`-coordinates only sees the `G_Q`-coordinates. -/
theorem rowEvalB_congr (lam : Fin G.cd.ℓ) (c : G.Idx lam → Kb)
    (hc : ∀ j, c j ∈ endDiffs (G.cd.ψ lam)) (y y' : Fin G.n → Kb)
    (h : ∀ j : G.Idx lam, c j ≠ 0 → y j.1 = y' j.1) :
    rowEvalB G G.cd.cls c y = rowEvalB G G.cd.cls c y' := by
  rw [rowEvalB_eq_sum G lam c hc, rowEvalB_eq_sum G lam c hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h0 : c j = 0
  · rw [h0, Sec5PosN1.endoOf_zero]; simp [evalAdd]
  · rw [h j h0]

/-- **Heights of rows against relations** (vanishing of `‖·‖_x` on relation rows and
`r`-subadditivity, [LD, Section 5.3]): for an integral row `Z` and `R ∈ R_{x,λ} ⊗ E_λ`,
`ĥ(f_Z(x)) ≤ ∑_j |Z_j - R_j|^r ĥ(x_j)`. Route: `d R` is integral with `f_{dR}(x)` torsion for some
`d ∈ A ∖ 0`; `ĥ(ψ_d f_Z(x)) = ĥ(f_{d(Z - R)}(x))`, and `ĥ(ψ_c z) = |c|^r ĥ(z)` for `c ∈ B_λ`. -/
theorem relation_height_bound (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (Z : G.Idx lam → G.E lam) (hZ : IsIntRow G Z) (R : G.Idx lam → G.E lam) (x : Fin G.n → Kb)
    (hR : (fun j => (R j : Kb)) ∈ relSpan G lam x) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (rowEvalB G G.cd.cls (fun j => (Z j : Kb)) x) ≤
      ∑ j, absE (G.E lam) ((Z j - R j : G.E lam) : Kb) ^ (G.cd.ψ lam).r *
        ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (x j.1) := by
  classical
  set ψ := G.cd.ψ lam with hψ
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel ψ (G.cd.ψ_s lam)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a, ha0, ha⟩ :=
    exists_integral_multiples (Polynomial Fq) (RatFunc Fq) (Finset.univ.image R)
  set α : G.E lam := algebraMap (Polynomial Fq) (G.E lam) a with hα
  have hαK : ((α : G.E lam) : Kb) = polyToK a := rfl
  have hEnd : ∀ x : G.E lam, x ∈ intE G lam → (x : Kb) ∈ endDiffs ψ := fun x hx =>
    hmax lam _ x.2 hx
  have hau : ∀ i, α * R i ∈ intE G lam := fun i =>
    (isIntegral_iff_elem _ _).mp (by
      rw [hα, ← Algebra.smul_def]
      exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have haZ : ∀ i, ((α * Z i : G.E lam) : Kb) ∈ endDiffs ψ := fun i => by
    rw [IntermediateField.coe_mul, hαK]; exact (endoOf_polySmul G lam a (hZ i)).1
  set d : G.Idx lam → G.E lam := fun i => α * R i - α * Z i with hd
  have hdend : ∀ i, ((d i : G.E lam) : Kb) ∈ endDiffs ψ := fun i => by
    rw [show ((d i : G.E lam) : Kb) = ((α * R i : G.E lam) : Kb) - ((α * Z i : G.E lam) : Kb)
      from rfl, sub_eq_add_neg]
    exact TwoIneqB.add_mem_endDiffs G lam (hEnd _ (hau i)) (endDiffs_neg G lam _ (haZ i))
  set X := rowEvalB G G.cd.cls (fun i => (Z i : Kb)) x with hX
  have hL3 : rowEvalB G G.cd.cls (fun i => ((α * Z i : G.E lam) : Kb)) x =
      ZilberPink.Infra.FFHeight.phiEval ψ a X := by
    have e : (fun i => ((α * Z i : G.E lam) : Kb)) = fun i => polyToK a * (Z i : Kb) := by
      funext i; rw [IntermediateField.coe_mul, hαK]
    rw [e]; exact rowEvalB_polySmul G lam a _ hZ x
  have hadd : rowEvalB G G.cd.cls (fun i => ((α * R i : G.E lam) : Kb)) x =
      rowEvalB G G.cd.cls (fun i => ((α * Z i : G.E lam) : Kb)) x +
        rowEvalB G G.cd.cls (fun i => ((d i : G.E lam) : Kb)) x := by
    have e : (fun i => ((α * R i : G.E lam) : Kb)) =
        (fun i => ((α * Z i : G.E lam) : Kb)) + fun i => ((d i : G.E lam) : Kb) := by
      ext i; simp [hd]
    rw [e]; exact rowEvalB_add G hG hmax lam _ _ haZ hdend x
  obtain ⟨b, hb0, hbt⟩ := torsion_of_mem_span G hmax lam x
    (fun i => ((α * R i : G.E lam) : Kb)) (fun i => hEnd _ (hau i)) (by
      have : (fun i => ((α * R i : G.E lam) : Kb)) = α • fun i => (R i : Kb) := by
        ext i; simp [Algebra.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ hR)
  have ht0 := canHeight_eq_zero_of_torsion G lam hb0 hbt
  set t := rowEvalB G G.cd.cls (fun i => ((α * R i : G.E lam) : Kb)) x with ht
  set Y := rowEvalB G G.cd.cls (fun i => ((d i : G.E lam) : Kb)) x with hY
  have hphi : ZilberPink.Infra.FFHeight.phiEval ψ a X = t - Y := by
    rw [← hL3, hadd]; ring
  have hqa : absE (G.E lam) (α : Kb) = (Fintype.card Fq : ℝ) ^ a.natDegree := by
    have hne : algebraMap (Polynomial Fq) (RatFunc Fq) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr ha0
    change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) = _
    rw [absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, zpow_natCast]
  have hdabs : ∀ i, absE (G.E lam) (d i : Kb) =
      (Fintype.card Fq : ℝ) ^ a.natDegree * absE (G.E lam) ((Z i - R i : G.E lam) : Kb) := by
    intro i
    have e : d i = α * -(Z i - R i) := by simp only [hd]; ring
    rw [e]
    change absEAbv G lam (α * -(Z i - R i)) = _
    rw [map_mul, AbsoluteValue.map_neg]
    change absE (G.E lam) (α : Kb) * absE (G.E lam) ((Z i - R i : G.E lam) : Kb) = _
    rw [hqa]
  have hYb : ZilberPink.Infra.FFHeight.canHeight ψ Y ≤
      (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) *
        ∑ j, absE (G.E lam) ((Z j - R j : G.E lam) : Kb) ^ ψ.r *
          ZilberPink.Infra.FFHeight.canHeight ψ (x j.1) := by
    rw [hY, rowEvalB_eq_sum G lam _ hdend]
    refine (ZilberPink.Infra.FFHeight.canHeight_sum_le ψ _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hspec := Sec5PolarProof.endoOf_spec G lam (hdend j)
    refine (canHeight_evalAdd_endo_le G lam hspec.1 (x j.1)).trans (le_of_eq ?_)
    rw [hspec.2, hdabs, mul_pow, ← pow_mul, mul_comm a.natDegree ψ.r, mul_assoc]
  have hq0 : (0 : ℝ) < (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) := by
    have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
    positivity
  have key : (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) *
      ZilberPink.Infra.FFHeight.canHeight ψ X ≤
      (Fintype.card Fq : ℝ) ^ (ψ.r * a.natDegree) *
        ∑ j, absE (G.E lam) ((Z j - R j : G.E lam) : Kb) ^ ψ.r *
          ZilberPink.Infra.FFHeight.canHeight ψ (x j.1) := by
    rw [← ZilberPink.Infra.FFHeight.canHeight_phi ψ ha0 X, hphi]
    refine (ZilberPink.Infra.FFHeight.canHeight_sub_le ψ t Y).trans ?_
    rw [ht0, zero_add]
    exact hYb
  exact le_of_mul_le_mul_left key hq0


theorem coeE_mul' {lam : Fin G.cd.ℓ} (x y : G.E lam) : coeE G (x * y) = coeE G x * coeE G y :=
  AbsoluteValue.Completion.coe_mul (WithAbs.toAbs _ x) (WithAbs.toAbs _ y)

theorem coeE_add' {lam : Fin G.cd.ℓ} (x y : G.E lam) : coeE G (x + y) = coeE G x + coeE G y :=
  AbsoluteValue.Completion.coe_add (WithAbs.toAbs _ x) (WithAbs.toAbs _ y)

/-- `T^m` as an element of `E_λ`. -/
def tE (lam : Fin G.cd.ℓ) (m : ℕ) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ m))

theorem tE_coe (lam : Fin G.cd.ℓ) (m : ℕ) :
    ((tE G lam m : G.E lam) : Kb) = polyToK (Fq := Fq) (Kb := Kb) (Polynomial.X ^ m) :=
  rfl

theorem Tpow_eq (lam : Fin G.cd.ℓ) (m : ℕ) : Tpow G lam m = coeE G (tE G lam m) := rfl

theorem absE_tE (lam : Fin G.cd.ℓ) (m : ℕ) :
    absE (G.E lam) ((tE G lam m : G.E lam) : Kb) = (Fintype.card Fq : ℝ) ^ m := by
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hne : algebraMap (Polynomial Fq) (RatFunc Fq) (Polynomial.X ^ m) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr
      (pow_ne_zero _ Polynomial.X_ne_zero)
  change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) = _
  rw [absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow,
    zpow_natCast]

theorem norm_Tpow (lam : Fin G.cd.ℓ) (m : ℕ) : ‖Tpow G lam m‖ = (Fintype.card Fq : ℝ) ^ m := by
  rw [Tpow_eq, norm_coeE, absE_tE]

theorem sum_block_le_hhat (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) :
    ∑ j : G.Idx lam, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (y j.1) ≤ hhat G y := by
  classical
  unfold hhat ZilberPink.Infra.FFHeight.canHeightProd
  have e : ∀ j : G.Idx lam, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (y j.1) =
      ZilberPink.Infra.FFHeight.canHeight (G.φ j.1) (y j.1) := fun j => by rw [hG.2 j.1, j.2]
  rw [Finset.sum_congr rfl fun j _ => e j]
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => G.cd.cls j = lam)
    (p := fun j => G.cd.cls j = lam) (by simp)
    (fun j => ZilberPink.Infra.FFHeight.canHeight (G.φ j) (y j))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun j _ _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _

theorem canHeight_rowEvalB_le_sum (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (Z : G.Idx lam → G.E lam) (hZ : IsIntRow G Z) (y : Fin G.n → Kb) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (rowEvalB G G.cd.cls (fun j => (Z j : Kb)) y) ≤
      ∑ j, absE (G.E lam) (Z j : Kb) ^ (G.cd.ψ lam).r *
        ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (y j.1) := by
  have h := relation_height_bound G hG hmax lam Z hZ 0 y (by
      have : (fun j => ((0 : G.Idx lam → G.E lam) j : Kb)) = 0 := by ext; simp
      rw [this]; exact (relSpan G lam y).zero_mem)
  simpa using h


/-! ### The row heights `‖c‖_y^r` over `E_λ` and `E_{λ,∞}` ([LD, Section 5.3]) -/

/-- A common clearing denominator of a row over `E_λ`. -/
theorem exists_row_clear (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (c : G.Idx lam → G.E lam) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ ∀ j, polyToK a * (c j : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  letI := polyAlg (G.E lam)
  haveI : IsScalarTower (Polynomial Fq) (RatFunc Fq) (G.E lam) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a, ha0, ha⟩ :=
    exists_integral_multiples (Polynomial Fq) (RatFunc Fq) (Finset.univ.image c)
  refine ⟨a, ha0, fun j => ?_⟩
  have hint : algebraMap (Polynomial Fq) (G.E lam) a * c j ∈ intE G lam :=
    (isIntegral_iff_elem _ _).mp (by
      rw [← Algebra.smul_def]
      exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  exact hmax lam _ (algebraMap (Polynomial Fq) (G.E lam) a * c j).2 hint

theorem clearDen_spec (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (c : G.Idx lam → G.E lam) :
    clearDen G lam c ≠ 0 ∧ ∀ j, polyToK (clearDen G lam c) * (c j : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  Classical.epsilon_spec (p := fun a : Polynomial Fq =>
    a ≠ 0 ∧ ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) (exists_row_clear G hmax c)

theorem absApow_pos (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : 0 < absApow G lam a := by
  unfold absApow
  have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  positivity

theorem canHeight_psiAct (lam : Fin G.cd.ℓ) {a : Polynomial Fq} (ha : a ≠ 0) (z : Kb) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (psiAct (G.cd.ψ lam) a z) =
      absApow G lam a * ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) z :=
  ZilberPink.Infra.FFHeight.canHeight_phi (G.cd.ψ lam) ha z

/-- **Independence of the clearing denominator.** -/
theorem rowHtE_eq (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.Idx lam → G.E lam) (a : Polynomial Fq) (ha0 : a ≠ 0)
    (ha : ∀ j, polyToK a * (c j : Kb) ∈ endDiffs (G.cd.ψ lam)) (y : Fin G.n → Kb) :
    rowHtE G lam c y = ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
      (rowEvalB G G.cd.cls (fun j => polyToK a * (c j : Kb)) y) / absApow G lam a := by
  obtain ⟨hd0, hd⟩ := clearDen_spec G hmax c
  set d := clearDen G lam c
  unfold rowHtE
  change ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
      (rowEvalB G G.cd.cls (fun j => polyToK d * (c j : Kb)) y) / absApow G lam d = _
  have key : psiAct (G.cd.ψ lam) a (rowEvalB G G.cd.cls (fun j => polyToK d * (c j : Kb)) y) =
      psiAct (G.cd.ψ lam) d (rowEvalB G G.cd.cls (fun j => polyToK a * (c j : Kb)) y) := by
    rw [← rowEvalB_poly G hG hmax lam a _ hd, ← rowEvalB_poly G hG hmax lam d _ ha]
    congr 1; funext j; ring
  have h := congrArg (ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)) key
  rw [canHeight_psiAct G lam ha0, canHeight_psiAct G lam hd0] at h
  have h1 := absApow_pos G lam a
  have h2 := absApow_pos G lam d
  rw [div_eq_div_iff h2.ne' h1.ne']
  linarith

theorem rowHtE_int (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.Idx lam → G.E lam) (hc : IsIntRow G c) (y : Fin G.n → Kb) :
    rowHtE G lam c y = ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
      (rowEvalB G G.cd.cls (fun j => (c j : Kb)) y) := by
  rw [rowHtE_eq G hG hmax c 1 one_ne_zero (fun j => by rw [map_one, one_mul]; exact hc j)]
  simp [absApow]

theorem rowHtE_nonneg (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    0 ≤ rowHtE G lam c y :=
  div_nonneg (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) (absApow_pos G lam _).le

theorem rowHtE_add_le (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c c' : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    rowHtE G lam (c + c') y ≤ rowHtE G lam c y + rowHtE G lam c' y := by
  obtain ⟨a, ha0, ha⟩ := exists_row_clear G hmax c
  obtain ⟨a', ha0', ha'⟩ := exists_row_clear G hmax c'
  have hb : ∀ j, polyToK (a * a') * (c j : Kb) ∈ endDiffs (G.cd.ψ lam) := fun j => by
    rw [map_mul, mul_comm (polyToK a), mul_assoc]
    exact (endoOf_polySmul G lam a' (ha j)).1
  have hb' : ∀ j, polyToK (a * a') * (c' j : Kb) ∈ endDiffs (G.cd.ψ lam) := fun j => by
    rw [map_mul, mul_assoc]
    exact (endoOf_polySmul G lam a (ha' j)).1
  have hbs : ∀ j, polyToK (a * a') * (((c + c') j : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) :=
    fun j => by
      rw [Pi.add_apply, IntermediateField.coe_add, mul_add]
      exact TwoIneqB.add_mem_endDiffs G lam (hb j) (hb' j)
  have h0 : a * a' ≠ 0 := mul_ne_zero ha0 ha0'
  rw [rowHtE_eq G hG hmax _ _ h0 hbs, rowHtE_eq G hG hmax _ _ h0 hb, rowHtE_eq G hG hmax _ _ h0 hb',
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (absApow_pos G lam _).le
  have e : (fun j => polyToK (a * a') * (((c + c') j : G.E lam) : Kb)) =
      (fun j => polyToK (a * a') * (c j : Kb)) + fun j => polyToK (a * a') * (c' j : Kb) := by
    funext j; simp [mul_add]
  rw [e, rowEvalB_add G hG hmax lam _ _ hb hb']
  exact ZilberPink.Infra.FFHeight.canHeight_add_le _ _ _

theorem rowHtE_le (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    rowHtE G lam c y ≤ rowNorm G (coeRow G c) ^ (G.cd.ψ lam).r * hhat G y := by
  obtain ⟨a, ha0, ha⟩ := exists_row_clear G hmax c
  rw [rowHtE_eq G hG hmax c a ha0 ha, div_le_iff₀ (absApow_pos G lam a)]
  set Z : G.Idx lam → G.E lam := fun j => algebraMap (RatFunc Fq) (G.E lam)
    (algebraMap (Polynomial Fq) (RatFunc Fq) a) * c j with hZ
  have hZc : (fun j => ((Z j : G.E lam) : Kb)) = fun j => polyToK a * (c j : Kb) := rfl
  have h := canHeight_rowEvalB_le_sum G hG hmax lam Z (fun j => ha j) y
  rw [hZc] at h
  refine h.trans ?_
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  have hqa : absE (G.E lam) (polyToK a) = (Fintype.card Fq : ℝ) ^ a.natDegree := by
    have hne : algebraMap (Polynomial Fq) (RatFunc Fq) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr ha0
    change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) = _
    rw [absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, zpow_natCast]
  have hterm : ∀ j : G.Idx lam, absE (G.E lam) ((Z j : G.E lam) : Kb) ^ (G.cd.ψ lam).r *
      ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (y j.1) ≤
      absApow G lam a * (rowNorm G (coeRow G c) ^ (G.cd.ψ lam).r *
        ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (y j.1)) := by
    intro j
    have e1 : absE (G.E lam) ((Z j : G.E lam) : Kb) =
        absE (G.E lam) (polyToK a) * absE (G.E lam) (c j : Kb) := by
      change absEAbv G lam (_ * c j) = _
      rw [map_mul]; rfl
    have hcj : absE (G.E lam) (c j : Kb) ≤ rowNorm G (coeRow G c) := by
      rw [← norm_coeE]
      exact le_ciSup (f := fun j => ‖coeRow G c j‖) (Set.finite_range _).bddAbove j
    rw [e1, hqa, mul_pow, ← pow_mul, absApow, mul_comm a.natDegree, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (absE_nonneg _ _) hcj _)
      (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)) (by positivity)
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_comm (absApow G lam a)]
  refine mul_le_mul_of_nonneg_right ?_ (absApow_pos G lam a).le
  exact mul_le_mul_of_nonneg_left (sum_block_le_hhat G hG lam y)
    (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _)

theorem coeRow_sub {lam : Fin G.cd.ℓ} (c c' : G.Idx lam → G.E lam) :
    coeRow G (c - c') = coeRow G c - coeRow G c' := by
  funext j; exact (coeE_sub G (c j) (c' j)).symm

theorem rowHtE_le_add (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (c c' : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    rowHtE G lam c y ≤ rowHtE G lam c' y +
      rowNorm G (coeRow G c - coeRow G c') ^ (G.cd.ψ lam).r * hhat G y := by
  have h := rowHtE_add_le G hG hmax c' (c - c') y
  rw [add_sub_cancel] at h
  have h2 := rowHtE_le G hG hmax (c - c') y
  rw [coeRow_sub] at h2
  linarith

theorem rowHtE_tE (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (m : ℕ) (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    rowHtE G lam (fun j => tE G lam m * c j) y =
      absApow G lam (Polynomial.X ^ m) * rowHtE G lam c y := by
  obtain ⟨a, ha0, ha⟩ := exists_row_clear G hmax c
  have hb : ∀ j, polyToK a * (((tE G lam m * c j : G.E lam)) : Kb) ∈ endDiffs (G.cd.ψ lam) :=
    fun j => by
      rw [IntermediateField.coe_mul, tE_coe, mul_left_comm]
      exact (endoOf_polySmul G lam _ (ha j)).1
  rw [rowHtE_eq G hG hmax _ a ha0 hb, rowHtE_eq G hG hmax c a ha0 ha, mul_div_assoc']
  congr 1
  rw [← canHeight_psiAct G lam (pow_ne_zero m Polynomial.X_ne_zero),
    ← rowEvalB_poly G hG hmax lam _ _ ha]
  congr 2; funext j
  rw [IntermediateField.coe_mul, tE_coe]; ring

/-- **`‖b‖_y^r` over `E_{λ,∞}` is the limit of `‖c‖_y^r` along `c → b`** (uniform continuity,
`|‖c‖^r - ‖c'‖^r| ≤ |c - c'|^r ĥ(y)`). -/
theorem coeRow_comap_neBot {lam : Fin G.cd.ℓ} (b : G.Idx lam → Einf G lam) :
    (Filter.comap (coeRow G) (𝓝 b)).NeBot :=
  Filter.comap_neBot fun t ht => by
    obtain ⟨_, htt, ⟨a, rfl⟩⟩ :=
      mem_closure_iff_nhds.1 (Sec5PosCurves.denseRange_coeRow G lam b) t ht
    exact ⟨a, htt⟩

theorem rowHtInf_tendsto (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (b : G.Idx lam → Einf G lam) (y : Fin G.n → Kb) :
    Tendsto (fun c => rowHtE G lam c y) (Filter.comap (coeRow G) (𝓝 b))
      (𝓝 (rowHtInf G lam b y)) := by
  haveI : (Filter.comap (coeRow G) (𝓝 b)).NeBot :=
    coeRow_comap_neBot G b
  have hC : Cauchy (Filter.map (fun c => rowHtE G lam c y) (Filter.comap (coeRow G) (𝓝 b))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set r := (G.cd.ψ lam).r
    have hH : 0 ≤ hhat G y := ZilberPink.Infra.FFHeight.canHeightProd_nonneg G.φ y
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, (2 * δ) ^ r * hhat G y < ε := by
      set t0 : ℝ := min 1 (ε / (2 * (hhat G y + 1))) with ht0
      have hp2 : 0 < 2 * (hhat G y + 1) := by linarith
      have ht0p : 0 < t0 := lt_min one_pos (div_pos hε hp2)
      refine ⟨t0 / 2, half_pos ht0p, ?_⟩
      rw [show 2 * (t0 / 2) = t0 by ring]
      have h1 : t0 ^ r ≤ t0 := pow_le_of_le_one ht0p.le (min_le_left _ _) (G.cd.ψ lam).r_pos.ne'
      have h2 : t0 ≤ ε / (2 * (hhat G y + 1)) := min_le_right _ _
      have h3 : t0 ^ r * hhat G y ≤ ε / (2 * (hhat G y + 1)) * hhat G y :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hH
      have h4 : ε / (2 * (hhat G y + 1)) * hhat G y < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hp2]; nlinarith
      linarith
    refine ⟨(fun c => rowHtE G lam c y) '' (coeRow G ⁻¹' Metric.ball b δ),
      Filter.image_mem_map (Filter.preimage_mem_comap (Metric.ball_mem_nhds b hδ)), ?_⟩
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    have hn : rowNorm G (coeRow G c - coeRow G c') ≤ 2 * δ := by
      rw [Sec5PosCurves.rowNorm_eq_norm]
      have h1 : ‖coeRow G c - b‖ < δ := by rw [← dist_eq_norm]; exact hc
      have h2 : ‖coeRow G c' - b‖ < δ := by rw [← dist_eq_norm]; exact hc'
      calc ‖coeRow G c - coeRow G c'‖ = ‖(coeRow G c - b) - (coeRow G c' - b)‖ := by abel_nf
        _ ≤ ‖coeRow G c - b‖ + ‖coeRow G c' - b‖ := norm_sub_le _ _
        _ ≤ 2 * δ := by linarith
    have hn' : rowNorm G (coeRow G c' - coeRow G c) ≤ 2 * δ := by
      rw [← neg_sub, Sec5PosCurves.rowNorm_eq_norm, norm_neg, ← Sec5PosCurves.rowNorm_eq_norm]
      exact hn
    have hr0 : 0 ≤ rowNorm G (coeRow G c - coeRow G c') :=
      Real.iSup_nonneg fun _ => norm_nonneg _
    have hr0' : 0 ≤ rowNorm G (coeRow G c' - coeRow G c) :=
      Real.iSup_nonneg fun _ => norm_nonneg _
    have e1 := rowHtE_le_add G hG hmax c c' y
    have e2 := rowHtE_le_add G hG hmax c' c y
    have p1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hn r) hH
    have p2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0' hn' r) hH
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨L, hL⟩ := cauchy_iff_exists_le_nhds.1 hC
  have hlim : rowHtInf G lam b y = L := by
    unfold rowHtInf
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨L, hL⟩) hL
  rw [hlim]; exact hL

theorem rowHtInf_nonneg (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (b : G.Idx lam → Einf G lam) (y : Fin G.n → Kb) : 0 ≤ rowHtInf G lam b y := by
  haveI : (Filter.comap (coeRow G) (𝓝 b)).NeBot :=
    coeRow_comap_neBot G b
  exact ge_of_tendsto (rowHtInf_tendsto G hG hmax b y)
    (Filter.Eventually.of_forall fun c => rowHtE_nonneg G lam c y)

/-- `‖b‖_y^r ≤ ‖c‖_y^r + |b - c|^r ĥ(y)` for `b` over `E_{λ,∞}` and `c` over `E_λ`. -/
theorem rowHtInf_le (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (b : G.Idx lam → Einf G lam) (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    rowHtInf G lam b y ≤ rowHtE G lam c y + ‖b - coeRow G c‖ ^ (G.cd.ψ lam).r * hhat G y := by
  haveI : (Filter.comap (coeRow G) (𝓝 b)).NeBot :=
    coeRow_comap_neBot G b
  have hg : Tendsto (fun c' => rowHtE G lam c y +
      ‖coeRow G c' - coeRow G c‖ ^ (G.cd.ψ lam).r * hhat G y)
      (Filter.comap (coeRow G) (𝓝 b))
      (𝓝 (rowHtE G lam c y + ‖b - coeRow G c‖ ^ (G.cd.ψ lam).r * hhat G y)) := by
    have hc : Continuous fun v : G.Idx lam → Einf G lam =>
        rowHtE G lam c y + ‖v - coeRow G c‖ ^ (G.cd.ψ lam).r * hhat G y := by fun_prop
    exact (hc.tendsto b).comp tendsto_comap
  refine le_of_tendsto_of_tendsto (rowHtInf_tendsto G hG hmax b y) hg
    (Filter.Eventually.of_forall fun c' => ?_)
  have := rowHtE_le_add G hG hmax c' c y
  rwa [Sec5PosCurves.rowNorm_eq_norm] at this

variable (p : ℕ) [Fact p.Prime] [CharP Kb p] [PerfectRing Kb p] (w : ℕ)

/-! ### `Θ` in `𝕃` -/

section Theta

variable (U : Ultrafilter ℕ)

theorem w_pos (hq : Fintype.card Fq = p ^ w) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with h | h
  · exfalso; rw [h, pow_zero] at hq
    exact (Fintype.one_lt_card (α := Fq)).ne' hq
  · exact h

theorem skewOf_add' {f g : ℤ → Kb}
    (hf : BddAbove (Function.support f)) (hg : BddAbove (Function.support g)) :
    skewOf (s := qFrob p w) (f + g) = skewOf f + skewOf g := by
  have : f + g = (skewOf (s := qFrob p w) f + skewOf g).coeff := by
    rw [SkewLaurent.coeff_add, skewOf_coeff p hf, skewOf_coeff p hg]
  rw [this, skewOf_coeff_self]

theorem embedL_add (hw : 0 < w) (f f' : Lk (Kb := Kb) p w) :
    embedL p w (Kst (Kb := Kb) U) (f + f') =
      embedL p w (Kst (Kb := Kb) U) f + embedL p w (Kst (Kb := Kb) U) f' := by
  ext n
  rw [SkewLaurent.coeff_add, Pi.add_apply, Sec9RowsStable.embedL_coeff p w U hw,
    Sec9RowsStable.embedL_coeff p w U hw, Sec9RowsStable.embedL_coeff p w U hw]
  split_ifs <;> simp

theorem thetaL_add (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (x y : Einf G lam) :
    thetaL p w U G (x + y) = thetaL p w U G x + thetaL p w U G y := by
  have h := ThetaFacts.thetaCoeff_sub G hG hmax (x + y) y
  rw [add_sub_cancel_right] at h
  have h' : thetaCoeff G (x + y) = thetaCoeff G x + thetaCoeff G y := by rw [h]; ring
  unfold thetaL
  rw [h', skewOf_add' p w (ThetaFacts.thetaCoeff_bddAbove G hG hmax x)
    (ThetaFacts.thetaCoeff_bddAbove G hG hmax y), embedL_add p w U (w_pos p w hq)]

theorem thetaL_mul_endo (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (b : G.E lam)
    (hb : (b : Kb) ∈ endDiffs (G.cd.ψ lam)) (x : Einf G lam) :
    thetaL p w U G (coeE G b * x) =
      embedL p w (Kst (Kb := Kb) U) (addSkew p w (endoOf G lam (b : Kb))) * thetaL p w U G x := by
  unfold thetaL addSkew
  rw [ThetaFacts.thetaCoeff_mul_endo G hG hmax b hb x,
    ThetaAlg.skewOf_twMul p hq (twOfAdd_bdd (ThetaAlg.endo_bdd G hb))
      (ThetaFacts.thetaCoeff_bddAbove G hG hmax x),
    Sec9RowsStable.embedL_mul p w U (w_pos p w hq)]

theorem Ea_one (hq : Fintype.card Fq = p ^ w) (lam : Fin G.cd.ℓ) :
    ThetaAlg.Ea G p w lam 1 = 1 := by
  have h1 : (1 : Kb) ∈ endDiffs (G.cd.ψ lam) := PointClosureProof.one_mem_endDiffs lam
  have hm := ThetaAlg.Ea_mul G p hq h1 h1
  rw [mul_one] at hm
  have hne : ThetaAlg.Ea G p w lam 1 ≠ 0 := by
    have := ThetaAlg.Ea_polyToK_ne_zero G p (w := w) lam (one_ne_zero : (1 : Polynomial Fq) ≠ 0)
    rwa [map_one] at this
  exact (mul_left_cancel₀ hne (hm.symm.trans (mul_one _).symm))

theorem thetaL_coeE_int (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (c : G.E lam)
    (hc : (c : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    thetaL p w U G (coeE G c) = embedL p w (Kst (Kb := Kb) U) (addSkew p w (endoOf G lam (c : Kb))) := by
  have h := ThetaAlg.thetaE_eq G p hq hmax c (one_ne_zero : (1 : Polynomial Fq) ≠ 0)
    (by rw [map_one, one_mul]; exact hc)
  rw [map_one, one_mul, Ea_one G p w hq, inv_one, one_mul, ThetaAlg.Ea_coeff G p hc] at h
  unfold thetaL addSkew
  rw [ThetaFacts.thetaCoeff_coeE G hG hmax, h]

theorem sum_rowLL_eq {lam : Fin G.cd.ℓ} (F : Fin G.n → LL p U (Kb := Kb) → Kst (Kb := Kb) U → Kst (Kb := Kb) U)
    (hF : ∀ j z, F j 0 z = 0) (b : G.Idx lam → Einf G lam) (y : Fin G.n → Kst (Kb := Kb) U) :
    ∑ j, F j (rowLL p w U G b j) (y j) =
      ∑ j : G.Idx lam, F j.1 (thetaL p w U G (b j)) (y j.1) := by
  classical
  unfold rowLL
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => G.cd.cls j = lam)]
  have h2 : ∑ j : {j // ¬ G.cd.cls j = lam}, F j.1 (if hj : G.cd.cls j.1 = lam then
      thetaL p w U G (b ⟨j.1, hj⟩) else 0) (y j.1) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [dif_neg j.2, hF]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos j.2]

/-- **Partial sums of an integral row**: `Θ(c)[y] = [f_c(y)]` for large `N`. -/
theorem trunc_int (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (c : G.Idx lam → G.E lam) (hc : IsIntRow G c) (y : ℕ → Fin G.n → Kb) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∑ j, truncApply (rowLL p w U G (coeRow G c) j) N (uPt U G y j) =
      uSeq U (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i)) := by
  classical
  choose Nj hNj using fun j : G.Idx lam => ThetaAlg.endo_bdd G (hc j)
  refine ⟨w * ∑ j, Nj j, fun N hN => ?_⟩
  rw [sum_rowLL_eq G p w U (fun _ R z => truncApply R N z) (fun _ z => by simp [truncApply])]
  have hterm : ∀ j : G.Idx lam, truncApply (thetaL p w U G (coeRow G c j)) N (uPt U G y j.1) =
      uSeq U (fun i => evalAdd (Fintype.card Fq) (endoOf G lam (c j : Kb)) (y i j.1)) := by
    intro j
    rw [coeRow, thetaL_coeE_int G p w U hq hG hmax _ (hc j),
      Sec9Algind.truncApply_embedL_addSkew p w U (w_pos p w hq) _ (Nj j) (hNj j) N
        (le_trans (Nat.mul_le_mul_left w (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j))) hN), ← hq]
    exact Sec9Wiring.evalAdd_mk U (hNj j) _
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  unfold uSeq
  rw [← map_sum]
  congr 1; funext i
  rw [Finset.sum_apply, rowEvalB_eq_sum G lam _ hc]

/-- **Lipschitz bound** for a single series `Θ(x)` with `|x| ≤ ρ`: its coefficients vanish above
`τ_0`-degree `w k_0` (`ρ^r < q^{k_0}`), so `𝔥(∑_{|k| ≤ N} Θ(x)_k τ_0^k z) ≤ p^{w k_0 + 1} 𝔥(z)`. -/
theorem frakH_trunc_theta_le (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (M : ℕ → ℝ) (hU : UltraSetting U M) {lam : Fin G.cd.ℓ} (ρ : ℝ)
    (k₀ : ℕ) (hk₀ : ρ ^ (G.cd.ψ lam).r < (Fintype.card Fq : ℝ) ^ k₀)
    (x : Einf G lam) (hx : ‖x‖ ≤ ρ) (z : Kst (Kb := Kb) U) (N : ℕ) :
    frakH hS M U (truncApply (thetaL p w U G x) N z) ≤
      (p : ℝ≥0∞) ^ ((w * k₀ + 1 : ℕ) : ℤ) * frakH hS M U z := by
  classical
  have hw := w_pos p w hq
  have hcoef : ∀ n : ℤ, (w * k₀ : ℤ) < n → (thetaL p w U G x).coeff n = 0 := by
    intro n hn
    unfold thetaL
    rw [Sec9RowsStable.embedL_coeff p w U hw]
    split_ifs with hd
    · obtain ⟨m, rfl⟩ := hd
      have hwz : (0 : ℤ) < w := by exact_mod_cast hw
      rw [Int.mul_ediv_cancel_left _ hwz.ne', skewOf_coeff p (ThetaFacts.thetaCoeff_bddAbove G hG hmax x)]
      have hm : (k₀ : ℤ) < m := by
        by_contra h; push Not at h
        exact absurd hn (not_lt.2 (mul_le_mul_of_nonneg_left h hwz.le))
      rw [ThetaFacts.thetaCoeff_eq_zero_of_lt G hG hmax x m ?_, map_zero]
      have hq1 : (1 : ℝ) ≤ Fintype.card Fq := Nat.one_le_cast.2 Fintype.card_pos
      calc ‖x‖ ^ (G.cd.ψ lam).r ≤ ρ ^ (G.cd.ψ lam).r :=
            pow_le_pow_left₀ (norm_nonneg _) hx _
        _ < (Fintype.card Fq : ℝ) ^ k₀ := hk₀
        _ = (Fintype.card Fq : ℝ) ^ (k₀ : ℤ) := (zpow_natCast _ _).symm
        _ ≤ (Fintype.card Fq : ℝ) ^ m := zpow_le_zpow_right₀ hq1 hm.le
    · rfl
  have hF0 : ∀ n, (thetaL p w U G x).coeff n ∈ F0 hS M U :=
    (Sec9RowsStable.mem_L0 p U M hU _).1 (Sec9RowsStable.embedL_mem_L0 p w U M hU _)
  unfold truncApply
  refine (Sec9RowsStable.frakH_sum_le U M hU _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) N,
      frakH hS M U ((thetaL p w U G x).coeff n *
        (((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _)) ^ n) z) ≤
      (if n ≤ (w * k₀ : ℤ) then (p : ℝ≥0∞) ^ n * frakH hS M U z else 0) := by
    intro n _
    split_ifs with hn
    · exact Sec9RowsStable.frakH_term_le p U M hU _ _ (hF0 n) n
    · rw [hcoef n (by omega), zero_mul, Sec9Proofs.frakH_zero (Fq := Fq) U M]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter]
  calc ∑ n ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun n => n ≤ (w * k₀ : ℤ)),
        (p : ℝ≥0∞) ^ n * frakH hS M U z
      ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) ((w * k₀ + 1 : ℕ) - 1 : ℤ), (p : ℝ≥0∞) ^ n * frakH hS M U z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => zero_le
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; push_cast; omega
    _ = (∑ n ∈ Finset.Icc (-(N : ℤ)) ((w * k₀ + 1 : ℕ) - 1 : ℤ), (p : ℝ≥0∞) ^ n) *
          frakH hS M U z := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_left (Sec9RowsStable.geom_Icc_le p _ _) _

theorem rowHtInf_tE (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (m : ℕ) (b : G.Idx lam → Einf G lam) (y : Fin G.n → Kb) :
    rowHtInf G lam (fun j => Tpow G lam m * b j) y =
      absApow G lam (Polynomial.X ^ m) * rowHtInf G lam b y := by
  haveI := coeRow_comap_neBot G b
  set g : (G.Idx lam → G.E lam) → (G.Idx lam → G.E lam) := fun c j => tE G lam m * c j
  have hcg : ∀ c, coeRow G (g c) = fun j => Tpow G lam m * coeRow G c j := fun c => by
    funext j; simp only [g, coeRow, coeE_mul', Tpow_eq]
  have hg : Tendsto g (Filter.comap (coeRow G) (𝓝 b))
      (Filter.comap (coeRow G) (𝓝 (fun j => Tpow G lam m * b j))) := by
    rw [Filter.tendsto_comap_iff]
    have hc : Continuous fun v : G.Idx lam → Einf G lam => fun j => Tpow G lam m * v j := by
      fun_prop
    have := (hc.tendsto b).comp (tendsto_comap (f := coeRow G) (x := 𝓝 b))
    refine this.congr fun c => ?_
    simp only [Function.comp, hcg]
  have h1 := (rowHtInf_tendsto G hG hmax (fun j => Tpow G lam m * b j) y).comp hg
  have h2 : Tendsto (fun c => rowHtE G lam (g c) y) (Filter.comap (coeRow G) (𝓝 b))
      (𝓝 (absApow G lam (Polynomial.X ^ m) * rowHtInf G lam b y)) := by
    simp only [g, rowHtE_tE G hG hmax]
    exact (rowHtInf_tendsto G hG hmax b y).const_mul _
  exact tendsto_nhds_unique h1 h2

theorem canHeight_le_of_hgtSeq (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (ψ : DrinfeldData Fq Kb) (z : ℕ → Kb) (K : ℝ) (hK : 0 ≤ K)
    (h : hgtSeq (Fq := Fq) U M z ≤ ENNReal.ofReal K) :
    ∀ᶠ i in (U : Filter ℕ), ZilberPink.Infra.FFHeight.canHeight ψ (z i) ≤ (K + 1) * M i := by
  obtain ⟨C0, hC0⟩ := ZilberPink.Infra.FFHeight.exists_abs_canHeight_sub_stdHeight_le ψ
  unfold hgtSeq hgt uSeq at h
  rw [frakH_mk, seqHt] at h
  have hlt : limsup (fun n => ENNReal.ofReal (hS (z n) / M n)) (U : Filter ℕ) <
      ENNReal.ofReal (K + 1 / 2) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  have hev := Filter.eventually_lt_of_limsup_lt hlt
  have hM : ∀ᶠ i in (U : Filter ℕ), 2 * C0 ≤ M i :=
    hU.1 (by rw [Nat.cofinite_eq_atTop]; exact hU.2.2.eventually_ge_atTop _)
  filter_upwards [hev, hM] with i hi hMi
  have hMi0 := hU.2.1 i
  rw [ENNReal.ofReal_lt_ofReal_iff (by linarith), div_lt_iff₀ hMi0] at hi
  have := (abs_le.1 (hC0 (z i))).2
  nlinarith

theorem hgt_uPt_le (hG : IsNormalized G) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (y : ℕ → Fin G.n → Kb) (H : ℝ) (hy : ∀ᶠ i in (U : Filter ℕ), hhat G (y i) ≤ H * M i)
    (j : Fin G.n) : hgt (Fq := Fq) U M (uPt U G y j) ≤ ENNReal.ofReal H := by
  refine hgtSeq_le_of_canHeight U M hU (G.cd.ψ (G.cd.cls j)) (fun i => y i j) H ?_
  filter_upwards [hy] with i hi
  refine le_trans ?_ hi
  unfold hhat ZilberPink.Infra.FFHeight.canHeightProd
  rw [← hG.2 j]
  exact Finset.single_le_sum (f := fun k => ZilberPink.Infra.FFHeight.canHeight (G.φ k) (y i k))
    (fun k _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) (Finset.mem_univ j)

theorem rowLL_mem_L0 (M : ℕ → ℝ) (hU : UltraSetting U M) {lam : Fin G.cd.ℓ}
    (b : G.Idx lam → Einf G lam) (j : Fin G.n) :
    rowLL p w U G b j ∈ Sec9RowsStable.L0 Fq p U M hU := by
  unfold rowLL
  split_ifs
  · exact Sec9RowsStable.embedL_mem_L0 p w U M hU _
  · exact (Sec9RowsStable.L0 Fq p U M hU).zero_mem

theorem frakH_sub_le' (M : ℕ → ℝ) (hU : UltraSetting U M) (a c : Kst (Kb := Kb) U) :
    frakH hS M U (a - c) ≤ frakH hS M U a + frakH hS M U c := by
  rw [sub_eq_add_neg]
  refine (Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 _ _).trans ?_
  rw [Sec9Proofs.frakH_neg (Fq := Fq) U M]

/-- Lipschitz bound for a row with `|δ_j| ≤ ρ`. -/
theorem frakH_trunc_row_le (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (M : ℕ → ℝ) (hU : UltraSetting U M) {lam : Fin G.cd.ℓ} (ρ : ℝ)
    (k₀ : ℕ) (hk₀ : ρ ^ (G.cd.ψ lam).r < (Fintype.card Fq : ℝ) ^ k₀)
    (δ : G.Idx lam → Einf G lam) (hδ : ∀ j, ‖δ j‖ ≤ ρ) (z : Fin G.n → Kst (Kb := Kb) U) (N : ℕ) :
    frakH hS M U (∑ j, truncApply (rowLL p w U G δ j) N (z j)) ≤
      (p : ℝ≥0∞) ^ ((w * k₀ + 1 : ℕ) : ℤ) * ∑ j, frakH hS M U (z j) := by
  classical
  rw [sum_rowLL_eq G p w U (fun _ R z => truncApply R N z) (fun _ z => by simp [truncApply])]
  refine (Sec9RowsStable.frakH_sum_le U M hU _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ =>
    frakH_trunc_theta_le G p w U hq hG hmax M hU ρ k₀ hk₀ (δ j) (hδ j) _ N).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  rw [← Finset.sum_subtype (Finset.univ.filter fun j => G.cd.cls j = lam)
    (p := fun j => G.cd.cls j = lam) (by simp) (fun j => frakH hS M U (z j))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le

/-- **Quantitative left multiplication** (the Lipschitz version of
`Sec9RowsStable.isZero_smul`): if the partial sums of `R[x]` have `𝔥 ≤ K` eventually and `c ∈ 𝕃`
has no coefficients above `τ_0^A`, then those of `(cR)[x]` have `𝔥 ≤ p^{A+1} K + ε` eventually. -/
theorem frakH_trunc_smul_le (M : ℕ → ℝ) (hU : UltraSetting U M) {g : ℕ} (c : LL p U (Kb := Kb))
    (hc : c ∈ Sec9RowsStable.L0 Fq p U M hU) (A : ℤ) (hcA : ∀ i, A < i → c.coeff i = 0)
    (R : Fin g → LL p U (Kb := Kb)) (hRS : ∀ j, R j ∈ Sec9RowsStable.L0 Fq p U M hU)
    (x : Fin g → Kst (Kb := Kb) U) (hx : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) (K : ℝ≥0∞)
    (hK : ∀ᶠ N in atTop, frakH hS M U (truncApplyRow R N x) ≤ K) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ N in atTop, frakH hS M U (truncApplyRow (fun j => c * R j) N x) ≤
      (p : ℝ≥0∞) ^ (A + 1) * K + ε := by
  classical
  by_cases hKt : K = ⊤
  · refine Filter.Eventually.of_forall fun N => ?_
    rw [hKt, ENNReal.mul_top (ENNReal.zpow_pos (Sec9RowsStable.p_ne_zero' p)
      (Sec9RowsStable.p_ne_top' p) _).ne', top_add]
    exact le_top
  obtain ⟨A', hA'0, hcA'⟩ := c.bdd_nonneg
  set A0 : ℤ := max A' A
  have hcA0 : ∀ i, A0 < i → c.coeff i = 0 := fun i hi => hcA' i (by omega)
  have hA00 : 0 ≤ A0 := le_trans hA'0 (le_max_left _ _)
  choose Bj hBj0 hBj using fun j => (R j).bdd_nonneg
  set B : ℤ := ∑ j, Bj j
  have hB : ∀ j l, B < l → (R j).coeff l = 0 := fun j l hl => hBj j l
    (lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hBj0 j) (Finset.mem_univ j)) hl)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hBj0 j
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hK
  set C : ℝ≥0∞ := K + ∑ n ∈ Finset.Icc (-B) (max (n₀ : ℤ) B),
    frakH hS M U (Sec9RowsStable.Vs p U R x B n)
  have hCtop : C < ⊤ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hKt,
    ENNReal.sum_lt_top.2 fun n _ => Sec9RowsStable.Vs_lt_top p U M R x B hU hRS hx n⟩
  have hC : ∀ n : ℤ, frakH hS M U (Sec9RowsStable.Vs p U R x B n) ≤ C := by
    intro n
    by_cases h1 : n < -B
    · have : Sec9RowsStable.Vs p U R x B n = 0 := by
        unfold Sec9RowsStable.Vs; simp [Finset.Icc_eq_empty (show ¬ -n ≤ B by omega)]
      rw [this, Sec9Proofs.frakH_zero (Fq := Fq) U M]; exact zero_le
    by_cases h2 : n ≤ max (n₀ : ℤ) B
    · exact (Finset.single_le_sum (f := fun n => frakH hS M U (Sec9RowsStable.Vs p U R x B n))
        (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨by omega, h2⟩)).trans le_add_self
    · have hn : n = (n.toNat : ℤ) := by omega
      rw [hn, Sec9RowsStable.Vs_eq p U R x B hB _ (by omega)]
      exact (hn₀ _ (by omega)).trans le_self_add
  have hp1 : (p : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have htail : Tendsto (fun L : ℕ => C * (p : ℝ≥0∞) ^ (-(L : ℤ))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp1)
      (Or.inr hCtop.ne) (a := C)
    rw [mul_zero] at this
    refine this.congr fun L => ?_
    rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 htail _ hε)
  refine Filter.eventually_atTop.2 ⟨max (n₀ + L + B.toNat) (A0 + B).toNat, fun N hN => ?_⟩
  have hNAB : A0 + B ≤ N := by omega
  rw [Sec9RowsStable.trunc_smul_eq p U R x B c A0 hcA0 hB N hNAB]
  refine (Sec9RowsStable.frakH_sum_le U M hU _ _).trans ?_
  set V := fun n : ℤ => frakH hS M U (Sec9RowsStable.Vs p U R x B n)
  have hterm : ∀ i ∈ Finset.Icc (-(N : ℤ) - B) A0,
      frakH hS M U (c.coeff i * ((frobeniusEquiv (Kst (Kb := Kb) U) p : RingAut _) ^ i)
        (Sec9RowsStable.Vs p U R x B (N + i))) ≤
      (if i < -(L : ℤ) then (p : ℝ≥0∞) ^ i * C else 0) +
        (if -(L : ℤ) ≤ i ∧ i ≤ A then (p : ℝ≥0∞) ^ i * K else 0) := by
    intro i _
    by_cases hiA : i ≤ A
    · refine (Sec9RowsStable.frakH_term_le p U M hU _ _ (hc i) i).trans ?_
      by_cases hiL : i < -(L : ℤ)
      · rw [if_pos hiL]; exact le_add_right (mul_le_mul_right (hC _) _)
      · rw [if_neg hiL, if_pos ⟨by omega, hiA⟩, zero_add]
        refine mul_le_mul_right ?_ _
        have hn : N + i = ((N + i : ℤ).toNat : ℤ) := by omega
        show frakH hS M U (Sec9RowsStable.Vs p U R x B (N + i)) ≤ K
        rw [hn, Sec9RowsStable.Vs_eq p U R x B hB _ (by omega)]
        exact hn₀ _ (by omega)
    · rw [hcA i (by omega), zero_mul, Sec9Proofs.frakH_zero (Fq := Fq) U M]; exact zero_le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, add_comm]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter]
    calc _ ≤ ∑ i ∈ Finset.Icc (-(L : ℤ)) (A + 1 - 1), (p : ℝ≥0∞) ^ i * K := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => zero_le
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_left (Sec9RowsStable.geom_Icc_le p (A + 1) (-(L : ℤ))) _
  · rw [← Finset.sum_filter]
    calc _ ≤ ∑ i ∈ Finset.Icc (-(N : ℤ) - B) (-(L : ℤ) - 1), (p : ℝ≥0∞) ^ i * C := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => zero_le
          simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢; omega
      _ = C * ∑ i ∈ Finset.Icc (-(N : ℤ) - B) (-(L : ℤ) - 1), (p : ℝ≥0∞) ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ C * (p : ℝ≥0∞) ^ (-(L : ℤ)) := mul_le_mul_right (Sec9RowsStable.geom_Icc_le p _ _) _
      _ ≤ ε := hL L le_rfl

theorem frakH_trunc_smul_le' (M : ℕ → ℝ) (hU : UltraSetting U M) {ι : Type*} [Fintype ι]
    (c : LL p U (Kb := Kb)) (hc : c ∈ Sec9RowsStable.L0 Fq p U M hU) (A : ℤ)
    (hcA : ∀ i, A < i → c.coeff i = 0)
    (R : ι → LL p U (Kb := Kb)) (hRS : ∀ j, R j ∈ Sec9RowsStable.L0 Fq p U M hU)
    (x : ι → Kst (Kb := Kb) U) (hx : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤) (K : ℝ≥0∞)
    (hK : ∀ᶠ N in atTop, frakH hS M U (∑ l, truncApply (R l) N (x l)) ≤ K) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ N in atTop, frakH hS M U (∑ l, truncApply (c * R l) N (x l)) ≤
      (p : ℝ≥0∞) ^ (A + 1) * K + ε := by
  set e := (Fintype.equivFin ι).symm
  have hsum : ∀ (F : ι → Kst (Kb := Kb) U), ∑ l, F l = ∑ k, F (e k) := fun F =>
    (Equiv.sum_comp e F).symm
  have h := frakH_trunc_smul_le p U M hU c hc A hcA (R ∘ e) (fun k => hRS (e k)) (x ∘ e)
    (fun k => hx (e k)) K (hK.mono fun N hN => by
      unfold truncApplyRow; rw [hsum] at hN; exact hN) ε hε
  refine h.mono fun N hN => ?_
  rw [hsum]; exact hN

/-- `Φ^m = ψ_{T^m}` in `𝕃`. -/
def PhiM (lam : Fin G.cd.ℓ) (m : ℕ) : LL p U (Kb := Kb) :=
  embedL p w (Kst (Kb := Kb) U) (addSkew p w (endoOf G lam (tE G lam m : Kb)))

theorem isLead_PhiM (hq : Fintype.card Fq = p ^ w) (lam : Fin G.cd.ℓ) (m : ℕ) :
    ThetaAlg.IsLead (PhiM G p w U lam m) ((w : ℤ) * ((m * (G.cd.ψ lam).r : ℕ) : ℤ)) := by
  have hw := w_pos p w hq
  have hwz : (0 : ℤ) < w := by exact_mod_cast hw
  have hL := ThetaAlg.Ea_polyToK_lead G p (w := w) lam (pow_ne_zero m (Polynomial.X_ne_zero (R := Fq)))
  rw [Polynomial.natDegree_X_pow] at hL
  have hE : addSkew p w (endoOf G lam (tE G lam m : Kb)) = ThetaAlg.Ea G p w lam (polyToK (Polynomial.X ^ m)) := rfl
  unfold PhiM
  rw [hE]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [Sec9RowsStable.embedL_coeff p w U hw, if_pos (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ hwz.ne']
    exact (map_ne_zero_iff _ (algebraMap Kb (Kst (Kb := Kb) U)).injective).2 hL.1
  · rw [Sec9RowsStable.embedL_coeff p w U hw]
    split_ifs with hd
    · obtain ⟨n, rfl⟩ := hd
      rw [Int.mul_ediv_cancel_left _ hwz.ne', hL.2 n ?_, map_zero]
      by_contra h; push Not at h
      exact absurd hk (not_lt.2 (mul_le_mul_of_nonneg_left h hwz.le))
    · rfl

theorem PhiM_mem_L0 (M : ℕ → ℝ) (hU : UltraSetting U M) (lam : Fin G.cd.ℓ) (m : ℕ) :
    PhiM G p w U lam m ∈ Sec9RowsStable.L0 Fq p U M hU :=
  Sec9RowsStable.embedL_mem_L0 p w U M hU _

theorem trunc_PhiM (hq : Fintype.card Fq = p ^ w) (lam : Fin G.cd.ℓ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : ℕ → Kb, truncApply (PhiM G p w U lam m) N (uSeq U z) =
      uSeq U (fun i => psiAct (G.cd.ψ lam) (Polynomial.X ^ m) (z i)) := by
  have htE : ((tE G lam m : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    rw [tE_coe]; exact ThetaAlg.polyToK_mem G lam _
  obtain ⟨N1, hN1⟩ := ThetaAlg.endo_bdd G htE
  refine ⟨w * N1, fun N hN z => ?_⟩
  unfold PhiM
  rw [Sec9Algind.truncApply_embedL_addSkew p w U (w_pos p w hq) _ N1 hN1 N hN, ← hq]
  unfold uSeq
  rw [Sec9Wiring.evalAdd_mk U hN1]
  congr 1; funext i
  rw [tE_coe, ThetaAlg.endoOf_polyToK]; rfl

/-- `Θ(x) ∈ k̄((τ^{-1}))`. -/
def thetaK {lam : Fin G.cd.ℓ} (x : Einf G lam) : Lk (Kb := Kb) p w :=
  skewOf (s := qFrob p w) (thetaCoeff G x)

theorem thetaL_eq {lam : Fin G.cd.ℓ} (x : Einf G lam) :
    thetaL p w U G x = embedL p w (Kst (Kb := Kb) U) (thetaK G p w x) := rfl

theorem thetaK_add (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (x y : Einf G lam) : thetaK G p w (x + y) = thetaK G p w x + thetaK G p w y := by
  have h := ThetaFacts.thetaCoeff_sub G hG hmax (x + y) y
  rw [add_sub_cancel_right] at h
  have h' : thetaCoeff G (x + y) = thetaCoeff G x + thetaCoeff G y := by rw [h]; ring
  unfold thetaK
  rw [h', skewOf_add' p w (ThetaFacts.thetaCoeff_bddAbove G hG hmax x)
    (ThetaFacts.thetaCoeff_bddAbove G hG hmax y)]

theorem thetaK_coeff_zero (hG : IsNormalized G) (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ}
    (x : Einf G lam) (n : ℤ) (hn : ‖x‖ ^ (G.cd.ψ lam).r < (Fintype.card Fq : ℝ) ^ n) :
    (thetaK G p w x).coeff n = 0 := by
  unfold thetaK
  rw [skewOf_coeff p (ThetaFacts.thetaCoeff_bddAbove G hG hmax x)]
  exact ThetaFacts.thetaCoeff_eq_zero_of_lt G hG hmax x n hn

theorem thetaK_mul_endo (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (b : G.E lam)
    (hb : (b : Kb) ∈ endDiffs (G.cd.ψ lam)) (x : Einf G lam) :
    thetaK G p w (coeE G b * x) = ThetaAlg.Ea G p w lam (b : Kb) * thetaK G p w x := by
  unfold thetaK ThetaAlg.Ea
  rw [ThetaFacts.thetaCoeff_mul_endo G hG hmax b hb x,
    ThetaAlg.skewOf_twMul p hq (twOfAdd_bdd (ThetaAlg.endo_bdd G hb))
      (ThetaFacts.thetaCoeff_bddAbove G hG hmax x)]

theorem thetaK_mul_coeE (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) {lam : Fin G.cd.ℓ} (c : G.E lam) (x : Einf G lam) :
    thetaK G p w (coeE G c * x) = thetaK G p w (coeE G c) * thetaK G p w x := by
  obtain ⟨a, ha0, hac⟩ := ThetaAlg.exists_clear G hmax c
  set α : G.E lam := algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a)
  have hα : ((α : G.E lam) : Kb) = polyToK a := rfl
  have hαm : ((α : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    rw [hα]; exact ThetaAlg.polyToK_mem G lam a
  have hαc : ((α * c : G.E lam) : Kb) ∈ endDiffs (G.cd.ψ lam) := by
    rw [IntermediateField.coe_mul, hα]; exact hac
  have hθc : thetaK G p w (coeE G c) =
      (ThetaAlg.Ea G p w lam (polyToK a))⁻¹ * ThetaAlg.Ea G p w lam (polyToK a * (c : Kb)) := by
    unfold thetaK
    rw [ThetaFacts.thetaCoeff_coeE G hG hmax, ThetaAlg.thetaE_eq G p hq hmax c ha0 hac,
      skewOf_coeff_self]
  have hne : ThetaAlg.Ea G p w lam (polyToK a) ≠ 0 := ThetaAlg.Ea_polyToK_ne_zero G p lam ha0
  have key : ThetaAlg.Ea G p w lam (polyToK a) * thetaK G p w (coeE G c * x) =
      ThetaAlg.Ea G p w lam (polyToK a * (c : Kb)) * thetaK G p w x := by
    rw [← hα, ← thetaK_mul_endo G p w hq hG hmax α hαm, ← mul_assoc, ← coeE_mul',
      thetaK_mul_endo G p w hq hG hmax (α * c) hαc, IntermediateField.coe_mul]
  rw [hθc, mul_assoc, ← key, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **`Θ` is multiplicative on `E_{λ,∞}`.** Coefficientwise: approximate `c` by `c' ∈ E_λ`; the
errors `Θ((c - c') x)` and `Θ(c - c') Θ(x)` have top degree tending to `-∞`. -/
theorem thetaK_mul (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (c x : Einf G lam) :
    thetaK G p w (c * x) = thetaK G p w c * thetaK G p w x := by
  ext n
  set r := (G.cd.ψ lam).r
  have hq1 : (1 : ℝ) < Fintype.card Fq := Nat.one_lt_cast.2 Fintype.one_lt_card
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (‖x‖ ^ r) hq1
  -- choose `ε` with `ε^r < q^{n - D - 1}` and `(ε ‖x‖)^r < q^n`
  set t : ℝ := (Fintype.card Fq : ℝ) ^ (n - D - 1) with ht
  have htpos : 0 < t := zpow_pos (by linarith) _
  set tn : ℝ := (Fintype.card Fq : ℝ) ^ n with htn
  have htnpos : 0 < tn := zpow_pos (by linarith) _
  have hr0 : r ≠ 0 := (G.cd.ψ lam).r_pos.ne'
  have hx0 := norm_nonneg x
  set ε : ℝ := min 1 (min (t / 2) (min 1 tn / (2 * (‖x‖ + 1)))) with hεdef
  have hm1 : 0 < min 1 tn := lt_min one_pos htnpos
  have hε : 0 < ε := lt_min one_pos (lt_min (half_pos htpos) (div_pos hm1 (by linarith)))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεt : ε ^ r < t := by
    have h1 : ε ^ r ≤ ε := pow_le_of_le_one hε.le hε1 hr0
    have h2 : ε ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεx : ε * ‖x‖ ≤ min 1 tn / 2 := by
    have h2 : ε ≤ min 1 tn / (2 * (‖x‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : ε * (‖x‖ + 1) ≤ min 1 tn / 2 := by
      rw [le_div_iff₀ (by linarith)] at h2; linarith
    nlinarith
  have hεn : (ε * ‖x‖) ^ r < tn := by
    have h0 : 0 ≤ ε * ‖x‖ := mul_nonneg hε.le hx0
    have h1 : ε * ‖x‖ ≤ 1 := by linarith [min_le_left 1 tn]
    have h2 : (ε * ‖x‖) ^ r ≤ ε * ‖x‖ := pow_le_of_le_one h0 h1 hr0
    linarith [min_le_right 1 tn]
  obtain ⟨c', hc'⟩ := ThetaFacts.exists_coeE_near' G c hε
  set d : Einf G lam := c - coeE G c' with hd
  have hdn : ‖d‖ < ε := by rw [hd, norm_sub_rev]; exact hc'
  have hsplit1 : c * x = coeE G c' * x + d * x := by rw [hd]; ring
  have hsplit2 : c = coeE G c' + d := by rw [hd]; ring
  have hz1 : (thetaK G p w (d * x)).coeff n = 0 := by
    refine thetaK_coeff_zero G p w hG hmax _ n (lt_of_le_of_lt ?_ hεn)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le d x).trans
      (mul_le_mul_of_nonneg_right hdn.le hx0)) r
  have hdk : ∀ k, n - D - 1 < k → (thetaK G p w d).coeff k = 0 := fun k hk =>
    thetaK_coeff_zero G p w hG hmax d k (by
      calc ‖d‖ ^ r ≤ ε ^ r := pow_le_pow_left₀ (norm_nonneg _) hdn.le r
        _ < t := hεt
        _ ≤ _ := zpow_le_zpow_right₀ hq1.le hk.le)
  have hxk : ∀ k, (D : ℤ) < k → (thetaK G p w x).coeff k = 0 := fun k hk =>
    thetaK_coeff_zero G p w hG hmax x k (by
      calc ‖x‖ ^ r < (Fintype.card Fq : ℝ) ^ D := hD
        _ = (Fintype.card Fq : ℝ) ^ (D : ℤ) := (zpow_natCast _ _).symm
        _ ≤ _ := zpow_le_zpow_right₀ hq1.le hk.le)
  have hz2 : (thetaK G p w d * thetaK G p w x).coeff n = 0 :=
    (SkewLaurent.lead_mul hdk hxk).2 n (by omega)
  rw [hsplit1, thetaK_add G p w hG hmax, SkewLaurent.coeff_add, Pi.add_apply, hz1, add_zero,
    thetaK_mul_coeE G p w hq hG hmax, hsplit2, thetaK_add G p w hG hmax, add_mul,
    SkewLaurent.coeff_add, Pi.add_apply, hz2, add_zero]

theorem thetaL_mul (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} (c x : Einf G lam) :
    thetaL p w U G (c * x) = thetaL p w U G c * thetaL p w U G x := by
  rw [thetaL_eq, thetaL_eq, thetaL_eq, thetaK_mul G p w hq hG hmax,
    Sec9RowsStable.embedL_mul p w U (w_pos p w hq)]

theorem isZero_smul' (M : ℕ → ℝ) (hU : UltraSetting U M) {ι : Type*} [Fintype ι]
    (c : LL p U (Kb := Kb)) (hc : c ∈ Sec9RowsStable.L0 Fq p U M hU)
    (R : ι → LL p U (Kb := Kb)) (hRS : ∀ j, R j ∈ Sec9RowsStable.L0 Fq p U M hU)
    (x : ι → Kst (Kb := Kb) U) (hx : ∀ j, hgt (Fq := Fq) U M (x j) < ⊤)
    (hR : IsZeroInCompl hS M U R x) : IsZeroInCompl hS M U (fun l => c * R l) x := by
  set e := (Fintype.equivFin ι).symm
  have hsum : ∀ (F : ι → Kst (Kb := Kb) U), ∑ l, F l = ∑ k, F (e k) := fun F =>
    (Equiv.sum_comp e F).symm
  have h := Sec9RowsStable.isZero_smul p U M hU c hc (R ∘ e) (fun k => hRS (e k)) (x ∘ e)
    (fun k => hx (e k)) (by
      unfold IsZeroInCompletion truncApplyRow
      unfold IsZeroInCompl at hR
      simp only [hsum] at hR
      exact hR)
  unfold IsZeroInCompl
  simp only [hsum]
  exact h

theorem truncApply_neg (f : LL p U (Kb := Kb)) (N : ℕ) (v : Kst (Kb := Kb) U) :
    truncApply (-f) N v = -truncApply f N v := by
  unfold truncApply; simp [neg_mul, Finset.sum_neg_distrib]

theorem truncApply_sum {ι : Type*} (s : Finset ι) (f : ι → LL p U (Kb := Kb)) (N : ℕ)
    (v : Kst (Kb := Kb) U) : truncApply (∑ a ∈ s, f a) N v = ∑ a ∈ s, truncApply (f a) N v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [truncApply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold truncApply
    simp [add_mul, Finset.sum_add_distrib]

theorem thetaL_zero' (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} : thetaL p w U G (0 : Einf G lam) = 0 := by
  have h := thetaL_add G p w U hq hG hmax (0 : Einf G lam) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem thetaL_sum (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    {lam : Fin G.cd.ℓ} {ι : Type*} (s : Finset ι) (f : ι → Einf G lam) :
    thetaL p w U G (∑ a ∈ s, f a) = ∑ a ∈ s, thetaL p w U G (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using thetaL_zero' G p w U hq hG hmax
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, thetaL_add G p w U hq hG hmax, ih]

end Theta

/-- **Criterion for `b[y] = [z]`** (first half of `eq:hnorm`, in the form used by `lem:limit`).
Route: `RowEqU` is the vanishing of the partial sums of `(Θ(b), -1)` on `([y], [z])`. Multiply by
`Φ^m = ψ_{T^m}`: `Φ^m Θ(b) = Θ(T^m b) = Θ(c) + Θ(δ)` with `|δ| ≤ ρ`; the partial sums of `Θ(c)[y]`
are `[f_c(y)]` for large `N`, those of `Θ(δ)[y]` have `𝔥 ≤ K_ρ H` (Lipschitz constant of a series
of top degree bounded by `ρ`), and `𝔥([f_c(y) - ψ_{T^m} z]) ≤ K`. So the partial sums of `Φ^m(Θ(b),
-1)` have `𝔥 ≤ K + K_ρ H` eventually, and multiplying back by `Φ^{-m}` (top degree `-wrm`) gives
`≤ 2 p^{-wrm}(K + K_ρ H)`, for every `m`. -/
theorem rowEqU_criterion (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam) (y : ℕ → Fin G.n → Kb) (z : ℕ → Kb)
    (H : ℝ) (hy : ∀ᶠ i in (U : Filter ℕ), hhat G (y i) ≤ H * M i)
    (hz : ∀ᶠ i in (U : Filter ℕ), ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (z i) ≤ H * M i)
    (ρ K : ℝ)
    (hc : ∀ m : ℕ, ∃ c : G.Idx lam → G.E lam, IsIntRow G c ∧
      rowNorm G (fun j => Tpow G lam m * b j - coeE G (c j)) ≤ ρ ∧
      ∀ᶠ i in (U : Filter ℕ), ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)
        (rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i) -
          psiAct (G.cd.ψ lam) (Polynomial.X ^ m) (z i)) ≤ K * M i) :
    RowEqU p w U M G b y z := by
  classical
  set ψ := G.cd.ψ lam with hψ
  set r := ψ.r with hr
  have hq1 : (1 : ℝ) < (Fintype.card Fq : ℝ) := Nat.one_lt_cast.2 Fintype.one_lt_card
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (ρ ^ r) hq1
  have hyj := hgt_uPt_le G U hG M hU y H hy
  have hzf : hgtSeq (Fq := Fq) U M z ≤ ENNReal.ofReal H := hgtSeq_le_of_canHeight U M hU ψ z H hz
  set Bd : ℝ≥0∞ := (p : ℝ≥0∞) ^ ((w * k₀ + 1 : ℕ) : ℤ) * ∑ j, frakH hS M U (uPt U G y j) with hBd
  have hBdt : Bd < ⊤ := ENNReal.mul_lt_top (ENNReal.zpow_lt_top (Sec9RowsStable.p_ne_zero' p)
      (Sec9RowsStable.p_ne_top' p) _) (ENNReal.sum_lt_top.2 fun j _ =>
        (hyj j).trans_lt ENNReal.ofReal_lt_top)
  set K2 : ℝ≥0∞ := ENNReal.ofReal K + Bd with hK2
  have hK2t : K2 < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hBdt⟩
  set R : Fin G.n ⊕ Unit → LL p U (Kb := Kb) := Sum.elim (rowLL p w U G b) (fun _ => -1) with hR
  set X : Fin G.n ⊕ Unit → Kst (Kb := Kb) U := Sum.elim (uPt U G y) (fun _ => uSeq U z) with hX
  have hRS : ∀ l, R l ∈ Sec9RowsStable.L0 Fq p U M hU := by
    rintro (j | u)
    · exact rowLL_mem_L0 G p w U M hU b j
    · exact (Sec9RowsStable.L0 Fq p U M hU).neg_mem (Sec9RowsStable.L0 Fq p U M hU).one_mem
  have hXf : ∀ l, hgt (Fq := Fq) U M (X l) < ⊤ := by
    rintro (j | u)
    · exact (hyj j).trans_lt ENNReal.ofReal_lt_top
    · exact hzf.trans_lt ENNReal.ofReal_lt_top
  unfold RowEqU IsZeroInCompl
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- choose `m`
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hpinv : (p : ℝ≥0∞)⁻¹ < 1 :=
    ENNReal.inv_lt_one.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have htend : Tendsto (fun m : ℕ => (p : ℝ≥0∞) * K2 * (p : ℝ≥0∞)⁻¹ ^ m) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hpinv)
      (Or.inr (ENNReal.mul_lt_top (ENNReal.natCast_lt_top p) hK2t).ne) (a := (p : ℝ≥0∞) * K2)
    rwa [mul_zero] at this
  obtain ⟨m, hm⟩ := (Filter.eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 htend _ hε2)).imp
    fun m h => h m le_rfl
  have hm' : (p : ℝ≥0∞) ^ (-((w : ℤ) * ((m * r : ℕ) : ℤ)) + 1) * K2 ≤ ε / 2 := by
    refine le_trans ?_ hm
    have hw := w_pos p w hq
    have hr0 := ψ.r_pos
    have hle : -((w : ℤ) * ((m * r : ℕ) : ℤ)) + 1 ≤ -(m : ℤ) + 1 := by
      have : (m : ℤ) ≤ (w : ℤ) * ((m * r : ℕ) : ℤ) := by
        have h' : m ≤ w * (m * r) :=
          le_trans (Nat.le_mul_of_pos_right m hr0) (Nat.le_mul_of_pos_left _ hw)
        exact_mod_cast h'
      omega
    calc (p : ℝ≥0∞) ^ (-((w : ℤ) * ((m * r : ℕ) : ℤ)) + 1) * K2
        ≤ (p : ℝ≥0∞) ^ (-(m : ℤ) + 1) * K2 :=
          mul_le_mul_left (ENNReal.zpow_le_of_le hp1 hle) _
      _ = (p : ℝ≥0∞) * K2 * (p : ℝ≥0∞)⁻¹ ^ m := by
          rw [ENNReal.zpow_add (Sec9RowsStable.p_ne_zero' p) (Sec9RowsStable.p_ne_top' p),
            zpow_one, ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]; ring
  obtain ⟨c, hcint, hcρ, hcK⟩ := hc m
  set δ : G.Idx lam → Einf G lam := fun j => Tpow G lam m * b j - coeE G (c j) with hδ
  have hδb : ∀ j, ‖δ j‖ ≤ ρ := fun j =>
    (le_ciSup (f := fun j => ‖δ j‖) (Set.finite_range _).bddAbove j).trans hcρ
  set Φ := PhiM G p w U lam m with hΦ
  have hΦ0 : Φ ≠ 0 := (isLead_PhiM G p w U hq lam m).ne_zero
  have htE : ((tE G lam m : G.E lam) : Kb) ∈ endDiffs ψ := by
    rw [tE_coe]; exact ThetaAlg.polyToK_mem G lam _
  have hsplit : ∀ j, Φ * rowLL p w U G b j = rowLL p w U G (coeRow G c) j + rowLL p w U G δ j := by
    intro j
    unfold rowLL
    split_ifs with hj
    · rw [hΦ, PhiM, ← thetaL_mul_endo G p w U hq hG hmax _ htE, ← thetaL_add G p w U hq hG hmax]
      congr 1
      simp only [hδ, coeRow, Tpow_eq]; ring
    · simp
  obtain ⟨N₀, hN₀⟩ := trunc_int G p w U hq hG hmax c hcint y
  obtain ⟨N₁, hN₁⟩ := trunc_PhiM G p w U hq lam m
  have hneg : ∀ (f : LL p U (Kb := Kb)) N (v : Kst (Kb := Kb) U),
      truncApply (-f) N v = -truncApply f N v := fun f N v => by
    unfold truncApply; simp [neg_mul, Finset.sum_neg_distrib]
  have hbound : ∀ᶠ N in atTop, frakH hS M U (∑ l, truncApply (Φ * R l) N (X l)) ≤ K2 := by
    refine Filter.eventually_atTop.2 ⟨max N₀ N₁, fun N hN => ?_⟩
    have hA : ∑ j, truncApply (Φ * rowLL p w U G b j) N (uPt U G y j) =
        uSeq U (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i)) +
          ∑ j, truncApply (rowLL p w U G δ j) N (uPt U G y j) := by
      change truncApplyRow (fun j => Φ * rowLL p w U G b j) N (uPt U G y) = _
      rw [show (fun j => Φ * rowLL p w U G b j) =
          (fun j => rowLL p w U G (coeRow G c) j) + fun j => rowLL p w U G δ j from
          funext hsplit, Sec9RowsStable.truncApplyRow_add, ← hN₀ N (le_of_max_le_left hN)]
      rfl
    have hB : truncApply (Φ * -1) N (uSeq U z) =
        -uSeq U (fun i => psiAct ψ (Polynomial.X ^ m) (z i)) := by
      rw [mul_neg_one, hneg, hN₁ N (le_of_max_le_right hN)]
    have e1 : ∑ l, truncApply (Φ * R l) N (X l) =
        uSeq U (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i) -
          psiAct ψ (Polynomial.X ^ m) (z i)) +
          ∑ j, truncApply (rowLL p w U G δ j) N (uPt U G y j) := by
      rw [Fintype.sum_sum_type]
      simp only [hR, hX, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
      rw [hA, hB]
      unfold uSeq
      rw [show (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i) -
          psiAct ψ (Polynomial.X ^ m) (z i)) =
          (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i)) -
            fun i => psiAct ψ (Polynomial.X ^ m) (z i) from rfl, map_sub]
      ring
    rw [e1]
    refine (Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 _ _).trans (add_le_add ?_ ?_)
    · exact hgtSeq_le_of_canHeight U M hU ψ _ K (hcK)
    · exact frakH_trunc_row_le G p w U hq hG hmax M hU ρ k₀ hk₀ δ hδb _ N
  have hinvL := (isLead_PhiM G p w U hq lam m).inv
  have h := frakH_trunc_smul_le' p U M hU Φ⁻¹
    (Sec9RowsStable.L0_inv p U M hU Φ (PhiM_mem_L0 G p w U M hU lam m))
    (-((w : ℤ) * ((m * r : ℕ) : ℤ))) (fun i hi => hinvL.2 i hi) (fun l => Φ * R l)
    (fun l => (Sec9RowsStable.L0 Fq p U M hU).mul_mem (PhiM_mem_L0 G p w U M hU lam m) (hRS l))
    X hXf K2 hbound (ε / 2) hε2
  refine h.mono fun N hN => ?_
  simp only [inv_mul_cancel_left₀ hΦ0] at hN
  calc _ ≤ _ := hN
    _ ≤ ε / 2 + ε / 2 := add_le_add hm' le_rfl
    _ = ε := ENNReal.add_halves ε

/-- **`b[y] = 0` forces `‖b‖_{y_i}^r = o(M_i)`** (second half of `eq:hnorm`). Route: as in
`rowEqU_criterion`, `Φ^m Θ(b)[y] = 0` and `Φ^m Θ(b) = Θ(c) + Θ(δ)` give `𝔥([f_c(y)]) ≤ K_ρ H`, so
`ĥ(f_c(y_i)) ≤ (K_ρ H + 1) M_i` along `U`; then
`q^{rm} ‖b‖_{y_i}^r = ‖T^m b‖^r ≤ ‖c‖^r + ‖δ‖^r ≤ (K_ρ H + 1 + ρ^r H) M_i`, for every `m`. -/
theorem rowHt_tendsto_zero_of_isZero (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G)
    (hmax : HasMaxOrders G) (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M)
    (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam) (y : ℕ → Fin G.n → Kb) (H : ℝ)
    (hy : ∀ᶠ i in (U : Filter ℕ), hhat G (y i) ≤ H * M i)
    (h0 : IsZeroInCompl hS M U (rowLL p w U G b) (uPt U G y)) :
    Tendsto (fun i => rowHtInf G lam b (y i) / M i) (U : Filter ℕ) (𝓝 0) := by
  classical
  set ψ := G.cd.ψ lam with hψ
  set r := ψ.r with hr
  set q : ℝ := (Fintype.card Fq : ℝ) with hqdef
  have hq1 : (1 : ℝ) < q := Nat.one_lt_cast.2 Fintype.one_lt_card
  obtain ⟨ρ0, hρ0, happ⟩ := approx_proof G lam
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (ρ0 ^ r) hq1
  have hyj := hgt_uPt_le G U hG M hU y H hy
  set Bd : ℝ≥0∞ := (p : ℝ≥0∞) ^ ((w * k₀ + 1 : ℕ) : ℤ) * ∑ j, frakH hS M U (uPt U G y j) with hBd
  have hBd : Bd < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.zpow_lt_top (Sec9RowsStable.p_ne_zero' p)
      (Sec9RowsStable.p_ne_top' p) _) (ENNReal.sum_lt_top.2 fun j _ =>
        (hyj j).trans_lt ENNReal.ofReal_lt_top)
  set K' : ℝ := (1 + Bd).toReal with hK'
  have hK'0 : 0 ≤ K' := ENNReal.toReal_nonneg
  -- the bound for each `m`
  have key : ∀ m : ℕ, ∀ᶠ i in (U : Filter ℕ),
      rowHtInf G lam b (y i) ≤ (q ^ (r * m))⁻¹ * (((K' + 1) + ρ0 ^ r * H) * M i) := by
    intro m
    choose c hcI hc using fun j => happ (Tpow G lam m * b j)
    have hcint : IsIntRow G c := fun j => mem_endDiffs_of_intE G hG hmax _ (hcI j)
    set δ : G.Idx lam → Einf G lam := fun j => Tpow G lam m * b j - coeE G (c j) with hδ
    have hδb : ∀ j, ‖δ j‖ ≤ ρ0 := fun j => hc j
    set Φ := embedL p w (Kst (Kb := Kb) U) (addSkew p w (endoOf G lam (tE G lam m : Kb)))
    have htE : ((tE G lam m : G.E lam) : Kb) ∈ endDiffs ψ := by
      rw [tE_coe]; exact ThetaAlg.polyToK_mem G lam _
    have hΦ := Sec9RowsStable.isZero_smul p U M hU Φ (Sec9RowsStable.embedL_mem_L0 p w U M hU _)
      (rowLL p w U G b) (fun j => rowLL_mem_L0 G p w U M hU b j) (uPt U G y)
      (fun j => (hyj j).trans_lt ENNReal.ofReal_lt_top) h0
    have hsplit : ∀ j, Φ * rowLL p w U G b j =
        rowLL p w U G (coeRow G c) j + rowLL p w U G δ j := by
      intro j
      unfold rowLL
      split_ifs with hj
      · rw [← thetaL_mul_endo G p w U hq hG hmax _ htE, ← thetaL_add G p w U hq hG hmax]
        congr 1
        simp only [hδ, coeRow, Tpow_eq]; ring
      · simp
    obtain ⟨N₀, hN₀⟩ := trunc_int G p w U hq hG hmax c hcint y
    have hfin : hgtSeq (Fq := Fq) U M (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i)) ≤
        1 + Bd := by
      have hev := (ENNReal.tendsto_nhds_zero.1 hΦ) 1 one_pos
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hev
      set N := max N₀ N₁
      have h1 := hN₁ N (le_max_right _ _)
      have heq : truncApplyRow (fun j => Φ * rowLL p w U G b j) N (uPt U G y) =
          uSeq U (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i)) +
            ∑ j, truncApply (rowLL p w U G δ j) N (uPt U G y j) := by
        rw [show (fun j => Φ * rowLL p w U G b j) =
            (fun j => rowLL p w U G (coeRow G c) j) + fun j => rowLL p w U G δ j from
            funext hsplit, Sec9RowsStable.truncApplyRow_add]
        rw [← hN₀ N (le_max_left _ _)]; rfl
      have h2 : uSeq U (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i)) =
          truncApplyRow (fun j => Φ * rowLL p w U G b j) N (uPt U G y) -
            ∑ j, truncApply (rowLL p w U G δ j) N (uPt U G y j) := by
        rw [heq]; ring
      unfold hgtSeq hgt
      rw [h2]
      refine (frakH_sub_le' U M hU _ _).trans (add_le_add h1 ?_)
      exact frakH_trunc_row_le G p w U hq hG hmax M hU ρ0 k₀ hk₀ δ hδb _ N
    have hfin' : hgtSeq (Fq := Fq) U M (fun i => rowEvalB G G.cd.cls (fun j => (c j : Kb)) (y i)) ≤
        ENNReal.ofReal K' := by
      rw [hK', ENNReal.ofReal_toReal (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hBd⟩).ne]
      exact hfin
    have hcan := canHeight_le_of_hgtSeq U M hU ψ _ K' hK'0 hfin'
    filter_upwards [hcan, hy] with i hi hyi
    have hT := rowHtInf_tE G hG hmax m b (y i)
    have hle := rowHtInf_le G hG hmax (fun j => Tpow G lam m * b j) c (y i)
    rw [rowHtE_int G hG hmax c hcint] at hle
    have hnorm : ‖(fun j => Tpow G lam m * b j) - coeRow G c‖ ≤ ρ0 :=
      (pi_norm_le_iff_of_nonneg hρ0.le).2 fun j => hδb j
    have hA : absApow G lam (Polynomial.X ^ m) = q ^ (r * m) := by
      simp only [absApow, Polynomial.natDegree_X_pow, hqdef, hr, hψ]
    have hqm : 0 < q ^ (r * m) := pow_pos (by linarith) _
    have hhy : 0 ≤ hhat G (y i) := ZilberPink.Infra.FFHeight.canHeightProd_nonneg _ _
    have hpow : ‖(fun j => Tpow G lam m * b j) - coeRow G c‖ ^ r * hhat G (y i) ≤
        ρ0 ^ r * (H * M i) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnorm r) hyi hhy (pow_nonneg hρ0.le _)
    rw [hA] at hT
    rw [le_inv_mul_iff₀ hqm, ← hT]
    nlinarith
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact Filter.Eventually.of_forall fun i =>
      ha.trans_le (div_nonneg (rowHtInf_nonneg G hG hmax b (y i)) (hU.2.1 i).le)
  · set Cst := (K' + 1) + ρ0 ^ r * H
    have hr0 : 0 < r := ψ.r_pos
    obtain ⟨m, hm⟩ : ∃ m : ℕ, Cst < a * q ^ (r * m) := by
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Cst / a) (one_lt_pow₀ hq1 hr0.ne')
      refine ⟨m, ?_⟩
      rw [pow_mul]
      rwa [div_lt_iff₀ ha, mul_comm] at hm
    filter_upwards [key m] with i hi
    have hMi := hU.2.1 i
    have hqm : 0 < q ^ (r * m) := pow_pos (by linarith) _
    rw [div_lt_iff₀ hMi]
    calc rowHtInf G lam b (y i) ≤ (q ^ (r * m))⁻¹ * (Cst * M i) := hi
      _ < a * M i := by
        rw [inv_mul_lt_iff₀ hqm]
        nlinarith

/-- **Linear combinations** (`\widehat{𝓜}` is a left `𝕃`-module and `Θ` is a ring homomorphism):
if `A_a[y] = [z_a]` for every `a` and `∑_a Θ(c_a)[z_a] = 0`, then `(∑_a c_a A_a)[y] = 0`. -/
theorem isZero_comb (hq : Fintype.card Fq = p ^ w) (hG : IsNormalized G) (hmax : HasMaxOrders G)
    (U : Ultrafilter ℕ) (M : ℕ → ℝ) (hU : UltraSetting U M) (S : Fin G.cd.ℓ → ℕ)
    (A : ∀ lam, Fin (S lam) → G.Idx lam → Einf G lam) (y : ℕ → Fin G.n → Kb)
    (zs : (Σ lam, Fin (S lam)) → ℕ → Kb) (H : ℝ)
    (hy : ∀ᶠ i in (U : Filter ℕ), hhat G (y i) ≤ H * M i)
    (hzs : ∀ l, hgtSeq (Fq := Fq) U M (zs l) < ⊤)
    (hA : ∀ l : Σ lam, Fin (S lam), RowEqU p w U M G (A l.1 l.2) y (zs l))
    (lam : Fin G.cd.ℓ) (c : {l : Σ lam, Fin (S lam) // l.1 = lam} → Einf G lam)
    (h : IsZeroInCompl hS M U
      (fun l : Σ lam, Fin (S lam) => if h : l.1 = lam then thetaL p w U G (c ⟨l, h⟩) else 0)
      (fun l => uSeq U (zs l))) :
    IsZeroInCompl hS M U
      (rowLL p w U G (fun j => ∑ a : Fin (S lam), c ⟨⟨lam, a⟩, rfl⟩ * A lam a j)) (uPt U G y) := by
  classical
  have hyj := hgt_uPt_le G U hG M hU y H hy
  set ca : Fin (S lam) → Einf G lam := fun a => c ⟨⟨lam, a⟩, rfl⟩ with hca
  set P : Fin (S lam) → ℕ → Kst (Kb := Kb) U := fun a N =>
    ∑ j, truncApply (thetaL p w U G (ca a) * rowLL p w U G (A lam a) j) N (uPt U G y j) -
      truncApply (thetaL p w U G (ca a)) N (uSeq U (zs ⟨lam, a⟩)) with hP
  have hPt : ∀ a, Tendsto (fun N => frakH hS M U (P a N)) atTop (𝓝 0) := by
    intro a
    have hR := hA ⟨lam, a⟩
    unfold RowEqU at hR
    have h1 := isZero_smul' p U M hU (thetaL p w U G (ca a))
      (Sec9RowsStable.embedL_mem_L0 p w U M hU _) _ (by
        rintro (j | u)
        · exact rowLL_mem_L0 G p w U M hU _ j
        · exact (Sec9RowsStable.L0 Fq p U M hU).neg_mem (Sec9RowsStable.L0 Fq p U M hU).one_mem)
      _ (by
        rintro (j | u)
        · exact (hyj j).trans_lt ENNReal.ofReal_lt_top
        · exact hzs ⟨lam, a⟩) hR
    unfold IsZeroInCompl at h1
    refine h1.congr fun N => ?_
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, mul_neg_one,
      truncApply_neg, hP, sub_eq_add_neg]
  set Q : ℕ → Kst (Kb := Kb) U := fun N =>
    ∑ a, truncApply (thetaL p w U G (ca a)) N (uSeq U (zs ⟨lam, a⟩)) with hQ
  have hQt : Tendsto (fun N => frakH hS M U (Q N)) atTop (𝓝 0) := by
    unfold IsZeroInCompl at h
    refine h.congr fun N => ?_
    rw [Fintype.sum_sigma, Finset.sum_eq_single lam]
    · simp only [hQ, hca, dite_true]
    · intro lam' _ hne
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [hne, dite_false]
      simp [truncApply]
    · intro h0; exact absurd (Finset.mem_univ lam) h0
  have hsum : ∀ N, ∑ j, truncApply (rowLL p w U G (fun j => ∑ a, ca a * A lam a j) j) N
      (uPt U G y j) = ∑ a, P a N + Q N := by
    intro N
    have hrow : ∀ j, rowLL p w U G (fun j => ∑ a, ca a * A lam a j) j =
        ∑ a, thetaL p w U G (ca a) * rowLL p w U G (A lam a) j := by
      intro j
      unfold rowLL
      split_ifs with hj
      · rw [thetaL_sum G p w U hq hG hmax]
        exact Finset.sum_congr rfl fun a _ => thetaL_mul G p w U hq hG hmax _ _
      · simp
    simp only [hP, hQ, Finset.sum_sub_distrib, sub_add_cancel, hrow, truncApply_sum]
    exact Finset.sum_comm
  unfold IsZeroInCompl
  rw [show (fun N => frakH hS M U (∑ j, truncApply (rowLL p w U G
      (fun j => ∑ a, c ⟨⟨lam, a⟩, rfl⟩ * A lam a j) j) N (uPt U G y j))) =
      fun N => frakH hS M U (∑ a, P a N + Q N) from funext fun N => by rw [← hsum N]]
  have hle : ∀ N, frakH hS M U (∑ a, P a N + Q N) ≤ ∑ a, frakH hS M U (P a N) + frakH hS M U (Q N) :=
    fun N => (Sec9Proofs.frakH_add_le (Fq := Fq) U M hU.2.1 _ _).trans
      (add_le_add (Sec9RowsStable.frakH_sum_le U M hU _ _) le_rfl)
  have hlim : Tendsto (fun N => ∑ a, frakH hS M U (P a N) + frakH hS M U (Q N)) atTop (𝓝 0) := by
    have := (tendsto_finsetSum Finset.univ fun a _ => hPt a).add hQt
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun N => zero_le) hle

end Main

end

end ZilberPinkCurves.Hnorm
