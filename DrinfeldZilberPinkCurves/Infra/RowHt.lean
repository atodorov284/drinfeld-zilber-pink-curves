module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ApproxRel
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ContinuityGen
public import DrinfeldZilberPinkLowDim.Infra.ThetaAlg

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# API for row heights `rowHtE`, `rowHtInf` (`‖b‖_y^{r_λ}`, [LD, Section 5.3])

Part 1 (this section): elementary estimates for rows over `E_λ`.
-/

universe u v w

namespace ZilberPinkCurves.RowHt

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5 ZilberPinkLowDim.Sec5PolarProof Filter
open scoped Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- `∑_{j ∈ I_λ} ĥ_{ψ_λ}(y_j)`. -/
def blockHt (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) : ℝ :=
  ∑ j : G.Idx lam, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (y j.1)

theorem blockHt_nonneg (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) : 0 ≤ blockHt G lam y :=
  Finset.sum_nonneg fun _ _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _

/-- `rowEvalB` is additive under subtraction of rows with entries in `R_λ`. -/
theorem rowEvalB_sub (lam : Fin G.cd.ℓ) (c c' : G.Idx lam → Kb)
    (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) (hc' : ∀ i, c' i ∈ endDiffs (G.cd.ψ lam))
    (y : Fin G.n → Kb) :
    rowEvalB G G.cd.cls (fun i => c i - c' i) y =
      rowEvalB G G.cd.cls c y - rowEvalB G G.cd.cls c' y := by
  have hd : ∀ i, c i - c' i ∈ endDiffs (G.cd.ψ lam) := fun i => ThetaAlg.sub_mem G (hc i) (hc' i)
  rw [rowEvalB_eq_sum G lam _ hd, rowEvalB_eq_sum G lam _ hc, rowEvalB_eq_sum G lam _ hc',
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : endoOf G lam (c j) = endoOf G lam (c j - c' j) + endoOf G lam (c' j) := by
    rw [← endoOf_add G lam (hd j) (hc' j)]; congr 1; ring
  have h2 := PointClosureProof.evalAdd_add_coeff (Kb := Kb) (Fq := Fq) (C := Kb)
    (a := endoOf G lam (c j - c' j)) (b := endoOf G lam (c' j))
    (ThetaAlg.endo_bdd G (hd j)) (ThetaAlg.endo_bdd G (hc' j)) (y j.1)
  rw [← h1] at h2
  rw [h2]; ring

/-- `ĥ(f_c(y)) ≤ ρ^r ∑_j ĥ(y_j)` for a row `c ∈ R_λ^{I_λ}` with `|c_j| ≤ ρ`. -/
theorem canHeight_rowEvalB_le_norm (lam : Fin G.cd.ℓ) (c : G.Idx lam → Kb)
    (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcρ : ∀ i, absE (G.E lam) (c i) ≤ ρ) (y : Fin G.n → Kb) :
    ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (rowEvalB G G.cd.cls c y) ≤
      ρ ^ (G.cd.ψ lam).r * blockHt G lam y := by
  rw [rowEvalB_eq_sum G lam c hc y]
  refine (ZilberPink.Infra.FFHeight.canHeight_sum_le _ _ _).trans ?_
  unfold blockHt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := canHeight_evalAdd_endo_le G lam (b := endoOf G lam (c j)) (endoOf_spec G lam (hc j)).1
    (y j.1)
  rw [(endoOf_spec G lam (hc j)).2] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _))
  exact pow_le_pow_left₀ (absE_nonneg _ _) (hcρ j) _

/-- A clearing denominator of a row exists (maximal orders). -/
theorem exists_clearing_row (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    ∃ a : Polynomial Fq, a ≠ 0 ∧ ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam) := by
  obtain ⟨a, ha⟩ := exists_common_clearing G hmax (N := G.n) G.cd.cls (ι := Unit)
    (fun _ => lam) (fun _ => c) (fun _ => c)
  exact ⟨a (), (ha ()).1, (ha ()).2.1⟩

theorem clearDen_spec (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    clearDen G lam c ≠ 0 ∧ ∀ i, polyToK (clearDen G lam c) * (c i : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  Classical.epsilon_spec (p := fun a : Polynomial Fq =>
    a ≠ 0 ∧ ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) (exists_clearing_row G hmax lam c)

theorem absApow_pos (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : 0 < absApow G lam a := by
  unfold absApow
  have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  positivity

/-- `rowHtE c y = ĥ(f_{a c}(y)) / |a|^r` for every clearing `a` of `c`. -/
theorem rowHtE_eq (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (a : Polynomial Fq) (ha : a ≠ 0) (hac : ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam))
    (y : Fin G.n → Kb) :
    rowHtE G lam c y =
      hhatBlock G lam (rowEvalB G G.cd.cls (fun i => polyToK a * (c i : Kb)) y) /
        absApow G lam a := by
  obtain ⟨h0, h0c⟩ := clearDen_spec G hmax lam c
  set a0 := clearDen G lam c
  unfold rowHtE
  rw [div_eq_div_iff (absApow_pos G lam a0).ne' (absApow_pos G lam a).ne']
  have e1 := rowEvalB_polySmul G lam a (fun i => polyToK a0 * (c i : Kb)) h0c y
  have e2 := rowEvalB_polySmul G lam a0 (fun i => polyToK a * (c i : Kb)) hac y
  have e3 : rowEvalB G G.cd.cls (fun i => polyToK a * (polyToK a0 * (c i : Kb))) y =
      rowEvalB G G.cd.cls (fun i => polyToK a0 * (polyToK a * (c i : Kb))) y := by
    congr 1; funext i; ring
  have h1 := ZilberPink.Infra.FFHeight.canHeight_phi (G.cd.ψ lam) ha
    (rowEvalB G G.cd.cls (fun i => polyToK a0 * (c i : Kb)) y)
  have h2 := ZilberPink.Infra.FFHeight.canHeight_phi (G.cd.ψ lam) h0
    (rowEvalB G G.cd.cls (fun i => polyToK a * (c i : Kb)) y)
  rw [← e1, e3, e2, h2] at h1
  unfold hhatBlock absApow
  linarith

/-- `|rowHtE c y - rowHtE c' y| ≤ ρ^r ∑_j ĥ(y_j)` if `|c_i - c'_i| ≤ ρ`. -/
theorem rowHtE_sub_le (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c c' : G.Idx lam → G.E lam)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hcc : ∀ i, absE (G.E lam) ((c i - c' i : G.E lam) : Kb) ≤ ρ)
    (y : Fin G.n → Kb) :
    |rowHtE G lam c y - rowHtE G lam c' y| ≤ ρ ^ (G.cd.ψ lam).r * blockHt G lam y := by
  obtain ⟨a, ha⟩ := exists_common_clearing G hmax (N := G.n) G.cd.cls (ι := Unit)
    (fun _ => lam) (fun _ => c) (fun _ => c')
  obtain ⟨ha0, hac, hac'⟩ := ha ()
  rw [rowHtE_eq G hmax lam c (a ()) ha0 hac y, rowHtE_eq G hmax lam c' (a ()) ha0 hac' y,
    ← sub_div, abs_div, abs_of_pos (absApow_pos G lam (a ()))]
  rw [div_le_iff₀ (absApow_pos G lam _)]
  set X := rowEvalB G G.cd.cls (fun i => polyToK (a ()) * (c i : Kb)) y
  set X' := rowEvalB G G.cd.cls (fun i => polyToK (a ()) * (c' i : Kb)) y
  have hdiff : X - X' = rowEvalB G G.cd.cls
      (fun i => polyToK (a ()) * (((c i - c' i : G.E lam)) : Kb)) y := by
    rw [← rowEvalB_sub G lam _ _ hac hac' y]
    congr 1; funext i; push_cast; ring
  have hdm : ∀ i, polyToK (a ()) * (((c i - c' i : G.E lam)) : Kb) ∈ endDiffs (G.cd.ψ lam) :=
    fun i => by
      have := ThetaAlg.sub_mem G (hac i) (hac' i)
      convert this using 1; push_cast; ring
  have hq0 : (0 : ℝ) ≤ (Fintype.card Fq : ℝ) ^ (a ()).natDegree := by positivity
  have hb := canHeight_rowEvalB_le_norm G lam _ hdm ((Fintype.card Fq : ℝ) ^ (a ()).natDegree * ρ)
    (mul_nonneg hq0 hρ) (fun i => by
      have := absE_polyToK_mul G lam ha0 (c i - c' i)
      change absE (G.E lam) _ = _ at this
      rw [this]
      exact mul_le_mul_of_nonneg_left (hcc i) hq0) y
  rw [← hdiff] at hb
  have hl : |hhatBlock G lam X - hhatBlock G lam X'| ≤ hhatBlock G lam (X - X') := by
    unfold hhatBlock
    have h1 := ZilberPink.Infra.FFHeight.canHeight_add_le (G.cd.ψ lam) X' (X - X')
    have h2 := ZilberPink.Infra.FFHeight.canHeight_add_le (G.cd.ψ lam) X (X' - X)
    rw [add_sub_cancel] at h1
    rw [add_sub_cancel, ← neg_sub X X', ZilberPink.Infra.FFHeight.canHeight_neg] at h2
    rw [abs_le]; constructor <;> linarith
  refine hl.trans (hb.trans (le_of_eq ?_))
  unfold absApow
  rw [mul_pow, ← pow_mul, mul_comm (a ()).natDegree, mul_assoc]
  ring

/-! ## Part 2: the extension to rows over `E_{λ,∞}` -/

/-- Rows over `E_λ` as rows over `E_{λ,∞}`. -/
def coeRow (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) : G.Idx lam → Einf G lam :=
  fun i => coeE G (c i)

theorem norm_coeRow_sub_le (lam : Fin G.cd.ℓ) (c c' : G.Idx lam → G.E lam) (i : G.Idx lam) :
    absE (G.E lam) ((c i - c' i : G.E lam) : Kb) ≤ ‖coeRow G lam c - coeRow G lam c'‖ := by
  have h := norm_le_pi_norm (coeRow G lam c - coeRow G lam c') i
  simp only [coeRow, Pi.sub_apply] at h
  rw [coeE_sub, norm_coeE] at h
  exact h

theorem denseRange_coeRow (lam : Fin G.cd.ℓ) : DenseRange (coeRow G lam) := by
  refine Metric.denseRange_iff.mpr fun m r hr => ?_
  have h : ∀ i : G.Idx lam, ∃ e : G.E lam, ‖m i - coeE G e‖ < r / 2 :=
    fun i => exists_coeE_near G (m i) (half_pos hr)
  choose x hx using h
  refine ⟨x, ?_⟩
  refine (dist_pi_lt_iff hr).mpr fun i => ?_
  rw [dist_eq_norm]
  exact (hx i).trans (half_lt_self hr)

/-- The estimate of `rowHtE_sub_le` in terms of the norm of `E_{λ,∞}`-rows. -/
theorem rowHtE_sub_le' (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c c' : G.Idx lam → G.E lam)
    (y : Fin G.n → Kb) :
    |rowHtE G lam c y - rowHtE G lam c' y| ≤
      ‖coeRow G lam c - coeRow G lam c'‖ ^ (G.cd.ψ lam).r * blockHt G lam y :=
  rowHtE_sub_le G hmax lam c c' _ (norm_nonneg _) (norm_coeRow_sub_le G lam c c') y

/-- The limit defining `rowHtInf` exists. -/
theorem tendsto_rowHtE (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam)
    (y : Fin G.n → Kb) :
    ∃ L, Tendsto (fun c => rowHtE G lam c y) (comap (coeRow G lam) (𝓝 b)) (𝓝 L) := by
  have hne : (comap (coeRow G lam) (𝓝 b)).NeBot := by
    refine comap_neBot_iff.mpr fun t ht => ?_
    obtain ⟨_, h1, x, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_coeRow G lam b) t ht
    exact ⟨x, h1⟩
  refine cauchy_map_iff_exists_tendsto.mp ?_
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  set S := blockHt G lam y with hS
  have hS0 : 0 ≤ S := blockHt_nonneg G lam y
  set r := (G.cd.ψ lam).r with hr
  have hr1 : 1 ≤ r := (G.cd.ψ lam).r_pos
  set ρ := min (1 / 2) (ε / (4 * (S + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine ⟨(fun c => rowHtE G lam c y) '' (coeRow G lam ⁻¹' Metric.ball b ρ), ?_, ?_⟩
  · refine mem_map.mpr (mem_of_superset (preimage_mem_comap (Metric.ball_mem_nhds b hρ0)) ?_)
    intro x hx
    exact ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hx hx'
    have hxx : ‖coeRow G lam x - coeRow G lam x'‖ ≤ 2 * ρ := by
      have := norm_sub_le (coeRow G lam x - b) (coeRow G lam x' - b)
      rw [sub_sub_sub_cancel_right] at this
      linarith
    have h2ρ : 2 * ρ ≤ 1 := by
      have : ρ ≤ 1 / 2 := min_le_left _ _
      linarith
    have h3 : ‖coeRow G lam x - coeRow G lam x'‖ ^ r ≤ 2 * ρ := by
      calc _ ≤ ‖coeRow G lam x - coeRow G lam x'‖ ^ 1 := by
            refine pow_le_pow_of_le_one (norm_nonneg _) (hxx.trans h2ρ) hr1
        _ ≤ 2 * ρ := by rw [pow_one]; exact hxx
    have h4 : ρ ≤ ε / (4 * (S + 1)) := min_le_right _ _
    rw [Real.dist_eq]
    refine (rowHtE_sub_le' G hmax lam x x' y).trans_lt ?_
    calc _ ≤ 2 * ρ * S := mul_le_mul_of_nonneg_right h3 hS0
      _ ≤ 2 * (ε / (4 * (S + 1))) * (S + 1) := by
          gcongr
          linarith
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε

theorem neBot_comap_coeRow (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam) :
    (comap (coeRow G lam) (𝓝 b)).NeBot := by
  refine comap_neBot_iff.mpr fun t ht => ?_
  obtain ⟨_, h1, x, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_coeRow G lam b) t ht
  exact ⟨x, h1⟩

theorem tendsto_rowHtInf (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam)
    (y : Fin G.n → Kb) :
    Tendsto (fun c => rowHtE G lam c y) (comap (coeRow G lam) (𝓝 b))
      (𝓝 (rowHtInf G lam b y)) := by
  have := neBot_comap_coeRow G lam b
  exact tendsto_nhds_limUnder (tendsto_rowHtE G hmax lam b y)

/-- `|‖b‖_y^r - ‖c‖_y^r| ≤ |b - c|^r ∑_j ĥ(y_j)` for `c` over `E_λ`. -/
theorem rowHtInf_sub_coe_le (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (b : G.Idx lam → Einf G lam) (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    |rowHtInf G lam b y - rowHtE G lam c y| ≤
      ‖b - coeRow G lam c‖ ^ (G.cd.ψ lam).r * blockHt G lam y := by
  have := neBot_comap_coeRow G lam b
  have hf := ((tendsto_rowHtInf G hmax lam b y).sub_const (rowHtE G lam c y)).abs
  have hg : Tendsto (fun c' => ‖coeRow G lam c' - coeRow G lam c‖ ^ (G.cd.ψ lam).r *
      blockHt G lam y) (comap (coeRow G lam) (𝓝 b))
      (𝓝 (‖b - coeRow G lam c‖ ^ (G.cd.ψ lam).r * blockHt G lam y)) :=
    (((tendsto_comap (f := coeRow G lam) (x := 𝓝 b)).sub_const (coeRow G lam c)).norm.pow _).mul_const _
  exact le_of_tendsto_of_tendsto' hf hg fun c' => rowHtE_sub_le' G hmax lam c' c y

theorem rowHtInf_coe (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (y : Fin G.n → Kb) : rowHtInf G lam (coeRow G lam c) y = rowHtE G lam c y := by
  have h := rowHtInf_sub_coe_le G hmax lam (coeRow G lam c) c y
  rw [sub_self, norm_zero, zero_pow (G.cd.ψ lam).r_pos.ne', zero_mul, abs_nonpos_iff,
    sub_eq_zero] at h
  exact h

/-- **Lipschitz estimate** `|‖b‖_y^r - ‖b'‖_y^r| ≤ |b - b'|^r ∑_j ĥ(y_j)`. -/
theorem rowHtInf_sub_le (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (b b' : G.Idx lam → Einf G lam) (y : Fin G.n → Kb) :
    |rowHtInf G lam b y - rowHtInf G lam b' y| ≤
      ‖b - b'‖ ^ (G.cd.ψ lam).r * blockHt G lam y := by
  have := neBot_comap_coeRow G lam b'
  have hf := ((tendsto_rowHtInf G hmax lam b' y).const_sub (rowHtInf G lam b y)).abs
  have hg : Tendsto (fun c' => ‖b - coeRow G lam c'‖ ^ (G.cd.ψ lam).r * blockHt G lam y)
      (comap (coeRow G lam) (𝓝 b')) (𝓝 (‖b - b'‖ ^ (G.cd.ψ lam).r * blockHt G lam y)) :=
    ((((tendsto_comap (f := coeRow G lam) (x := 𝓝 b')).const_sub b).norm.pow _)).mul_const _
  exact le_of_tendsto_of_tendsto' hf hg fun c' => by
    simpa [abs_sub_comm] using rowHtInf_sub_coe_le G hmax lam b c' y

theorem rowHtInf_nonneg (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (b : G.Idx lam → Einf G lam) (y : Fin G.n → Kb) : 0 ≤ rowHtInf G lam b y := by
  have := neBot_comap_coeRow G lam b
  refine ge_of_tendsto' (tendsto_rowHtInf G hmax lam b y) fun c => ?_
  rw [rowHtE_eq G hmax lam c (clearDen G lam c) (clearDen_spec G hmax lam c).1
    (clearDen_spec G hmax lam c).2 y]
  exact div_nonneg (ZilberPink.Infra.FFHeight.canHeight_nonneg _ _) (absApow_pos G lam _).le

theorem continuous_rowHtInf (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) :
    Continuous fun b : G.Idx lam → Einf G lam => rowHtInf G lam b y := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
    (g := fun b' : G.Idx lam → Einf G lam => ‖b' - b‖ ^ (G.cd.ψ lam).r * blockHt G lam y)
    (fun _ => dist_nonneg) (fun b' => ?_) ?_)
  · rw [Real.dist_eq]; exact rowHtInf_sub_le G hmax lam b' b y
  · have h0 : Tendsto (fun b' : G.Idx lam → Einf G lam => ‖b' - b‖) (𝓝 b) (𝓝 0) := by
      have h := ((continuous_id.sub (continuous_const (y := b))).norm).tendsto b
      simpa using h
    have h1 := (h0.pow (G.cd.ψ lam).r).mul_const (blockHt G lam y)
    rwa [zero_pow (G.cd.ψ lam).r_pos.ne', zero_mul] at h1

/-- `∑_{j ∈ I_λ} ĥ(y_j) ≤ ĥ(y)` for a normalized product. -/
theorem blockHt_le_hhat (hG : IsNormalized G) (lam : Fin G.cd.ℓ) (y : Fin G.n → Kb) :
    blockHt G lam y ≤ hhat G y := by
  unfold blockHt hhat ZilberPink.Infra.FFHeight.canHeightProd
  have h1 : ∀ j : G.Idx lam, ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam) (y j.1) =
      ZilberPink.Infra.FFHeight.canHeight (G.φ j.1) (y j.1) := fun j => by
    rw [hG.2 j.1, j.2]
  simp_rw [h1]
  rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin G.n => G.cd.cls i = lam)
    (fun i => by simp) (fun i => ZilberPink.Infra.FFHeight.canHeight (G.φ i) (y i))]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => ZilberPink.Infra.FFHeight.canHeight_nonneg _ _)

/-- **`rowHt_lipschitz`**: `|‖b‖_y^r - ‖c‖_y^r| ≤ |b - c|^r ĥ(y)` for `c` over `E_λ`. -/
theorem rowHt_lipschitz (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (b : G.Idx lam → Einf G lam) (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    |rowHtInf G lam b y - rowHtE G lam c y| ≤
      ‖b - fun i => coeE G (c i)‖ ^ (G.cd.ψ lam).r * hhat G y :=
  (rowHtInf_sub_coe_le G hmax lam b c y).trans
    (mul_le_mul_of_nonneg_left (blockHt_le_hhat G hG lam y) (by positivity))

/-- `|‖b‖_y^r - ‖b'‖_y^r| ≤ |b - b'|^r ĥ(y)`. -/
theorem rowHtInf_lipschitz (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (b b' : G.Idx lam → Einf G lam) (y : Fin G.n → Kb) :
    |rowHtInf G lam b y - rowHtInf G lam b' y| ≤ ‖b - b'‖ ^ (G.cd.ψ lam).r * hhat G y :=
  (rowHtInf_sub_le G hmax lam b b' y).trans
    (mul_le_mul_of_nonneg_left (blockHt_le_hhat G hG lam y) (by positivity))

/-! ## Part 3: homogeneity under `A` -/

/-- `a ∈ A` as an element of `E_λ`. -/
def polyE (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : G.E lam :=
  algebraMap (RatFunc Fq) (G.E lam) (algebraMap (Polynomial Fq) (RatFunc Fq) a)

theorem coe_polyE (lam : Fin G.cd.ℓ) (a : Polynomial Fq) :
    ((polyE G lam a : G.E lam) : Kb) = polyToK a := rfl

/-- `‖a b‖_y^r = |a|^r ‖b‖_y^r` for `a ∈ A ∖ 0` and `b` over `E_λ`. -/
theorem rowHtE_polySmul (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (a : Polynomial Fq) (ha : a ≠ 0) (y : Fin G.n → Kb) :
    rowHtE G lam (fun i => polyE G lam a * c i) y = absApow G lam a * rowHtE G lam c y := by
  obtain ⟨h0, h0c⟩ := clearDen_spec G hmax lam c
  set a0 := clearDen G lam c
  have hac : ∀ i, polyToK a0 * ((polyE G lam a * c i : G.E lam) : Kb) ∈
      endDiffs (G.cd.ψ lam) := fun i => by
    have := (endoOf_polySmul G lam a (h0c i)).1
    convert this using 1
    simp only [IntermediateField.coe_mul, coe_polyE]; ring
  rw [rowHtE_eq G hmax lam _ a0 h0 hac y, rowHtE_eq G hmax lam c a0 h0 h0c y]
  have e1 := rowEvalB_polySmul G lam a (fun i => polyToK a0 * (c i : Kb)) h0c y
  have e2 : rowEvalB G G.cd.cls (fun i => polyToK a0 * ((polyE G lam a * c i : G.E lam) : Kb)) y =
      rowEvalB G G.cd.cls (fun i => polyToK a * (polyToK a0 * (c i : Kb))) y := by
    congr 1; funext i
    simp only [IntermediateField.coe_mul, coe_polyE]; ring
  rw [e2, e1, show hhatBlock G lam _ = _ from ZilberPink.Infra.FFHeight.canHeight_phi (G.cd.ψ lam) ha _]
  unfold absApow
  have : (0 : ℝ) < absApow G lam a0 := absApow_pos G lam a0
  unfold absApow at this
  push_cast
  field_simp

theorem coeE_mul' (lam : Fin G.cd.ℓ) (x y : G.E lam) :
    coeE G (x * y) = coeE G x * coeE G y := map_mul (coeEHom G lam) x y

/-- **Homogeneity under `A`**: `‖a b‖_y^r = |a|^r ‖b‖_y^r` for `a ∈ A ∖ 0`. -/
theorem rowHtInf_polySmul (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (b : G.Idx lam → Einf G lam) (a : Polynomial Fq) (ha : a ≠ 0) (y : Fin G.n → Kb) :
    rowHtInf G lam (fun i => coeE G (polyE G lam a) * b i) y =
      absApow G lam a * rowHtInf G lam b y := by
  refine (denseRange_coeRow G lam).induction_on b
    (isClosed_eq ((continuous_rowHtInf G hmax lam y).comp
      (continuous_pi fun i => continuous_const.mul (continuous_apply i)))
      (continuous_const.mul (continuous_rowHtInf G hmax lam y))) fun c => ?_
  have h1 : (fun i => coeE G (polyE G lam a) * coeRow G lam c i) =
      coeRow G lam (fun i => polyE G lam a * c i) := by
    funext i; exact (coeE_mul' G lam _ _).symm
  rw [h1, rowHtInf_coe G hmax, rowHtInf_coe G hmax, rowHtE_polySmul G hmax lam c a ha]

end

end ZilberPinkCurves.RowHt
