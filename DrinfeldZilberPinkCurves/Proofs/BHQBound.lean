module

public import DrinfeldZilberPinkCurves.Defs
public import DrinfeldZilberPinkLowDim.Proofs.Sec5ApproxRel
public import DrinfeldZilberPinkLowDim.Proofs.Polar
public import DrinfeldZilberPinkLowDim.Proofs.ParamConstruction
public import DrinfeldZilberPinkLowDim.Proofs.Sec5Approx

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Row heights over `E_λ` and the bound on `P'` (`prop:bh`, *Charts*)

API for `ZilberPinkCurves.rowHtE` / `rowHtInf` (`Defs.lean`) used in the proof of `prop:bh`:

* `rowHtE_eq` (homogeneity, [LD, Section 5.3]): `‖c‖_y^r = ĥ(f_{a c}(y)) / |a|^r` for every
  clearing `a`;
* `rowHtE_le_add`: `‖c'‖_y^r ≤ ‖c‖_y^r + ρ^r ĥ(y)` if `|c' - c| ≤ ρ`;
* `rowHtInf_coeE`: `rowHtInf` of a row over `E_λ` is `rowHtE` (continuity);
* `rowHtE_Q_le`: for `w ∈ R_{x,λ} ⊗ E_λ` with `|w_J| ≤ 1`, the `G_Q`-part `c` of `w` has
  `‖c‖_x^r ≤ ĥ(x)` (`Sec5.canHeight_rowEvalB_le`), and `‖c‖_x = ‖c‖_γ` (`rowHtE_Q_eq`);
* `absE_Q_le` (the manuscript's `|P'| ≤ c_γ^{-1} max(1, h₀)^{1/r}`): with `lem:gammanorm`.
-/

universe u v w

namespace ZilberPinkCurves.BHQBound

open DenisAxSchanuel WeakZilberPink WeakZilberPink.ProdModule ZilberPink ZilberPinkLowDim
  ZilberPinkLowDim.Sec5
open scoped Topology

noncomputable section

variable {Fq : Type w} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- Rows over `E_λ` have clearing denominators (maximal orders). -/
theorem exists_clear (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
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

theorem clearDen_spec (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    clearDen G lam c ≠ 0 ∧
      ∀ i, polyToK (clearDen G lam c) * (c i : Kb) ∈ endDiffs (G.cd.ψ lam) :=
  Classical.epsilon_spec (p := fun a : Polynomial Fq => a ≠ 0 ∧
    ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) (exists_clear G hmax lam c)

theorem absApow_pos (lam : Fin G.cd.ℓ) (a : Polynomial Fq) : 0 < absApow G lam a := by
  unfold absApow
  have : (0 : ℝ) < Fintype.card Fq := by exact_mod_cast Fintype.card_pos
  positivity

/-- `ĥ(f_{a c}(y)) / |a|^r` does not depend on the clearing `a`. -/
theorem ratio_eq (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb)
    {a b : Polynomial Fq} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam))
    (hb : ∀ i, polyToK b * (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    hhatBlock G lam (rowEvalB G G.cd.cls (fun i => polyToK a * (c i : Kb)) y) / absApow G lam a =
      hhatBlock G lam (rowEvalB G G.cd.cls (fun i => polyToK b * (c i : Kb)) y) /
        absApow G lam b := by
  have h1 := rowEvalB_polySmul G lam b _ ha y
  have h2 := rowEvalB_polySmul G lam a _ hb y
  have heq : (fun i => polyToK b * (polyToK a * (c i : Kb))) =
      (fun i => polyToK a * (polyToK b * (c i : Kb))) := by
    funext i; ring
  rw [heq, h2] at h1
  have h3 := congrArg (ZilberPink.Infra.FFHeight.canHeight (G.cd.ψ lam)) h1
  rw [ZilberPink.Infra.FFHeight.canHeight_phi _ ha0,
    ZilberPink.Infra.FFHeight.canHeight_phi _ hb0] at h3
  have hpa := absApow_pos G lam a
  have hpb := absApow_pos G lam b
  unfold hhatBlock
  unfold absApow at hpa hpb ⊢
  rw [div_eq_div_iff hpa.ne' hpb.ne']
  linarith

/-- **Homogeneity**: `rowHtE c y = ĥ(f_{a c}(y)) / |a|^r` for every clearing `a`. -/
theorem rowHtE_eq (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (y : Fin G.n → Kb) {a : Polynomial Fq} (ha0 : a ≠ 0)
    (ha : ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam)) :
    rowHtE G lam c y =
      hhatBlock G lam (rowEvalB G G.cd.cls (fun i => polyToK a * (c i : Kb)) y) /
        absApow G lam a := by
  obtain ⟨h0, hs⟩ := clearDen_spec G hmax lam c
  exact ratio_eq G lam c y h0 ha0 hs ha

/-- `‖c'‖_y^r ≤ ‖c‖_y^r + ρ^r ĥ(y)` if `|c' - c| ≤ ρ`. -/
theorem rowHtE_le_add (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (c c' : G.Idx lam → G.E lam) (y : Fin G.n → Kb) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hcc : ∀ i, absE (G.E lam) ((c' i - c i : G.E lam) : Kb) ≤ ρ) :
    rowHtE G lam c' y ≤ rowHtE G lam c y + ρ ^ (G.cd.ψ lam).r * hhat G y := by
  classical
  haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
    endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
  obtain ⟨a₁, ha₁0, ha₁⟩ := exists_clear G hmax lam c
  obtain ⟨a₂, ha₂0, ha₂⟩ := exists_clear G hmax lam c'
  set a := a₁ * a₂ with hadef
  have ha0 : a ≠ 0 := mul_ne_zero ha₁0 ha₂0
  have hpk : polyToK (Fq := Fq) (Kb := Kb) a = polyToK a₂ * polyToK a₁ := by
    rw [hadef, map_mul, mul_comm]
  have hpolyE : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f ∈ endDiffs (G.cd.ψ lam) :=
    fun f => ParamConstr.polyToK_mem_endDiffs _ (G.cd.ψ_s lam) f
  have hac : ∀ i, polyToK a * (c i : Kb) ∈ endDiffs (G.cd.ψ lam) := fun i => by
    rw [hpk, mul_assoc]; exact endDiffs_mul (hpolyE a₂) (ha₁ i)
  have hac' : ∀ i, polyToK a * (c' i : Kb) ∈ endDiffs (G.cd.ψ lam) := fun i => by
    rw [hadef, map_mul, mul_assoc]; exact endDiffs_mul (hpolyE a₁) (ha₂ i)
  set d : G.Idx lam → Kb := fun i => polyToK a * ((c' i - c i : G.E lam) : Kb) with hd
  have hdE : ∀ i, d i ∈ endDiffs (G.cd.ψ lam) := fun i => by
    have : d i = polyToK a * (c' i : Kb) + polyToK (Fq := Fq) (Kb := Kb) (-1) * (polyToK a * (c i : Kb)) := by
      simp only [hd, map_neg, map_one]; push_cast; ring
    rw [this]
    exact endDiffs_add (hac' i) (endDiffs_mul (hpolyE _) (hac i))
  rw [rowHtE_eq G hmax lam c' y ha0 hac', rowHtE_eq G hmax lam c y ha0 hac]
  have hsplit : rowEvalB G G.cd.cls (fun i => polyToK a * (c' i : Kb)) y =
      rowEvalB G G.cd.cls (fun i => polyToK a * (c i : Kb)) y + rowEvalB G G.cd.cls d y := by
    have e : (fun i => polyToK a * (c' i : Kb)) = (fun i => polyToK a * (c i : Kb)) + d := by
      funext i; simp only [hd, Pi.add_apply]; push_cast; ring
    unfold rowEvalB
    rw [e, Sec5PolarProof.rowPolyB_add G G.cd.cls _ _ hac hdE, map_add]
  -- `ĥ(f_d(y)) ≤ (|a| ρ)^r ĥ(y)`
  have hdint : ∀ i, (⟨d i, ParamConstr.endDiffs_subset_endField _ (hdE i)⟩ : G.E lam) ∈
      intE G lam := fun i => by
    obtain ⟨b, hb, hb0⟩ := hdE i
    have := Infra.EndoDegree.endDiff_isIntegral (G.cd.ψ lam) (G.cd.ψ_s lam) hb
    rw [hb0] at this
    exact this
  have hqa : absE (G.E lam) (polyToK (Fq := Fq) (Kb := Kb) a) =
      (Fintype.card Fq : ℝ) ^ a.natDegree := by
    have hne : algebraMap (Polynomial Fq) (RatFunc Fq) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr ha0
    change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) = _
    rw [absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, zpow_natCast]
  have hY := canHeight_rowEvalB_le G hG hmax lam y
    (fun i => ⟨d i, ParamConstr.endDiffs_subset_endField _ (hdE i)⟩) 0 hdint
    (Submodule.zero_mem _) ((Fintype.card Fq : ℝ) ^ a.natDegree * ρ) (by positivity) (fun i => by
      have hpE : polyToK (Fq := Fq) (Kb := Kb) a ∈ G.E lam :=
        ParamConstr.endDiffs_subset_endField _ (hpolyE a)
      have e : (((0 : G.Idx lam → G.E lam) i -
          (⟨d i, ParamConstr.endDiffs_subset_endField _ (hdE i)⟩ : G.E lam) : G.E lam) : Kb) =
          (-(⟨_, hpE⟩ * (c' i - c i) : G.E lam) : Kb) := by
        simp [hd]
      rw [e]
      change absEAbv G lam (-(⟨_, hpE⟩ * (c' i - c i))) ≤ _
      rw [AbsoluteValue.map_neg, map_mul]
      change absE (G.E lam) (polyToK a) * absE (G.E lam) ((c' i - c i : G.E lam) : Kb) ≤ _
      rw [hqa]
      exact mul_le_mul_of_nonneg_left (hcc i) (by positivity))
  have hadd := ZilberPink.Infra.FFHeight.canHeight_add_le (G.cd.ψ lam)
    (rowEvalB G G.cd.cls (fun i => polyToK a * (c i : Kb)) y) (rowEvalB G G.cd.cls d y)
  have hpa := absApow_pos G lam a
  have hrw : ((Fintype.card Fq : ℝ) ^ a.natDegree * ρ) ^ (G.cd.ψ lam).r =
      absApow G lam a * ρ ^ (G.cd.ψ lam).r := by
    unfold absApow; rw [mul_pow, ← pow_mul, mul_comm a.natDegree]
  rw [hrw] at hY
  unfold hhatBlock
  rw [hsplit, div_add' _ _ _ hpa.ne', div_le_div_iff_of_pos_right hpa]
  have hd' : (fun i => ((⟨d i, ParamConstr.endDiffs_subset_endField _ (hdE i)⟩ : G.E lam) : Kb)) =
      d := rfl
  rw [hd'] at hY
  nlinarith [hY, hadd]

/-- **Continuity**: `rowHtInf` of a row over `E_λ` is its `rowHtE`. -/
theorem rowHtInf_coeE (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) (y : Fin G.n → Kb) :
    rowHtInf G lam (fun i => coeE G (c i)) y = rowHtE G lam c y := by
  set g : (G.Idx lam → G.E lam) → (G.Idx lam → Einf G lam) := fun c i => coeE G (c i) with hg
  haveI : (Filter.comap g (𝓝 (g c))).NeBot :=
    Filter.comap_neBot fun t ht => ⟨c, mem_of_mem_nhds ht⟩
  refine Filter.Tendsto.limUnder_eq ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hr : 1 ≤ (G.cd.ψ lam).r := (G.cd.ψ lam).r_pos
  have hhy : 0 ≤ hhat G y := Infra.FFHeight.canHeightProd_nonneg G.φ y
  set H := hhat G y + 1 with hH
  have hH0 : 0 < H := by linarith
  set δ := min 1 (ε / (2 * H)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  rw [Filter.eventually_comap]
  filter_upwards [Metric.ball_mem_nhds (g c) hδ0] with b hb c' hc'
  subst hc'
  have hcc : ∀ i, absE (G.E lam) ((c' i - c i : G.E lam) : Kb) ≤ δ := fun i => by
    have h1 := (dist_le_pi_dist (g c') (g c) i).trans (Metric.mem_ball.mp hb).le
    rw [dist_eq_norm] at h1
    have e : g c' i - g c i = coeE G (c' i - c i) := by
      simp only [hg]; exact ((coeEHom G lam).map_sub _ _).symm
    rw [e, norm_coeE] at h1
    exact h1
  have hcc' : ∀ i, absE (G.E lam) ((c i - c' i : G.E lam) : Kb) ≤ δ := fun i => by
    have e : ((c i - c' i : G.E lam) : Kb) = -((c' i - c i : G.E lam) : Kb) := by
      simp
    rw [e, show absE (G.E lam) (-((c' i - c i : G.E lam) : Kb)) =
      absE (G.E lam) ((c' i - c i : G.E lam) : Kb) from by
        have := AbsoluteValue.map_neg (absEAbv G lam) (c' i - c i)
        exact this]
    exact hcc i
  have h1 := rowHtE_le_add G hG hmax lam c c' y δ hδ0.le hcc
  have h2 := rowHtE_le_add G hG hmax lam c' c y δ hδ0.le hcc'
  have hpow : δ ^ (G.cd.ψ lam).r ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by omega)
  have hb2 : δ ^ (G.cd.ψ lam).r * hhat G y < ε := by
    calc δ ^ (G.cd.ψ lam).r * hhat G y ≤ δ * H := by
          apply mul_le_mul hpow (by linarith) hhy hδ0.le
      _ ≤ ε / (2 * H) * H := mul_le_mul_of_nonneg_right (min_le_right _ _) hH0.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `f_c(x) = f_c(γ)` for a `G_Q`-row `c` when `x` and `γ` have the same `G_Q`-coordinates. -/
theorem rowEvalB_Q_eq (lam : Fin G.cd.ℓ) (qQ : Fin G.n → Bool) (c : G.Idx lam → Kb)
    (hc : ∀ i, c i ∈ endDiffs (G.cd.ψ lam)) (hcQ : ∀ j : G.Idx lam, qQ j.1 = false → c j = 0)
    (x γ : Fin G.n → Kb) (hγJ : ∀ i, qQ i = false → γ i = 0)
    (hxQ : ∀ i, qQ i = true → x i = γ i) :
    rowEvalB G G.cd.cls c x = rowEvalB G G.cd.cls c γ := by
  rw [rowEvalB_eq_sum G lam c hc, rowEvalB_eq_sum G lam c hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases hq : qQ j.1
  · have hc0 := hcQ j hq
    have hsp := Sec5PolarProof.endoOf_spec G lam (hc j)
    rw [hc0] at hsp
    have hz : endoOf G lam (c j) = 0 := by
      rw [hc0]
      funext n
      exact DenisAxSchanuel.morph_eq_zero_of_diff _ hsp.1 hsp.2 n
    simp [hz, evalAdd]
  · rw [hxQ j.1 hq]

/-- The `G_Q`-part of a row. -/
def qPart (lam : Fin G.cd.ℓ) (qQ : Fin G.n → Bool) (w : G.Idx lam → G.E lam) :
    G.Idx lam → G.E lam :=
  fun j => if qQ j.1 = true then w j else 0

/-- **`‖w_Q‖_x^r ≤ ĥ(x)`** for `w ∈ R_{x,λ} ⊗ E_λ` with `|w_J| ≤ 1`. -/
theorem rowHtE_Q_le (hG : IsNormalized G) (hmax : HasMaxOrders G) (lam : Fin G.cd.ℓ)
    (qQ : Fin G.n → Bool) (x : Fin G.n → Kb) (w : G.Idx lam → G.E lam)
    (hw : (fun i => (w i : Kb)) ∈ Submodule.span (G.E lam) (torsRel G Kb lam x))
    (hwJ : ∀ j : G.Idx lam, qQ j.1 = false → absE (G.E lam) (w j : Kb) ≤ 1) :
    rowHtE G lam (qPart G lam qQ w) x ≤ hhat G x := by
  classical
  set c := qPart G lam qQ w with hc
  obtain ⟨ha0, ha⟩ := clearDen_spec G hmax lam c
  set a := clearDen G lam c
  have hpolyE : ∀ f : Polynomial Fq, polyToK (Fq := Fq) (Kb := Kb) f ∈ endDiffs (G.cd.ψ lam) :=
    fun f => ParamConstr.polyToK_mem_endDiffs _ (G.cd.ψ_s lam) f
  set α : G.E lam := ⟨polyToK a, ParamConstr.endDiffs_subset_endField _ (hpolyE a)⟩ with hα
  have hc₁ : ∀ i, α * c i ∈ intE G lam := fun i => by
    obtain ⟨b, hb, hb0⟩ := ha i
    have := Infra.EndoDegree.endDiff_isIntegral (G.cd.ψ lam) (G.cd.ψ_s lam) hb
    rw [hb0] at this
    exact this
  have hu : (fun i => ((α * w i : G.E lam) : Kb)) ∈
      Submodule.span (G.E lam) (torsRel G Kb lam x) := by
    have : (fun i => ((α * w i : G.E lam) : Kb)) = α • fun i => (w i : Kb) := by
      ext i; simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ hw
  have hqa : absE (G.E lam) (polyToK (Fq := Fq) (Kb := Kb) a) =
      (Fintype.card Fq : ℝ) ^ a.natDegree := by
    haveI : FiniteDimensional (RatFunc Fq) (G.E lam) :=
      endField_finiteDimensional_rel (G.cd.ψ lam) (G.cd.ψ_s lam)
    have hne : algebraMap (Polynomial Fq) (RatFunc Fq) a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr ha0
    change absE (G.E lam) (algebraMap (RatFunc Fq) Kb _) = _
    rw [absE_algebraMap _ _ hne, RatFunc.intDegree_polynomial, zpow_natCast]
  have hY := canHeight_rowEvalB_le G hG hmax lam x (fun i => α * c i) (fun i => α * w i) hc₁ hu
    ((Fintype.card Fq : ℝ) ^ a.natDegree) (by positivity) (fun i => by
      change absEAbv G lam (α * w i - α * c i) ≤ _
      rw [← mul_sub, map_mul]
      change absE (G.E lam) (polyToK a) * absE (G.E lam) ((w i - c i : G.E lam) : Kb) ≤ _
      rw [hqa]
      refine mul_le_of_le_one_right (by positivity) ?_
      by_cases hq : qQ i.1 = true
      · have : w i - c i = 0 := by simp [hc, qPart, hq]
        rw [this]; simp [absE]
      · have hq' : qQ i.1 = false := by simpa using hq
        have : w i - c i = w i := by simp [hc, qPart, hq]
        rw [this]; exact hwJ i hq')
  have hrw : ((Fintype.card Fq : ℝ) ^ a.natDegree) ^ (G.cd.ψ lam).r = absApow G lam a := by
    unfold absApow; rw [← pow_mul, mul_comm a.natDegree]
  rw [hrw] at hY
  have hpa := absApow_pos G lam a
  rw [rowHtE_eq G hmax lam c x ha0 ha, div_le_iff₀ hpa]
  unfold hhatBlock
  have e : (fun i => ((α * c i : G.E lam) : Kb)) = fun i => polyToK a * (c i : Kb) := rfl
  rw [e] at hY
  linarith

/-- **The bound on `P'`** (manuscript, *Charts*: `|P'| ≤ c_γ^{-1} max(1, h₀)^{1/r}`), from
`lem:gammanorm` (`hγ`): for `w ∈ R_{x,λ} ⊗ E_λ` with `|w_J| ≤ 1` and `x` with `G_Q`-part `γ`,
`|w_j| ≤ max(1, ĥ(x)/c_γ^r)` on the `G_Q`-columns. -/
theorem absE_Q_le (hG : IsNormalized G) (hmax : HasMaxOrders G) (qQ : Fin G.n → Bool)
    (γ : Fin G.n → Kb) (hγJ : ∀ i, qQ i = false → γ i = 0) (cγ : ℝ) (hcγ : 0 < cγ)
    (hγ : ∀ (lam : Fin G.cd.ℓ) (b : G.Idx lam → Einf G lam), IsQRow G qQ b →
      (cγ * rowNorm G b) ^ (G.cd.ψ lam).r ≤ rowHtInf G lam b γ)
    (x : Fin G.n → Kb) (hxQ : ∀ i, qQ i = true → x i = γ i) (lam : Fin G.cd.ℓ)
    (w : G.Idx lam → G.E lam)
    (hw : (fun i => (w i : Kb)) ∈ Submodule.span (G.E lam) (torsRel G Kb lam x))
    (hwJ : ∀ j : G.Idx lam, qQ j.1 = false → absE (G.E lam) (w j : Kb) ≤ 1)
    (j : G.Idx lam) (hj : qQ j.1 = true) :
    absE (G.E lam) (w j : Kb) ≤ max 1 (hhat G x / cγ ^ (G.cd.ψ lam).r) := by
  classical
  set c := qPart G lam qQ w with hc
  set b : G.Idx lam → Einf G lam := fun i => coeE G (c i) with hb
  have hbQ : IsQRow G qQ b := fun i hi => by
    have : c i = 0 := by simp [hc, qPart, hi]
    simp only [hb, this]
    exact (coeEHom G lam).map_zero
  have h1 := hγ lam b hbQ
  rw [hb, rowHtInf_coeE G hG hmax lam c γ] at h1
  obtain ⟨ha0, ha⟩ := clearDen_spec G hmax lam c
  have hcQ : ∀ i : G.Idx lam, qQ i.1 = false →
      polyToK (clearDen G lam c) * (c i : Kb) = 0 := fun i hi => by
    simp [hc, qPart, hi]
  have hxγ : rowHtE G lam c γ = rowHtE G lam c x := by
    unfold rowHtE
    rw [rowEvalB_Q_eq G lam qQ _ ha hcQ x γ hγJ hxQ]
  rw [hxγ] at h1
  have h2 := h1.trans (rowHtE_Q_le G hG hmax lam qQ x w hw hwJ)
  set t := absE (G.E lam) (w j : Kb) with ht
  have ht0 : 0 ≤ t := absE_nonneg _ _
  have htn : t ≤ rowNorm G b := by
    have e : ‖b j‖ = t := by
      rw [hb, norm_coeE]
      simp [hc, qPart, hj, ht]
    rw [← e]
    exact le_ciSup (f := fun i => ‖b i‖) (Set.finite_range _).bddAbove j
  have hr : 1 ≤ (G.cd.ψ lam).r := (G.cd.ψ lam).r_pos
  rcases le_or_gt t 1 with h | h
  · exact le_max_of_le_left h
  · refine le_max_of_le_right ?_
    have hcr : 0 < cγ ^ (G.cd.ψ lam).r := pow_pos hcγ _
    rw [le_div_iff₀ hcr]
    have h3 : (cγ * t) ^ (G.cd.ψ lam).r ≤ hhat G x :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left htn hcγ.le) _).trans h2
    have h4 : t ≤ t ^ (G.cd.ψ lam).r := le_self_pow₀ h.le (by omega)
    calc t * cγ ^ (G.cd.ψ lam).r ≤ t ^ (G.cd.ψ lam).r * cγ ^ (G.cd.ψ lam).r :=
          mul_le_mul_of_nonneg_right h4 hcr.le
      _ = (cγ * t) ^ (G.cd.ψ lam).r := by rw [mul_pow, mul_comm]
      _ ≤ hhat G x := h3

end

end ZilberPinkCurves.BHQBound
